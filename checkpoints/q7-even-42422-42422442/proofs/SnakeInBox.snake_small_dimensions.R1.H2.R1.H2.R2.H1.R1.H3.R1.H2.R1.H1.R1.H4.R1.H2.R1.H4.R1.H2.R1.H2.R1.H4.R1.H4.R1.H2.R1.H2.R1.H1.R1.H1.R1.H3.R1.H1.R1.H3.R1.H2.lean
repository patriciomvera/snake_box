import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s29740 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277107) (lf 57349) (lf 57349)) (node (lf 99517413499013) (lf 7896161313535881281566) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713432342661) (lf 1130531060959739942) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 1062939679260966944) (lf 1876069) (lf 1876069))) (node (node (lf 109961364447364) (lf 3309929) (lf 109961364447364) (lf 109961364447364)) (node (lf 11142112669538808283150) (lf 9371954901322555981888) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128656552321162) (lf 1130537662458789992) (lf 128656552321162) (lf 128656552321162)) (node (lf 15906726061) (lf 8781532974780047196196) (lf 15906726061) (lf 15906726061))) (node (node (lf 86321931657363) (lf 95668115193886) (lf 86321931657363) (lf 86321931657363)) (node (lf 30239992635415) (lf 1130504670935449612) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852433429) (lf 8560181037701221892104) (lf 7852433429) (lf 7852433429)) (node (lf 134706483601589) (lf 9076861042636729712710) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 18143619751945) (lf 139654889193596) (lf 18143619751945) (lf 18143619751945)) (node (lf 1400987) (lf 738675561106538518) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 7674674275065304383502) (lf 1663131) (lf 1663131)) (lf 70926889394241))) (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 100067236438150) (lf 7822284272944942678060) (lf 100067236438150) (lf 100067236438150)) (node (lf 127008023044231) (lf 1130531062167699512) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443547845) (lf 1071957873766367264) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887797121270128132100) (lf 3309943) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8781505959233624260750) (lf 9298113888429124780108) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 1153059509691744372) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438291503) (lf 9076861023945032040484) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 6641530511650192507012) (lf 1409068) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968418967) (lf 698139315632504846) (lf 135801968418967) (lf 135801968418967)) (node (lf 7986667591) (lf 7231862344203410636812) (lf 7986667591) (lf 7986667591)) (lf 13798700558169410289718)) (node (node (lf 101165338640520) (lf 105563317338136) (lf 101165338640520) (lf 101165338640520)) (node (lf 16980123837) (lf 1107970730551590934) (lf 16980123837) (lf 16980123837)) (node (lf 15101304989) (lf 1107966880112705556) (lf 15101304989) (lf 15101304989)) (lf 3260675))) (node (node (node (lf 1105927) (lf 3539277) (lf 1105927) (lf 1105927)) (node (lf 1333122668064718884) (lf 112161863598126) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 57729259986953) (lf 1098986071620747332) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 1107994367903711264) (lf 16577798375) (lf 16577798375))) (node (node (lf 2080497671) (lf 3473791) (lf 2080497671) (lf 2080497671)) (node (lf 1482805) (lf 1130481580922486792) (lf 1482805) (lf 1482805)) (node (lf 7449698319) (lf 7231799291609604079624) (lf 7449698319) (lf 7449698319)) (node (lf 1958121) (lf 9076861025044543668262) (lf 1958121) (lf 1958121))) (node (node (lf 84023517546408279848181766) (lf 1474612) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4362543157) (lf 1044920335231418382) (lf 4362543157) (lf 4362543157)) (node (lf 6510272597) (lf 9445669791436188024844) (lf 6510272597) (lf 6510272597)) (lf 1040507)) (node (node (lf 990878240020267148) (lf 7822230220953321111580) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228243487) (lf 130852286480416) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 8707908119275567382548) (lf 8523603999) (lf 8523603999)) (lf 3195157))) (node (node (node (lf 11208351879) (lf 3539291) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238057828838834188) (lf 109963377180726) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595147913) (lf 1044949473161969744) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 6789149506826970382372) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 138548666662936) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 1130517864806744072) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 6789149491433807593480) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 9076861034940148318264) (lf 7852679219) (lf 7852679219))) (node (node (lf 118209782145159) (lf 117661166649416) (lf 118209782145159) (lf 118209782145159)) (node (lf 516147) (lf 828747553519894548) (lf 516147) (lf 516147)) (node (lf 761931) (lf 1098956382188863502) (lf 761931) (lf 761931)) (lf 2089087)) (node (node (lf 8191210140077751713934) (lf 139648446742556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806492703664705601568) (lf 1044925283906158628) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 140752589668572) (lf 7305739397988488773654) (lf 140752589668572) (lf 140752589668572)) (lf 3490079)))) (node (node (node (node (lf 1161938600137375748) (lf 3473719) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 125356406571173) (lf 138549069316126) (lf 125356406571173) (lf 125356406571173)) (node (lf 117111747289221) (lf 1130534359494672422) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258149) (lf 828753594659684384) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033287691) (lf 3211631) (lf 5033287691) (lf 5033287691)) (node (lf 11142328850567594819598) (lf 112163608428616) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535388872717) (lf 1071986464089030764) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484325) (lf 8781541981979301953572) (lf 16980484325) (lf 16980484325))) (node (node (lf 117108525670547) (lf 109961766567966) (lf 117108525670547) (lf 117108525670547)) (node (lf 93694038668630720082395158) (lf 936833944040112140) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007206597) (lf 9445669789237164769288) (lf 134705007206597) (lf 134705007206597)) (node (lf 134705544077493) (lf 9076861048134287851600) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3825410069) (lf 6420241640352802766872) (lf 3825410069) (lf 3825410069)) (node (lf 4362575925) (lf 882790749182656534) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 7674737325460087685134) (lf 6510321741) (lf 6510321741)) (lf 17249067233))) (node (node (node (lf 4630814725) (lf 3260741) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981531652230) (lf 109962706092076) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1035945575462789254) (lf 1130534360702631992) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1892455) (lf 936856480001851424) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835723) (lf 3219847) (lf 112711552835723) (lf 112711552835723)) (node (lf 1581229) (lf 139651667968076) (lf 1581229) (lf 1581229)) (node (lf 121509793800333) (lf 8559919828922833928200) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943791) (lf 7674674288259443916838) (lf 16040943791) (lf 16040943791))) (node (node (lf 7822230220957683957892) (lf 105564793733166) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925158) (lf 738675560569667598) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 8781388846397831544844) (lf 65426780905495) (lf 65426780905495)) (lf 135805995245751)) (node (node (lf 1286299) (lf 7896161310237346398232) (lf 1286299) (lf 1286299)) (node (lf 12684992669) (lf 91269867290656) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 7674584206371291693076) (lf 16980353229) (lf 16980353229)) (lf 3350935))) (node (node (node (lf 4764803079) (lf 3244369) (lf 4764803079) (lf 4764803079)) (node (lf 11611234443) (lf 139649654702126) (lf 11611234443) (lf 11611234443)) (node (lf 7047028805) (lf 1153059506470518852) (lf 7047028805) (lf 7047028805)) (node (lf 16040911047) (lf 1107999865461932064) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938911367) (lf 86871619387416) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864341) (lf 85221278220296) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322920488879407054862) (lf 828737101985218568) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 15906709713) (lf 8560172056890246201400) (lf 15906709713) (lf 15906709713))) (node (node (lf 87421443301511) (lf 116560447045686) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288719541) (lf 1071941932995690510) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510272537) (lf 9445840928222028414988) (lf 6510272537) (lf 6510272537)) (lf 2056427)) (node (node (lf 1302559) (lf 9297978754052024352796) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 140754333728800) (lf 12953575583) (lf 12953575583)) (node (lf 17114587351) (lf 1044917583901622294) (lf 17114587351) (lf 17114587351)) (lf 3277079))) (node (node (node (lf 13356032135) (lf 3490145) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125901) (lf 9371909859828724056118) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035209) (lf 1071971070926241872) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943787) (lf 8560036937906308562980) (lf 16040943787) (lf 16040943787))) (node (node (lf 7748434236364146507923) (lf 95667980976156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 1130533257969762312) (lf 134702322458773) (lf 134702322458773)) (node (lf 12470512451469814947858) (lf 8781397851398063046664) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16443662515) (lf 8560226106682844512324) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026202252887867526) (lf 1671244) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564861) (lf 1130512368053829652) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 6789140487533087719438) (lf 1810643) (lf 1810643)) (lf 115457101795695841518534718)) (node (node (lf 35736342749209) (lf 7527055295275178770462) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953559225) (lf 1107975678689460260) (lf 12953559225) (lf 12953559225)) (node (lf 843877) (lf 7674737329858134196246) (lf 843877) (lf 843877)) (lf 3309863)))) (node (node (node (node (lf 1138823) (lf 3473723) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 95669054717996) (lf 1368103) (lf 1368103)) (node (lf 1026937276696404100) (lf 1153059504457252902) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 6778560549) (lf 1044926379994693664) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 11745419407) (lf 9298113886230101524552) (lf 11745419407) (lf 11745419407)) (node (lf 100344827939109294114947084) (lf 1108015261108060268) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484269) (lf 8707800041680603316260) (lf 16980484269) (lf 16980484269))) (node (node (lf 117108525703317) (lf 1294366) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669491) (lf 1062934733606715404) (lf 135802102669491) (lf 135802102669491)) (node (lf 990909030104334484) (lf 5534662810227242549260) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1103514964915290292) (lf 9076897092324469669996) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 84122774184073) (lf 7527055291976643887128) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074925) (lf 1044920335768289302) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 9076861011850404134926) (lf 8389369941) (lf 8389369941)) (lf 17249050817))) (node (node (node (lf 13221568645) (lf 3211591) (lf 13221568645) (lf 13221568645)) (node (lf 3825524745) (lf 117659287601196) (lf 3825524745) (lf 3825524745)) (node (lf 4899528773) (lf 891820488761327684) (lf 4899528773) (lf 4899528773)) (node (lf 7047274535) (lf 1098986069003108384) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552966797) (lf 3441021) (lf 112711552966797) (lf 112711552966797)) (node (lf 7717953587) (lf 138552827412566) (lf 7717953587) (lf 7717953587)) (node (lf 8707800064226900869260) (lf 6124958618387998687240) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773485231) (lf 7674728331454972461094) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47830836387863) (lf 117659421818926) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 828747553117241358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976533143) (lf 7231952416195958210572) (lf 122609976533143) (lf 122609976533143)) (lf 135805189939383)) (node (node (lf 18143888187405) (lf 123155503644696) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 107762541953056) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 7231952420594004721684) (lf 6510338135) (lf 6510338135)) (lf 3178761))) (node (node (node (lf 2617434119) (lf 3211609) (lf 2617434119) (lf 2617434119)) (node (lf 1053937981860438154) (lf 9298023803242437673012) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5436416009) (lf 1062958374113345606) (lf 5436416009) (lf 5436416009)) (node (lf 15503777959) (lf 1153049056546455584) (lf 15503777959) (lf 15503777959))) (node (node (lf 95668115988618) (lf 100065759117336) (lf 95668115988618) (lf 95668115988618)) (node (lf 101716973740197) (lf 1130494775062216712) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223437) (lf 1107960283042938888) (lf 6510223437) (lf 6510223437)) (node (lf 17248886993) (lf 8781541992974418231352) (lf 17248886993) (lf 17248886993))) (node (node (lf 118207768879239) (lf 109964048269376) (lf 118207768879239) (lf 118207768879239)) (node (lf 105565532897460) (lf 1107970730014720014) (lf 105565532897460) (lf 105565532897460)) (node (lf 5704851481) (lf 738668406630514702) (lf 5704851481) (lf 5704851481)) (lf 114852675792889672121417788)) (node (node (lf 86441664369572614550798358) (lf 7822338307344378200092) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325175) (lf 1130504672546062372) (lf 17114325175) (lf 17114325175)) (node (lf 70925010313297) (lf 6125057705276382412822) (lf 70925010313297) (lf 70925010313297)) (lf 3440925))) (node (node (node (lf 9740205143286557491204) (lf 3195235) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12684992653) (lf 112163071557696) (lf 12684992653) (lf 12684992653)) (node (lf 1044945627757707400) (lf 1130538760359821392) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792478765) (lf 7305739405685070168100) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 46731190542357) (lf 112160655638556) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 1130537656016338952) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 8560117987306438590472) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 9076843027138708570180) (lf 2007157) (lf 2007157))) (node (node (lf 13745439023113) (lf 138552693194836) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056381) (lf 1130531059751780372) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 8560027918612425900046) (lf 1827027) (lf 1827027)) (lf 9445881521099734106302)) (node (node (lf 53328528777241) (lf 98966650126366) (lf 53328528777241) (lf 53328528777241)) (node (lf 1613893) (lf 1130504672680280102) (lf 1613893) (lf 1613893)) (node (lf 1594336947366314084) (lf 9076843001849941131286) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3457325)))) (node (node (node (node (lf 1089541) (lf 3408193) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 98967589650476) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736550504451858438) (lf 1130512370469748792) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638241445) (lf 891813885987192864) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957888523) (lf 3309941) (lf 24740957888523) (lf 24740957888523)) (node (lf 16040452239) (lf 138551887888456) (lf 16040452239) (lf 16040452239)) (node (lf 130305886871749) (lf 1108016360619688046) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298226494919463764140) (lf 9445669804630327558180) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516339626117) (lf 98967589650476) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107859607) (lf 1098963530625744908) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653250196) (lf 1062926485121400844) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 69826975260759)) (node (node (lf 828746454143238280) (lf 100065759117336) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8389107757) (lf 1071941933532561430) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 882786895388737556) (lf 8389369885) (lf 8389369885)) (lf 3162371))) (node (node (node (lf 11074183301) (lf 3375437) (lf 11074183301) (lf 11074183301)) (node (lf 7046897701) (lf 7896026214343152943150) (lf 7046897701) (lf 7046897701)) (node (lf 57729796874311) (lf 1130531062973005892) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798663) (lf 1044943972181000224) (lf 7986798663) (lf 7986798663))) (node (node (lf 918828892453707914) (lf 3359103) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16308936883) (lf 139654889193596) (lf 16308936883) (lf 16308936883)) (node (lf 7449747531) (lf 666607513789169672) (lf 7449747531) (lf 7449747531)) (node (lf 17248936173) (lf 8560226090190170095654) (lf 17248936173) (lf 17248936173))) (node (node (lf 84022336846697872777953286) (lf 105565196386356) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772813337) (lf 891797947900542990) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553951382) (lf 8560172032700990390284) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1112522164304265398)) (node (node (lf 85837127663781805736280076) (lf 94568469331996) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523358271) (lf 138002668584992) (lf 8523358271) (lf 8523358271)) (node (lf 8523604055) (lf 9002839851673342902292) (lf 8523604055) (lf 8523604055)) (lf 3178765))) (node (node (node (lf 10134560903) (lf 3359067) (lf 10134560903) (lf 10134560903)) (node (lf 11068316684945203691532) (lf 139650057355316) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595147973) (lf 1130537660177088582) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 1153052355081388064) (lf 15638257865) (lf 15638257865))) (node (node (lf 1543675923) (lf 116558433779736) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573461) (lf 1130511267736879112) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027432137) (lf 7305649318299359805448) (lf 14027432137) (lf 14027432137)) (node (lf 1153052362330144976) (lf 8707800052675719594040) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 118209782145171) (lf 1572928) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565532881048) (lf 85222083526676) (lf 105565532881048) (lf 105565532881048)) (node (lf 1549285556453179416) (lf 891790796242812942) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 9445872513900345131196)) (node (node (lf 855771350710796430) (lf 116558702215196) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581121) (lf 936838887815544859) (lf 1581121) (lf 1581121)) (node (lf 70925010214945) (lf 8560027923010472411158) (lf 70925010214945) (lf 70925010214945)) (lf 3359007))) (node (node (node (lf 900803497552822404) (lf 3178857) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709974640019669132) (lf 9298113881832055013440) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 630859) (lf 1130533264412213352) (lf 630859) (lf 630859)) (node (lf 13429788191944845590572) (lf 9445561718239270469668) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 83418980732527781374738436) (lf 1277980) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339772796967) (lf 1130481581190922252) (lf 31339772796967) (lf 31339772796967)) (node (lf 5704933397) (lf 8560172030501967134728) (lf 5704933397) (lf 5704933397)) (node (lf 13724904574675183108148) (lf 9076734941847163109446) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 2214797335) (lf 1835104) (lf 2214797335) (lf 2214797335)) (node (lf 2056383) (lf 1130537656821645332) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 9076536752677232869390) (lf 1728715) (lf 1728715)) (lf 2105473)) (node (node (lf 3557138469) (lf 105563719991326) (lf 3557138469) (lf 3557138469)) (node (lf 11953940565910847266820) (lf 1130512369261789222) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1925351) (lf 882795691481792544) (lf 1925351) (lf 1925351)) (lf 3408175))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 155653) (lf 155653)) (node (lf 125906229502117) (lf 116558836432926) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377215173) (lf 1062940781927301158) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 1071946878649925664) (lf 7315726437) (lf 7315726437))) (node (node (lf 1138699) (lf 3195245) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852390) (lf 138551351017536) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1679437) (lf 1108013062084804712) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 7674737337554715590692) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 99516071190675) (lf 98966650126366) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633258007) (lf 882790748511567884) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135043605) (lf 9076689871766028861448) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461525) (lf 8707908152260916215888) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 31338296188949) (lf 6420169582758764707864) (lf 31338296188949) (lf 31338296188949)) (node (lf 2056363) (lf 747682760361295894) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 8781478919489890746382) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17249067261))) (node (node (node (lf 1409392645) (lf 3178821) (lf 1409392645) (lf 1409392645)) (node (lf 126456052433063) (lf 105564659515436) (lf 126456052433063) (lf 126456052433063)) (node (lf 126458200129735) (lf 1062950677531951160) (lf 126458200129735) (lf 126458200129735)) (node (lf 16443547813) (lf 1107986671322202144) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887797121271134789636) (lf 3342711) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12953444525) (lf 117661435084876) (lf 12953444525) (lf 12953444525)) (node (lf 114912724033677) (lf 1153059509825962102) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735087) (lf 9076870031144286797860) (lf 8523735087) (lf 8523735087))) (node (node (lf 7822122132367603810436) (lf 138550008840236) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802505322663) (lf 698140415144149006) (lf 135802505322663) (lf 135802505322663)) (node (lf 5839052823) (lf 7305649320498383061004) (lf 5839052823) (lf 5839052823)) (lf 13798732086115580952630)) (node (node (lf 101165338624136) (lf 7822320290746845429784) (lf 101165338624136) (lf 101165338624136)) (node (lf 12685058221) (lf 1130538756467507222) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 1153002877057499156) (lf 14832804045) (lf 14832804045)) (lf 3293443))) (node (node (node (lf 1006706695) (lf 3359055) (lf 1006706695) (lf 1006706695)) (node (lf 3154485291) (lf 9298077843139431333934) (lf 3154485291) (lf 3154485291)) (node (lf 5436416069) (lf 1130537660042870852) (lf 5436416069) (lf 5436416069)) (node (lf 15638257863) (lf 1044949469739221024) (lf 15638257863) (lf 15638257863))) (node (node (lf 3154370575) (lf 3506559) (lf 3154370575) (lf 3154370575)) (node (lf 64324987412501) (lf 698139315229851656) (lf 64324987412501) (lf 64324987412501)) (node (lf 7449665551) (lf 8559964864919107715080) (lf 7449665551) (lf 7449665551)) (node (lf 2105583) (lf 9076870032243798425638) (lf 2105583) (lf 2105583))) (node (node (lf 87421443301523) (lf 138550545711156) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953542169) (lf 1130531059349127182) (lf 35737953542169) (lf 35737953542169)) (node (lf 5839167561) (lf 8707908114877520871436) (lf 5839167561) (lf 5839167561)) (lf 2072827)) (node (node (lf 990895282651873428) (lf 8264952078723155656732) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341871) (lf 138004682096672) (lf 8523341871) (lf 8523341871)) (node (lf 15101321431) (lf 9076861015148939018260) (lf 15101321431) (lf 15101321431)) (lf 3277077))) (node (node (node (lf 13355835527) (lf 3318163) (lf 13355835527) (lf 13355835527)) (node (lf 11068532865973856010252) (lf 112162400469046) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107132035269) (lf 1130531063778312272) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 7231871364596804927524) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161191059) (lf 139648178307096) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 1044920334828765192) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839167571) (lf 7305658325498614562824) (lf 5839167571) (lf 5839167571)) (node (lf 7986896947) (lf 7674737355146901635140) (lf 7986896947) (lf 7986896947))) (node (node (lf 6715326495144419672198) (lf 123158724870216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516139) (lf 1130504671472320532) (lf 516139) (lf 516139)) (node (lf 1007709) (lf 1107963581577822222) (lf 1007709) (lf 1007709)) (lf 70927023792239)) (node (node (lf 18144022470681) (lf 6420241643651337650206) (lf 18144022470681) (lf 18144022470681)) (node (lf 11806492703664705568800) (lf 1130531060825522212) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1153045214564942032) (lf 8560117995003019984918) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3309861)))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 1106053) (lf 1106053)) (node (lf 125355869642884) (lf 139648580960286) (lf 125355869642884) (lf 125355869642884)) (node (lf 1026937276964864197) (lf 1098969578946330662) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7852630117) (lf 882796790993436704) (lf 7852630117) (lf 7852630117))) (node (node (lf 9597722763) (lf 3285391) (lf 9597722763) (lf 9597722763)) (node (lf 11745452199) (lf 9371864833728054919240) (lf 11745452199) (lf 11745452199)) (node (lf 59928820162573) (lf 1130534364192292972) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906676941) (lf 9002902910864219226148) (lf 15906676941) (lf 15906676941))) (node (node (lf 117110136283283) (lf 112160789856286) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855654) (lf 1130517865075179532) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330671253) (lf 9076842994153359736840) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041812513980628) (lf 9445840965605423759440) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 2214797321) (lf 7527046284777389129752) (lf 2214797321) (lf 2214797321)) (node (lf 4362575917) (lf 1130511268676403222) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 8560181040999756775438) (lf 8389402717) (lf 8389402717)) (lf 17249067201))) (node (node (node (lf 9463472261) (lf 3293509) (lf 9463472261) (lf 9463472261)) (node (lf 3825524773) (lf 9298059827641410191404) (lf 3825524773) (lf 3825524773)) (node (lf 126458200121478) (lf 1130537659237564472) (lf 126458200121478) (lf 126458200121478)) (node (lf 7449944167) (lf 1044942872669356064) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293049477) (lf 3375485) (lf 95118293049477) (lf 95118293049477)) (node (lf 12886327468) (lf 117661971955796) (lf 12886327468) (lf 12886327468)) (node (lf 130305886822541) (lf 9002641686692668473352) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718439) (lf 8560118003799113007142) (lf 17114718439) (lf 17114718439))) (node (node (lf 7822230220957885309060) (lf 109962840309806) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361651925142) (lf 747682759824424974) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 9445471633052583362572) (lf 135804116164807) (lf 135804116164807)) (lf 140204310323415)) (node (node (lf 1302683) (lf 8265096191712208519192) (lf 1302683) (lf 1302683)) (node (lf 16980091053) (lf 137999849668640) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 8560027921910960783380) (lf 14832738461) (lf 14832738461)) (lf 3482023))) (node (node (node (lf 1543626759) (lf 3293521) (lf 1543626759) (lf 1543626759)) (node (lf 15772000427) (lf 8264961099116549947444) (lf 15772000427) (lf 15772000427)) (node (lf 4899512329) (lf 1130517868967493702) (lf 4899512329) (lf 4899512329)) (node (lf 16040911015) (lf 1153035862406725664) (lf 16040911015) (lf 16040911015))) (node (node (lf 783713206178758790) (lf 94568200896536) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987297813) (lf 738675560167014408) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920488879407022094) (lf 882780298318970888) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1941737) (lf 8707746009480191049784) (lf 1941737) (lf 1941737))) (node (node (lf 100615985504407) (lf 1490998) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107974297) (lf 1130534357884059662) (lf 101717107974297) (lf 101717107974297)) (node (lf 5839069209) (lf 6051198666989325418510) (lf 5839069209) (lf 5839069209)) (lf 2072701)) (node (node (lf 18144022421519) (lf 105563585773596) (lf 18144022421519) (lf 18144022421519)) (node (lf 17114341567) (lf 747687708499165220) (lf 17114341567) (lf 17114341567)) (node (lf 14967038111) (lf 1098960780235374614) (lf 14967038111) (lf 14967038111)) (lf 3326231))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12684992677) (lf 138550679928886) (lf 12684992677) (lf 12684992677)) (node (lf 1044949476249747652) (lf 1130534362313244752) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9224444023324234301610) (lf 8781397866791225835556) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 98966515908636) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 1071941932593037320) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 9445480638052814864392) (lf 14430150867) (lf 14430150867)) (node (lf 16577880275) (lf 9445669822222513602628) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551489900678) (lf 138552156323916) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548467) (lf 936833944576983060) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 7231862345302922264590) (lf 1810635) (lf 1810635)) (lf 141304358953199)) (node (node (lf 53328528793625) (lf 95668115193886) (lf 53328528793625) (lf 53328528793625)) (node (lf 17248559293) (lf 1153011674963247140) (lf 17248559293) (lf 17248559293)) (node (lf 942181) (lf 8560181045397803286550) (lf 942181) (lf 942181)) (lf 3457321)))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 1204359) (lf 1204359)) (node (lf 3691372583) (lf 9371729710346070769708) (lf 3691372583) (lf 3691372583)) (node (lf 1026937276964839556) (lf 882806692436803640) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906709733) (lf 1107976775717404704) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624270987) (lf 3178869) (lf 13624270987) (lf 13624270987)) (node (lf 16040452263) (lf 8265105225299742343240) (lf 16040452263) (lf 16040452263)) (node (lf 100344827939107644646129676) (lf 1130538762238869612) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906480301) (lf 8781587017975575740452) (lf 15906480301) (lf 15906480301))) (node (node (lf 99516071190661) (lf 138549069316126) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015777091751) (lf 1130533258238197772) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269653364884) (lf 6051171644292049518604) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9298262528114529304756)) (node (node (lf 101715094462613) (lf 95667712540696) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094074909) (lf 1130531059885998102) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 9076897040647423164430) (lf 6241820701) (lf 6241820701)) (lf 141304224555201))) (node (node (node (lf 10000375941) (lf 3260743) (lf 10000375941) (lf 10000375941)) (node (lf 7046897703) (lf 138550008840236) (lf 7046897703) (lf 7046897703)) (node (lf 57729259987013) (lf 1130512371275055172) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986864231) (lf 1107993268392067104) (lf 7986864231) (lf 7986864231))) (node (node (lf 774704907278172292) (lf 3473789) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11289920813158069854226) (lf 139652339056726) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 8707854109071898132620) (lf 7305550239107557474312) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773452463) (lf 8560172046994641551398) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47832447000599) (lf 1425454) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515577) (lf 1130504671069667342) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 7674674273965792755724) (lf 135804116066455) (lf 135804116066455)) (lf 1144050111280365782)) (node (node (lf 33537319477269) (lf 138548666662936) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362592311) (lf 138001863180320) (lf 4362592311) (lf 4362592311)) (node (lf 794719) (lf 7305739396888977145876) (lf 794719) (lf 794719)) (lf 3211529))) (node (node (node (lf 4764917767) (lf 3277145) (lf 4764917767) (lf 4764917767)) (node (lf 1417261) (lf 8265042163909842763828) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 1130533262130511942) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 1099008059235991584) (lf 1908841) (lf 1908841))) (node (node (lf 95668115988614) (lf 105563317338136) (lf 95668115988614) (lf 95668115988614)) (node (lf 101716973740181) (lf 828747552714588168) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223433) (lf 1152996279987732488) (lf 6510223433) (lf 6510223433)) (node (lf 2105577) (lf 9002902921859335503928) (lf 2105577) (lf 2105577))) (node (node (lf 118209782161559) (lf 112163071557696) (lf 118209782161559) (lf 118209782161559)) (node (lf 864792845495992472) (lf 1153006726288506894) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510157849) (lf 747675606019473422) (lf 6510157849) (lf 6510157849)) (lf 114852565098911132447113276)) (node (node (lf 86441664369572614550798350) (lf 112160655638556) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819226783) (lf 882795697320525860) (lf 12819226783) (lf 12819226783)) (node (lf 8657838161) (lf 6789140491931134230550) (lf 8657838161) (lf 8657838161)) (lf 3473693))) (node (node (node (lf 110511187370119) (lf 3228003) (lf 110511187370119) (lf 110511187370119)) (node (lf 15906218125) (lf 7896161332227578953792) (lf 15906218125) (lf 15906218125)) (node (lf 1044949476249747592) (lf 1153035864219058256) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68726792429613) (lf 7674674287159932289060) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 46732801155093) (lf 116558702215196) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 1107970729612066824) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 9445561702846107680776) (lf 14430134419) (lf 14430134419)) (node (lf 68727329415253) (lf 9445777908613570691140) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 31337759301653) (lf 139652204838996) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564851) (lf 1062934734143586324) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 8707601871202370748430) (lf 1827019) (lf 1827019)) (lf 9445881521099733975230)) (node (node (lf 53330676293661) (lf 7896026205547059920926) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953940565911115726917) (lf 882796796832153638) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1892581) (lf 9076861016248450646038) (lf 1892581) (lf 1892581)) (lf 3506477)))) (node (node (node (node (lf 872488965) (lf 3473729) (lf 872488965) (lf 872488965)) (node (lf 10847144912193109417990) (lf 9297969755648862617644) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127008023060679) (lf 936849887965347896) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443613413) (lf 936849882931986464) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143932939) (lf 3162487) (lf 42333143932939) (lf 42333143932939)) (node (lf 96218744414351) (lf 139651399532616) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 1130538762373087342) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 8781695104366632828964) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670533) (lf 100067101294636) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 1130537656284774412) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 1098955282677235724) (lf 1761367) (lf 1761367)) (lf 69826975031351)) (node (node (lf 84122707067016) (lf 7822284261949826400280) (lf 84122707067016) (lf 84122707067016)) (node (lf 8389107741) (lf 1130534358420930582) (lf 8389107741) (lf 8389107741)) (node (lf 15101305045) (lf 891794094777696276) (lf 15101305045) (lf 15101305045)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 3391821) (lf 13221666949) (lf 13221666949)) (node (lf 7046733833) (lf 100067235512366) (lf 7046733833) (lf 7046733833)) (node (lf 44535120453641) (lf 1062957274601717828) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798631) (lf 1062958370958917664) (lf 7986798631) (lf 7986798631))) (node (node (lf 918828892453707908) (lf 3383707) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12282388627) (lf 698134917183275016) (lf 12282388627) (lf 12282388627)) (node (lf 7449747527) (lf 6789068426640514777096) (lf 7449747527) (lf 7449747527)) (node (lf 1958125) (lf 9445669805729839185958) (lf 1958125) (lf 1958125))) (node (node (lf 84023517438318590189256710) (lf 112162266251316) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362543159) (lf 1130512367651176462) (lf 4362543159) (lf 4362543159)) (node (lf 1108003719927611542) (lf 8560181039900245147660) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1144050110474928310)) (node (node (lf 85837127663780156267462668) (lf 9297933718055750565916) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228309039) (lf 127553751547936) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 8560172037099036901396) (lf 6376054815) (lf 6376054815)) (lf 3195149))) (node (node (node (lf 11208302727) (lf 3391835) (lf 11208302727) (lf 11208302727)) (node (lf 11068532865973856059428) (lf 7822284278442500816950) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 110514274869385) (lf 1107994370387132486) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241481) (lf 1108019656671526944) (lf 15638241481) (lf 15638241481))) (node (node (lf 3422724115) (lf 117657945423896) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447589) (lf 891797947497889800) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206733) (lf 7674584199774221926408) (lf 15101206733) (lf 15101206733)) (node (lf 1990771) (lf 8781587028970692018232) (lf 1990771) (lf 1990771))) (node (node (lf 100615985488007) (lf 138551351017536) (lf 100615985488007) (lf 100615985488007)) (node (lf 516157) (lf 738675560972320788) (lf 516157) (lf 516157)) (node (lf 1549291054145536024) (lf 936826793187606542) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 9445872513900345000124)) (node (node (lf 999886538786652302) (lf 117658213859356) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11806208975238779568160) (lf 936838892849070116) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 106390194929471084095471648) (lf 8781388851895389683734) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3408159))) (node (node (node (lf 109960357789828) (lf 3211625) (lf 109960357789828) (lf 109960357789828)) (node (lf 1433647) (lf 8265105220901695832128) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 1071984265065775208) (lf 15772262603) (lf 15772262603)) (node (lf 13429720636300764741676) (lf 7305793448880598712356) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 83418980840616371656237074) (lf 138548935098396) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 31339772698647) (lf 698139315498287116) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135158293) (lf 9076680864566774104072) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936101521842143284) (lf 9445669823322025230406) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 31337759301641) (lf 138553498501216) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466539) (lf 1107970730417373204) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 9445471634152094990350) (lf 2056403) (lf 2056403)) (lf 70927023841377)) (node (node (lf 6778363941) (lf 109961766567966) (lf 6778363941) (lf 6778363941)) (node (lf 11953940565911115702276) (lf 936839992360697894) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1990887) (lf 891802890870751264) (lf 1990887) (lf 1990887)) (lf 3457327))))) (node (node (node (node (node (lf 155655) (lf 3359031) (lf 155655) (lf 155655)) (node (lf 125905692565637) (lf 117658348077086) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111478853765) (lf 1130533259983028262) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 1107975676205760544) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739467) (lf 3244397) (lf 1006739467) (lf 1006739467)) (node (lf 11142328842320922066958) (lf 139650862661696) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928551710733) (lf 1130538761970434152) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127639725) (lf 8560181053094384680996) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117108257235091) (lf 100066161770526) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638307581975) (lf 1130511268005314572) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704470319301) (lf 9445624753240890982408) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461493) (lf 9003056057440805912656) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 2214797333) (lf 85772107743256) (lf 2214797333) (lf 2214797333)) (node (lf 2056347) (lf 1130494776001740822) (lf 2056347) (lf 2056347)) (node (lf 1810525) (lf 7305793436785970806798) (lf 1810525) (lf 1810525)) (lf 141304359002337))) (node (node (node (lf 4630618117) (lf 3195205) (lf 4630618117) (lf 4630618117)) (node (lf 126455515504774) (lf 9298023798844391161900) (lf 126455515504774) (lf 126455515504774)) (node (lf 117661167575174) (lf 1130533261190987832) (lf 117661167575174) (lf 117661167575174)) (node (lf 15369543845) (lf 1153022668266995744) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049483) (lf 3449251) (lf 95118293049483) (lf 95118293049483)) (node (lf 1433773) (lf 123158993305676) (lf 1433773) (lf 1433773)) (node (lf 130306155323533) (lf 7231754255613330292744) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503584176538450182190) (lf 7231952430489609371686) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 7822230220957885309074) (lf 139649520484396) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135801968320663) (lf 1130485979371716622) (lf 135801968320663) (lf 135801968320663)) (node (lf 7986667543) (lf 7674584201973245181964) (lf 7986667543) (lf 7986667543)) (lf 140204310421719)) (node (node (lf 237595) (lf 109961363914776) (lf 237595) (lf 237595)) (node (lf 12685058205) (lf 1153059503383511062) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 7231862348601457147924) (lf 16980353237) (lf 16980353237)) (lf 3318163))) (node (node (node (lf 1543577607) (lf 3457359) (lf 1543577607) (lf 1543577607)) (node (lf 7181017131) (lf 116559910174766) (lf 7181017131) (lf 7181017131)) (node (lf 57729796874309) (lf 1107993270875504708) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 1071971067906097184) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961448981879698046982) (lf 3539327) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 31339638464533) (lf 1130484879457419272) (lf 31339638464533) (lf 31339638464533)) (node (lf 12322920488879407054918) (lf 738665108095631368) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1958097) (lf 7305793459875714990136) (lf 1958097) (lf 1958097))) (node (node (lf 100615582834835) (lf 105565330604086) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825639449) (lf 1062934733740933134) (lf 3825639449) (lf 3825639449)) (node (lf 5839167513) (lf 9003056020057410568204) (lf 5839167513) (lf 5839167513)) (lf 2089211)) (node (node (lf 990895282651873420) (lf 7822239228152575868956) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341855) (lf 135250333057056) (lf 8523341855) (lf 8523341855)) (node (lf 17114603743) (lf 828744798566613014) (lf 17114603743) (lf 17114603743)) (lf 3326229))) (node (node (node (lf 11208417415) (lf 3375457) (lf 11208417415) (lf 11208417415)) (node (lf 11611234469) (lf 116560447045686) (lf 11611234469) (lf 11611234469)) (node (lf 114912455598217) (lf 1062963871671484496) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 7305658340891777351716) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013723795) (lf 86871887822876) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 1130531058946473992) (lf 103915996881045) (lf 103915996881045)) (node (lf 7718215763) (lf 7674593206973476683784) (lf 7718215763) (lf 7718215763)) (node (lf 16577896691) (lf 8560181070686570725444) (lf 16577896691) (lf 16577896691))) (node (node (lf 7895918115861830975622) (lf 1638472) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417835) (lf 882790749048438804) (lf 417835) (lf 417835)) (node (lf 104576584825608356753915930) (lf 1152999578522615822) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 115457138711704186634616894)) (node (node (lf 35736342749213) (lf 94568603549726) (lf 35736342749213) (lf 35736342749213)) (node (lf 11806492703664571351072) (lf 1062939682415673380) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 140752589668560) (lf 9076626829067826954262) (lf 140752589668560) (lf 140752589668560)) (lf 3162407)))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 1138821) (lf 1138821)) (node (lf 125356406513796) (lf 6641611587432091074604) (lf 125356406513796) (lf 125356406513796)) (node (lf 954875284611965060) (lf 1130537658029604902) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7315693637) (lf 891803990382395424) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476770955) (lf 3309935) (lf 11476770955) (lf 11476770955)) (node (lf 11745452175) (lf 7896161336625625464904) (lf 11745452175) (lf 11745452175)) (node (lf 59928551661581) (lf 1099008061853302892) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676909) (lf 9076689887159191650340) (lf 15906676909) (lf 15906676909))) (node (node (lf 86321931657349) (lf 116558836432926) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855638) (lf 1044920335097200652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 9445777875628221857800) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513980596) (lf 9076861061328427384936) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3825475609) (lf 94568200896536) (lf 3825475609) (lf 3825475609)) (node (lf 4362575901) (lf 891797948437413910) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 8560226076996030562318) (lf 6510321693) (lf 6510321693)) (lf 141304358772929))) (node (node (node (lf 10000343173) (lf 3342661) (lf 10000343173) (lf 10000343173)) (node (lf 2617548809) (lf 112161729380396) (lf 2617548809) (lf 2617548809)) (node (lf 1646665) (lf 1130538758749208632) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 1062957271447273504) (lf 7986815079) (lf 7986815079))) (node (node (lf 112710479093893) (lf 3391869) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 138552693194836) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 5534662808028219293704) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911023) (lf 9445561719338782097446) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 112161863598126) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 747675611723776014) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118211661586583) (lf 7231871351402665394188) (lf 118211661586583) (lf 118211661586583)) (lf 140204310323383)) (node (node (lf 1269907) (lf 116558433779736) (lf 1269907) (lf 1269907)) (node (lf 16980091037) (lf 101165472088096) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 8781388850795878055956) (lf 16980353181) (lf 16980353181)) (lf 3514795))) (node (node (node (lf 2617368583) (lf 3293523) (lf 2617368583) (lf 2617368583)) (node (lf 11745452171) (lf 100067638165556) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 1044943975603830854) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 1062977062656868384) (lf 16577781959) (lf 16577781959))) (node (node (lf 86871016292486) (lf 95667712540696) (lf 86871016292486) (lf 86871016292486)) (node (lf 93089501971846011145191444) (lf 1130493675550572552) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1712209) (lf 891787497707929608) (lf 1712209) (lf 1712209)) (node (lf 2105581) (lf 7674737348549831868472) (lf 2105581) (lf 2105581))) (node (node (lf 118208171548823) (lf 138550679928886) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288719513) (lf 1098963530759962638) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510256201) (lf 6051207674188580175886) (lf 6510256201) (lf 6510256201)) (lf 70926889558125)) (node (node (lf 86440483642843358226989070) (lf 9298023790048298139676) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12819292335) (lf 1130494776941264932) (lf 12819292335) (lf 12819292335)) (node (lf 17114587295) (lf 1107967979624333334) (lf 17114587295) (lf 17114587295)) (lf 3375389))) (node (node (node (lf 1122313) (lf 3539297) (lf 1122313) (lf 1122313)) (node (lf 11611185293) (lf 139650191573046) (lf 11611185293) (lf 11611185293)) (node (lf 936859236700815496) (lf 1130537660848177232) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1941613) (lf 9445480653445977653284) (lf 1941613) (lf 1941613))) (node (node (lf 29139004465171) (lf 105563585773596) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424759972) (lf 1130534357481406472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309199059) (lf 7231952413996934955016) (lf 16309199059) (lf 16309199059)) (node (lf 16577880243) (lf 8707908145663846449220) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026205551422750854) (lf 139651667968076) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548459) (lf 1130517865612050452) (lf 1548459) (lf 1548459)) (node (lf 2056413) (lf 7305649321597894688782) (lf 2056413) (lf 2056413)) (lf 141304358953151)) (node (node (lf 53330676293663) (lf 9297942726354516951070) (lf 53330676293663) (lf 53330676293663)) (node (lf 17248559289) (lf 1153059504323035172) (lf 17248559289) (lf 17248559289)) (node (lf 942183) (lf 9076734915458884042774) (lf 942183) (lf 942183)) (lf 3391789)))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 3154436103) (lf 7084360466799689891884) (lf 3154436103) (lf 3154436103)) (node (lf 1630279) (lf 1130511270958104632) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 1153012772662198304) (lf 16443580645) (lf 16443580645))) (node (node (lf 7453250302387237781643) (lf 3195253) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819226767) (lf 117661166649416) (lf 12819226767) (lf 12819226767)) (node (lf 114912724082885) (lf 1153059509154873452) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590573) (lf 9002947946860493013028) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117108257235077) (lf 139648580960286) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015777091735) (lf 1071941932861472780) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098995421161226388) (lf 7305550241306580729868) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1135041811574325428)) (node (node (lf 101715094462601) (lf 9297942723055982067736) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107765) (lf 1062934734277804054) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 675621310113693716) (lf 8389369933) (lf 8389369933)) (lf 17248821441))) (node (node (node (lf 11074117765) (lf 3293511) (lf 11074117765) (lf 11074117765)) (node (lf 7046750217) (lf 139649520484396) (lf 7046750217) (lf 7046750217)) (node (lf 40136939708425) (lf 1130517868833275972) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927751) (lf 1153029265336860704) (lf 7449927751) (lf 7449927751))) (node (node (lf 918820095354028164) (lf 3506557) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12282405043) (lf 138553498501216) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 8559928836122088685576) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144045712696983726) (lf 8707745999584586399782) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 30238650327059) (lf 138550143057966) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953558581) (lf 882790748645785614) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951430) (lf 8560117989505461846028) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1144050111280365750)) (node (node (lf 51129505521685) (lf 139648178307096) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362592303) (lf 138001997414432) (lf 4362592303) (lf 4362592303)) (node (lf 8523620447) (lf 7674674278363839266836) (lf 8523620447) (lf 8523620447)) (lf 3260681))) (node (node (node (lf 4765048839) (lf 3293529) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964941) (lf 116560312827956) (lf 59926403964941) (lf 59926403964941)) (node (lf 7047028745) (lf 1071965573368102982) (lf 7047028745) (lf 7047028745)) (node (lf 7047258185) (lf 1108015258624950304) (lf 7047258185) (lf 7047258185))) (node (node (lf 783713206178758790) (lf 109961363914776) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 99517816152213) (lf 1130504670667014152) (lf 99517816152213) (lf 99517816152213)) (node (lf 1513262256791060552) (lf 6125057697579801018376) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1908945) (lf 9076689898154307928120) (lf 1908945) (lf 1908945))) (node (node (lf 100615985488019) (lf 116561118134336) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717040857240) (lf 698140415546802196) (lf 101717040857240) (lf 101717040857240)) (node (lf 12691792315561036808216) (lf 828740400520101902) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 141304224719037)) (node (node (lf 86441664369572064459407374) (lf 9298077833243826683932) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325167) (lf 891802896575283236) (lf 17114325167) (lf 17114325167)) (node (lf 6510223393) (lf 7305649325995941199894) (lf 6510223393) (lf 6510223393)) (lf 3490077))) (node (node (node (lf 110511187370117) (lf 3309923) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915460010125) (lf 8265096213702441074752) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044949476249731208) (lf 1153059507275825232) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68726792233005) (lf 8560118002699601379364) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 29139004465157) (lf 117658213859356) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424645268) (lf 1130538755527983112) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1089988771796639890) (lf 7305793433487435923464) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 68727329169461) (lf 9076861041537218084932) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1677910037) (lf 123159664394326) (lf 1677910037) (lf 1677910037)) (node (lf 1564843) (lf 1071941933398343700) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 8781388847497343172622) (lf 2056415) (lf 2056415)) (lf 9445881521099197104318)) (node (node (lf 53330676293657) (lf 100066161770526) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953868503918762827780) (lf 1130511269750145062) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1925349) (lf 747687700647411744) (lf 1925349) (lf 1925349)) (lf 3522861)))) (node (node (node (node (lf 1409359877) (lf 3506497) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360903) (lf 100067101294636) (lf 100617059360903) (lf 100617059360903)) (node (lf 118210990497927) (lf 1130517868027969592) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676933) (lf 1044936275599491104) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143932933) (lf 3252619) (lf 42333143932933) (lf 42333143932933)) (node (lf 131403384971407) (lf 8265096220299510841420) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871693) (lf 1153052356893474926) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438324271) (lf 9076843009546522525732) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 117110136348821) (lf 105564659515436) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669463) (lf 1107970729880502284) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839151127) (lf 1107962482066194444) (lf 5839151127) (lf 5839151127)) (lf 13798732086116386390102)) (node (node (lf 101165338640532) (lf 7896071238244798824472) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953559221) (lf 1098963531296833558) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 936830091722489876) (lf 15101305037) (lf 15101305037)) (lf 3195139))) (node (node (node (lf 13221798021) (lf 3457357) (lf 13221798021) (lf 13221798021)) (node (lf 7046897673) (lf 9371765740242601426990) (lf 7046897673) (lf 7046897673)) (node (lf 7047028807) (lf 1130533261996294212) (lf 7047028807) (lf 7047028807)) (node (lf 6912794663) (lf 1071965570347876384) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 1130480481410842632) (lf 16308953267) (lf 16308953267)) (node (lf 5436399631) (lf 675614713043927048) (lf 5436399631) (lf 5436399631)) (node (lf 17248936169) (lf 9076843010646034153510) (lf 17248936169) (lf 17248936169))) (node (node (lf 84023517546408279848181778) (lf 116560312827956) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 35737953558553) (lf 936833944174329870) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553853078) (lf 8560226075896518934540) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 9372058511608756486326)) (node (node (lf 121506572181645) (lf 7527055294175667142684) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228309023) (lf 138004279394336) (lf 4228309023) (lf 4228309023)) (node (lf 1040479) (lf 8560181044298291658772) (lf 1040479) (lf 1040479)) (lf 3244301))) (node (node (node (lf 13355786375) (lf 3473755) (lf 13355786375) (lf 13355786375)) (node (lf 11068532857727317475340) (lf 105565330604086) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107132035271) (lf 1130538759688732742) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108541542600) (lf 1153055653616320544) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5570207763) (lf 123155503644696) (lf 5570207763) (lf 5570207763)) (node (lf 103916265447573) (lf 1130512367248523272) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101206729) (lf 8560027915313891016712) (lf 15101206729) (lf 15101206729)) (node (lf 7986913395) (lf 9002947957855609290808) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532423) (lf 139650862661696) (lf 118208171532423) (lf 118208171532423)) (node (lf 499763) (lf 747682760227078164) (lf 499763) (lf 499763)) (node (lf 1549291054011318296) (lf 1044913185855111182) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 9445872513899808129212)) (node (node (lf 999903581552459926) (lf 123155772080156) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11806492703664705601592) (lf 936838890701586468) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1153045214564942032) (lf 6789149499130388987926) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3440927))) (node (node (node (lf 900803497552822404) (lf 3228009) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026049810447) (lf 117660629778496) (lf 61026049810447) (lf 61026049810447)) (node (lf 13758980235) (lf 1130534363923857512) (lf 13758980235) (lf 13758980235)) (node (lf 16980484331) (lf 7674728330355460833316) (lf 16980484331) (lf 16980484331))) (node (node (lf 83418980840614172431630340) (lf 139648446742556) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424767508519) (lf 747682759690207244) (lf 65424767508519) (lf 65424767508519)) (node (lf 7852433477) (lf 9445615746041636225032) (lf 7852433477) (lf 7852433477)) (node (lf 139104664576213) (lf 9076843028238220197958) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1677910025) (lf 2064508) (lf 1677910025) (lf 1677910025)) (node (lf 1466523) (lf 1153059503249293332) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 8560036925811680657422) (lf 1728667) (lf 1728667)) (lf 70927023841345)) (node (node (lf 6778429477) (lf 112160789856286) (lf 6778429477) (lf 6778429477)) (node (lf 117111747322053) (lf 1130517866820010022) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 936838887815544864) (lf 1990891) (lf 1990891)) (lf 3506479))))) (node (node (node (node (node (lf 155659) (lf 3424567) (lf 155659) (lf 155659)) (node (lf 98967590576260) (lf 123155906297886) (lf 98967590576260) (lf 98967590576260)) (node (lf 125908377247941) (lf 1071947981182058534) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 1153011673150554144) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885804043) (lf 3162479) (lf 2885804043) (lf 2885804043)) (node (lf 11142328850567594852366) (lf 7822338331533634011208) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928820162629) (lf 1153059508886437992) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 8707755005684329529380) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516339626131) (lf 105563719991326) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633159703) (lf 1130512367516958732) (lf 65424633159703) (lf 65424633159703)) (node (lf 117112149942421) (lf 8560226073697495678984) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664330421) (lf 9445777915210640457808) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1677893641) (lf 86871619387416) (lf 1677893641) (lf 1677893641)) (node (lf 9224227824150015983770) (lf 1130504671606538262) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321749) (lf 8560172033800502018062) (lf 6510321749) (lf 6510321749)) (lf 141304359002305))) (node (node (node (lf 4630683653) (lf 3227973) (lf 4630683653) (lf 4630683653)) (node (lf 126456052375686) (lf 7527172396562072010796) (lf 126456052375686) (lf 126456052375686)) (node (lf 126457260597382) (lf 1071957876786708536) (lf 126457260597382) (lf 126457260597382)) (node (lf 9003074085041038983332) (lf 891820483057057824) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112710479093899) (lf 3187075) (lf 112710479093899) (lf 112710479093899)) (node (lf 1581231) (lf 138552156323916) (lf 1581231) (lf 1581231)) (node (lf 130306960629957) (lf 7305541231908302716936) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718443) (lf 7305739406784581795878) (lf 17114718443) (lf 17114718443))) (node (node (lf 7822230218758660702340) (lf 100067235512366) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7010591510958326464662) (lf 85221680873486) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003799) (lf 8560027917512914272268) (lf 65426781003799) (lf 65426781003799)) (lf 140204310421687)) (node (node (lf 253979) (lf 112160387203096) (lf 253979) (lf 253979)) (node (lf 16980091061) (lf 90170355646496) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 7305649324896429572116) (lf 14832803997) (lf 14832803997)) (lf 3326211))) (node (node (node (lf 2617319431) (lf 3539279) (lf 2617319431) (lf 2617319431)) (node (lf 11745468587) (lf 138550143057966) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 1130538759554515012) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 1098992666072973344) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938911371) (lf 85772107743256) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864357) (lf 698140414741495816) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322848423588385046542) (lf 747672307484590088) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 17248919785) (lf 7674728341350577111096) (lf 17248919785) (lf 17248919785))) (node (node (lf 118207768879251) (lf 112162400469046) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543129) (lf 1130533258372415502) (lf 4362543129) (lf 4362543129)) (node (lf 6510272585) (lf 9076861010750892507148) (lf 6510272585) (lf 6510272585)) (lf 2056435)) (node (node (lf 8117414155484147122316) (lf 100066027552796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 138005219033120) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 891795194289324054) (lf 15101321375) (lf 15101321375)) (lf 3162391))) (node (node (node (lf 13355901063) (lf 3408225) (lf 13355901063) (lf 13355901063)) (node (lf 11611234445) (lf 117659958689846) (lf 11611234445) (lf 11611234445)) (node (lf 128106595131529) (lf 1130533262801600592) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 7674593222366639472676) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161207443) (lf 94568469331996) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460757) (lf 1062934733338279944) (lf 134702859460757) (lf 134702859460757)) (node (lf 5704933395) (lf 8560036922513145774088) (lf 5704933395) (lf 5704933395)) (node (lf 16443662547) (lf 9076689904751377694788) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026205551489900690) (lf 117661435084876) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 94905178124558540946620442) (lf 1130511268542185492) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827037) (lf 6125057700878335901710) (lf 1827037) (lf 1827037)) (lf 115457138711704186097745982)) (node (node (lf 53328528793629) (lf 9371720695450234617886) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575609) (lf 1071946881670430756) (lf 12953575609) (lf 12953575609)) (node (lf 140752589652176) (lf 8560172038198548529174) (lf 140752589652176) (lf 140752589652176)) (lf 3211559)))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 1204357) (lf 1204357)) (node (lf 1026919682631049348) (lf 6715398563727063498796) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1026932878649892996) (lf 1130538757541249062) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7852564549) (lf 936839987327189024) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624254603) (lf 3342703) (lf 13624254603) (lf 13624254603)) (node (lf 12819226791) (lf 116561655005256) (lf 12819226791) (lf 12819226791)) (node (lf 100344237589254090412032012) (lf 1130537662727225452) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980484301) (lf 8560226089090658467876) (lf 16980484301) (lf 16980484301))) (node (node (lf 99516339658901) (lf 123155906297886) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107957927) (lf 1130531059214909452) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653364932) (lf 9076861008551869251592) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1135041812513849524) (lf 9076870070726705397868) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 3825410057) (lf 9297933715856727310360) (lf 3825410057) (lf 3825410057)) (node (lf 8389140541) (lf 1130517865746268182) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 9445669792535699652622) (lf 6241820749) (lf 6241820749)) (lf 17249050849))) (node (node (node (lf 11074084997) (lf 3162439) (lf 11074084997) (lf 11074084997)) (node (lf 7046750245) (lf 116559775957036) (lf 7046750245) (lf 7046750245)) (node (lf 44535120453701) (lf 1153059505665212472) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274567) (lf 1071964470836232224) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552835717) (lf 3416479) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691421747) (lf 139652204838996) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 6051171642093026263048) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718383) (lf 7305793449980110340134) (lf 17114718383) (lf 17114718383))) (node (node (lf 30238650343447) (lf 116559910174766) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 1130494775464869902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 8560036924712169029644) (lf 135804653068487) (lf 135804653068487)) (lf 140204310192311)) (node (node (lf 1269899) (lf 117657945423896) (lf 1269899) (lf 1269899)) (node (lf 9298023808193998979228) (lf 138001057775648) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1826911) (lf 8560036929110215540756) (lf 1826911) (lf 1826911)) (lf 3547567))) (node (node (node (lf 4764852231) (lf 3178841) (lf 4764852231) (lf 4764852231)) (node (lf 15772016811) (lf 105565196386356) (lf 15772016811) (lf 15772016811)) (node (lf 7047094345) (lf 1130531063107223622) (lf 7047094345) (lf 7047094345)) (node (lf 16577781927) (lf 1108013059601661984) (lf 16577781927) (lf 16577781927))) (node (node (lf 95667109314694) (lf 98966247473176) (lf 95667109314694) (lf 95667109314694)) (node (lf 93091568025198314593337364) (lf 747682759421771784) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436448841) (lf 1044909887320227848) (lf 5436448841) (lf 5436448841)) (node (lf 1941713) (lf 8560181064089500958776) (lf 1941713) (lf 1941713))) (node (node (lf 100615582834823) (lf 139650191573046) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288703129) (lf 1130537656418992142) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510256153) (lf 9445408583757311688718) (lf 6510256153) (lf 6510256153)) (lf 114852675792889672658288700)) (node (node (lf 86441664234464075638292494) (lf 109961632350236) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12819292319) (lf 828752501791981604) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 1153003976569126934) (lf 1843297) (lf 1843297)) (lf 3391773))) (node (node (node (lf 4899151881) (lf 3162467) (lf 4899151881) (lf 4899151881)) (node (lf 15906218149) (lf 109964048269376) (lf 15906218149) (lf 15906218149)) (node (lf 8560226109437932765320) (lf 1107999867945271376) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792478797) (lf 7231952429390097743908) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 29139004497941) (lf 109961632350236) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 1098963530357309448) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 7674674271766769500168) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056519836713138) (lf 9003056050843736145988) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1253401) (lf 1736788) (lf 1253401) (lf 1253401)) (node (lf 1548443) (lf 1044920335634071572) (lf 1548443) (lf 1548443)) (node (lf 1810587) (lf 7674584203072756809742) (lf 1810587) (lf 1810587)) (lf 9445881521099734106334)) (node (node (lf 35736342732825) (lf 9371729702649489375262) (lf 35736342732825) (lf 35736342732825)) (node (lf 1153027620231151800) (lf 828753601303609382) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942187) (lf 9445669796933746163734) (lf 942187) (lf 942187)) (lf 3440941)))) (node (node (node (node (lf 80273610948740) (lf 3375425) (lf 80273610948740) (lf 80273610948740)) (node (lf 30239724199943) (lf 7527082324569524437036) (lf 30239724199943) (lf 30239724199943)) (node (lf 5839069255) (lf 891813891691561016) (lf 5839069255) (lf 5839069255)) (node (lf 15638241477) (lf 882806686598234144) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 3277173) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 123158724870216) (lf 16040583343) (lf 16040583343)) (node (lf 114912724082829) (lf 1130537662861443182) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127393965) (lf 9076734923155465437220) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136316053) (lf 95669054717996) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802505339063) (lf 1130534357749841932) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002017000365523092) (lf 891789696731185164) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023543)) (node (node (lf 101715094446217) (lf 98966247473176) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094009373) (lf 1130533258909286422) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 828743699054985236) (lf 6241755165) (lf 6241755165)) (lf 1157564759124213952))) (node (node (node (lf 13221601413) (lf 3342663) (lf 13221601413) (lf 13221601413)) (node (lf 3825508361) (lf 98967723868206) (lf 3825508361) (lf 3825508361)) (node (lf 5436416071) (lf 1044942876092203076) (lf 5436416071) (lf 5436416071)) (node (lf 7449927719) (lf 936857579513495584) (lf 7449927719) (lf 7449927719))) (node (node (lf 918828891447050372) (lf 3539325) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12148170899) (lf 139653010145376) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 5534689829625983565832) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960233) (lf 8560181054193896308774) (lf 16040960233) (lf 16040960233))) (node (node (lf 47832447049751) (lf 139649654702126) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655861) (lf 1130511268139532302) (lf 3825655861) (lf 3825655861)) (node (lf 999917328870719638) (lf 8707691942095406694412) (lf 999917328870719638) (lf 999917328870719638)) (lf 1144050111280234678)) (node (node (lf 85837127663781805736280084) (lf 86871887822876) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362592287) (lf 114359611818016) (lf 4362592287) (lf 4362592287)) (node (lf 6510338079) (lf 8560117993903508357140) (lf 6510338079) (lf 6510338079)) (lf 3326217))) (node (node (node (lf 9597689991) (lf 3342681) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 117659824472116) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614661) (lf 1130534361642156102) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621353597059760200) (lf 1108016358136594464) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1204243) (lf 112160387203096) (lf 1204243) (lf 1204243)) (node (lf 134702322573477) (lf 882790748243132424) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556937) (lf 6789140484234552836104) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105553) (lf 8560226100085774745656) (lf 2105553) (lf 2105553))) (node (node (lf 118208171532435) (lf 123158187999296) (lf 118208171532435) (lf 118208171532435)) (node (lf 105565532897432) (lf 1130485979774369812) (lf 105565532897432) (lf 105565532897432)) (node (lf 1549291054145634328) (lf 882783596853854222) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 9445872513900345131228)) (node (node (lf 105014031999119) (lf 9371864809538799108124) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325151) (lf 1130512369127571492) (lf 17114325151) (lf 17114325151)) (node (lf 8657838113) (lf 7674584207470803320854) (lf 8657838113) (lf 8657838113)) (lf 3522845))) (node (node (node (lf 83572078723204) (lf 3342691) (lf 83572078723204) (lf 83572078723204)) (node (lf 130303739076749) (lf 116561118134336) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 1062977065811017832) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845590604) (lf 8781478931584518651940) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 46732801187861) (lf 123155772080156) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 1153059502443986952) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 7674728314962298044424) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781667380) (lf 8560226107782356140102) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 18143619768329) (lf 1753174) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564827) (lf 1098963531162615828) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 9002749776382260445198) (lf 1826971) (lf 1826971)) (lf 9408965512754617893054)) (node (node (lf 1351717) (lf 9297978755151535980574) (lf 1351717) (lf 1351717)) (node (lf 11953940561512800755716) (lf 891803996086911014) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1990885) (lf 828752495148040224) (lf 1990885) (lf 1990885)) (lf 3359023)))) (node (node (node (node (lf 2483101701) (lf 3522881) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 9371765739143089799212) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007083520135) (lf 1044936279022436408) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906676901) (lf 1062950674377408544) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217805837) (lf 3277175) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384938639) (lf 116561923440716) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510062301381) (lf 1153059509289091182) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735143) (lf 9445777891021384646692) (lf 8523735143) (lf 8523735143))) (node (node (lf 117110136283269) (lf 112161729380396) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968418983) (lf 1153059502712422412) (lf 135801968418983) (lf 135801968418983)) (node (lf 6376054807) (lf 1152998479010988044) (lf 6376054807) (lf 6376054807)) (lf 13798732086116386258998)) (node (node (lf 828746454143238280) (lf 8265006119719660945432) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559197) (lf 1130537656955863062) (lf 12953559197) (lf 12953559197)) (node (lf 16980386013) (lf 1098959680723746836) (lf 16980386013) (lf 16980386013)) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 3490125) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1333096278577676296) (lf 105564793733166) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 4899528713) (lf 1130534361507938372) (lf 4899528713) (lf 4899528713)) (node (lf 16040927463) (lf 1098987168514752544) (lf 16040927463) (lf 16040927463))) (node (node (lf 2080497675) (lf 3441023) (lf 2080497675) (lf 2080497675)) (node (lf 1089971177462849682) (lf 698136016694919176) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 7449747471) (lf 6789077433839769534472) (lf 7449747471) (lf 7449747471)) (node (lf 16040927441) (lf 9445777892120896274470) (lf 16040927441) (lf 16040927441))) (node (node (lf 84023517546404981246148614) (lf 123157382692916) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655833) (lf 1130517865209397262) (lf 3825655833) (lf 3825655833)) (node (lf 9076798001593970114710) (lf 8707800028486463782924) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1024123)) (node (node (lf 846763051944411276) (lf 95667980976156) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341879) (lf 129752774836256) (lf 8523341879) (lf 8523341879)) (node (lf 778271) (lf 9002947938064399990804) (lf 778271) (lf 778271)) (lf 3162383))) (node (node (node (lf 10134610055) (lf 3490139) (lf 10134610055) (lf 10134610055)) (node (lf 11068532865973856059404) (lf 7896107283534492270646) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912455614601) (lf 1153059506604736582) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 1153056753127964704) (lf 7449976939) (lf 7449976939))) (node (node (lf 10134659219) (lf 1245208) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 936833943771676680) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159329734856) (lf 9445471630853560107016) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852679251) (lf 9445777902016500924472) (lf 7852679251) (lf 7852679251))) (node (node (lf 118209782210711) (lf 116561655005256) (lf 118209782210711) (lf 118209782210711)) (node (lf 499755) (lf 1130494775867523092) (lf 499755) (lf 499755)) (node (lf 778333) (lf 1071934784021987342) (lf 778333) (lf 778333)) (lf 9335178535360133824700)) (node (node (lf 999903581552459918) (lf 138548935098396) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 96718788228421268288241696) (lf 1130517866685792292) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 123709958095056) (lf 8560036930209727168534) (lf 123709958095056) (lf 123709958095056)) (lf 3473695))) (node (node (node (lf 109961364447366) (lf 3260777) (lf 109961364447366) (lf 109961364447366)) (node (lf 61026049777679) (lf 123158187999296) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772246155) (lf 1099005862830047336) (lf 15772246155) (lf 15772246155)) (node (lf 15906726093) (lf 8560172045895129923620) (lf 15906726093) (lf 15906726093))) (node (node (lf 83418980840616371656237060) (lf 94568603549726) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 65424767508503) (lf 1130494775330652172) (lf 65424767508503) (lf 65424767508503)) (node (lf 5704818709) (lf 7674737322161552801800) (lf 5704818709) (lf 5704818709)) (node (lf 139104664576181) (lf 9445777909713082318918) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3825410071) (lf 2080894) (lf 3825410071) (lf 3825410071)) (node (lf 2056371) (lf 85222217744406) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 7305739393590442262542) (lf 2056395) (lf 2056395)) (lf 70927023611969)) (node (node (lf 10773348927599370608644) (lf 9298077834343338311710) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 125907840344261) (lf 1044926383417786406) (lf 125907840344261) (lf 125907840344261)) (node (lf 133056612319460) (lf 1044925280483049504) (lf 133056612319460) (lf 133056612319460)) (lf 3522863))))))
set_option maxRecDepth 524288 in
private def p29740 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x99c1c3508182de065c6d4852301b241b283fc573095941f62618e92a0f7062c6fe50798c1e13f41fc453da03a35ba29dc53b0ae214f283bc0691f3d41d62758538a0e713fc1fc506ba0d241ac09f507182ee37f2837c01f00363492836c419027641ae82e8832a0d318e42948418865f193402e8428865b0cb41b9832ea0cf00ac81b50658096072c09d50638c2a1972830c00f0016058a82fc00b02c9417644587c885eb018c21342f185ea0dac178505b8b3641662e185dea0af01a47bc4a51829a172c29c4a1b8222169c2894a15943629441cc8a1494370e3c1c4838b143541562b6856707a21dca6cbc02b00ee004405b416b831e061c6cb416782d6004c0b35053a0a641546ff82371c39415611d823d1bed414e6678cc904723312828c035040d413e4cb8347149d41368268d9702fe3652826c18902ea3712825c0df02411c562cd85de8e1f1c542fb870ea0931e3c2f1504789ae167425b47f191221fc23fac8210fe94116312820e8a0f141c2c15043811602ca820c6e50e190c5e37286210e190c4618b8311070d08a61e783d3045140fe1e68326a07b037c0b24f3d850e1d0479e503b8116033a81cc08b019540de04580b6a06b1d143a18796a0670e1c816c6ed057d1cee37287108e6f1cdc2fd873a821304248165031819e092404582788bcf166c2ce84128bcb179c2b385e4a05f0c3445fc8bf100f2294403502d8b4e0f8a815c4810b0540a618e8536838b06a40e250278b8e177a812c08b0169408e0d781a90169408627686eea03f20c444ac8a91129407604580cca037092400b50199192231c0f388dca02f023c2405015836223da809c0550831225e4458896a0230ad41c3500f8076048a806c64b0bfd402e45487b29097218c4255009905e229c3d85007802600540665005806210423f1c5ff0e8e1bac2c141ff8fc607fa801c3b507b94006453882e9fff23240f288d28dcf1d1c3734ffd8c0e11141fb49ab830a13fc4d546e78dce160a7fdc7070eb53fe606f8122891f11e42c4848e9fef05342e581e0817717341eb8774817302e400680ba9e7f0f3c79f4ff58b460ff42574ff38e8a172439787729fe3069c1de812f03a13fbe0d383c10186074a7ddc3b51f753fb638186fd0bfd3fae1cc86750ea13fa62ed8fe787c23f96434886b103907760d581dc8ebb1d141e585c50f1a1dcc32383a10b3e1d747f1c66102553f862e287450f1a3f7e1e587749fbb069428081b69fb716a43ae412b8e861d6c3ae86e50c3617fa092c125001e04aa7ecc02f1faf188c040c2e1041901fe040800b00fd3f5602c807e9fa700ec2064fd18c9a109a7e7c0150026172c066479f80121e7c3ce4fcd8cce12027e4c0671f913f2e2ed876711722192000c0011f493f262998f8e9f8f185c20547b590a61ed27e2c319044d14261e88f668a0b141428485829f8719141134fc18c8a08927dfc5a309653ef632184289f770e3c1f04fb98ec626d27dbc0df02d11dde3a287769f6b00f400b4fb389d6160a7d8c4f70ab13ebe22c89a29ed300140008f68913322a43e04887914e221a3d2c7a511312d265a58b490b053eb6312803d081d3da607e8f690ab13eae28d85589f531b9439c4fa788ba268e32184268f8b13fc4d147a990ae03e43d487c4812b06bc04a428b851e0a2c1c34fa58ab23dac1fc4fa390fe214e44588529f2b024c06647d99f2a1f6279dc7ab0fbd211679d88449f431d14114864b0c9e1dda7cfc651084d3e7632782269f37037c0b14f9989ae177a3eac5a10fa93e5e1d481c29f2b22ec4324f938236042400b4115820a045400b41c38b4e070a7c8c5a30a213e3e326842a9f1b19442154f7183523dc27c5c65104513e262ce84d7095d1ef644e87bc9edf06a47b748439176210a7c3c8291f0b222c3e14885913a22127c1c6e50e153e062ce84ae9ed33da43e04f7f8b3e0e9c7bec7430eb93dee45488249ef319441134f77910a22744134f758f9e219a3d5c7ab10891fb645787ec9ee722b44334f6383523d8a7b8c5ab1edf0e7c0e247e39056218c3f14f6d8ab23dae4128f699152214278fc5ab1e3d1f4640188a50fa13c962f88f2510453d8e2d68f629ecf1d143b84f65835606bc0664f63875a0712458c803114a22c27b0c5f30e693d7e3d688b49ebb191c39a4f5b86623d661bd82a09e871cfc7a14f5780ae01ec00680cc9eab3d2c1ef4f5390321f3e45787ce840302bc10082789ea303ac37885129e9f0ad412383a3070d3d360d28599036d3d2e45688189e930e9408783e29e8f030c4844f45838a07041d281269e8716643a74f41822e068a79fc1ab02960772437c62108211f9645387e481a3034400880d2903f23141ee87af8f5e207a3ffc7af0ffd1e6e3cd886f0be13cf679a87669e7722444604f39829e068279bc2871e6b23043fdc8910ff53cce26b89648fef22ec3fb4f3181be005a0efc1ab03bd3cbe2758512915b22bc4564f2d902e3cae45d87d89e53230c3f0c86b0fc122e645d88b89e4f17c443c8f25914e21ba791c3e11e4322e445d88169e3f06a405887d5875207123d6c7ad0fa93c76490809f12d13c6e2d985da838706a408881c287cb17f42fc81ab03ba05340a5873887c706a40e1435b87ca0d6c1f14f19834a16341c681f3036d3c5e0d385b7076e074278ac47b09593c4e19e83b307c5) (ReplayFast.packedGroup 6 0x42b60b78e8321a6399c31e80411bae148c20c882f114e213c6fe86d3215a3a6286ad0d521ae39cc02c8dd702fe237a86bc07312c943567398cdb21a608c473350d39d06018483e8d6ea1a3399c739823119b541ae29482ff20d541f6360907ca19f183c866c50307f1432e3a68a98a1933e1c85250c7805a01e2862c82f114e213c2ac479d8396281229ec53d19b63a3c3ce90c38c8611842134519832201f228ac5150ad21462860c4ff004e156442888551152218c41288a107f217ac39050bf8ace14d285bc0d909fe04fc2ac87cb102a215a851c1cb1add1e7629e8cdb0f3a05bc7e7c077005a257e6d481851bf91f060bc8dfc8f3b3a3c29e8cdb1f9e257c2338e7d0f3a065446f479d8a7a336c7418dd700a6148c851863d083220c445488250f3a1f048548077003200b40158da91a4a036427f800901f2026c1fa50a98a46014c20c882f114e213c41888a90f82065c8408da91bfa036401384ff01f2079c2aa50a39d06375c29180531d1e14f466d8e6721461914113819705ee0c6c6d48e9701b241aa852c02501b213fc0d880f8a1473a0c6eb85231d1e399c3228227063614ec4d750398a36148474b86411f51257e5ed807b006200b40158e7d1b5234946fe84ff0362257c84a88ee9f9f39cc7e7818d1bf93f3e7e7896508ce42a27e7cbdb1f9e349481c8dd712ca119c73e88df032236a46fe81b109fe23e44b790958b4e0702844c5790ae614d281ccfcf1a4a3a0c02990391cce18f44b284671cfa148c0128419106222a441283f7091a428a81cd0951d053f3e7398e8300563f3c73380550c7a01ec03b84671cfa40e46eb81911b52009c27f83f91056208c4128863114e22a443a882f0832421c28d8e970c82429439c90892145429602a82f7214a1b0474950398c7a015417d8523083220d44198863111637f43f487c90436050413d81c9039640e46b74fcf9d0600ac32282271f9e375c1928e970a4201dc0a989769f9f3a0c3228225044e0f3417b90b71cfa00ac09680530a4642d46d48977217a022c00b8fcf01c614da85ecdfd025a2f6c6b790bb83b2072c48850b9805601ea85bc645211b119c84650b5804e13fc06c83f9027e41a6411888f914e1f1a2f4c5eb0bd214a483482ff106a223c39050b385ba0b4c1c350b1904a13fc45488510ab942be32f867a9e4b197c79246a58d823a4c31b827f0cbe422410d86a505ee1d8439a509f84f6072481c508585223f02254c4a90936160a7dcc52b0b0514f6747853d1f72426c8544fb99f724214733909f1d0542b62eb855aa1570244128509f9d2e011c2f585e9213d0d560c98354a13f1b4c3608e991d261d8c8438521106a223c38e4fb9a10a399c1188e73008e18042f48bdf0c821b2c32e8e910da61b04305860d1d2a39f437284591d063ee47d487350a3617247ef841906a20d5c41782e302de229c6d487b1003a01c2842d09f210942a673e860d21471b2c74850858c8a421284fc645044e1b2c18d8e911ce6183484f909b1cf94286024908686471ba41c3431f863e0c8c1c3453d8a7a3a3a451c51b0855226e40a88a28a7b1b2c29e4871915221c42f8488f90c622823d2c7a510552236453889a8ee31d8c352453d8a7a426c73e888d2142399c85182311ce63a5c31d804700423a4436986c11d323a4c3b887630cbe01c43db8815111e1a94109894aa1473a5c36986c11d32142474987631bfa17942eb8ab6a14314f444686432109223684d8e7d004222347338047046239cc39d882511521ecc83d8070911b190c113888d0449426e3218459211b185c32e5085844e42147498e970da63a64284876312fd22365ef8bdb06360c9418f8e731bae063c022828b111a185c30a8e7d1d2a0084837d0790e471c8c038488d9ce6375c022818f0c8601b432e82a708b239f401088df12b201c40cf83410f66250445482e7104a41e474a453d9d063a4484f8e732146399c29e85fb0be618fc3208e930cbe41ec446477182de3a5c7498e9117be0d541ab83e907da0f9c6fe8e990ee206043b18da905c63a543ac874d1571223674b863d0092421c418882f1152229c43887b10be201c436e8021003a3a5473e8da90e3f143417187108a7b3a4483d90a31cce18f4024853d1d2e421c290883510c6223445086d30d823a64749865f0ec61c7c10986a48a7b428c733863d1f7201248468071003a41bc6d4909b083220c4454887121121cd45ef86d30d823a4c05d84c30a7942363d987b71152205443888372112423420c4fb9a0f60bdc02490a11bae0c7474b9087105e229c3d88071003a36a40c986d30d823a6474985091f7142860248523083220bc41988a711161ec43e490a0a14f023400b50a58c7a1f9c10d827b04fe40ec6b750898db617c43609088a14701243228fc5044e375c17b831b1d2e41a4294882f1066229c44587b10f9205f4850c071000604fa84fce830462399c84ac645212a0892845d08b1d31427618d8226a137146c2918dd71f6f064c7db473b80420fe483c84ff0e763a541718da8a0171f3c3ed4723a016209238fc7230bda1c7a84cc02120f11cee01083f920f213dc74a86150e75425e0e58dfca12b4214849c29121233a4c2618d6ea11f19147e2508d8a361ce2845c5d71bf9422632f8e92a10f18e42908418a10b0a4c7e0508387ae17340ee426784e2)) (q (ReplayFast.packedGroup 6 0x16c328871d1d2e375c2928041032e36a48518e7d08b6109a028cdd70f82336c6eb8e6720d603e46d4802d010e01442f4805d00ed03e602885e919b6021c02e8cdb00ee3f446fe4087808201442f48cdb065e116c73e842d00ba18c45ee8bd9032e36a46fe80d909fe3a54013882b104620a443188a711161fa43cc87c70f86002485280f9010634940da81b3010e35bc09d8301060e3e3c74b430180a2086c84f81388277146c09d81c90199022602e842a810f01440e590650112021c09c851f0a3a0c04182856506ce1c7c42f432f99b60cbc0cb8da91bfa3f4402885e92177017403d4fd199b600c40158fd11cfa43246924fd199b6010400c80311cfa112486e432f99b601442f4805d065e0c1c7e88e96865f01442f4832f19b60174020907d00fa36a40188e7d2147181c22490b4a0d7375c73380511e9d0cbe1978cda9e9f01047398f4f218d0cbe28d8525065e3a5a7a7c5e919b6194402e822505220a3c85e8dd69147228c2ac4e95804e43724afc649084d17a62f4895f1d2a375c2f48cdb005a05bc7494e958f8217a23e4c3cd1e9d1c7e43588128e3b016c44445e98e3a010466d871f032e39cc8638cdb00b60104741862f087a1c7438f81911bae148c20c883311161f246fe85e90c9e089c11282f70522428c0a045e999b60104741843d0e3a1c7c0c88dd70a4618bc20c883510c622040cb8e731d2e17a432b471f80823a0c21e871d0c5e194c83589a508d642ec8758dd70a4610644d788350a76218c38f88811d2a43b63028656a1d7336c0168e92a1d308cc73950e78ad214d2835ccdb1cce016c835871ca17f15a485f50a980b601f2845c47d096542061878386a0d700b403b482f8d9a09e238ec0411d0610f438e8e6720d636a43178cdb211606546eb8dfd2152148c8408e7d083220bc41988a71116213c3e485590ab61cec27b850103da0c1c74a8e970c421b94388834f12b1422e0208e83087a41ac6d4862f0ca6269423590e71bae148c20c882f1066229c445884f0f92156c39d82f706ae0fb484550e799b63a660188e9380b201da450c0c3130d1c768358da900823a0c3178cdb00b6222474b843d0a42421c41a882f1066218c453888b1102228442787c90ab213dc28084ff1d2a39f43108e930e3a065429d89769d270bdc18c873b1bad1c7666d805b11123a5c02082270bf6192c749871d1d321c2c3c883568e3b1d8c32b85eb0e3941ae8358e67217739cc1198040a12310f44b2506b9d060104739843d1b5218bc66d805b2122375c06c852320d6106474b88330c9e42ea848ccdb00b63a0c020843d0c5e0c9474b8521210e20d443188811142424417b87210bd6195a871d01b070d424666d805b21223a0a863c2331ccd42ee44587c90e760bdc1134fcb80b601da44dc5b51f951f2e09f872111361f2a849c2911f3b01dc00680ce864b0c947ce5071845207623cfc79f1061336e0208cdb047a39cc8388049218e3a0a838ccdb008208f473982351cce41c403490ad1bae194411282911ade415c1898bdb217637f2838c0411d06336c11a8e67047a39cc83890931bad41c666d907100823a0c3178cdb0882438c28d84191066222c3e4882f114e1ec411a8e6721d201846b780710006439a874c0411d0618bc66d844121c6146c20c883311161f2411a8e6721d2000c09f82f7212143a674180410c5e336c22090e30a36437c20c50e7a0ca37f2871c04119b63a0c11a8e67047a39cc84990e2a123424411050e38082336c74184410c5e08d47338dd721c601846b7817d0a4610644178dfd114e072c3d8906d000601c2872c64f0445438e6eb804119b63a0c22082351cce08f4739865311123a5c2948473152943861138225061e0a2a86fc82f114e1ec403850dd8c0e41ca86dc521152943667a983daa1af0a4481d450b80d23e32283c50b0a0d10a63288428a1270c640328fc50442192c849509185220a4c84850d58a461062869c067085143460338424a18f011c0228e671bae42b618c9056a13b023c2c14e8f80c610aa38fc6e50c421c7a444c64f21391cee06c8175027d0106747873b0c860104216888914ce336a83ec197218d3ee62978fb891133a3c39d80412136222283dc0670a6610a2748c5a30a252ace3218a6780ba109a444c44b1cf9220e1e3832a8e773a0c39d888319b6015c6b7907d1d1d220e741843f0081202e45488828fcf183c28186f88f7f229c3df473b9d060104216843f0862336c73e86a5806201ea2ebc7890b8a178a003c007027114f645d880b06cd0106747853d0bae41ec0318d6f00ba336c0338dd700d2399c3218041213639f4856841d0d4a3a5c18385250da61b0474c8e930ec6299c2848ab28d4b1b2c748860d0e7620ac41288a910c61f9c44488750d4942b65ef865d20c6184c3698e951d223a643a684fd15322a3c2d28756a0f7017403490d08baf14f40208e8f17b63a0c86a85d700b2016c02b8dd71cce35bc31e907b0a461064419888b0f9237f40e5817902820bdc1ab83e703b2261a84bc0d902ea13fc01380fca0f7425c8405039830e14042ac45d79d1e14f466d907b0bae237a42bc6e50e65175e0b78e8321a6399c31e8cdb21aa0104856805f02a2053c0c98d6f1bfa36a400e80710f6e205441b8857210e130c20c8e971d2640e439b8e950ed6140474c85d70ab9) (ReplayFast.packedGroup 6 0x21dc0008d291d2d35ae30186569a5321dc00084bd046639c243bc00100ba21dc7358d6690ef227422d805d085a000443b8d711ad618c430382331ad234a44348d131b5b06cc7414d29832e35448358d4a90ef39dc44e845b00ba10b40008e8110ee21a46d68e9b009a12fc215864d0c92376c7018ea31a5205e40e583070a4a3a0c83481409b5b01744348dad005a3edc06f903d062a077c2b885670ae6005c04a836d038a412c7fc907185c6143a6d6c05d097e3a6c21586310c0e19240da8daca0db21ec32b506b8baa06148324877913a01742168001032a065c02684bf085619343248dad1bb63a8c183852510ed1ea63d4855c9d03227422d805d1d020002832d0b110414086324842a9cef017400084bf1d3610ac32482331ced3fee2cd85109fef0f5c7f9c5cd03bd3fbe2ce84ac9cd712fc21586491cd53fae25e8e649d3712fc21586491d353a0625f842b0c923a0244ec89d00fd3f7e08580e89d0700947414fdd86d20cc27e2c617081d3d3e318863d1d0935d6320865c95270e7c1f149638792076244ecf1712c635b46ba8d4d0a463d3c44e80011aa2175454985e50d7a34927a7cf17113a05bc6ba800112c635347a78d709d131064739c83310a6156a4b1cf17113a35d40008e891ce6072c7e28962914b0adc074489d800222744524fdb80b601ea7eac64110ad3f462d18fcf8a2215e42574fc59e8a24227c5c5730bbd3d6e02d88a89d1b148c2928e8c9d1312f46ea48499092209a452c8a500ba3ef47444f4f9ada014c291862f083220cc429855b0baa35427a2c5c703b5258e4b184bd10df17546fd450d8a1a21ba78bc05d08492276000889d1e2e3d0c21b8d6c9e8701747de4f17913a0004352805d211a18fc45d4e998c7e423245dc4bd117522be2e681e0913b0004457805d11393a5e25e8e849d2b11f404a4e9397aa2f5c2c14e7da0ba0022733c3cd1eb535d673e80591cce3ef46fe802d005635d40004e7d80b2399c7de8dfd006222940004d759aea39f2733c00100b237f40188965084a399c74284451cf53a2622784431cfd212e42588809d0712247fe4e7d9aa239ce25e8dfa9ccf10e42178e7e9bfb016403d4dd7879e36a62e381de9aeb36a425e8d4b1aea344a6d4cd231b4e35d62ea81b112c623bc6b7c5a10381349625e84bb1ae922ee25f8e88915f109444e800091530a4c453c64b0449229622184371cf5227e7c28008913b113c21b8e84912305d485a488b8b1a3f7243bc175216d034e02f80d290eb014c836487383523d12435c185214921a6015807690c7015c03b48618e7e3faa42ec7431ff51d763ae8fe0891f134424741b7834a06da0e6c1a70399074e0d381d28ea71cfc3a941b9834a06e20ddc1a5037507560d381d483a3069c0e841cf834e073a3b4c7410ed11d963a087648e9f1cfc3a747518e7e1d423b3c7410ecd20862248e948faf20843eb483f90d621a240ac86b107d1e9e40a87a68f6f20543db44e990c613a23d1c8630f4521564318854906b218c41a483d912220f23f5c8910fd5200e4528802901f22bc40747a1915e1e8241dc8af1075204645d8810900b22ec40242b391160aca42dc88b113d212644e88488f7722a43dd4799914e1e622f8c8770be1216643a85f0909b21cc2f8456590c21592409c85d0ac9204642c8564901f216c2b244e9909a13a21b3c81306cd20364078366900320441b347a1901a0d9a159c801056500263d080088f331e6400447a38f4600223d3c7a70011336e0d4909497bf10fc8504bdd8e8e40825edc1ab1fed2f663a18fda914716fc7f7485f8e8a3f7a415c0651f891f560d487d481d306b407446ef8e8e1bba3b7c7450edd1dce3a287728eeb1d143ba482583da3c5a0dfc1a9037d07060d481c0838f06a40e3466b8e9219aa3adc7430eb51d663a187588eaf1d0c3ab41db8356076a0f0c1ab03c107660d581d88ebf1d0c3af47e987363d0a192c06506491f1e326907a8f87019484747c180c2421238fc3d11fe502ee3a280ba8bd301a47c5432f809e01546b3404186f60dd4194400180823a0c2f480551cce336c0008059065e013c8498d6e8a3f0a44067451d89d614d2197c0411d0617a402a8e67009e35bc66d800100b20a44069c0d30296088207cc143002d01060008cdb008205bc02c8fce808303e466d800100b23e7c07c8cdb000201041978e73032a147473e84491349147666d8001032a3a62197d0c700810c160ca8fd481f3336c07c800106030164016829b832201da07cccdb01f2399c328804108b639f4216800100b236a427f8e95104a22a442888a281f30a6c66d802d000203e4749429b885a010466d845b1cfa181c3188da9036b3a540d9c82b10c604ee440865681f301040008cdb032a43a2028c87b113203f2000ccdb00a2375c000804b1ade014c7418651010f016c148822480033d3c6eb87c10082375c043804b1ade014466d805b00a63a0c328822517be2f6c82b830f06260a6c1c382f70e3a3a5c292813b084e10b422d80f91cfa36a4303800105ba13dc092839f06b104ee0288cdb1bae021c0298e8320ae0bdc02d86510e3a3a5c29281971b52109c07cc0410c5a336c216845b218239f2043cdd70f8237f46eb8cdb00a217a402d8651044a021c07c8d6f17b6072c838898681f30a44028408780a2336c2f4905705ee))) (q (q (ReplayFast.packedGroup 6 0x1f046c880430f8637cc3228f0f1caa05dc0e58e9b04f63a8c11382f7000e1ec4038842d0cb93a6e3e08e9b1f813ede78084c31b213de60698d0f1ed705dc72a4ea39e1e1f0474dcd9111eb01a447a427581a6343c7518ee104ea3b0411a8e9a9d47034c687823d1d373c3413680c484eb324c648827504da082c82885f30bea0b44870828b0022088c1288313070d09d616d82749d2f0e940df4e8d8c460832744c5670a713a1e2f9820a9d03051c07447bf80b2065403e40c58c32082a003c04b0f7e223c00380c49cef15c42ef49759f4e3c2213ac275040d237632286190f93089c112820d0f92082a352c6250419034e3528ec100b6034c4ba8e731dea112446e43f58396242a069c6a51d823d6c78780d31b220fd447a4e738062119403d4d6d8c4a082a1fac6a51d823d6c787805b07ea370c6b68d47005601ec22d84611dea3c343158607036935b63528ec120ae0bdc02d83f51b86034c6c88085004625d422f842900fe146c0b781531be6012c06c8e7d027d25d60698d911e121a947608f5b097e3c3a352c0d31b2235b478686a508d211844ba486b84da082a352c6a500b201ec182802f1dc208ac75046a59ada3c346f9886b07ea370c0ba80d90d4a034c6c8863d0a4621d40e58e549adb1a941fa8dc30c6208cc1178ee11d423f640178f110a0235b47808dd31be6380e0ba8dfb9ba2148c862479f81b20214011879e9ba701640ca80769adb017403d845b08be35b23cfc79f1ba125d678084bd1e11224601782068d4b10b44488f0d087a11247808ef500ba1a92448c89112cf1b547844961804e036444f909691eb130c7804891885a113c21b8f0d15663c021fac02d07ea37cc14dc05905350fd672a83f51e12224446ec6d51e1922464488f010a4604b429d83f51e1210f43178dd1106a22044b084651dea181c32b489187ea3c24016805d08be01ea1fac02d01a636441fa8f0d097a3c04437c05d08c201ea435cf010f53017486143f5889e17540698d91099a072c0bc812d005a23740cb8ee1097a3c041fa851b00ba01ec22d8d6d1f1a3b021fac05d089e034c6c881cb02f2012c437884f111e08cc0a08ec105ee3de2069c05707ea3bd40188e6b00f601dc786842d08ca116c7018f091e02034c6e181911caa37cc29187a91ba1034e02b83f51dea39ac7868dd31a8e00c403d845b1e02119478480d31be614ec2918e5501d617540d889751ade23d2069c05707ea3bd47358f0d006201dc0ca8ee104663b0414880d287eb015c739842d1bf63b844488ec11cee01dc0cb81951caa370c6f983f51062259c4148f8510d6351c6e98f0d08c23c0431e8dd092cf37ec77080571cee01dc0cb8dc309fe009c739842d10420fe4786861112ce3a821facdfb1dc2015c73b8077032a37cc0cb8dc31caa39cc2168f7b11320fd44358d469cef22447608e7300ae00340178ea1045e3c3423084691e023c2425d80cf05323c3a448cdfb1dc239cc21680570f82021c1488f0d0ca208843038f0105ee0c646f98f9d00a6065c6e18523112137ee02b8c9319223a04750802f12ce3c341198ec1010e0a442f982210416083415a826b04ca0e1c1e780d092cf015c01780771ce610b41f8846108d218647808f090416083413682c11a8e12c42448dfb1b8606446f9853b0a46259a6fdc02502de13fc43b8dfb105139ce02b807b003200bc016802b1d42370c6a386111ce639dc7708e81847208ac78687c11d8139de1828df31caa13fc4358f8707f139ce02b84491e1a110c2188f091f4e3c026fdcf851bf603fa735c03108ce01ea1fac02709fe0fd41fc84830c22419c1368ea09c0718a431880871d8137ee0d88e549ba7022c01580571ba601dc750826d20a202dc0598ddb821e37561d285ab07c5374e02b822f21ae3b026b6cf091dea08bc1198ea11dc200bc72a906b1b8612de0cb8076896312c42b584b690ef009c43b4d2592ee25e445dc54112dd229e14f88a6809b013402d88bb1a4a3e346b64d25809a016c00088a91a4936b63038dac9ba3014c86a4d298dba41e4390885b105119962918dd284d309a43328d289af30ad41754d778c9e08926b9c54912ed35a615e8bdc9a9b093c2ff47558eaa1c3a6a5c6691a53023412848bb8002013402d88a91176013402d8f8c913b148c6e8432f890e3ff2026c04d065e2272689c4ff02ea156244ec001113a11846898d6c9a4715747b583f49a271b0469247a98f5221ba43bc4ff07e921be2ea81790ab50cbe44e804d08c2000436088ba82730f441c3404d90ee01346b38d711ada3d3c197889d085a00046a885d5027235340bc85231d111ea64298832827301640008d510baa22742168d25046635a40ca88691a261ea40c28d4b1f6e0c746bc90870d76400409c8d728f531ea46bc90870a4239ca3d4c31d0c8e3edc0b48fa91a96035c6bb8023036214043d4404d90ee00047f5889d10ee11ac0008f4f1a52013474b484b8b3e1d5a026c04d113a10b400084bd1bf621bc4258dd502f2072c46ec8dd1e8a2322425c4bd10de22ec02c88691a461aec743848b0c06195c42584d4827321e46b5404d809a22742168001032a065c25e88bb1bf621bc6ea8da7039604e47468976827303640b786471bb615744278853111e21fc09c82f71f5243b47454ddb89ee140474586211f521b941a587109a53) (ReplayFast.packedGroup 6 0x98e2bc85730a710976131835f04b944d647681e7120d3cc61d6875a8ea716547988752a1fb16b487e51218b5a4482899c38b21fd44962d6912499b7044466d5107874a441a898c789225f1abc894510f8e5e443a896c4fd151d44ae0888510a2530f543ba51278b423d22892c10f2241448e2cf85c50f0a178a890c3ad07c512961d68f63094a2f6288fc0c30d460a1a79bc6a31e6e1da288ec7f70501446e27980e8a23300b403d511787423df20eac5c1078a1c6c0ea5115873a0d3c1f7511380c20882888c09f04bd0a0e12182130505443e0a9832aa21b0f142e08766a21717142f051098b92217a883c10f037d42d630f820a8fff0a1c3ff84c883ab04dc3b48f2903a91fbe8828286859b0e44157833703f20b343f782629003084c1de81a7101a200440387fb216944163f087fc8baf136c2ce85d6a207166c7b551018412188c30f875ea1ff090c12f47538cea16543a950fd875a3df2430c59510c1200e1d681c28fdf200c3f750fb88f2124287cc5c30bc543de10e903ea1eb1e8c42c50f38d1a1a042ff50f187721d92877c3950dea1d3a85bc3ab216d43ae20a853487bb0d041ee50e98ae612ca86ec61d082143567a58750a19b17143c285e091630e54458874ea193201c3ee50b78b3e42da863c621081d430e3258222a183191c09550bd89de03a285bc78f212542d618481cb050142c62df80c303a9429608782eea14713ac29b430b84260c2a850c4790991427e7c584b2a12b045c17748098ff62022849c6911ef9423e171870e9e773cec26450858b8e3cfa83dc2af042620043fd8282a0f30f143b28f2903a541ae3238732a0d3193421148458b7a11e442250679efa19b4248504b8dce1c427fcc6a30ecd3e9e07781b6916322c416748458ece21142644fa5823a0f8a7bcc5a115253dbe38d87649ed7170c2f048478722163c04f80f703751ffe3ff88469e8720f43e94a678c9a299a798c8b3107a1242788c12d0e2e0caa787c61904113c362d08f6e9e1316840e24f01878e0d341f74ef5832240f2466c18909fe009c7d248a191422332770c6191d8300bc1054ea388c23d0a0dec033025206a40de85829d43017c79847f98f421fe414348a780c2229a687c01d089641ca187c0350415034e40b83e0800f034c687830f1d82001c11a8f0c91eb189447a40078d82001a220c03908813a6e2e581de9be71ba415f47c98c4a00f43e44dc38072188c174820c9b2300dc2064d478c4a00f42094c93811e3f32187c0070c96034c6878c9319220a4c11282230022002c3608f0d047a08ec7708ea106260c3c7f5838704ca19a6334825092eb17f42fa871092cf037c16f812691eb00f42084813807a2372286c03b0a191f96248883d1025147e30b8e9a8883186421dc2df04190f9e0348fae84f7019c4d1421b88f619aa0bdc2b50655001e78780d31a1e001c00c817b1e1a0f9c10d8d47006e00d40198ef51d42370c11682370c223b0477087c10f8636446f980431ef201c43d98f7b20e509d630c865c843705ec7868019001600340698d0f04ea3b0411682311d423b8401e80391dea370c13a8ec10c3210ec780863701a6343c0238187098601c46c887b30f623dec3f290791e220b84067820904f60a8c10d82f706a110ee22080d31a1e011c21d80708883034c0c38d0e88771ecc7bd8fa71e12122443b42758f82364426189751e0105ee00c800b001a034c687823504763b04750803d00723bd46e1817b1e02130c28f8d9082f7181c0698d0f089a08ec750823d1dc208d47608c93192223d485686511b2237cc870804302e209ac16d807104121ecc3118f7b219a3c42003cf0f01a6343c6498c91000e351c0bd82751d420f9c7868235047a11047608ee11ff23c021f3c0d31a1e0f9c36a8f0108763c2213ac0d31a1e10b411d822d1e1a3b0413a8f0100d2268a1f3c0d31a1e426c36a8ef5088e3c2213ac0d31a1e10ec4b3417b81a6343c13a8ea31e1a05ec750822d046e3b0477087c31ed637ca0bdc0d31a1e324c6488619041a082c1d1817b1be63edc76082311dc209941f34fb780ca23721f3c17b1be605bc6498c9105a20e1c1f3831506ad05ee0698d0f02f605c477082df1b853a8e0698d0f1926324411a823d04763b047708ea11caa01a40308fb69cab3fac87085f3041a082c168826505160e1c189822084eb034c687801b1926324413a8f011caa364402180710f661eec7518f0d046a08f411d8ec11dc23a847fcc0690ca243847f5c26b05b6081a751c0d31a1e02147518ea1045a3b040348975897e25d2751c0d31a1e006c30c820b04a602842418e9b1dea12244b34e9b88b2103a72ac0d31a1e006c47a8f0d0f823b04116804704623a840388ee10c321ecc1068f7b05c23c4484d90791de923d603180d31a1e08d47608291086b1944112427581a6343c6498c9109763c242618d910daa3c3411a823d04763b047708ea100c20a441108225061e0c4c2f9820d04160b6c0bbc265070d001e78780d31a1e324c64882751d4208ec11682371e1a3b0477087c10c8a3644003827111ea4382003c0d31a1e09d4750822d1d8208ec78687c11b2208dc77087c31be6007c78780071caa05dc0e58e9b051e07640698d0f04763c3430b8ef5046e3b841168ec1119223fc0fc89030696415c32d8f01086a2422003c0d31a1e)) (q (ReplayFast.packedGroup 6 0x308a0c0c181086b2efc61d8b11085a028c63288cd00160064017803915ce2dcc6398c5108ba31dc0c38821105a1edc11a80711806010c21a8291168931ce0518c65119a2c440178415177e1b5423848cd8146319446686d518ed23365df8b11035a15bc2be81af18e62b9c466850f204645bc0398016a047028c6328b1118e62b9c5df8c3b08be31443178607085a06b40d78b73004e41cc41190011ba22e5402c8016919b2c440518c6518e62b9c22f8c51177e30ec303842d1fb2308c6e18b73119a08cc2908523180632441928b9498e7194c8118c5122ba31ca811cbbf00da194c588841508e12efe0518c652342028c6328b1108ae31442328ae70092118c63b862f085a06b40d78bbf17ca3ed48118b7318e601840328b450f3e2e52811cbbf17ca189401e80a318ca2c442328ae708c631dc11e820d05be308a5dfc0a318ca2c442328ae708c64622588d18112ca2c445a2806300ae4652588c96523022c445ca805900ce4652588d19f15ce04b48cd8c03230630ec0518c6503520ddc1be81ab204601fc5888bbf039623940d88b73032e308c19391a385f624128d0d0231621467e8cd80a318ca1b54639519b92ca4604034805b232b314421f8ae6a30725948c1844b15cd460e8c0805d086231428c0d18118ee460c61d9185889225928c1c1ad035e005c0d781ad1f6a2f948c08c77006208ec5735023806e128c811518181461b546325015887e2592051c0a3202a2d128aec1ad035e01a400b4bb7805602d20c0cbe5045a08ec11b8c0318ee460c61140a383022f940518b11099a16042b781af035645740318bb7019612b41489023180600ac8c0515d835645748bdc29901a1457662884bb19112ede0518b11006e06b40d78063002d08462c081a90ade06bc05c80b3006e12b20c0c0a3162200d40d481af04da02ca051d015168a45ec0518c6f1805028e5db8ae7008e084480a8b45046231cc61180a300c6314425d915c814746142208b730c322edc573801b035a06bc7da8c3b09122efc0d8818100e21ecc7bd87bb219e028c646825322c546165db8ae717ca46148c4c23b18ed31be1488c6ea30b40545a291850f82300a8c2cbe5176e46061168ae6a2f72edc2288ae6976f40545db8b44a2ef06b40d79176a02b06b40d7917b15ce460460184bf097a3224628864900ba109c2308c77002e00bc80a51838f8619142bb857d00d246528bdd17b23034604149919d097a31428c0c4bf19110206040820d22ff0b7c289517b98e612fc8aec6c1191140561178be4993b17040e94c73980608d463b484990920fda637c1af035631ca487c1af0356243c637829118e7018406a4c6f921e1b3c36686cb18de31cc5db8ac898e71b3c366856f0aee178c6394c6f8ade15dc2f18c6f18e706a40d59183035206ac8bd4c6f977608d45d44bb780ae3d925bac97916d725fc3bf895896a716641cd8750964f3cb41ef490f8d9e243a584d16d00ba30c2487c6bb0aee0ddc2b786cd0eea46245938c730bc62c245db8b3d18d20e040d4837703562d4c1508bfb230209fc48788e896a706b40d481af00b61c7400b8c6f005a1d8c5b581b111f92c9e8c486cd0d760e041bb8b530542016c8bf8b27233606b40d78017005a2c5658a81a9097e32745ba85d920292d4e35d83770aee1b343ba866d06660aac349869116a62c9e59384bf17812d4e0d485770ade06ac2f1915d16a617648c29180a2bb06a40d5915d2302243c06188e4a33b01a421a518f8fe2206a8c4c6bb06660e041bb9189054a0a848c7919b8d7646648c3518f8d76463c5848b15897e2c528c7c6bb0d96463c8cc84bf097a31528ccc5770afa465e0348651215a46562159193911214e28c8cbe7047631ea8c7cadf18c216040d4856f0476000430f820b007a12bc8c6cf1d11f1462636686cb0cda0aac349869104de0ddc2bb877522ba46240618abf23172d0411d8b28a3130ddc2bb87750356244c48389150efa1a8c64e51878b0215dc2b7857d167a2d2425d8b38a2bb06a40d5892911d2240449b892d126a0e340f283b70b2e1df48ae5185921e23da8c1c90f11ca07b447b490f83e607944875181835606a448388ed1252255c0f380c3164d45fe2bb856f0bc545f60f288f881fb227c07e517ba26a255a618cc31089245ea618cc31087a30da8bdc431189945b630e803108ca45b28bcc1ad035e00c400b5177805e005a8bac11f0a2145ce6ba8538a2e3027c48b516f835a06a401c8122a0e306b40d4856f0afa048c8388120a2db1284207516b835a06bc00b4a8b8ec62a2a226c48d089a0fda8b4c1b117752b5e56b803d00622b2a56bcad7005e2f4a8b3c31920c145961db83de90bb16941d3885ca18b148486290868f93194403487c8a2c70b84104468b813e06e22a6c54d12c919fe33f868b0bfd45862688589013e06e47a190faa2bf187430d850ea2bb3d543a8515b8e9245663338582a2af169c049808b0b060dc40e251558b1a3e9a8a9cf63006644828a8c4d9080211d28a7c1f303ea231a8a6c15702ba005a8a5c4d90d1e16a427583fd2272143c78a8feca29313ac28850fb8b1243ea8a3c6890cfa17fa8a2c6ff0e0a17fa8a1c3cf0b96057c0ee51418bf617cc388513f879e052c0ec513d8b9605340ed513b8b9605340ee4f759eea176a89cc659083611aa89bc0ad038d) (ReplayFast.packedGroup 6 0x2b22022c04d10ea007c63780690d9e27ca00fc181009a21d423089310196007c0348c4d00c2462c26186bb2321007e0c0804d10ea118449880cb17c2007c0be80450aee15f44448c830a7226a43d88071085a10fc2148c4c935340045ef8f8d189911860d685770afa06ac0328325063242b429a816c819708ec02688750302118400588a92322032c8cc8bd48197130c0658b2888c3011411d804d10ea060423089a916b6061c00e84550b0215dc2b7857d22ba3a4c31790df1ba126a630e84550b0206b42bb856f0afa06bc01d915d002e3a4c032862f170205f42918dd11066214c7d890dd08261284239446188aa21d42bb857d232e0e062388964830301342308381030226aa1c0cad307022b8a230c04d119a1b3c230800b115231bc4d4446188c22b8c567823315a526a64d48a691472306c11e8c6094d3309c11e8c7a947312fc5a0823d166127ce56f8adb097a2afa4d4cadf157e12fc5754875935221d457147a58f4a1f9a498cb9104762e02230c461126126ae60f823b179d060611e8180935326a45ff822d17c126a611a823b179524c660f823517dd21d6567822f1595118611e823117fd0e0611c823d15950606571823717c101360c08965009a1b2c02d91791f3e30c21bbc1530339013623088a1009a0ddc3658380830311844508181009a21d41bb838108d215bc2bb85df031a06b40d78435121f01cc51c487588c206042bb856f10ea117c8ae85df00ea063421a4875914211847ad805b01961b2c43a40cb835e06ac14880ca90eb21d411c8b41189a130c63d48758b0215dc2b7857d1d262ca42618be688c3060402684610d96243c43a8964921f307c02d91790892304a43ac05b22f2304c2bb856f10ea3e3422f915d0bbe306c01680750baa2d848a489aa90eb3d6c6138c17121e0a4443a490f80b63d6c61381af0356032c43ac4c31661118602688a106ee1b2c60f42778c3e09dc10541818d9606021fcc64121190e065f0822b17fd0dde1bb823904662f2a1bbcbcf045e2fba0c0c04d175a2eec11c89f2809b15dc2be8181032a0fe4026888922f214e43658875085230c44b2404d830206542bb857d009a0ddc309846122e63a8a1bbc3f9009a45dc0c0819707020ddc2b7857d1262144448789a908be3d944b2895f08920a8463d8bff16de2d0413f84ff125d26a60d681af1352259451cc075002d26a6221844918c124c61fc9178921f2b9c5f9404d87f23d94365804c90eb01d48b5404d87f206040ca819702de28e4026842d00ea243c8b688cd0b0215dc2b7857d12622e045948be11d262d6c5e580d90396148c3188874926315f42b785110aee14dc5ca893117fe2e0c5fb8b5d0c5e03640e5852310e924c60d58b11135208bc5738b9109fe072c2918a00921f06b40d7846b1f6a2dca026c181032a15dc2be853707f206b40d7890f12ca30c48b68fb5009a2c4421b893087f3060403983f912c928e65a289f391422e9a1fcc181032a01cc02b805b00ba0fe400581970ade15f45848c3116e643747ec8512921f2ffc8488bf687f315dc2be853707020ddc1be86130d6e35d4150833107f2243c5958bf70986301a487c90f1672316c62a827f060e149451c490f86ee15dc3bb85810ade15f40d5890f19322f045a483070a52072c4f9490f89862d44291830714721a8c53443f996462e645c64181830206b40d588a116b20fe45c0805902ca058c18e8be90aee15bc36786cd0d7600045f585e30e3e2f9c3b185d9156d0fe65ac81810aee15bc0d781ab177e21a436786cd0d761b2c48785e316fe0a9c5d883f900ee032c498802d162a2e525dfc18100ae016c02e805916462e0c5c6822f17221adc5ccc4c317312a962ea8aa4976315dc2be8b91045e464c5c14b7f835a06ac0b28b91045e2e0c7ad8b991f1a2e345d8822105222dfa5d8cf5b17322e345d8808716fd2ec65c68b99035e06ac10f80cb16ff130c5914b59914206040d681ab16fe01640b18319174e1b2c5a248a1805e23320c0c181005a00c42bb856f17620fb42f088a116b12ec6015890e96b32d645d8856f0afa144427f817511b12cf67ff88c6914305e421ac1ab035240620c0c07700fe15dc431818100ba016c466812d07020ddc2be81ab16e61adc23382a120e214dc21a8bbf167a22846344bbf87020ddc02d82a100ba2efc25e9186977f06ac59c8c55114309fc4504b7396e624c45ca84bd16222fda5cacb41045e2caa5b9c5770b0215bc2be80011d2612f45944b45975208bc5dd493197f608bc63048a1914224040988930830345b403f807708d2117c02d9071086a23342be856f0a2215dc096853713522b9c0c08b11989a08bc5ea4ae797a608bc61b49a996de08bc5ad48cd84de42d221ac57d0ade14442bb812d0a6e2fdc5f98b5d0303148c27f81751351028e0d580a318ca2c442168bbf187610d45f280290c220604573846908be31dc628862f045e08e46018c2307f22e546e888311ef641cc5b9802d032e41c21fcc19522ce374a0c0c18118a201245df8c3b086a2f940148b11085a15dc2be88cd172a14dc0be8071162201b40c08bbf08e2314461d843517ca1844014842d06de15bc3d987b11ef6400484c83f917be374464684f7192218d430a86e51faa3224385876b1ef92336588806d03022efc238843517ca08b411b8c030f86)))) (q (q (q (ReplayFast.packedGroup 6 0x1dc434802d037d41c645588b91575419602c8162a08b19043bb5039985e321c11c8beca04730bc643823d15ed089632780610449406645e8aba9fff13d42c14c998b760f1455d813719313fe67fc8237046237d27fcccc7045633127f9cff3046608c46674ff39c2208f46634fb595ee08c460842d585aa0e1a7cec0571f393ec67568ceb046e39b27d5c2391be93e9e3d6889e9f4b01640b44fa187960fba7cfd0c321ca3d9a6bbc05b1aed31062e68c409f1b016c1134f87802202d25bdcb7b116d3e16097830c9723169c5c84f778b823fc27b7c59509161d427b2d0e50bd20884032853a9e8f0ecc19e83de980f17341eb8c069e630e3c3a74f118e5e1dda5e4d03517913bd6216865686bf0d7c1ed4ea3829a0672749c11705e137f61a583769be7193c5ca4d6d8e0e2e726aec37504f12f663478bd89aa716f47fc4d5180ae017c0cd40ff9702231207dc151083a14ea001c0ff000603ea64ccf2903a1324655f8f1103a132362b485790969322608b82b70fed320e35780ba98ff12347634c7b9ebe227a63bc56721d103e60a480f898e7015c03d480587ae02f47f947f7828642f21b2c8050fee084c19d836498df068c6fe819c943713ac50d4c658b320e6c63281b6980703246014119823244da634c1f705d531967af87e898b744cc62ac7f10fa50d961858365050131460ef808b177531361d1868d040609e2622c5cd1e7d31061c381df187702445dd4c378e160bba618cf770cf5309e0838119002d308e7a983e0983f3cb41f04c1b87fa12c260bc2f115e61452609cf2d03a5302e23e8bba980f3e840308ff29807031c00b4bff8206005a15cc2b90ddd1e963d28b1097f700e41054bf7856e005a5b0c5a307fa2d8428747ef91460f043f74bf38126022c2574bef822e2e725c6c72d17192fae044800b006210ac2394be9849a0a82108c56f0b0208442594be79c8600041178e0e97cb354c6a8822f1ab92f4e1f18bd303892f8601a80c497ab01841134bd3806602da5e7cf5306b52f2e15c83868807100c3848626978317dc2f98738977f2c9c7f84bbb83ba077c02f80ce97633cb41ed417787460b440bb4bad802a05a2375c6eb0bfd2ea602b87e6811311d4044846a974f016c1104ba187fa12b25cec3fd0a292e661688386972b17341eb8776972304740e346b38d6617fa5c6c7270bfd2b1e2d38ac69713092c10d4b8387663d525c0c7af07bd2dfe1db81d296f71ebc1f04b77879e0e1a5b9c7f122652dbe125866a90d700d44354b09874a2c225b2c1370b7607425b0c57909592d761a3835a96b70b5413c46f38de621c240ac25f09221fce40a87f28d5b0e941f146a98d521ab42ff489b8e82226a573cadb15cd1ed622a87b4826b112c09a4b598352455a5aac39722c12d462249064969b18ac6b54b4587a2443a5a0c4eb22552ce626890fa966b07c48aa4b318b8241e2595c3a521492ca61c98fa69647009c839468b872e1a2a55fc5c1157d2aee1df8aba913f0e6c44f4b2180c2435a58ec62322c52c662c890ee962b112c84c4b11804e433a586c0591de92c262d38fa49607167c8664afd879236a257dc39f0385038616c80e095e700f46b64aef8b5a3cc2214c06908512bae01e904495cf173405d89311e7e191c39c4ad7878a3cac45c8ad695b70f2489d4ad78b822afc0e88717025a14e2345c5970d152b4e2cb90d90d152b3e2e385e09597165c1ef8f530d152b260e29153016d2b1e1f181c501163e4a561c11b038d2afe1e28764957716e47b74a698b8a0f443b94a398b3a136c2ee4a018b823cac45c81d105fe1d924fac78b10bd27ce097882493570e940e140fd810a008c07e49a98b7604c40e849618b8e1e542f149318b9a0f5c3b948f788f2163c2b248af82960f3c193489f8b3206e234bc69717b122261ea86af1ecd20b62df87730ede0ec434d8f3b03a51f9e1eb88ae85f30d941d982f907b51f161d9824307b60d9c17cc2f90501129e24c84a70b0508a611481dc81c303846f947b58c0e06cc84c479d88ce2aca2bec05901be06440b44133826204cc4fa446183c607ac47b42778016109a0c0cf47125504d60c387c481e703cc46780f111d503ce07b80f3118d032e30383f68147115c026c4a11f59011601a82768033028c3658018803f00f44664019814601340d681ab0302007c0fb861f119a09bc01c803522c6002c00c803d04120b0402280cb15ae2b8c5618aef0c0e112483984ff10523e144298897212e1f9c56386dd15e60c740b1816d02de3eaa065c0cb16de2c3463f8c37030e13fc3078d0f10523e148b480fe819708d422a8afd16ba302c5f99099030e13fc4148f8501fe06c45d440458146007c30f826f04120b040c09163119a00f401c8019001600d40fb804d0aee15f42308c6f111214e4022879d01962d045908b4d166a115409a90988f3b2e445c48b5517421e745ce40cb819614946418c4516f6181c68781359f0e425a065c13516f6032c58e4135808614540d587b516de2ddc5b28afb08aa18b484c84fd1a5202144168a01026a1e9a3dac0cb161a2c64581879d88aa426436e87a4819705f4021808512c230dc620845520721ed4038404580322b5c5618abb158e2afc84b80d9010a012c44f401f8302013443a801f18de2afc0228461158e222457985250aee15f429c81ab0f3a) (ReplayFast.packedGroup 6 0x489e4da92258aa62a6a911c3250a69488611d822d1d71487e2da8fe8a43b0e347f4521b8af215ac2895219874e1d7a8f4d1e91185485e1b9836905d93f967f2835aa42b16b43af52138772226a512c39b14492e461d28b9088c3173c2305205a40a25927efc4ef1fbd2dde0d58b7695970e5c56552118d22467a907c38d037108661c78218a41b187c34c4e8189e63a02905c5ad1ec6022c56452098c2e104253cc58b0b0e29e2539c71b14f926761c6838b1371266e4ce899b0a9229ca4cec54f0a822672230c461119207c4472446188c2079c4634ad3872e2b4a903d1f722c948162a988de9fbf0adc7ef4e81856e3a02901c1f3136d47b616f91ec93ab162c2c6858913a92f761b98bdca3ab47542a48553152943368668df6a4032bcc28882e90a1d47fe6b988dea3fb25440f988ee98ff31fc76c51fb94e2288c34589ca8c3b187420551f986e60da41794bff805a2ffc03e51f7871a0e2c1c789ba9d57017473ac02f00f51f663ec81d098270edc6094cdd805e31ca5ccc2db173104e63a282b50271335e0c881dc99ab33747308cd7045e08ec66a4e6199ba08f41198cd499af335c11a8e6099bb337473a822b046e335273aceab045a33c266ece751cd208c466e514fa29e23b40f888d2a3a7474c4d791f58a8226b28f9c37b06da0bca8f8c14d0a6d44d689a81f303da23928f7c58b0b122a9a8f6cfad05c214528f5cbf7070d47a641f85da8a9b15344b751e78b9e34928f2c5fb0be61c2a5bdc38f16f63cc28f1c9870a9e280a8f0c5b7076e477e2ed87d903a547764d0854f14ed476e59381d286170eec18551d98b1616242c38aa0a3af475c0f581f5120d475e46481ed11a547564d78547134930de8ae8c36a3a715242a78aaaa32b0e2c1c78922975b00445d647538cea0e643a94d358026002c09449dd83d246524d8cd35036236da0f1c9dd03c626c28e8c5a51fda1d6a8e7c2af237547362d6812a9f0b0ef47c2470d8c461c325a0c5a7168146262d381c49f430e7c7d0516d80be0592575caeb041e187c2564661802a003c8c4435581ca0e1a190c3ad0cc10436055810d037d039619080e484cf24c41cf90a507ae17340ee831d1fee02ec0d4874501ca0e1c14e826706aa06fa066c05722da03328b7c00d22dd472e0ca81dca39300bc03b4f4b8b921dd2375c6eb0b0522fe31185fe81cb0394816413d877e1c6c09e88bf061507062d5810d03813cd61c7833516323d2c80142859e6a0a128e3c1370f4d47160a8805703412b0e2d383a901562b0a8e1c22f1a0d47062e59074a37f025c7b151bd855e0b3a0e0c0ad03811f8e32687e2981715cc6054f858fba201c7c251bb84860e443d04f85855e0ce47c24bcf801a0054093469787561a5a594c343179e2ca25d8c33517610b3e1c982cf0b2542d685a8f7ca373005400980cea16b1a1485a4f919f220c5c28946e98dd21c328dbc72f20e946561e29194a36b0ee48644fb3a1de1d9a0a0c015001e02d209ec5b91f6500160a08005027946ce2c98f5f163143be1cd90eea3630d0c86b8b28a1df22f44628f4d8cd22e02167c0f7059d0b0e45587cd07263d3416187e884ab095429e4f1187a23c42817c6430bfd2aee1e790ee915f1b948a087348cd30e6c8d8429d853a19a23d3c3bf0e3640bc55d40ed81da03d43d34225a27e052c11288ae85131864106428585120d8c1424c1b89b2306a8d8c7cf115a3d3416487e8a35f1b0405d45938726164c07b81b6a35b0ecc1ef4b65877a2d928d5c5f30e191f463e781b68d4b00f435242cf8fa20b3a8d4c00f002601da746c0351d19469e22f8536a19b433470e4c558f06320a37dd00b0d151bde62a88168bd71bec2f586f68d670e2c12d46b18d621aca8d2c011001602da8d0c5c1078a07428cfc3a70e0e16943af4a01878a28028cdc02b1fb532761e28c9c823f102408f8f90a33344fc14888aea2c30e948b05177a2ee00bc1755161821e4584883519587be3cb47bb4be98c8e2fa400b4ceb846633aa8c9caf10e9a2ba28c8c41b08e5462e12680a71d29462605b81c6a30f17f42fc8738a30713ac8c0c3fd1f2144a68948f670b9245e63278738a19303fc3b34309a1920c228bbc2eb22ba082a7d9c71b0ed1056e27585a307fa143a0aac15b02aa005a181c3bf0b822afc18181d097971d1c5e54cc78b463eca662cccf198e08bc662517387ae31428b7c00b019d45b600680768cd302443344ab7956e2ad2330c5ad21fa42d433080baa2d719b43ac41198b560e9408c4ab7956e1df453f51698dca3d84385516789e6160a8b1c38b07c145868ae830f05d532462e083c51e5622e4648515d85d6188c177515788f21ffa5bbc2b516ed3cde2de8f36a2ab00b409150f58b521a3c3af4c5591722afa12fcc5504bd08661dc877d07c1085e10c821721e9410e01b9042a21f0f2c87dc78b222943be2e5815f03c1339e397817a844b08941954ce1a1560e1a66acce119aa08e467350df8ace144286ec57b0ada14427f9cff31992382411a8e1ca08b18fc82250d79ea60f7a867ce4709fa38a27c3c86900563e1a43ec88510f903c62c9838d01e206da866c22f1c1143060a790f6a16b24c486080baa14b0f241f7509987461c1434a8758a12f15cc0528094a11b0e6c7a646ad8ada1ab25d4c05917513e9e04b8fa6a0f3077402f81dea0e7)) (q (ReplayFast.packedGroup 6 0x274242dcb8504662e1a0dac62f005e028c42d8967252206d45ab4967805e374a42dcdd3171510be256857b0ada143c42d842f086713f42808b8b16ce4a0c0ca8966885f12b442d8575082a15ec29a856d0a1e00bc219842f1ba62e8a219c575082a15ec29a856d0a1e10cc55582330a42303a42dc57b0c5e15b428780a31ba220cc42d8b9b09fa2c925cdcc4717ea1b741839254895b2124317857b0ada143c0518b9b095a3744419885b164a13f42808c4716ce1b7492a82f705fe3e3460a85f308752c962918575082a15ec29a8aaa895b15d420a857b0ada143c4248b9b0a6a00bc2568dd31746148452bc74315622aac37a84fd0a02295c16f8b66895b21245cd84ac886715d420a857b0a6a30b42198c14895b15d420a857b0a6a15b4287802f0d9e3d6c2568fcb0656326c2198c3e8657212401780a306e20dfc5a684c30cbe21ec405832b03220bbc10682070be6094c13680870cf62be42468b3686570de41bf832b164a0a445d34b9b8c5e028c3278325253237447ad80871736130c59252998c5e028c09dc83502754a5e0bf8dfaa1971d0c61790cb18494a563a387452527193c18d8734a52300bc16f81972352049a947c0a30cad4a3643d8b4c87eb188c1fa528397ea49c61198c14887700e421d526d8dba1e6a8bfcc25047a2ba2443c6cf18f11dc611a8c0c8d931d243a385fe895b15ec2b6850f0aea105429a8c8f187a001c219c4fd085f148455543f58e8e1d0c6e190dd0e15028e1fa842d085e3eb40519270885f10bc2568af304da10ca256c42f087215fc2b686cf17c212d221cc57f0ada12bc02284ac886715fc2b6843315e612bc36484b4886715fc2b686930daa12ca217c42f07ea028c572843f189d10be05183f508aa10f456e41e388c2078a1fac0a3005e10bc14486a507ea49b462743f5814610bc352802f0512083430f820706f24a3402b857500b207842bf856d04da12d421c843318f22d0c5c98b0f091a0fd45de4439a4da30e2217d28d00ae028c216917f0ee21ee421c86c1110e10bc59f84c318d5221e59b84c3187d1ee69458fac887310e49414771a2fe028c3b886190c4a10e4627477181462284629928d00b62fe402b8b3b22fe312c017842d0afe15b4105825304da12cc5838fad0916021421c8c33189e00946ba86c10da6028462e8c5718be1ee413f865f110e1dc28bfc0a3251e45fc36a8c4ea2ff4a34051805b17f208cc8bf528f887a4a3a8bfc0a3085a15b42bd926d24de23d47ec917ea51f4a3402b86d50d8a2d0c2618c7ca51b00bc216807aa50730e42178c62909b113c21b8c4e814710b40518eab1099028e941902f085a115461c86250d4a3eb49158c01003e4a2c63c80a30c164a34640528b8afe15b400f924d0965028e22a902f250630e492f864918fa15d42b687490afe0e1431287e3190a48ac6008629085a23d435280a318f2197c946928b19014a36170823118414a2e27b82c10dba1be43cd8892a513007c633484da05e2b9432a928315b218949158ad124be192457685750ada1d242bf83850fc62bd4314842d007a40bc572844f15c2028c9448ae9110a197c42686dd15e23f5c1198ad4a513497c3248aed1f5a120c5798253014642bc574528388924a0a943c6cf15d14a1636b8af6a50740bc2258ae5085a3aaa817c619205d4a0623a8426865f0084197522b8e921d1c91546f390161bcc33b527f95e2143c896527d8e8e1d14327873292cf00e44b3527b88662c42931c7490e8a498a93bc7470e8649da93cc063019d49de170870ca05f1d243a3902ea4eb00d41369036889b08cc602401b8036180c2265273891a0fda938d27115b210fc61952718862112c56e526f887a3062503d17d12b1078e0f18a06888b034404a4439a4de10e42228c32a4df312c2198c34a4db10f42248c32a4d7188c385526983121562933cc1900aa2fc2932cbfd00aa312a81ac5df2069498e32486b4a4c317cc399525f8e921d1c31285fea4bb182c27e848707e52126303860518851356243860d1092135273ac05b1ce9496e3108f2ea4b31dfc8785257873e06fa92ac5210c721c82929c61904de0822928c2df20a137d6662823b046a37d2927c3b70b6e3fa27d8c5c7079207720ffc61103fd3a361708e8c8a330164016851899bf3ec4118822b19bd49361368af2a027006c0384be184da2f8276ec63d202538260008edd1b6b0b2c6da4cbf82f232fa6fbcdf71c1208b4664524b9e3207cc61151e9a3d243c250bc48d04ae285a924c5790ad6143a923c5710bb90fee2d1850e83ff07fc1fd47718c661dc2797c59b1e5d425615a834b212949161e985cd1fee07740a18c02a487163447c52418d1e1e0c3ab523f87421e445ec46838c86108a10dc683043548ce0618f3aa2570e4c0db4fc180c23f026b6c1171ad941ee2d3912a944b0e345124d5383d248ca5ccc39f21491fde08287f6966b0f0c6a94acf8b362b3a3fec39316691f163fe87c48f3f0eec83d404f809e1e7a356c1a905be1ab45cc4bf7874a309c5fb82f2a47b10147ef8016a4770e3491d4a3d87720ed41d98a3c946326342a48a30944b0e5c512523ba1ae06e2740c1031d0148e63108412a46f16d42db8914a46b3d7c4305233876e26a2918c7010ddd48be430891ca45b004400580b28fb31f642ed522b8ca217fa914d1a50389) (ReplayFast.packedGroup 6 0x317a2eccf7b251912de017869b01460e0c1bc8e7518e62fe459d82a104fe24aa1c2c5750af6465a195c01b06561b3c629432ba05e221c36286cf187a322c31586cf040a2ba401080a30e921d1c8bf8235180a194482b882b117e0bdc18d8b97191e001c2928d28840b117c7554085887202142568c66810b021461a801b189640bc6318607014618d41028c1d0036312c81785ed18c5081600d8c4b205e318c1958c6d186a028c1028bfd20ae01a418d8c71070a22a463543858c5a1b74303865f1e4e2d32102c01b18960cac6368085186a0e1410284b70bb118d66358635169912de81784b718c518d643d8f7b036a1c4a25bc23515c2017425b45d9a05e318c318860701462db40d98b10870b40bc63186310c0e028c3a4857f0e8e0e142ba856d0fc610ec2ff8c7116da192436e8b111e4a31aa195c01b189640bc631862324561ab2042c01b189640bc63184390146021458585d918ce0cac35a8c6c8bdb08f41198ae11eb62ff22ecc7490e864832195cc350e8612345538c350c0e06d47bd887b169a31ac3a686c318e9021600d8c4b205e318c61a80a3006a414410582c10c4631b419582df010a2db2195c01b189640bc6318439065510ce337879a810b181c58887a51ef617b4836401b803610e421985d90c6a318c303871918da12b404287bd1616414419582df16da49ec7bd887b0c5e4a3a195c035041641441b8837f183a457411e8ae1065604d23dec01b087210cc2ec863518c612b4633862f0146181c3b8c1b30369021612984330036176431a8c630c0e028c633808518d6197c1368b0b091a1cf661881b4810b176400d80850e2709b458540858bb2006c6338253086618d46318607082a028c3a48745004a12340da882710921ef45fe823515c21c4c0428b3e8e33181c05187490e8a188c256886b18ce2c2c24681b5104e221435a8253215e31ac42486ad97fa08d411986ac8d6b188c1058b1d005e307411e8ae08d5b2b847ec8c1c8c6b006c21c84ad0c321764219801b0872028c3a4874718ce1b0463586350cbe17fc320864518e22ff43568be116151ab63068745091a06d441190010f363b7438c8aa88bb3176436086b50bb2006c21c84150e921d14424873d097a1ab493a8aff046a1c4c55e46ad87060de45978af9046609b459990510d5a02e239ecb0f006a09b481b84bd16851ad62ec843301461d243a284bd0e7a21243b88c791686300430681b50532015441190010d6a191c8438c848ee310cc051877090930a4c32586b48e7b006c34cc43909591766219801b0872028c3a487430976176464580450c3e1a6458b84890e7a31f43b8c62f1b591cf63a390f30cb22a222ecc4bb0866028c30684870e7a2bb401083f71ef621ec3b8802101461b4c64f84d50bb22f0a3b8cc7d0c5e35aa39ec4bb0afe15d42b6857b0ee21cf425e8b488e7b1cf463e47718e921d1c30c84bd169617fc32c8cdc810b0214050473d8ca6006c20a87128c1f09b409a82071e9202e2219c01b186a10cc3078c390c321d243a383f4895b1d243a184ac8e2700bc02b846b00f5183e00d8c350aea0de425d84bd187e2cdc4538bf5046608d460a8ad9005e218c8e5917a895b187c1378698886712ec61f43f58c7e17fa195c10f017106d60129272826b09b46cb401b8daa105405187470e8606d4238801b18722b94024832b0c46370c86e8b710e2604d40c384ff05c2067c8628c21190a08c41928c0086571b5400d8c39036a105423880a30ada15ec287912d1901006e31781b50146006c56c823517ea1b143678c3f187a2d3443c900117be374462383251715006e195862f0daa10540da84710e8e1d0c1fa801b0c46370c17090dd0e25006e367862f036a006c64787b515d1006e2bd856d0a1e1b540da841508e218bc00d84330ee22bc2219c0a30e8613f4548874d0f6a4a1200dc57b0ada143c36a841508e2028c3a186c500362bc427e8a91085f464c942401b8af615b428780a3085e325c5a6887b1ef6006c2618b1b16422d3a217c0a322590fd656a86cf22fe0fd43da8c2a87eb028c2bf856d0c46370c43590dd16c612d41fa8b0086571b5420a81b508e2028c2bf856d047a2b6494386cf0656188c6e1886b21ba2b1425a8abd07eb13fc2468a8686572b6420a84710ada15ec93f41b587ea06d2164c1890a423da486241b58daa028c1b8856d06fe15ec28781b51872320427e832b184210bc5c9843305de2dc4164893c886701640c891c8885f308427e92970c7a18d46008f5b18f90cae30780a325222dc4591882910a6259c5c985231a2506d62bd856d0a1e00bc051862f109206d4621842f1ba22e7c6e981b5014618bc2bd856d0a1e2124621842f1ba22e7c0178c2b0466303419286cf1eb6323c7e5832b192d10be0518831106a3dec4408b2316f24a446158233181a1b3c7ad8c8f169a325a0dac57b0ada143c20a8575095a10bc0da812d0a4614dc52b80a30c5e374441a88810af610542ba812d0a6e1d1c1bc874506fe0c9c39e8647086608cc6148b4d0d9e3092219cbf117ea13f494b41b5895a21242bd856d0a1e00bc1b8837f086606d442d805913a22fc403b8bab03220bbc1f18b5f040e0b2413689c103622bfa4e8c059005e15fc1b8856d06fe08cc60a86cf184a01dc5d7819105de2d8c1f1820704da12d4580848d0362))) (q (q (ReplayFast.packedGroup 6 0x133400d925f0f7206cc233902f0c7e2b7425d8aec8367006c57982a9099a19b43a485750ada1d14197884903650fce2ba856d20690cbe00d84cd2516351c040924d12d2122c5878aff04662c02195c66d099a006c92f8af30aea15b403687b9055219642398649036740d436c413588763a42040c01b0c4a00f42b6857b010102169458d468087327c25d8c5e804b13343dc801b80861334012806d003640bc042847520ed0216042801b205e00940368043099a10e4051813518723004010860d090e0fdc4118231184249dc640832f18fa0cac31b81b2865f1d0c361896b0e9a321a195cb43097e31f20d9cc390c1a133403181b318fa197c3cd86dd190a193494041b38532498a09ac025026a08d45fa41358086021401284cd0872028c243832f1ef621ec11a823d17e249dc6b5862b07e63022042c02500da006c8178043099a11d400d902f004a010c2668439095a31e411a90771809006e02184cd0872006c04284ad18a5021600d8c33010a313c021802501461d243a2832f1ef608d443d8bf910922d3462b4085804a006c61980210086028c30c813518a6183424383f7104e22140d98253010906ce00d8c33008604d46298487004a0084051860d07ee208c30c87490e8e3c3c2ff86450bda2fe462c823105c2306209ac01b205e30cc30c8043099a10e405187490e8e1d1402286b7160e1b1c62b848918be17fc320865915163172012c025003640bc56e8ee104a630cc30c8043099a10e405184ad10d6314c583860d090e06d44138885010b1d243a390af07ea315a012c0430036028c0428c3315ba1574629832b160e00945da85d509a9021602184cd0872021409a81b3095a2ba20d9c55d03662c4c195c02f0086133421c856d0c1d06ce195842f0aba1d1c3a48c8b0c9217fc3118c8f09fa06cc02184cd0872122454f455d8086133434c442f8e921d1c61e8c3f0c3e19242ff432b8086133421c832b095a30f2195c0a30c56010c303865710f63dec741805d005e133421c84ad06e215b4589832b097e2d1a0d9c56d0af643746e1850e826b021402184cd087212b463c40858086133421c87490e8e15b42bd8135085e021461c8c7d090e19242ff86231902143c27e84cd0aea15b45de85df0baa2a72042c085187e1d1c3a486490bfe188c6218603014615b42bd850f1eb62fd4318865710fe214c938804301464a445d98b670baa14040c2855c810b010c02e84cd087215b42bd8487036648ac311850f1152021464b41b38086121c0d98043099a10e42ba856d1786177c55241b38086121c30184cd08721d243a386490bfe188c0d983f3981a15b43a1857b0a1e13f455086c30e9a30420d9c63104661d1c3a486490bfe188c02180a307e606cc7fe43f38146009c0d980a307e613dc27e8b7925221ad2217c1350086028c3a4874715ca2bb456c86490bfe188c578842f096f35ac43d8f7b24b910be572863115a20e1603488a8826b010c051813515ca2b643158385157a12dc74143858086133421c9275097e2b02195c08b204a01dc00b810107c504d6195862b0c06017401780430cbe133421c80a3085e17cc311813518862d3443d887f10a601dc0b784bf166e49d4582848b0856146c3798558826b028c2178623065618ac1c280a3008617642bd856d0a1e121c301802f099a10e41bf880b1ef642bc741882104a62c6c5bc8207026a4a4459580b88bb3176492e44b79ef60e12217c32b005e082c136802f0416094c3018043014610bc582848b169a21f4857442f805e082c129862b0c06010c0518487215e202c1c2c87b1ad50cae01780430cbe028c61c860d090e0cac105886b04a61cf4587432b8c4632040218c39090e133421c856d0af6143c042c4fd153d010e00d8085070a010c1958c4f040a2b92195d02f15ba11a435f84b718ad010e1c280850656006c05187490e8e010c6198c4f0c1a1864217844124ee2da462c8b11104617fc2f6c6290c7e190462b8c5d0cbe49b2217c01b183210bc30c86c88bd73064217c64504622fe2021c385205e30e42178c2104623004817919d05222d0c021922b0c46320461080210146063c837442f810a0cac8178385085e31f432f8c390c1a49dc6408b1509fa209c4148885112e1b5c643874d0cee19e42f5848d04a60b048288b0e885f1b140424385810a0e1421786c5187d10be1c28085085e006c2f682050d8a2bb2217c385010a006c21785ed8d8a315a217c385010a10bc93b86c5192e17b460486310f6917b682b831b193618b43da442f870a0214362823d18510e1604283850bda18ac195842f0c6a3dec337823d0d6b305461588211b862d8a337c08506560e1431585ed085e18d47bd823d162a305231ac62b0c06028c836442f8656180c051906d15b20cac301866d01463dec44a81b5157a09b443590510c460b0457884fd085e17aa1c2c6350bda18ac1958603014619bc43d8f7b24ee0e143898ad915e206d45888abd0d6a2b12389d2771ef60cac30180a3046a2fd460681b516222bfc5af86b584da4942356c6dd10e119be1958603251d18d62f6862b0656180c00d80a318662b7431a81b3014606d4583826d1d1a414462c82df16222da231ac23d183117b619586030036028c1028c33169a21ec7bd8895036a20845838b6904da370c8288c59058213f42f5874d0dae) (ReplayFast.packedGroup 6 0x2c7c13c848b04ae289a4cfcc2303711ef61a187bc8a1f13ac287499b9336267a4e0c00f20bd2696554877f14e1267e53a8a7b0a8a267a4b3cb351e52228a495c389249d22fe293881082f70f3c0a5834b02f521c672288711c6d22c61c488b08cdf3cac45c88250cde4962294c529194522c61a183de912f17143b74433871a10ca44ac3d10ee9224e3c3885e910f1dec430487f87963d9a43ec1950a7521c62618d5a90b712fc71e48498912350a41bc77f242520ae24484871a3120a67d487728fdf0edc8b147e3866605ea3eccf750d151ef66a98f2d22c91ee62c5838f249d1ede3c08f308f6b07b492747a589a2176a3cdc68f21f91d3645184790186134479d46f98b5a0eb487e8bd90df11cf61d586910eb11c661d590928e270ed41ed46f98d222b221b0c8b1116e0d845c046f38486030c3f746b78f221a4488b46b5875a071a356c3d722751a662e591f08cf73d4c0db4679871e3d1a33bc6c5017519be09687170a7519267fc8df68c6b19d45aa462d8b6a49622bbc5770bc1188e2e185368c1f0f2474d46058b8e16842f045ef8b3e43e22f6c3d3227517ae2b383e28bb310fc22a844b1dc915762e48582895b10c421e8cf883ff00a40ff44a188923402231c5b7077a1f6222bc443086233fa1fbc3f72119113691a868a88730f4c0ee443387720f7a217c39b0f9e22b47b7889e87ef3d7c5a943f58de203ac6324183812e31ec5a940038362060c001431386264202197c87b1016225433d85ef0df10b2602d907c836b13ac86f90a2836706547d240a38e0e4252042c60d036902060408dc70a4a3902040c5230a423732026c04d1b3213f46cf404d8a0213fc71840498a22431c2894025804a390c21e8e36804b113c21b8e388037006c0248085009200940408c1d0036497c31486a50582028c2ba837906fe15ec0268c63205e19043228c4b18e214d41949265252e43141648b8f031e2db42be8ae0809b01240128081183a006c92f80a3009a370c5b68189036631ac324864b0c8e312c93290c518e106ce0128049010230740268dc316da062400d86a50582028c926801f1616319c5a6887b1132000c0d88bb8809b0124012801b24be1a9416080a318da18140268c6b03660094024801b24be1a941608c6d0c0a020460e887b112a1be436e8c710c9e08cc5fe408180920202026c6490c96191c625926507ee31c2024c01b07ea115c19780490866006c352804d05c2370c92f80a30e8e0dc43a1837f186e0b0427b823d04662b1456e8ad10592193c57a43f5865e0124219844d01461d0c3a28a9715362a6436b823d0ef62bda197c04900361a9402682e1007a028c2ba837906fe119466e8e751d5601ec47a805921460c9c42d81e1152a298409b89fa8093113400d803d014615d43a1874500921194217807b11ea016454b8a9b1532428c36b877b152a317c2918ba4809310cc00d86a5009a0b8492f862500920cbc817922b07e90cbe56e85eb189d0126219801b009a370c92f80a3065e23d46a3846309462dc45728b0f0312012421c8c010c9e32145ef88370f6e404a21cc23115c90cbe219801b0d4a01346e1925f0582028c27b843908c62dc457282c9065d10e6219844d0036497c05187430e8a2a5c54d8a990ef61b5c64386451f6910ce00d86a5009a0b846e1925f01462d8c21c8ad50866061c610902f0c82191423185eb185a499c47a84f7218910e600d86a5009a0b8492f8629007a028c232807f1d5601ec47a816f1832016427b8dfb170d10ce00d86a5009a0b843128ad5087230649158432887301346e1801b0d4a0b845b18ad5030e189405187490e8e012421c8c2d17be431441a84f71102351c11a84a117e245fc8068b4d185110e6026801b0d4a0b8421c925e889b006c0518f3309ba3eb2197cc850c9e0cba026c01b009a189421d856d0af6144c177404d80360134177c8f509b2351a026c01b24be1a9416080a309ee0134232846308ae0bbc56a8c2118563064302804907ee30b421cc64f086708d45f842ef80360134231846524be0bbc3278433047a08cc56844338036497c32783f595ca0cbe1188c0085df006c026845708c61194352837106fe0bbc08b832f0aea15ec29a8ae5189e32140c78521135d0cbe00d804d07fa115c23284f7047a15d42bd85350036497c31486a505821d0c9438af115ea2b7430186dd0a421be45518ab10866224a026c01b0d4a0dc41bf82ef022e028c3a1804d00fe0fd41978439153208f48c986d7204510e661586d721950fd600d86a506e20dfc1778117009a01fc27b925f0c52028c817863f0c820fd456a8c19184a30a4616865f17be20c4615860b0d590fd61bf83790c82191419483f50aea15ec29a8ad115ea2b7417e852114bd0fd632286410bd608c40248c0f031e4312197c37106fe0bbc08b8c2115ca063c4d241b3969a4a22042c4f70109009600d832f0366133401287b9003e116c1fa8c5286570e6c7aa8b52804b0cac01281b30036497c325801f180a08cc61243f78dba421c80f86f8804b0cbc0d9801b004a119c1fb442f8036116c75543f7803e31e2197c32b065d0206040801a865f0cbc0d9801b0c4a007c6298c25205e48ac2268c78865f06cc00d925f003e0cac19783f58976322a197cc2515d218fc11e8c788657006c2668081a51602046a341b38656)) (q (ReplayFast.packedGroup 6 0xd92546c5a3151905de2d5817694eb1e3c53a4181871206023e4c01b0f91140e00d8502895b10fc2564b1d8c0642ba58dc153236d204e00d8812962f006c7db4a278b3643e24e1c783144d143e1ea89c281e307bc078449d8b36143a051c3a7014501f624e807c888f186422346878d0e2e22566c01b15992c5600d8be28f8b20743e2435d8c9e2fa217cc35d05f12c4e1ea9128961f07b48f04b0b83de2ca2583c3c31e6d2c1600d8e5496030ccc7304aff875642d2449c5c90f8e1dca3c3c5c908a70e841e5878708a6224a57cc78317b12bde6288cda95eb0aec0a2903e95e3084c351871b1d852bb61db8bb116c92ba62d98fe895c316d47ba4add871a492a56cc3b90efe487a56ac3cd06612b46671822f1a012b260ca8538958b0e342cb81b695371bc454d42798d9e09e22bbc38d183d15be2b785768fa303ac3e84ac183ca10ca552c4dd204d2a8e2e29130954308bc56847b78b161eda54ec38d21ae03c22d4c5a924812a6e0758f2e953316d43b34a958f0a2bba548c58b16f51ad62d686b483ab1a8c06181d4951b13645d04185830a062c0c68cba82f306140c58179196d2a2e59a8f2120052a262ce909e950f37d46628e11045a37fa53dc12d0f4d297e0d385bf14bd29d62cf8a3909b61a3c8744a5f88f21f9252bc39303de46c252ac4d70bc9294e609835a94970da41934a278cfa289c3ba85670ae63df41b6866a944f0da41ba8f7d0ad619aa50bcb8d0a112776395864a93a30cd48de49c38d5e1dda22bc5d908ae24fe2568cf4816b004400580b48aff2c9c0e8424f8afe1f3210dc24f043523762c481ed076e1e0433a873a90df3cb4451445388a61dca3a4c39f0b423c243a483e2909b077c83c8ac68f8f1cac39285fe8f7b3c8421947499f62145c57e473b871e43541f0411b875a16b408d91368e3b1dfc458467b871a19ec21946639e562092325c5c90edd18e61dc81ef071216643be91b08c531f3c456908d1ea21d3a308c3a70eb515fe79588a28af748cc45145758b42442a294c319174d147632086ed0bfd145e04580331d4114360ef8369038912562cf85c7075a0f8c78491531b5207740458ea088a7191c7f18f7c851f018c21240fda11a03f444f418183d21ef20bbc401015a12ba09cc5c30a3904d632582930626088a06bc73902721cca03ec663202d014621385f9090100962bc8fad11ea1a9401280511e82045c1708e9080a31894028909b004a333403e8fad092a38dc22888d480fb061c0c78d9b08763862028c0251f5a12542c08573007a2bcc352862500fa10ec0bb85810036014203ec0250ae623d47d684950b0215e401e8af30d4a006c74882e102ee01463e48ff2804b3eb423d847d092a126424d857911ea13dc35282c1007a18940c0813500fa005c5ff816f01ae3f7c7408e9121a21c0468b8e3b004a38e46cd85ff004618a40288d6a826b016c09a805d1c1a08cc71c41819f5a00f403d879d092a38dc02b8d59097e3a6471e4177803638dc6668e39047a08d42298e191c1a39540bb806100ca0a3c0ed81811ab104d602e8e191fb204d2281c03911b9111e017820c883300c420642ed9156095e45c8b3480a7259412b805305da106400d843d20ee08e45eb4419a0ee49ba176c05304ae006c20c82ed17a1106600d823904662f321f9c33523590e0e533853686ff1c3c18b851085db08e41178bf080a70bb4369805286e30cf44ee42ed80362f8c12b8c2105da08dc57242ed80fe014c12b86d718c6006c5f18c2106e215d41bc856d06fe2ef4176819105d62dc41f185df058a175452989c3109a06c43e38b0f190a466c600832905fa292a176cbbd0aea259402982570dae318c00d8be318420dc42b6837f070630e42ef819d0baa14341768c81058e24fa1c1c44318c5095e02986d704ad0b2e00d823504762f3212bc05307da0fca02ac5992475014e00d8bed0596317c1c18c87088e2df40298c490c2210c459188232002095c60880551dba421c28d84b51945095e12b82cb18be0e0c643844716fa006c5f68053189218442188b23104640042818af709fe15ec2b685110f86106438e8ba50a522a32281c01b17da08b45ef8c11252a328a029c2cb18be0e0c64382570c2e35d46518639088e2df400d8bed0e921d1c290850300a620cc2ff905d0c8a3044116805515ee00c43df8ba5060e1cea281c383190e0b2c62f84370daa31d225ac7470e8a190439944198aea15ec25a40539dba106460880530f862e9225ac7c3252a14fa1c1c2cb18be15d42bd843d0706095c00d8bed045e08ec608871d15ed0e0e651853521b50b2e00d8bed0596321c11783828597111c5be801b17da0dc42b6837f0af6190c8318ca105e60b2c25a8c490a2e140c52a44b58e921d1c30b85fe870741dc6084257985e006c5f68257046e2bda12bc257185e006c5f683830afe0dc42b6837f088e40e41158b7d05d63044162919b00b61b2c58f8e73192a09e425a8a171891095e00d903910de30bc00d8bed04ae08ac6084257a3361b2c12b486f98ea21bc2218c4890df31d44e88031086e21bc62f49d1889e321a223c01b17da111c617823704562bdc608802d1fb5111e00d8bed0e921d1c4e88af7047608b46438c110c8a17fc30b86d5189231d4223896493a3065c03f4257992a31d400d8bed070615fc1b8856d0966) (q (ReplayFast.packedGroup 6 0x8600e8e33004a393c3038bc5178e009c6688021047a08d411d8e231c2638140148041000e195c43d8f7b019602142418d1d006a09b48d28b048083187c13788cd0412003400582db05a2438414585f904a20c4c1104029804a013c7274027804e384c0128e4f0082381411c8e23059236840148e410c5e00747198821104640046e883051b9901060138e751c2500a61028027804e38140128e4f003a38cc75584b71c81009e012822f1c9d00960128e05003a38cc01480d50daa1b2c3698e49000e397c2e984d4804b020c012863f1cae011c66887a9014100960238cd10f52390401780d5004a384c00e8e3304ea11a4724802708823f646d08e5b1622208c8008edd097a02046b1819510c5009e13a804719a21ea472080d5004a384c00e8e331c46009c28d853b1dba20cc429804106023682020c4ff24d1009e0238cd108d201046d08e230312392400e8e3309fe009c0238cd11dc2094c06a8be1114220ac00388771a46183441385d3110a397c85786bd1cad010671180251c26011c66887a91c8218f477084470746035400e8e33178e370c72d84fd252e37342be8b0d00822dda06ac04719a20074719842d08622acc72040838daa3922023c01d1c66112c0128e130106388c0238441045a3812023c0251c26007471980d5000e18346d08d0f008e00840c3872281ab020c71180251c26011c00e8e33004208b4702844124a6368417081871cb61c8c58840a189763902041c135004b1b5472480251f8246740508d62804b00947248293097e395a012c7c11ac5007600e8e4f004a33440418e4111223a640eb8d62803b03540418e410246381400e883511021824216862f0cad00760128cd101aa10b40418e410c5e2cdc00e412381aa10b40418e410c5e048c6e68dd1106a22046b5801f000d048e0128cd1003a00ec14d4083804a33443ce845b01aa393a012c01d0246393c0418e050882388c5e2803b004a373458b81348277090c1b34025803a048c72780831c0a1104711818f00da2f1409681a10462384c0128502826b08c470940838246393c0418e4107ce05c2041c1231c9e08b470987c10106358a091c135003a048c06a82351c2604ec720862f085a1894106843b1a8e019471184f7252e3732091c2351c2604ec72081231c9212f46b180610419048e09a849f094603541ff83fd046a384c036801d0076083421d801300ca06844398122841b007401d8bc5047a08ec7118b051c0904ee5e287c9026b08ec70240d5803a035471181351c0a08ec1178cd10592384a09ac6250875035600e803b047a08e41198cd11c0a384c593862511ea045c106404f8c5e0354720403d826a075a00ec01d1c9e2f140278cd1007a390409d8e050f9208d4709413b803a393c027823b19a10356318862b1c260e1472b403d809e334400e8e4f007a08f4711403d803a393c3178da1009e334422a8bc50476381401e8fd71cb6140470182351b9a384c0328b04809f013c702826b1c820074727862f01aa182411c8e2302760074727862f006237446e98dcc84d7013c702801d1c9e116c1178205a0ee384a06ac031003a393c216843d21763902027c01d1c9e013c21e844f1c820814724404f809e390422d8964809f2284003862510d6347406a8031041a0b041058253003a393c3018da10c5e013c724826b1c463f6472d8501065e43b2135c62f0c06195c43d880b215e12f472b8d63114e08cc709404f803a393c317862510d634740188da108ca31cc03d8d6300b2013c6e640d58906122c7d684651c91028625e8e40803b00746b180d519a21e7405040d5803a035436a8d631c9212f458e40d5803a358c06a8dcd00ce0282041c0830d7e075e2618e5681ab36840c3801d00da04b40cd80251c0a03540b8c22d1c2503566b1806901431b547208083897a3922012c00b004a14ec04088da804b2f84466841508b2147c36a88f5004a3efa00ecda10106017c02b806300c237346688e411c2605c400e8b33087e2cec8048edc81072f1c5e288791c0a3ebc72088131c2600f46d0889119a200740c3843f119a2f840628289000e3474129826b04ca2cec3d987b10f76400476e80810daa392425d848b1cae028414c808301aa075c8f54b3b808e01c243cc8790f82384a58ecfaf1c8121e61178e4f10f2224602b8e6a90f308b46684831847a3342294ce23047238144508007085a3d6c72b808708ca49345798b4d1c923474129887b0916202c58e4087885a38cc0438e410c5e12dc7098f5b1cae14a471182391c0a22840038b4d10f621e47bd9001104237446d083011b9914a67ad8e570c5e20c40168da11042208c8008dd1098637346b182910a5120c67e58dd302de065c6e68dfb09fe368225bc62f045e08cc7028e23005e22847ec8dd3000e396c6e684fd1ba237ec41881751ef6368404282df1a3a09b44484087885a117c72480871c2618c411782331c0a388c4508fd9000e12dc72d40879eb6194472b8087097e358a59bc3011ba23732599c05f00c60202597c00b0849125e04784971f992cae0d485c909d612a45a04b29875a485217fc34d0e6d05a6007800b02d104fe06c82ff02e604fa593c02f21512c962da83b9068e07d48644b23877216d47d94b21876e22c258dc5c916352c7e1c681ed102e206479587cf104a05d40db43658776) (ReplayFast.packedGroup 6 0x2b564ac850d83ea237a25bcac30a1900a601484b6850b084c1424695a2760dcc56a810d227a053441d86ad0752450c2e5869506a2041c8928f49021e441c2b480a5002e018c29f916904da0bca34ad13d029a2b545c4913d22862b5435685cf1076172c34a87971ec6471481d46958b9e2dd434a8b8712952e26083810f10f6441a5c3c97d12b224cc4b78f3512811a560d585ad1ec643f4577807d0d2a412a5c2c1f312b10a16351828516692b5656a8b8392b22e060f988f895ab2b6c546c8f9111307c446f46f9971a222224ac78f0df10d7e10f8ad4839b0f4c24a412f876a04bc17c81cd0fbe3cac38b87fb102e0d7c3b7452998362a34164922d0a51267e1c6899e96fb02ac00b4b798b1a0d9a342c6950d0a17fa5bbc38f0cd2459218fc31f0dda45e2123c3d3048e0ea40868021061a300c07c909703bd00860a1810100412dc61c981b896db00c40d14b698cda32325b3c4090a2904361d4810c96c71e2c8974b618b16176c7b988608fbb08f4675435f8d360d7a17cc3b7067a04bc0e687df0fba3cac3fd8807102e0be25afc4dd0e292d5e2028514969f300c8c5435f86be0a1a5a6c2af0615035e5e580d69697060c8ea4b49867a2efa306c60d0e9d2d1e2d38312968b22e455f87171e564684096832d043a324415d80ac9687402c3fe4963856a4662112c2b504490886889822100ca258a59fc78d0ae921e63518878908b1a8c2688844967716b435b4b378b6a1344599c4791146030c3518f3a965f3e147f847938b8e1e4a4b0c59d09b62582593c35906592c761dc838b1e462cd2409cff70b9a0f5c3a281ab0f160aa44fa8b9904ce320c14e90b310252c5e26886a3106d2c460618d64961b3dcc3d24303878a1d040d38f2b11720c0c29e4b058f061c62559c64d15651d5e3e3883486df17241b4836f0eea456c44947038b9213ac2d287430eae3df4381836906de224c8ac877495db0f446734acf8c42102a55bc5a51fda1d5a559c42b1f92018c3f34a9d871a079409b85bb0afd2a6e0f283b724752a560f288a293871fcc87f48db8d4e270a454c4eb0b9a14e2452c72f0a1d145e1e485cb0a2e183a415c1c1014e02b407c882a83c3172c8a681e0815b029c05680169077070c1b4913a891f22f441d91bf091d22462d3815d229a3e4c31e48858fce147c03180931806033a1b0c781071e162c1b087b688d313642344441866a110243dc08b0336354401580168a1b172c27585a70352076c0ef850d229a0de484e4879848609d20ebc5b703ad19f63c190fd15de19f47f688778d562772429c7431656044435a4835a29a4702419c5cb0c1e0f247b191210a2f145c0ee48318b5a13ac383811d0a25041e2798157020e2292415cd5103b10c361e98c0303b10be617c830c88a716942294827873e0f2442648238efe0f7a409c3d70b9a314492b480ba1063d8c89085171fed1f2612187fe8f83443425f8c9c8f7f167426d85de8f27167c3c985e0894b448c3c284a48f7722b43e7908d15361fa23dcc115002e102428847b38a4a2afa3cec423084a17cc005840e8f33103c24e47718f1215d217ac5370c9a0bd239dc59f0f1e178230fc5a103521e242e18a9521fa186c33e87c7112e1aac8a391450dce01f42408bcf0d690bde3b082f70c3d1c8e018805d00f1195e597840c8c7f07bc54e463d880a452230fc7370e36001a223c2b506962d120c1c3fd088e1bc45b092490cda060c7fa460d8de21d443368b608c0f3c542ff46058f5e1fba2f5c4dd20b1174e1c791648afb16842ef45798b3a3e62294c47d0229147e2e590a28a070e7480844ef956e13bc014c781005113be55b84b7896e2a0a26acc0303c112de3bd8a84861f0ad418782f289473b7c68682311d7d127e348878321f911a61fe85a3022241ec1648fcf09de13b433f80a7121e196423a44478b4631943f480eb116a3e9c7e74441871e2e0c798433988820ce419e8a4e8883265c19a89a0887748dc2ed43e7876a3fa21c2c3ad24150d9e1c58ad882d305a43df432f8a4a14846f04323849a0252090c0170242049c052918886270ea40e2430586e63d62180cde10a42379216dc3230eb50b4608b82c9951a15e48c0429b8d461bca144c4dd0bc909d61e18f3c84d7168482c4265a42e335c17842238da646ba106c213223908164378fba83af3fc47968f1282e307a47f8413587122bb2091c09f18b61a2a06accdf1d5a39e41168cf28197381c728822f1c2902861158ebe810f3b7c756822f1cf102163c087b88107166c26e85dc809f168481386d70c09011e2e190590dae1782020c59b0b8e2b3c36b85de807b162c3c0873a80732bcc01c851480531dfc4c04027a0ae488a012d0c321ca1dba00ec0d900961e62003c0251c9e00747198449000d00862f581dc800f009c003802900423342014c0291c2600947278bc5178e08f411d8e2300823812010c021004a393c00e8086805300947278235045e33444508e04804f008400e80251c9e009c70982350051009e010801d004a393c0138e05047600a60438cd0804f0084014801d1c6600947278607178a009c4548e570c562c1401a87711a3900a60128e4f1c4614a44184027804a393c5e28bc70022002c030805b00d2358c6688e41047a388c7f5802704ca00f2013cfeb040e082c16885f30bea0a2c11182510625)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e941c484f7085a146c1fa890b076e295c2ac884f07c20edc2d9881710323cac3e7882503a63c6405f80f500390c464a085a7091e13ac02b86950356172c5618ac70e860eac2d28a4d0b06452c57f886710da1f3c3d78f190ffa0fcc4f880eb11a2024c2899149029a1a6452884810dfa116c326824b0e6a0c440cf4aff8b66490c34a87a512d12b1e5618941091e13ac02b92430b4e1a5457f886510ce21b442187cf0f5e3c643fe83f313e203ac46880bd23061a6420a8b0d158e25aa586c5b308f213442634aff8b661a543d2897d158f0fd44b44ac380ae23e2526c48f0b4a1e0c57f448f8d2a015c4a088f9091e29342d992430d2a1e944b4869712de164c3e688b9054a1e0c4998b3512fd123e47c848f12dd24ae397832c87eb056c1fa91828b4f25642d3890989a62592477c4d312111d7e26988ee8b4f015c92186950b4e24ac4a045a79222250434a805711f2169c3af854c949b219c3e7859312dd169e92185b30bb6219c43687cf0b4e1ebc3fe84eb07e627c417a88d1a28623424f8cabb129522962e488a492bf27c4504493d8b1616344e645398a7214d40a8895e8ebf06ac34885a507561c643af8783127a05341528bb2927b1b5c49e4971881202bc25846778dae19da4a1c5b523d10bd60a685cb05ea294249ed1430ccd22be2c6858913a50ce63c18338909b0e3456c468d90ce21b43d78b7688e3101423845a78f9e22b428f88fb12e2164c4a1448fa36625f21a9c1ad22cd0c4e018803b033504262c6838d07cd03ce5d580a9002d03be07988f311b203bc49e405780ae04243568695093e0a9415fc911040b25644be8205126505864518928824311cc23686170825042602b85c90e8a0ea40d486950b9e08c427585a71586160c24782a51e3e2c2408483e30626034419c8121014a324c2408f110bfa092c0b08353057e38846aa83870eda12fc70d84df083a4222247c057091e08c2342c4d112d51a062db91de8ccf05841a98e1a896f199c049848086731c7c25b816182c20ce2247c3a90b920f5c4264339867229720b0c339091d05660b08159002d12de38f83531c49123e4cc834314990b7e49886c31729077e535833d1365051e1eb86810d1a1f1c44986b9172901ae3e386a70cd5015e4bf8f1f09e63c7c02b895900d6077c37e8ac3077216d425b8b4102220b7c1f886b5014a051c4b4848f0c5a1d9c38b869b04c614ec20d8fed0d0a2dba25bcf1f00ae01ac25b88310b6a1a544b4843b103a20fc3d244f38b1225a225bc3a9038612da035c0571e3e1a540ef854d046213cc0358911054a2802035c9750b5a1d0c0d485cb1e7e053489e8ba7115e01aa279c5ad0dfe043c279800b02a203ec20e8073033e2f0c1a587349403259c49948d78d4624ca461c3b910ca21b450087af10451ba619d88d088c7254c4a284d108c5188626888d680d714ec030806316fa0c4a02bcf1f00ae01ac561862105bf0b7c5a0462180ae481221dc9591222237c590894080d7153402bc057075210ec2d38ac311862d040888a1b0c42071c052814700d60c5c37480fb22362df2035cac30752169c08881c7014a051c50d8e8109e61c04487841d01f601ac949819e918710ec56185a707521a544619237161204241f18121083a256448888df12820edc45888170cde25fa461c4b70877015c78f91ef0d2a08c489e923712fe10ec4be8969161a147a21dc0571e3e08c489e891123de1a54461841d09e615a42b38ad710ca10ea461c0571e3e08c489e869511861c5c07d90bf09e5230e48891ef157e230c41f843b88762326268896889e70ea40878e81174901862b48e8880af0ea402b81c30b9e1e5c34a806109e5147e4a08b1912dd13ce3878e5d039f25bc4be86f51281015e02b806307522b1c11840579e3e073c02b854d16822b0c16fd0c71435073e05e83a900c2015c0e78b410b4e04445618a1b038e0c5c05281470a75073e78f8695039e172c34c8f3f029a147c08684f109e614ec0528735121e2f0a0e7d23712220b7c38b853b025a073c4b787db115a2e844be451f8d3215a418942df966225fa02bc5cf0f2e0ea434a8231168e015c02f8ac680af02f429d851f0e2e40746e7805719a605f44718b31119101862e787970d2a0b7c05280ab00c22efc740814710f52f0e2f98641082611c25dfcb0904610b7e8838b9104632ee44b74061984e015c0308cd31c2a08c471282df045a381a5adc37b16b52ef615a833097572eac00b4bb98a9e237a5dac58b0b0e25c23eec3b90e390b563ee84a28037006c16a44d587a613525d9c7430b9613ac8e0851f0dfa160c32687351fda2aec23f9278976301442c14baf880e0fea5d5d01b1d291bbe27886ee974f0054279902a824f003409386b487e70e241f9414782a2051a5d2c1c716fb02945be4b59936a2abe2a78aae9653162455445f9936a22c452c453f82a214dc02e819a896f450c2e58f1f075206a427585a71612042456184b7109a2d641f181211d420de403185830a7e12042fe85f90e69077e3488b2882af172c1e981df03ba055c6014ba383ce23e24f8ca030dea27c25d0cb1912812e7e0f68958828f051c00b4b9b92fe1dec4be4b9994161dec5044b9792222e4e0f588de8d2b0aa434a4b8f85da2c625c5c3c10186211234ac695171325645c3c1ed12211a5615282a90d2a) (ReplayFast.packedGroup 6 0x1e0452381470212173c2778959076a051c3c08779021202ec553869b0b6611e402b8a33048620143ff4147828e29040a3810912b22b542d98aa70b160e3c1f341478212256456a8057028e1db440585890b661e9443687af148e0e3c5b086791426283c1dc89430e3a208c1e7815f0e2e1f8c506480b93121af44ca47bd8cea00f2084c9590f7a1dfc084897e8f7b04244ac80570f7a290456a8aa9163a247a3decad512b204243de8a490b120d9c02b8a108f7b015c084895915aa1db62c485b3162e1e9443687af09e328d4101c3b522c5042610181090ef224c44d3872b0e4a451c381854f153d042610185b31016256456a8108880b1c1419c4109948204244e9420395aa051c3bc871f126202ec3958725040a451c3828202828f16242d98ad50f4a219442184051fee051c05e80bb0d3613c23b5c95b16c22472274c4e910b11da61e186a30ed2131438b90ea8ebf219c3e791fa880b172c7888abb0d361012382c3a70e0a1d62279c24322ad101605e84f0807f101401f41478d722b5446489590ef2051c2d984f30e133fa41c589208dd31a2c48b46bd8b662d82100d1f704022852251c5c91e221cbc25146b98552015a34cc96711d11a5e49b80c31229169e34a8910877f0efc2d346218c4224da34ac0c312651a1e45189328ccf00c42094621914624522f4c3a3075601da2d3c3c3124d160681690e289bf1a9c26f455d93661dec4da45598b46101c2884249849214ea278c5b32141137e1e5889289ab3df43ac85a522810b1e1638db489470a7c196449f8e8a1572247c54f14c911fe2b3907e88bb172478844038bee3d82124c4f10e6901e627583ab074601e204ac24901290eae018802d0a210e8e02c805d21450dce2c5858d13bd0c1e83b8a6706590bae00a800f23720782174d0cd05d208cc7d542e99bfe08ac70840a1806248e2043c087014208cc11c8e6c85ab128c16a8cf3046a3ab215fc001057e08e416bc22b1d710afe76b822f1d5102860508e9e82d705ac65c818919910ade2c585891485015e34a85cf00ae1de45ba871f04c61a4439e849f0e061bc402f895912de252c47c89d11281098e4ac878112f9094e58491dc840b236c3e385ff0d56192a101c6c50ccd08061ca8393139907fe22a844919ed042e23c80c31059015e02b895881f7030c34040f38b96053426a40bf88d600c42394057854a015a035c5c9225d017e39e88db10ee451202bc057248602fc34a806b00be1a4c08581ff01e613ac08b82d11bfa3a44499897f0e021a8c4b38e59106e3d7452888ee81e707fc03586970216017c05f805701f603ca0ffc10b017e017c03580570d2a173c3cb82b7242203ee8a186950a9a03ec38b82628217017c05f86ad074601ac57c80f281eb045c8c140f38d2a0afa02fc06b017e173c0ff805f0f2e4844118405f80d61a4c05f81ff0b92017c068823109d61b5c188897101ea0ba407992050216460a02fc69307463fdc841805f2062080c07a82de83ff120c160869504a648141188bb902b60ff40ff9182828f0ecc1da892680d7080438b8695028e01ac02b82d7017e1a543568911040a426446d87c684031a540a3806b00ae02fc10082b7029a123c1834201817e1a54356864b12221a9c3558205228a1cf20a3c1470e2e01ac02b869504020b5e1319143056d098e22e824b8676252a0a3c69500d6051c05f85cf00ae092c3cb8263056f2444500897e84c705341d5424b80d6080634a86ad0f060afa0a3c06b00ae02fc34a85cf0a9a13ac08b92110f2e1724356853f028e1cac3b58427214604b406885cf09be24cc1da88710ebe23bc2bb8824828f111c2e4811709d60e8c83a85350a7217a413d877706e6051c7a08eab05d5051e27591ed15922a1a035c05724861a5403581470e2e23244a1820122861c7c0688915162224da100c3571c4a0d1c37441478d2a01ac4b4823109d608044648147228624444998b3712fd051e34a8e4b240a015c9218a3d028e16bc2ed8865117225fc46b876684031a540359205046213ac2e4871f126241d4174814720c23e6c72580771b4618840c38cd280d702fc118921109d6173c34a8bc900ae0e8c3cb806b04021cbc392876d0e561dac879920508061f1c125866b0b020e1c15b82d7016a058c13142d7874620bc5ad82d72435100e101865b0805098e7ef824b0cd615ac23f923d22ea005a100c5cf00ae02fc11892110f2e01ac2e484eb0d2a41d41748535240a106c8ce8201056a3c4435386b90d7a098c91885fe84c7080c201420182c60d5c8d486d31fe503ee0a6806104c61a4c26c80fb0966156474083a317b603cc1ba82008ab302a4067448f899a1a54498924311f221344bf445d91f225fc3de862c860f14ec8ce845d065a0c1a22ec34b060f23246f78ebb1e160c1c4a5443b8c9a190423943ab8d22490c34a806104c614ec90c841b228a092c335869b119220dc4bf40f58ed603d2188c709175d0ba6275853500ce41d20a3c5350bd2385422e8e5106ae08cc712406b8b963fdc1eb8147237245bc81290791776406c626809300d60b7a0ffc2e91c6a07fc70340f58d0e1f1a05fc9590d2a25041c48311158602fc433886d0f9e1ebc78c83f301d6252c21d891106ee0ccc8b240bf8b4e015c921848f12820c4456185b30d2a1e9405f897d229625a205fc5b30d2a)) (q (ReplayFast.packedGroup 6 0x1ae4452850f00d6252c38b8783165e08c44a08b090eb10ade917895a811b114c172891109a2173c2af8bc910ca3cac2db8ff10ac206a435c858900520adc2d683ad1ec62f4c04685d1068a29b42fcc3cd20210d1643687af068a2a122e8c6b9078a16dc3848958856f219c45686b90eb6157c2db886d0f5e1ae415b9195068e15fa2b0c5cf03c61584172d23705c915862e781e30ac221b43d78b5c8ac3173c0f1855f10ce1f3c35c91fa8abf0a9c01443e78772282a1a2c1eb076e17e20c4c38d03120f9c8b287cd02fe198a0c4cf19071a0f9c0c4916484b30d647128257868a413a106c5c916c500a612b8029041a2a3412c85c90abb209c118445383d62442141c3bb05050836106896886a70d4c00b420d841a24ca176c8fd0ef623ea106c2570052083412c883315190a6e0f888f884b32e5c12b420d8052096430780bd22861ae45cd829b129e24943ad83bb04860834455425984b226d412c898704b215745c5425984ae07ac505825703d62e6435c8258853702f43374259941207ac4f282ed10c1095e49982570ef200a412c85610b0a157c2c4858b0ba20a6c3b085c910be1e1c3f1869b0fba15ec4ff429b84b2162435c8a2d005222bc3ee858905362aa212cc9690052096412b85c90ef2217c34d86b908a624841a48911102623e431a897c84b309644bf45659e56188212fc68b013e097a1a4c5b70e99096612c896885370a6c4fe425984ae1d840148259069220cc5cd43c787861d048e74349966e244212cc8df04ae1d843bc802917361ae449088f907424634121868b034a1f343e987d71e5622e442187f104b224442e585b50e8211e4268856509c21da212cc8f9072e3ddc4a583c707de0d2412c81f912811f762e587dc8fc716342c289d50f0e275a3eec833104e476212bc25712d11f166a590b28f7b1a8c269889a84af232412b476d8f161c7a12bc02904ae1db23d2c98d0a9e28ba3b6c6b90ed625f45b085af0b6e08c448888270eb11dae35c89208eb7260443089248eb32484391c97d089a23e238ec66f12fd1ba62d38d648cf327ec2a9898684af134433c80290e3a1ba487e88330e46095c499472381a21a5c3678d8e8dd31c7435c86790b1202e439185b50bb6219c3e782570dd223a212bc5890b6a095c2ed47238e46347a392d17111d11c8e47e809f12491c763c8802884af095c432463d8b4a18f238cc5b305c919e601485c908a7114c118466f878621122bfc3b91045140e2c48b1689bf0ef454e4169832a05a2262c781152110163a28b2a87cf163458f43d18efe2c92172c5890f4906163c584de82d706140b542058f06081200dc2e500350dbe1e3850285ef146c17b433983ea1f7215cc6b912ed077e22d872283af0e2c3e24173876e15fa0a3c5b50cdd04fe1d691cc810b07b4042412f876a0edc4f54127876a0ee449b41238f06236c1d3805f228a15a43ac8689228e1f1c15c4029805225a2084c781154d00a6268802880bf0e9c8a2875a80af1344538402980ae00a402f8781148e015c02f877f0052292402b877900522b544c98a410a9e29142d287030cfa1c6433689bf16aa284202fca3f0053015c0848ad500be048c01481230f0226cc50487790e3e17243c08a6b03be030c09741238efe1de40918a0b076a1dfc3bc89b5024e217452c8343071221bc1ed41278efe2d62091c12309d6169438188db0d120dbc10285fb23a1048e09181270e3e17242a78a6501860cf409741278b92269c46d88a302161f6c39587250f8e1f3c8a3870321fa1c144d689850b26265a091c9fd23c6169433e87030e3226dc336812313c9017e02b826315aa015c02f8127150a2cdc4d2412780ae1de42e4805f0e862b544d0813f035216b457790fd0c36051c46d82050cfa2e9c3738481011e049a0a3c83123b904fe3bc871f0b6e477452e89cb10ba3fc45a18a4e80bf04244fc405795aa017c0eb813f0212051c52085b700ae291c5b08a10828f27a44f789ed0b6a2d8402b89e2827f075c09f8589148104fe0b98147080a0edc2db81d715aa176c43687af116228dc09f883102e6075c2a78a4482e7075c4c9413f83ae04fc2c68589137904fe28d8ad503ae051c20283b700be292409f85b70bb62194433886d1e561f3c3d781d102e626fa09fc3b70b6e26444c185891286176c587886510ce21b479587cf0f5e074478c920f15820364025813f0046026c73e4173871a3c640b9916483af017c0848ad503ae2ca44b3858913f90ade35c833880bf2b540a384050b6e0edc02f83d1056e176c432886d1e561ebc0e8812d132627cc1db88b1148e174c1998a3b15da28da1e8c05f23de075e0a3840501862c3a02fc3d114820f44202814715aa1e0c38f805f07ce1a6c26281d714c51316379898a87a30f4456a8147080a16dc2c485db11be219479589f30b9228ec788872f0d360edc2db85890bb6219479581d1025a210c23c84c5082a14ea1e8cad5028e237c20285b70b12176c43687af04060edc45888651e5627cc0e8812d00ae287439783d106b61f8c50c4405821227f4084840513d5192e1da87bc880b16240a3810915aa1ae41da89e507162ba21f3c8db0f06192c4ee87250f8e451c20243398ed6254a0a3ca3f14e22b5408485890b66176c4328f2b114627e202fc78300be0ce207dc3c101f504264ac8109028e) (ReplayFast.packedGroup 6 0x6de4b3897e80471c74499802301b7259c54240238e3a24cc04e8023161224f42d184eb11461f6c54186291395008e04e82b914f2030c45187db0fbe47743e788ad0ff6111c6ed89cb144a06dc0dc8a830fd2222c52d8a21115a1fa45a9860b0e7e008c1e081a7048602643d0867105021b8406d472d93f21e04504471d807a244207ed1d71bb644d2025c04b01fa06da38dc80b03451c0691f85608c0f168c1fe84eb02b644e4188870106df19fc303403d807a24ca15fc5fb235500f601e894083e31b5c36982be807b07c41b7803d07ae43ea389c54712c9198e3c1885c8793227c5a9809716d10dbe01e81f10b9a0f5c3a281ab1fee420c3318bbb06de024c5d6820d198e08c201ec03d12b108960628648844329f42a38a6e83e307c401e895912fe0f2488a8adb12ee0d3c36182250e6e0884578894a8abf1c5c0bd855e8e0b15044ec46ab8e36271a28bc399137107c601e81f112b2145c46f4635838a083228bc561073a23e458491d3038b16ac5498517038907c601e86f703e22e6c3bc84c5874e2f620f8c6f703e2131491f88d2898b153c91f805f12a907c637b88df03e2152422ec97712fa08c41fa920488131024203875680bf0e9c02f442f89722a6206cc3d715761174397815f114e2ef2052c1f3243900f601e893280bf1c1c87a403d92820f642e7803d074e017c3bc8b75014a02ec19088f912d218d446d86ab03e624848a2916b16a9017e01e805f0d7248448f3405f81b2017c8928b81085d03661d388db013a1e0c06c405f898a017a37bc56111bd017e286805f085f248458e897e803b23e48c6801d12d102963bc8bd8807b0f64131803d085e13146ed91071e920434052856701f245cc0ed80bd0e3a25a2262c6b923fd10be1ec8263098a376c8838097085d13161da897d11be07d42b084c50de208c4902815b23fd10be4be89210fc225a201ecb8112fa0f6413183b5007a0ae435c8217885e47fa01ec97d07b2098c1da803c81b7036c10b403d871e0f8440c87cf007a19b4262924311f22b7490785b301d646347f4888b09a625bc1648964885f16c41c792430b9e0f842628fe910321bc42a388f91a4a25942178bef12d11b8e3c089de8d6707d4467429d83561d141eb80bb12623fdc14e90828d4f0f0485842558b321cfc2ae832b04aa48ea350c5a30f710f6e0f483da8d3b08d46b34309855e084c5b2813706111a261b58fdc8cab0dac0744355875e0e1a14ec29d06a907fe32a81ff0ed11956221844f08a233e231ecd9502fa32e221ecd07087a33fa310c03b081d12de033816484a3037c807405f8f06017c1d380bb013a1aac128412383561e0c04685cd126202ec7fb86ab096e048a2e0cfed21e90d061b58a4a820b0aec08290bc86171bdc560423f8f06236c389823e8607170459942b38786447a13fc2430406463c359427d85ea44f2120c017022a18f2102c2af0e821e7c4068763100e0c2a046c8db0f06023410288930f8e1bf45ee423f91b61e0c55b8fed0d1220248a341fd8d4e228a091c8db0e8616945e086ea81b306ac7fb83d7126202ec8558620813b1e0c43b812280bf236c3c1805f20aa1cb4382409b8d121c42038c2af066a471a00ec597133d00261c685c107721d041f08787102e206440d876b158a3cac45c87eb013602748d081d3221a2afc06c804b003a1a8434e827d04fe1e8c00487b10f420c0c3718859056607f41a08241047e19540384823856a458237dc1e50df62a52409c9c30921202e0818113002d0236275808c90132e346b448058e3626623f1c4cf14bd1f8633a87e110c11f2635180c30f9109d612185c104e91f865b988b284eb1a8c06182748fbb166c289436586ca205c1da87dc8c530e6c31447dd86760f6a3c3c3b918451bfe1b6824d17a519f637f91468c3f19f430f41d79146030c3f081d681ff03fc878425f872e097a26fc33509bd1dae2cb920e8ed33ba42258d068bf30d642fc83568e9b26d44d782f713311ce62ec893e8e4f1c3c72940fd81b203f2084c10914e10946128893085072024141405f8f06236c02f87138be61c4a382c727171a451c38247138d56285a353cf2d07161c4a337c5490571094639c80bb0d4e320c49883d703561d1437286ed0e7a0e1c12890ab0cdd1be61d08b630ace1be2384c32905760592381d00b23f51be646d87830df21a247be46bd89a21ed2337cbad0fcd198e2e683d718763fda31ac7830e7a236c49880bb0c8e451207dc4d101f5114e3e7845286bb1ff447c40d7849a0d7406b46218c8e035a307c24d0bf1174638d894a8aff218447d4561841a35ca2afca7314b9157640b916285370edc5a4420d805225a2046c5a522be1c0a014c029011a157c3bc806b16d5023646f84d1053602340148c55041a1dac0fa86bd12f9083610689588537134414d433d89c2204214dc29b0d7216242b0897f03ea16d42ed886d0f5e24841c5857f067a252a172c38b0712246214dc08d00520b940ab800d07a6172c0ee829b0aba154c8ee889112a10b9646482e5011a00a42e8883312b1174635c85d10c1e0a9c4ae460f8b6a2d841538a828ba30a9c51142e58d7200a42c482a705c915868a1808c88a7219c38c42e5950a2b848fd408d91be02343bc802900d60b921a2ca350efe288a172c08d0abe2daa046c4531222023401485b70b92))) (q (q (ReplayFast.packedGroup 6 0x314892801b06660edc490838b00720f7a062c05f00360d2c1a78333006a03140878f491bb6066c2c2812d1222118c2db919502e5031601f805f00360d3c19989590b6e47dc903803982e6206409687cf033603ac01c403f806a244200dc03500be173c00d81a10346040c08980c501d21d0c1d380d5007e05441f182270be619145fd9052818b017c0d181131e8206846698e25018a03cc11e80d882f7415c113864508e503ce0a991e681d30a9c3cb40d5856a430406a880a807f05b401f80650449006e00d805f0346044c08181a1006a03a42e4806b0a1e1b4c1928ff281d305b4032803f0da6031200dc05f034606841ea82b52182202c0d7824d00361abc3249053064a1b4c28440d985aa394206ac1af0c1d00fe8298ff300ca05b4113800f1d0d00e678c88f8806b03547fb8c5501aa03a402f8035175217341e991cb018e202c01c814d01b203cc0c4872b005600c40178a6705ea3e3416c81b51f06186c646803f190500e606a80351752017c063880b01d217341e991cb00722f040f08ec105e21b947c186b1191202ec6018677005600c47e8803f919207c201cc0d5188a017a01ac0d50b9a0f4c02f817b007244941d2910703861ab408780e9248a420c1f28bc1006a3e0c19282f30a3a2a1a01cc0d518aa03547fb805f03320354074817b07a6031c064880b05da3224601803905c2094c27580b9007e0bd2170c5cd17822acc17090451aea3ea45ab42e192ee11c4389403985c200e2176c0d50446017c17680f30a9a454418842ed81aa088c06a80e9156625dc33b84730a8e1504547421f85da0e020ccc0d500be3fdc06380c90e3505ee15a814b069643043f381a3018e202a074c5cd0a1d03561e9805f01aa0ad40a5817b0696430481f821f22763cfc89f8571018e202c0cc80e9061a00bc42b82f086231d644b440f39d0203ca16cc113033e062466e82f084a7322408c80f2831301d40cf40d587a6017c89d897712960bdc4bf405f80be0b041528028810b19bc02fc2c10052035402f85610312021206ac05f041a03542b08a310312269c4d9844d161226120c4c0d5023f2174366919e81ab017c2234085854e26843c089b280bf237c02f8779098a0924131405f823e03546ea8b09074a017c2a482c10052094c8e987a50b6e0edc1c58b49091e22945ac834707a2294c25f8ad9010a0b6206ac05f049226742e7811f0aa6153c2a482c10052094c2db8189076e2d244e389db13b2273c45280d5086a0d1c71242538622281202fc24904a609242a4854f0aa6272c53b8a7d14de017c1fa8a8285b3161c1db8aad145e43d41c582d905c60dc453283cd19221572188c67909b20c42223c20d23a50d1682b83451f1910d60ad82e323051026803916c87df0a4c58943e3844a3fca1a2c64f0a750bb639c85d9095a128214fcd47053d0b560328fc2853f00ec1794261900a26d206ac05f0f2d031616a80c501a9047e08f824f8a3647fa124c2c1054e00a20f1c4eb0356168c24f847b0811078614f8df317a9075e1248536836f093474a411f858200a44bb820d02ae08c408cc4eb023d041e1e981070232300c8c581e0830b309c0df40fd81fa133428d89b31696261207ec5b10bb6162c4d9402991be1524011c977004624cc07e81850e3a120c014910f036e2e6c1ce848300520d3c88781e70d7206dc5c581098782069c47e8925021e441c1218097021106de0f384830052449447c4185804603f4499803d122206140db8b9b1266162401e80fb122104264c0875b0e7e0e6433a8108836f17244fa869b0691061648884830052449404e8b370d7223f451a868b0aca1f3208ec24f0d1503f601189330e3a03f408e8969221e079c6ed923f05da079c6ed910f0d7223f413a88e6823b1c740118933030a04744b4923f1735061607e89330e3a008c88781b681fb1c741068023073a24cc01e85cf0d7248fc07e81eb03c63dc421a88cb11c216ac1f1826111c61dec13a40fd926603f4106923f1736047635c85c913ea1a6c379892081fb24cc0c2820d247e08c407e920523060fd408e869911f9061610685c913ea06140eb8230862308348f186070cf109861ce874507961e2c2e4885f0f8a0fba0ebc4eb0621042645588b30a7a1fc41568c6904c1008e4bb8023041a24cc2e781d712b213c43bc87810212158c1a284ef0dc6111c1c68a6b0b9207b406184d102161c5c1b243458efe02744f082b9013a1bec1a24563841a449413144f183ae256449984f103da144e2c480fa89e3008c4b44109821202744d241d7807a13c40eb877f0e5a027450541d789e2008c499803d0a2607cc0eb89b7041a27f435c83a5021e06fc04b87e113c9144e01e8933004613c40eb86b913fa192c4f241d79412075c901809d13fa140c50544f1807a27e20ebd1250419008e4bb80230ef2131413140fd92ce2602011c03d01fa008c38e893303ae0ae427841d792661c74011860b0ce2111c37082b903ae158c27585a3022e03d428986f10186228c58787db1e56134c45688171e62080c5154563914647dc3ed8f2b0f9e22b440b820314661edc4dc888b145d075e0d385630b1616344e481d713751b866ed86718c160ae433884eb0b462c241b988a30fb63cac40b820313720624314898e8ce31e9443782028c1702740db44f192ce228c795881709e1) (ReplayFast.packedGroup 6 0x12e07c80230212006c02583af01ca420a08fd187205a3382072c3d70e8a06ac0728c4081f3008c084801b00960ebc01c83d70e8a420c0d5814b029203945e083872082093408a8b6701f1042616f80228097008c8418023009600e40a59187178231542d183d70b9a1d140d58c0b0dd6191c3c180ba8097012c01141038b46160c23e86a080971e0c4984023804604240818039004625dc41d804b003608042e5814d20ea1c5c4bf811f0d0a015c1dc862d117a22e4268891f127623c40d281f30cd20b0c12a411f820600e401189770b96053483a871709d614dc20a897f0b6a44f405e913b0bda0ec43b288c10f56132c3518b0d1259012e01c802312ee040c025410f8fa222f2084cadb12ed040e01c802312ee44f4049c09309d6172c0a685370b460bd403180cf07fa13645f9409389d6172c0a6853707a62f6c17a8063018e040a025c5cb029a41d4275853703561d0c2d28fb900962aec08282f500c6024c120404b8b96053483a81ab09d614dc2d287431f72193439a85fd0902024c89e40238096042401c802303860dac3fb83690222336c57d880301d2047c096814b021e252c15783350f4d047e43d81d882330774157833514f5043e4a982b720e22512025c109004600e466d8097100624944b6875b130222cc33a883d0095042601c802303860dac3fb8cdb06d2044441540238046043c46440239242043c05c803911f204644bf80e9004625a404f897d110e19d40844023834a169415387910742445c78086cf0046027c6a041198b6223e42c6810f12d22e143ec4023928e008c496410f924204644bf88f9023e043c59a813d854e24ca087c039117a22b45a9866d021d047e91f897c8233256400d897f02322e0c08f8741248616c42e783b911f206944be879705ee252c4a08b230aba43bc0a584b90c5a22fc6e7411f92b2490c1b3411980721a3c087c5290e250426459883d1671041e3268e8e820704548c040fb9bda148c77c40c5866e04f201cc0390d5a479a01cc96f12fe03ec01e80d9007203141c2913d014503ee2f680a2818b031401c80a5007a03d64bf80d992662e3c4be40c5807202944bf854112ee2b6c89e80bd018a16d449488791239031601c897f0a8225dc89d83b1227a07047b180a701f2448408080ad014a00f41c48063238a14ec1998717103e18b2052c1c1014a050c5a780f8814b0f4c18681dd020200842b8865480972ce44b6403992de028c06288f90072029401e85930f9e20640258932814b23e405180a51fee00e406c40f38036286206cc14d01d2164c3e7881907e60d6c19984a3129502964b780a50a8225dc062cadb12b10296062803912fe0ee42da858701b20292074c01b128103661dc85b50e820e340d2858715ba0f8427c8817102222e421740c581b223b456d80c481b3036401c88fd11ce2c7447440d98bda031201cc96f00721ab4051403991f225bc0f981a5003615044bb914315b617b44a280d9123a24e449483c7117a2cd2011c3c72031006e01c802300361bdc8a78b09058200a48eb85cf020e25dc4cd81f523e900fe6a6866a804700fc58482c1004600f41e9913b23cd00fe01c801b058244d401e83d3227625dc01f86af1fee49146228b95018e003c089854723fa243c17091e6807f006c1608039226a00f407480390b9e03cc3cb801b01b20b0489a803d07a644ec4bb8737007e17542a38f0b23fa136405c918d1a9103ce01c801b058244d401e83d32276047c8f340e98696258a06cc8fd03e62572065c85d23cd00fe2af81f30d5500e61608023054e00f2011c911003607b44ac81c900462e5c00d4023a21e008c5cf801a804700e4011803e814715044bb4023803607245cb82c1054e008c4998ddb069e0e7405180cb03aa252a065c34f1045028e00d81e7021225b201fcba3003500e600d8b93003644945d1401b80720b0400d871c8073028c01f8373007100fe01f89ab00bd00e6160801b0046151c051893300be00fc08b816f01960b0400d80230a8e028c49983c100be00fc08b84f70b6205bc01c8a290de22e7407d8a2c807328cc4dc839b00721fa2065c8f9078213dc2d8839712fa259401c8751089a19b4164896881470b0400d8933078200fc011805f0e0e467c051866d019626ac2a380d901d2080c13f881703ee3cac7498b650666271c5308acb1ada298a074c05f0146146c1108a5d1ada1c0c5b240d98582006c011805f007e028c50e8c990cc628d2065c05f069e00fc3838117182d012e1018920807f0b0400d88bb004500e645588b51e561eb40e88f2b0096074a01ac8c312fd0076302886c803700e408f82a7006a017c00d8039224a24442db8743074e00fc4a583bd0a9a490c8f38e81121e093447c8959067648ec529801d012e02f474a40c58e0a276a01fc2b5069600fa01cc039054e256201fc0d522ed00e601c8b09006a00e448883b70b6e465400d805f124215345da87b507c2205c79581d3017a479c740890f231625a446e868480730f6400d805f0b9e00fc1db80391d02031408b84eb01b204642d180f50ab2480403d81510a7e017402d819d0b9221f43cb8d75019503661db801c818b0edc2db924323ee23e4490854d0e46243c4b483e1102e206479587cf03a6483c05e8097036d00e64bb821712f9006e02f801b069e256401f85b700be)) (q (ReplayFast.packedGroup 6 0x12c07483a10ef2237c56d90a51e0225dc17f8007026b17444bf412b821a012c08ec97f1266244459b8968821b012c07685cf247e2dd2076c04b173502ee0618934804306ac1d49079021a00842c0406b80b20592025c06b00960266154892080971de40258c83126602ec34d89310e2e02644a5828303890266025806b188a1db48ff404b922202640f381eb00d60aa41e587791242237c47c8fa1054e0d3449980d10d2a3e7c4a58213165a012a04cc06b013203e446f80ed013224443bc82c100d604ac08e813c8257236c1d085ad15de43f457d91410d7604ac43f411d80d648fc16081350312047209ac06b247e1de4884869b069225a208ec8f92486228c3ed87cf231a2dc2076c06b0eda47fc035876d12ee02643bc86f9047e48fc1a68fa1055224cc488870512d20474490409980d60a9c48881a700d604d43b689770b6624cc34a83c103a6093c3ef87fb0fb601ac3bc834d1f4201ac154892111f20e4c3e7924303720264121912b0fda07e4143828104b618dc10a865f01da25f439f867323760ac42f8413580d60a9c48881a712960abc2d9893307761a540e987db026a24848dd873f12f904d64888199057101ae4ac82630ef201ac641893101760c84323893311f207cc09a88db055e0cd40e386f11fda0b3c4b741c7876a16a439e896915a62482035c2630ef201ac09ac94b0e3e08fc8f3406b866a24440f68779026a25dc15c806b124207f44994135922207b409a41c5866e2d320dbc7410e7e2ae20dac55314dd012e1c8804a83330cdc0cc41af83f2279a0ccc3c1061106261e5879107421adc348873d0ace1354414415187e214420a5c39310ce3d34436414983da476a0a2c58b07121ed2062c2af018903561a580d4828705e431e4123876e0f6a08fc5bf0af504160f4829a819349f40644103806a187a07cc16f0e0103d61cf863481e70e7c0e2408582de0212014c2c1005103a60b7856081a70f345a240c986f60c7a052c1e905f1028e3a382da80731f3c45680d2803b248407c80a303ce0074064897d089a25a200ec0f90146079c01c80a5003a48fc26c818312f903961a6888281a70f2431440a592ca03e405181e70b1a0074052813c8193028c00e803915f6006c1d08791247e169488080b912823c740fc8d2a8147007401c8afb11f1021e4878f39002d00e6490896f003a028c043801b0072250406483911222069c58c88ab0e7e0a9c4998243078214f4157894b0eda03d2064c97d010f007400d808712823d8c3c883a122423c0487e866d012e03ac060c2cd1295024e48182cd1209021e07c80e9003a48fc4b488f9108e079c229401d803a2562025c243010d007600e809303da012c38c8389076e07b47f3404b809603ca00ec04b003a28b2049c0c9009703e40f6804b01260edc0f691628127207441f8718809725a400ec9591242007402585ab0036024c08880c10b92214c2028a1b230613ac5a081c7062e0da429c87768183024c02580e512ed024e00e80f90206012c00d91e7006a2ed44be894112de147c37a88ab08823cac4a588a50d0d00d61d68af8803b03e4081804b003600d42c585b7012603040889183003a24242ed40c18b1616dc28f88ab116a20fc06085da812725dc07291e6806b03e41db838b0206012c01a809301a604444bf84eb14360edc2db8f2b1172051c56b81d3153214c405e869b230641dc4be86870d6a086c1828fed223610840564093820603e44bb83b7071625fc04980d281cb11a438940939e5622e4049403581f2040c8f3851b02de00d43f7881712de0414060c0e512fd00d61c58865006a25fc4b785b7076e3cac0e988b9153213043168633034e1d0406088250b0e204427384e50f9504162c38f1a8207256401c8b868097012c4ac408d9e063ba42468d3c810f0abc19b8800809703e447c81f30b6e012c05e83b70aee074a02bc1450209012e01c9135010e012c02b85b311da16343af85da8097021c0258039226a023438c8968811b163443387cf231a483a025c04b0036490c17286bd11e1021e4ac8103007244d447c80f901d2021c2db858d011a25f434685db099a134c08ac18312c902363c1808d047e04546b289770186137c4934087876e021c4b741158d5e0f5457c85a90f0608fc1b686fd07de0a82081c10312b1042619e86288207248447c80f9076e00e489a897f16f203942ae40f98072244207bc3c30f79039679588b90f81032601c89e4814b0f0406184d30d01024e3d991a0810f03dc56e404b936e00e6011801b00722b6c6228ff70096301c8b7878b12620a745e0820f07d21e2c11180868123463469f404b804600e48418143188a006c7fb83d70e8a06ac64183eb05320a348198b948073008c1eb85cd0072029457b80a500460f5c2e68745007206ac00d804b1fee053458d84eb0a6e0bac8b788a900c6221481680cf093e02442d283548097008c025801b075e029404991b9188a0f5c3a281ab023e0b7a025c04b004600e411f8122814b008c35680230b9a143c04980c90072031c08a80a5003603946229245178200c4820851481cb024c0648039018e0454011801b034631141a840a598aa008a049cff70045012e011804b2106050c2e683d720f200e43a281ab020613b43c58ae6809700e401185cd07ae029402580931fed029666d80a518a1) (ReplayFast.packedGroup 6 0x255a010c01b1569007600d8981167e25ea00dc01d00361434010401d803600840f988f90052007435c8198804300840118889003500d603a81a0804700a400e82a912b1008647c89590046008401a91fe8047006c5cb802195f603ca00dc02900460084152801a8043250406480290042031c37b845d0b1a0214014851b0a92474c8ea89b30b4600e407e40218132032407480c7007a00844ac897d0c72237a010c0210052489c069809d12ee0fd44c0403d818e03a4064805f019603d401e40cb805225a4065871881eb25f4065811481d303cc11840c9819208c41278977041a452c90240d3804215244da40cb805225641dc814b12f9031e04288f8813300a407c8022810b026406580851281026606580e9004600a407a809901a6031c02f85b50672205c40c88b9115a43c438b80f70b163cc42a486f112ee4704275815d1f263a4207bc0f712f9034e069891081ef008c06580e901ea00a407b85b50672205c45c90f10e2e026408d810512ee04340638834821b032c0748099020a25dc8a580d302de19e2082c549019503de065802101d2041407b914b244904166b980ca818f031c8c540d381a6008c06580e9005216dc07a838906860edc0a480bd2316459440b818107b225dc02f91b50d36041404280210052173c3cb810c820b448410d8f93020a10840a34105875a1702069c02101ea00a406585b70712153c0828973129200a407a80cb06860e248b2881707b2021401080e902de008c2e7810d01a63d8c3cb40d386b2034a086c16f04b103de0108aaf019503d64ac82a70045026604c80ca81e722ec01e40cb91be0326014813b004500f601480c8804724cc065802300be0f0c095803d00521a8c54c88bd0f9e0d72065c12b0196008c07480f31ae5032e011805f078604ac01e80290d462a6446287af0672256204cc54f12dd008e07a812b007a017c011809901960f0c0149243118e1a8c59a80f707261bdc44d88bd11aa1334456860d247e2382065c12b007a008c07a80cb0133026407a40cb918e00a446c91b30a8223844bb923f019503d6011895911be04ac01e805f01ea00a400e82b924860e24349811d11f200a43898b35021e0b2207ac50312d1008e011812b006a25dc2a088df15f625ba01acadb01e9008e02f812b006a0ae40114035821a00d446f4023804200a401188cb163a234a086c6f7021a22ea095c12b12210436014810c825700a4500805e813b03a401088e280bf25fc010c02900be04bc00d82a500be008404e803d1711017e01080290256006c0a280290256006c1528189005204ac00d869300be1ae415c91e705a21c4a0a2c2a5007904ee152801c825f008404e8029028a04ec0ad801d0d6604ba0adc021007a3c7c12386f6828b23ac0f989388277008404e893903da240a097c09d0042293a095c021128100e643383fd007104367cb801c806b00a478f801c8043043404e802112b200a447c92431615008608680e9006a008208ec8bb05710436014811d021a00842d28b04823b00a445d82b90219032e014820d0d720072010c09d0042032c0fa89588197008408e897d0a9e032c0a2896f01d204ec1a185cd03521d140e240cb804225f41ca812b02760d0c2e480cb0b1600a409783df103222b43a786f101d205bc2a9896502b608c2095c02112fa153c1ca813b068616cc095858b005203a40b785490bb628148ea84cd22ca2064456860d155504ae0148fe4823b05142e48021023a04ac1a1854f01d21d140da81ab12de07162d184eb198e11f40f1851107f603ac3788360836b051401085c9023a04ac0da80cb914a143c38b80ca836b162c014812f14ae23e20a2cd73004104ae014854f01d202744e58a770a9229f41fa81b4823b0084014812b06e6277c2a48a5715620ed41d98a47114a29aa010c8df023a1ae4010814503330ea40e191e6828b02745c1402180420a9408e41158b62162c0148114804304741608745028a17341eb8021027606644be802912d223e449983b502961c620ccc13b12fa047435c8977005215042d8858b11f224cc4b783b50296045608a85da828b047435c89770a8205147cb896e828b04ec4be811d0d7225dc0a28189805224444b48513126505160148541122223e44b78145022b151c2668114827702744ac40219e7e008416f412b813a2a0a08ec029021b007446f40f985460072064c2b9003902760648941013202743c580c904ce2e5c04c809d0f16032413383cb23fe1c7c2e487730e2e237c065c5b312962cbc488409d813a48fc074809911bd032601482a9003502763c5809d013223e4641803d034a0e4c127897705721c7c46f87fd0f5a252c157893312fa24841dd873f02750276153878b0052034404c84610dd1026601482a9003900a604c802916d502660648099013a1de406540c98052098a025c0c9060900a6014804b054e1c72014c099054e00a40869125039248fc07c88f903ce0472086cb9b01f30264887824881db19fc26c84b281332504025c189009602645cd80f911bd026604c839f0ef23c040258b9b21fa44847b18b3b0cda03ac04b80c1124102660258b6b0132043407488df025603b41d087791e020e44153804b126623e412181a503ce2444852833312fe0efc102894a825704ac0c4c04b16d504ae153804b0b9e03b4095810d16ea)))) (q (q (q (ReplayFast.packedGroup 6 0x39fa10dc5c3025e0e0c080421783ba00a40b641dd807206548418f45017a171c0ee83d3042e31cc84282890ef224cc4bf82851295085e0ca80390b8e07741e9916f1e89036606c8dc881a710b406940c9885a032210ac44b12c9083e2678964841b11444b242078a962592102c43712c9080e2188964840311544b241ff889e2592025c37d009507c62df81fe822304440f840f5869603d20c2c3a50309040e0b78256818b194c06240218206449c01040e98c2e03a207cc0f9007100260d2800883ff0f0c3e441fd9e2e1a0c0f041f98c2e188205dc0bb122507de221896483eb15444b241f391e607944aa41f19bd6149477e41ad835a16742c185c7200d04962e1812483db179c82c41eb8a5a14c425340698ca201a42e1842a83cf01647d28dd702c9078e0d1816b11bd04260cd810883c307fc23a896483b3122c63f41d38b3e00e20e8c41712c9073609a8976838f409c01c41c58f7e00e20e1c5c70071070623f81b78af200e20daca39007106ce26d8038835f00e42ce84db204d026e04d88de80df01bc4b2416988e605a20ccc067204106260868d31090e34ca0c3c46f08ae25920c0c4bd1c7905ee569836304bd05d63be85d282bb15a492341098212237a09bcd150a46344208fc5231c7d019623c811e807b05740ba87c306320194856817b026e00f42e1812f004d05e6207925b081905d60ca807f032a42b43e180bf1f9505b6503891082d304dc4b2415d8a161f0c0b4847302ba25920b4c319032a46a40d9415d8f860c642168169026d056e03b807f00ba11aa0a8c78f0bdd053e3ca82888183054c39482bd20ea03020a5c13304c105262fb9260828f0afc42b41458f32127401d8f2e824b439c2f040ef8e1e049407781cf1b7102660f7809881c313fc07040db93f2036c51f4143828632d46be822d1ae1050e0a18cb1045e32ba0a1c23b0d3904fe09f8eb7045a3a1209fc23b046a399209dc0012442470c6724137826e114422784371a0104de21e8455087e3bda097c5691ced04ae5de8b26823b0bcc15a83568237046c66c823d1d09046e11c82371a0104661978ed4822b36bc0d88d2e822314842918df0821f0da46ae410d9d963b642448d36821305e40a1818702ea32f2082c56b1f150406030905881ff166439f81a5102e042440c40fd877203fa07cc59f0c2103de01b8fc481eb03546bc40f38f2627aa078c749007103a6233900481c311247b6882081b3148c71c401b80362d42069c01b0aa9032e00d85568193006c2ad40c7818e03241178de30a463b3a064cea70a463772063c6651ce103167a7862f1cc9030638786ee815b25640f4891080ab0ee43be8054814f02d485c40a38f121c7a04ec5c30af1026e1a3833f128902661c690d901e1024e3c685e4810b07942dc83b90e8206942cc877d0aba3cac45c91a1193a2afc88685270982204201ec01b152d00a601c85a1003a011c4bb401d803a449c01c401d928200741538029007a01c401c80290ef200f4144801d039a200c7b190fd0f36025c336897f010a280c2a189fa810b1d044b7896912ca138c2c787e280e325f402fc9590efa25fa01ec0290ef215d401c402980520a9c00e402980720074551802912b200f44a5897f1222171c1e98118807b0074551805e8053007401c9085079a00a44ac897d00e2021458c8a031f2e00f44f2886113f902165518a0b07720e2445b87af07b901c62dd81a7007200741e6802912fa2a8c0db85a100e204447cb8cdb007a248404b896910c2165433a8479115622cc408883d09c205442494071803a00e41e6802912fa01c41db85bb034e2a8c0db85a112de147c2718591115622e4408876708ee0a94490847912d2136c0e08aeb097207e40004071954625fa01ec1110b421efc01e85711f2100a62d081a9075a200c85b80290f1e1bfc0518aef013643f202fc94b00e225fa00ec039224e250400e804f809e00e200ec911010a017c00e897f12661df40498f9704ea2482049c01d00be02144bf877d0e9603644b740858ee200e203ec96f0a86259202fc911003a256457d8039167e0e7c3ca8f010a361cdc160874b0e1e04d402f8973125e07544a4405f81a21bd434a8d9280af25442a18954807b336c0e1811100ae02b40a7819b00b61a2200ec93312fa00e42d0801d058206a458180290f1e42dc4018f6315de43f404b807d0c3619b438886e70b5e25fc4b4896f12421d0427191330fea24440d388f680431e1401e401d803a256402f8a47003a256402f839f00421e54780808513ee1a8c0624085873e1e5478081d514d5017e4999121073e1e447808f6321fa2cec33680eb012e0b0402f809311fd017e1cf87911e0244847b190fd0cda03ac04b8b3b0182075448d4039803625e2014c78f0f35008e1218b06803b00740118029247e2ae2014d23f0071008e541801b003a0eb40118a811e12029c24a40238036129453f401d80460074014877900460e7c78081a90e862bbc87e8f63224203841348387079625fa01ecf6310062bbc87e861b0b5a06a42e29123228225d4388813f0dce125c44b4029804600a400e4039967e0082014c39f01a20b0428d81a90e863d8c890915302021e4459d8aef21fa3c0410391a504d203840b6838707961a5c6bd8d4f005204dc0d7402983f2287a011ca8300462c0c4ae40238036) (ReplayFast.packedGroup 6 0xa044b4811f216e1c5c0e4828711f602ec4a6838d06c90a1e49980390b8a1e24142869b112a252c1c780390b8a1e243b782810e2e030c1b241a78b76030c23c81a6823f008c140803909b61e242668289050e23a439289170b2e11e4907811f0fa624d441e859f20cd0a263818160850f23e437d8920850b24cc01c84cd09b60a0403289688503008c1408a06846f166c11b4283815a237a140c0390f1205d446f81e9007209fe59f895884eb15144b74269853e104a133c2f10142078a131c039224e237c13181e912b1098e027891084c33e8c77a425f8206237a12eceed10923c0a12dcec7042a33ba12cc25919ee40547714259842a080c67f41718b7e05c212bc4bf0976356212ac6210a0e094e2f9823d0022109a08ec11d06b1093e2268a82849b0e3c3be8a8a84933f242858328848f1b4c2f242459bb2330c1168dde8487170c82b80270c45090636981e083b31b4c0b4418983c209440f1410d821a07640c4423d8bea101c240420fa12233320fdc1fb1dd6083467e41fb83ee085468441f583ea25ba09ec13d199d07c601c8153069608f40d041bb8ace15a40dd41d58b4200e20ddd0290a69069e0e884c6823f165c3458f43023d069625d84bd1b0505f626e803881f703ec29285211bd105761628dbe8297100c32e41479a1a461467e413da30a332a098c1311b1a08146c5413183fe42446c4412d825a36148c28d8a825b080c8488d86823334348488d04803b00744bb40f98cfa03e2079c6ed0e6503c684882031de1039607e803b16d900de01b8186819f289c0ae85c3094e1872045c08b203a055c06740dd8016104205ec3152165001e0a5800681270c042918118812333240be8dc4804700e415482a7042e008c05e8093122e24dc59f8fe10d761b1406e8091125902f601c80bd0eba25f205ec02312fd024e01182170552024c49280bd12da037601c84db0f2a179205ec243073200e42ca820f08f219d407288fd1e1a025c409409380723f84362809281230aa405c820f0cea0242011c0bd0046085c154813d12d2083c23c81f1124102f6011821705520a9c06e80f112220f0c01c8afd0f2602f44b589230b7a1a8c10784f281e300e4079893481bb1d0401c812d125a245c48085bd0b2a19d41078479073203c457e872511d202f43a98491034a039441c88410fca091442187d70fea1b7c26484c70376097434f81d109f603740fd84e8825b04b40988137841e25a2098c03915fa02f449086a30b7a0f0c12187ff08f225a2096c039121623fc2ca8675041e11e41cc824301ca239478680971029039633a8595028e1fcc08f4023842e00e43ca82a9054e48fc2ce896109b6178c01c85c312ee04c40ba891112fa0f140d38741026e248449985a7048609040ea86a300461fe4096894b0e2e0ab40724131922201fc01c85c312ee03444998247119604c40e880c300de32b48688cb2848f25dc123824082b7056c0f042478262237a120c2430d4e44141594235851200e210bc14f007107762f28038832b2bcc7f780451f0105d62d0801d1ed625da0a3c397222104de1cd8516822b045411589b0823f027c33a8490808f00e4023814f00ad029e29d845f0201015e023819700723de40ca8795047e3c5c3ca85e509b6029c7d88f5712ee1e542f284db1f620aa4153918d0b4e04da023c039032e047c02380570b861efc11a4057823e011c018807b00ba085c01c8195032e25dc04082490f7e175c26d8571028e0902023c1970072085c08f81dd032a015c0ba804683bb166c7fd8571025e13ac2f08f170da203f202bc73b0f1e170c02b85e482eb1e2411b85e5047a015e78b86d501f9011e08f81dd00ae085c01c8195032e05d41a58247008e0902123c197042e015c0ee81750696047c01c8195047a09064bb8f170e6e020208fc1dd00ae085c01c8195032e0a2426e82310f1e04bc08f8ffb02ea0d2c501804d22d2001c08081cc823f00e426e812f05121e3c118807300ea077402b8217032a065c22d822712ee02040a487370bce0d2c1bf87dd023d05d63878174847701847b54175809a280a08fc95f023e372a07ec2411c72080c71540d9a30a07fc714405781b205d411d80fd042e06540cb82471e2e02041fc8d750c2a145402b40d982ea08ec78b8217007206540cb824701b20204120803104921efc2eb84db0ae21cdc0a3c1490bca0d2c208878f028e3a42124c40d081e166c11b8148848f08ec07e8a7c846b00c40bc40fd82ea085c01c819504763c5c11a85e512ee136c04080fd0b8a08dc2cd8419048203646ba86bf112a2f02120d091230a389a07ec17504763c5c01c82350bca136c10b8977005200e419988f9076e25fc4b480fd15a625f485b8920846b00a401c83330ef21e241208717046a23e2120c217032a02044bb423b82ea00e40ca823b047f3dac11ec56900c2299c311423b8dae086a11bc5c50f1217820b9cd590406355a07ec5bb071e1df40b9852501f905d610b802900720ccc11b8977051208c43bc878f12b225fc4be87410b76069c1c7817502e603f48da8817103223e42938f2b0b32203c2608b7e846f065401c8029066617ac144823100c21de438b88f912b208d6185897e84631e2414442278b8639cc22d812f0a6d07ce0f9890c844b36ec0d88d38844700c420680498b360122110ce850406)) (q (ReplayFast.packedGroup 6 0x190414c814a8007000c07e402b8142011c14f8059238a0174039805b05f244f40858569050200ac0eb80fd025a3adc6f581cb23463b3a015c02b230a08cc757402ba30a3b1200dc0a10182011c28d816f01a601d4015802f005a042c751819d0036045406580e501c239ba08acdb31b621ea48c28db681cb146c065865302c2415c070822f1d49032e15b80cb0a663b140728e188197032c76287a91d91032e06587a90da20492065c2b71c3a13fc4d889d88037011c069802d033a00ac15b8075021600bc05080c10a3605bc06590570a661ea400d81b103da038408a84ff13b1045608a82e883db08e415b8e2b1de2089475982fd138d06c611c822b1b5d006e15b81f3003636948c28daa8037006c0f681b11bf203846ff41f39a4e4614690401b9cc6006c73441ed83da08cc73f41eda30a13fc74e82fd1389039627f802303e5032e36a8047005a00ac03a802f0142146c0b780e50006461411c8e7a80073b941108dbd1a760b1427f80031132214406541619d8a3b3c0708db281a705f403d40c585ce1d52060c29f053a0acc27583a307560bdc060807a81430a7c05082b3074639ca050c0310142189417781ec814303a41018031008e05847428e71014201ec02d82331cc9028614f820301d2058474280310a3605bc0398465036e089c09781ed014206440a980270c023a2c6d380c501a5058614f820307e2011c28d816f04c20584304830300e611940db8227025e02840c88153004e3b4c6d98ea70c62034a181c3f10406011c0b0803100f6016c1178ea684c303a4101803104720c0c03d805b04c10c0e11c80e9053e080c0398465044e04bc0a9802704c308ac75b40d38a02098406942038062017422d807a811f09b405980b9011e0bca0ebc53b0c820a7c14c81d683ef07dc0ff830283ef080c10281f71dc9080e1018ee8860f0034008807a8407080c77b4303a1224614771426589fe07ca024c29d0092030c0068bb084b7096c0fb820d19d909060ee8779034e074c135816d11f20fdc4be41db84d605b20cbc191032e0a7c016815703b609948dc812883271b340ee411384620d2c0c98113032e040420181ed048108f6181820504790c0e76382031d99025677681f71e0500e604a8038806b00d401c40a5814a00e211bc23700710c067bf803885ff212c01c4247848e00e2121c2430071033e0678038844f089c01c417582ea00e2118c2310071029e0538038832b065401c42f98c4600e2024c0490071088e111803885ef3fec01c406980d200e204ec09d0071079e0f38038835b06b401c42f59f0200e2179cfef00710bb63ee803885d715bc01c4125824a00e20bcc179007109ae135803882a3054401c4145828a00e2172d0f900710b862be803883db07b401c412f825e00e2082c10500710b7e7b5803885b72a9401c42d996be00e216ac5eb00710b463dd80388107020c01c4041808200e2167ca27007104e609c8038859b29d401c42c994aa00e2161cf2f00710b065348038857f42dc01c42bd8bae00e215dd08500710ae67a28038856f35bc01c42b3a0b600e2158c5e700710abe8238038855b1c5401c42a79f1200e214fc5c300710a762cd803885371e3c01c42998f1200e2144c5c500710a1e3ca8038850b135c01c42818bc200e213fc5df007109e62ee8038847f167401c423d83ee3b1211dc23b1c6e080c714423b840a07dc71340df9c6e07fc71c40bd840a4244721403381be02f401990a68437073c39341f189fa07ca0c6c05d2041024e4bb81670e6e024a099c135026637920bfc20712ed048e036817f031a048a0ddc7d50071063e06382390456377a0c5cacd15422b920bfc09100da32fa0a7c00b1f89048e65e817f012103060c891a68147018c7ca406d831601b40c78090812b167c8244087924225a4345857e806b054c085817d0f1e00d40a79085020a0344155808704da0ba40be826b029e05b2043c10b02a606840398377065a1cc4394892b21e60254043880b0576028c087832681471e5c2e180c10e1a1a9424e810b02fa09ac842816d01a2048c051410b83761b5c08541bb8376072688180388377054c0e4803902ea3dac11d819b034206ec0f887311a6a109a0e4c153037308fc01c417184020854779410b83ba054c0858171034206ec0d3d059007105ce106820503ee33d20b8c153043600e20b0cecf01d23b12091c78f039d042e0a9810b008e0c1a085c15302160406080803882171de402981530e6214bc29584270022002c36981e10186066c08584a70952047e544803882173f4c207823d0a0d030e0618c6104022b7a061c20d03fe2b8a05dc48712d1029685b918c813f027c4bf40a38b4e358204fc3031265025e4b588fb013e248a010c02100cb2a8c01c402180721e2404b817511be0a0401c80bb076e00840b888a31352028a010c9330072136c4b480c30fbe1eac05d816f0072025c59f82810b8a1e240be84cd00ca042c0d3869b0e2e25dc44a80210136047c052894c823f3cac40b838f024502ee01c827f012d028e4bb80a3124d025e0118281039200e406885c509b61e240be84cd050a1a6c3ba836906ea25a408f90b7126602ec0b088ed15061f6c3ef85bf018611e42cb839b0f9e1eac0dc84c7012e105413c8fad02e502ee49980390b8a1e24142869b0ede22543ba836909b6) (ReplayFast.packedGroup 6 0x8fc0e3807d006a00c46398131057a0b34038807b00b601644bb80bd0e6e0d040ff82050b4e3bfc81f86c3009502f60ff8110806b01f4018803480fb00f416682bd00e605a403880d90d8e047a039c01b0852426c1018cd511ea1a9408b90d1033d000600d81dd025e0a6c05e80d500fa067417b8c6f005e000406190d323ca0bc403989408187030c0ee407d83ba446402e807c81ab02540f081a100ce3ef205ec01b12ee007406a803b006a02f406f81a0806b04140ee803d006a3f143638fbe81bf43440b440bd8076080c28c8c7301f60ae41fc80bc81ab068c0188c6e8193008c065403d8036007401e802b03ee03540e381dd050e02f60b680bd01bd02ee00e840f0446052428c816d0101022e23f827e80eb091c0b44047812a03dc0b4403d8036007401e922d084900f600d801d019208fc0e384290d063c5c14782a504da00a2016c5a714a500a62d3814280370a7c0e28029003600b401e80470dae029a023c6d7056500f60e4802d00363eb420c8fc7159e3f4c6c8861d05fe00f403a918d0116011c8fc81ce811732ac1008d4480eb18746c88fad021e011e7a586c5014d00f600d802d081617cc206800b084e006c085802d0816100c092402d807a00b400d804700461b5c01480c505be15a413e816c808f00b436b803d0036000c20a80fd02ea06e40a68060807b1b54016c01b007a011c04a827b0036042c0ee802d0201011e00d803d0f5202ec0ee403d83c2011c0fb40278496256200dc17d053e0acc097809d007a006c0d0815302ae07846a3802719a9006e0be812f03ba08c403a8003082a0be40a986d30035011e20a8002807b0274118817d0566011c01e810101160aec0ab840303c20c4c209408b82fa05441598047007a066c84781dd022604bc14f81a70ada0274082819304d605040be826b011505060b08141037905860e789690436391c2458d1a807b02740be82b3008e055c0f08d47007a0534135821702bb05b4543415782fa091a0a7c7370c8e1ccc376832681f303e4180414b83aa0b520a3c4ed0dca0bb20a2cad119b101ce0398e08827b33048c28cc280430084488412d868e2562094ccc31a1633c418e8736822b0de425a80e481eb07e40f140518f3a0a7c07a8179001a002c21380510be6102c282814481eb09547e940dd884a108c2f980dc81d703ac68190911a1503ae80a82011df903a60ff820d1a1503961ac8bbd06ad03860248fc502d1036606c8d05040a342206cc20d202a3bea06ac29d047e3642069c171028d032e00e80cb0399032605a8424818b04f410082151c55030606085211c710306100820e80fb0a1c4bb80ad003a01f414e81c70181030e36981f6818305b411d40bb84d604bc11d827d050e05b2056c07f01290126024814f13450126053879d059e1de402984eb053e0a74061858304a6103c310800b0091029e7e3840b083210342f9827702d101e614f829d00f1028611f84b1095e1b1c2b98278812b05cc12c408f85661e740fe408d815a2cf201ad20901d200ec0d1402b8da61b540ee401b853e09fc097846b0562100c29a40058b4e03440964003814200ac00d8003000a461401a8075053e09fc0e9826b12fa085c0b689591e7e055c356894b126625fc19d824c806b07743bc829f04fe1614082819305e609ac023851b02de00d470d8e1f01c2121c011829914e2274c33d8aa8806b0a7c13f81d30ada0774060851b02de00d40708d9d0322029c1198e0f12de433c38780c5012900d603a810503260bcc135851b02de03244288f7b1d0608e405d8d19011e3802002c0030056006c0c980a1008e146c0b78005006a385c7168603019221544408ef5046618ac7058f5b1c5d00d613580350117085c0b640358ca611ac20d8075020a064c1798047053e0534114913d011600d40468969021a122c1198eb4811b3b1c1198eb0806b34c41198d2c800b000c015801b014204bc135808d01b1000e015801b014204bc1358003006a3b947158005011b09f4030c02302d900160468e7f053e09fc097841b00c214cc0024095808e06741a280d51aed01860238ec9053e01840a9802704563aca046c0471d920a7c13f81d3025e030428d816f1d56106c0028153004e14cc7598ef10c760bf4064884f111a1c8436d86dd24d63bba002c0471d9209ac28d816f0192213c44782171bce38ac14f851b02da281c114800505f63aca01ac02b0036091a001c02b00360284001824700ea04140c982f3006a008c04a913d011625a4046848704b90256082819305e625a4060826b01ca064c069809481cb05b472140d384d603040758dc30482121c72181f11e0900d623581dd025e09ac060804700460a6401a8e4301a60394528816c81cb0a7c13f81d304d614cc8b4819d032e076a069c02304d6032e15d816c806b0774023802308d6106c03a829f04fe074c2b6810503260bcc13580c10196064405380d30e5200d46bb803f0c4e031407a870e807f17fc354803e806b0d0401a80f515ea04a2069c0eb03ba0a64011829f04fe074c082819305e609ac0609169032e02ec12040cb808e3a8c4b48095890e39341328dc0800700ac00d81050142064c179812f04d6011c0b7810b060e01ec88c8243176e00bc00187a9012a02ec00082d71dad01ce163815c80070774097829f0a3614d411e8003005b))) (q (q (ReplayFast.packedGroup 6 0x3c7c0468693000600f402b82af008200ca01ec001005e002403f80191f3a008c1558f1f011a1a4c00180311f96047c9268032803300bc00c86590cb601ca00bc29f000200bc0294009800200bc11f81a700120004017823f038d0026000802f0012006411f86cb011500260018009000246a4035802f00fe11ac05f8fcb07fe25dc00b88a100790026000807f005e000c0048045054a1b4c361846b017e2bcc7e5886300c300cc02cc07d11bd0116000802f03b900ce5f38be5097a216a017c28500fd0066233807e802f031c00b8239046622747324017802e063c11585231d6d005e74285231bb100261f681dc8007002400c82850006116405040038012006401783ff002e106c3288002802f08fc2ff847b01d9000e0008019004600bc101800319aa0d641ab887507fa0ffc00482cd0e161004142823f002e31dc84580610c9a107c5fb806f079e055407240178032008c000802f0406000c66a835706b20ad402c887507fa0ffc00482cd0e16100424c867f0c9a107c00b801509ea129c0e184b701ca0d7c1ba8444802f000466a835900b221d400b8bf70066129c0e1806e80670d5c07380e30d120472017c01900120a9c14281048013000403d8019000201e4022802f00060a1415581e107fa0ffc24d84ab0d52002410886d90c9a194420f829b19aa0164385835706b20f340728033023a47cc1d29043054101f64ac81e903de244402788f880f3000403c807b80ba21a203cc0450006006416481b700d20fb466a4073847e0dba022c01908b2190c142823f06de11641428613038100be0178019050a09cc0e0402f815202bc00c8285047e080c1ff8459093600bc285804500b3062c1658b15045a3002022c2030006006422c823f050a02bc05483ff093600bc285887507fa011420f80610552070c28580b102b9011610180030032116411f8285015e02a41ff849b005e142c0588017008a15c40e181ad028601640ae406f811a2a1a02cc2a30b4d01160db8018805f0a7c8c8841d0d920d4a001c01900060a1411f864308b218642ff847b1e2a011417a40038032105402c805d08b600bc8e48003085617cc02b820a80b3006414281e107fe100443588cd023d015e137826d055d006600c8eab00b1006600c806f00ae105402c800300fd016600c806f001e078202bd0771e2e41a4868897700ae01642929185040233ea037c6d50d060a7c11f801f8da609e200cd09b001e006400f8625007b21ac08f401f840641dc09d806f047e069a00cc20320ee007c09d866d003207fc1068ae500e601e4834803c80f3083410181ff15ca1b34067407383d64342037d06921a200f601e897680db11b404a4067853a09e2030c23f0d9210ac2ff801308f63ffa02fc5fb0855016e6a3826680b309142928d0b1d7a08b474e4053847e09fa028c20700da01444bb816f00f207d2028ccbf0121012e0fc81be801f05f4007800100de237a007c00f009e05f4000807f02fa1b5c011800f0cee1b540d581b300960144052807080a305f40d9800f03561b5433b86cf0002237c02c820712ee1b1402880b5017209b413882bf054a40c455d8f65129a24d4029898080b305f40d9800f03561b5436b804b004619dc02f405384261a8c674404b80a6012c069405199522af48489185194e0144652400f80460004007805902fa1b5414180c480770b0c18b8138801f00040be81b311be003c206817f0dae0722007c0590076002c00780010366237c0be810902d627040b1831d0dae0a7c1758125050215b40284059800205f403f404b80a20462024c1e1009205a2020c05b10d100fe00088de805312fc6bf40258976130c6c04021811a371200ec0690856019c198401b820e218c0b440098cfe00fa002c3b707cd0006000801b12ed0006002897d00360074010800122fa0084014877d004a25a40008041115a006c00e87cf000a021c0b788f900120a94499404190320862013c48501fd000601480210002085c00d802705762442013c77d077216e43b0838f039a009c40f90f080530004118897e804b000410b8959057a25fc000823f05b6009448880290efa07944b38933010a0162014c00512f9009600d801d11f10086000821712b10016000829b0469000600086d500360004002828f21a206cc3ce8f17003a031415c8060800b006c4bb8005004a006c00e806101f9001600081b3003600840128031000a106414e8023017615c436b8280800b008400081b3005200940328004805308dc20c4025800219dc15d801b0e6e009401480c901f900a60108001036600a2012c021000206cc012802980821062012c0f11dce461477e40218036000401089770576008c33b873701d6032c0604021800206cc10f8fad00360074266897712d200840758025004600a406588f90096074408d891112b20edc5698059854a2482025c09f122100a614c82c0804b04d4144829900ca034401280288043006c00089770366008438b821f1f5a0524310840b028e1ccc327804b1602424429190150251015e09e82010489012e09f8144807b083407481ff0a4a330a01ac969124219d404b88fb12262a0c2cb8a9a800300040ee803500ae076201ac01b0d063c5c00d81dd007a078401a86cd023d00d604786568003008c00d800103fa030c000c001026e01cc000801b007a) (ReplayFast.packedGroup 5 0x1c401c400d874a06a40a4800d184e061418780b71faa00da006c00d002a035a014c14b002e0064009802f009e06a40048065001e0004066828d0522102480e812b00660524014835905a642cc16e8b9105c609a408a818680530024032800f207e10ec079401983520024007800106d20dd41bc83cd0bf2026c14a82970049004e005814b005e013c0048065001e000415291a50052004c5c8801906b2097c10e812b21ee053c01280f30cb2006a009c02f00120a948d281d50026002c0008872805300bc00482a5234a002c009814b0002013c204806b005e003c000816902421b045c8835900510106007804103b1005e4bb800111be013c0048065002d0106369814b0002003c05f846b1f961b0c02040198012019400080188083013c00091a900d60334017800900ca010c7338305054a0f340a483271b2e199c5c88358805f003c0ee8041005e00ac00482a50002003c366847f03be01a42b9819500b22a1a017c02b00820024152800f0ae60654017800102d201fc0bb8fcb03ba1b0c0304043801e00041ab809b0049010600782e0805f013c0ea800f0002033401781dd0da605a40518063203a12ca017c04f0002033400786cd0d9606d414f816900c600ba01cc04318e900b64bb800900ca000400b402782ce048a00cc3570136024a004c00f0032070c004877900ce000401382310059009e0078019038600243bc80670002009c016c1f511bd009e01180090ef2006402781c30002020c4ac88f911be25bc093812d01310026011803f005a04b400c8009009e070c0078039004d00f614e84eb0bd1009e4ac88f912fe25f409381ef0c7e10cc195805512de206414e818305a225dc4b485b9004d00b601f802d003205fc8a1800106ae026c028402d82fe0064000807f009e070c007815f06ae026c12d800f0002071415680f503110026007800104620a6403f80088033003c0ee86d3001e077414380d10002237c01e86c30032023413181bb06b2040c055826d004a056c8ce81df19a9006600781dd05360a641438779003200b44838913122a0934480402d81b616fc01640198002237c14c82870ef2006201ec00f03ba0a1c155401786ae026c39b8016806706fc74b8359068100a612f802580523b340128eda805306940148ed0805f017c001400981b207ec004802f1e0e0834686402f840207fc684400993461a0c00582cf2411000e0048003001e01d200bc1670265002611f8001005e005c8d480091f3a069c0f382b880330d1c06d40178002005c03f82310012000c8d4806b12ee008c1558f1f011a0064835808080330004017800900fe00647ce80230556)) (q (ReplayFast.packedGroup 4 0x6bc006829b0012002c0e182d9000200fc0968013017225a421c800f01de1b34086825100b5005e43882570302357a008c00f03b9002e000807f001a002400781dd020a00ac0b481e10092071414f842501ba004400582a50d9a02cc7df4013854a0022006c009001a0a94009400d805e0034000807f11be003c1d683a5002e01244d180ad040e029c0fc803b12ed005e017800d000201fc0ea8016802700bc0ea92290025005e005800f0092038403681fd053e007a009c001001a01fc017800f0092268c056804700950036006800100260d641d28009054a00bc0ea9228801b0004009835706b20ad41d28009054a0034017804f03aa052c2158f8f06be00cc25b4013801a013c0ea801305aa005600483cd0002142c00a840903320c1412440158a1600241e68065000204ac81f864d01e5004e0069057002a004c02781d50012003c00080cd00ba41cc1b682a10d860b940c64015801a00041b4801300ba41ca009c00111be013c0a58026801b052c00b801900260104027800900ca003c00082a5005200341ac825f004a1b0414980150292053c10489c100ee335200ac7090255003600482a5002e0064017804f03aa01940078001074a41cc006801502ca00ce81e8660802b0ad41d2800103520024032800f02560d7c149828b01f2) (q (ReplayFast.packedGroup 3 0x14035897700060034046800900ca026c39b80070041001600c8001019a46a4001800d011a0a6c3bc800b00120194007829f007a0b5404e803f020a45542c28f87064641348328159006225bc4ac8005009a1bc45bd897c8007002415280130032002c0068001013a25dc00185fb06b20d5c15a8009079a0234015800f020a07145f58195003600740408dd302d1006e005800d00020064009809d000617ec015800f01122fac1ab808d00360c6c5f38be500de12fc25e845b0d8638f2009c01300020ccc0068019011a0a6c3bc8969124200d447c817b049d00660058001038600fc16c801906ae450c13a89768033) (ReplayFast.packedGroup 2 0x8c008802b001600340078001003202340018005000e027415981e11a8e414a003c00500060064015800f000e00540b44007801a000400c808d00120194016874c800b000c00680010032023400780cd000a001c00a86c3002d001e00c80012352)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29740 : (runProg 6 (evenMask 217) (s29740,get4 s29740 0) p29740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h44 h60 h72 h80 h84 h88 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have u20 := (R (R (R (R (R Z4796 u8 8) u60 60) u72 72) u84 84) u124 124)
  have u39 := (R (R (R (R (R Z4880 u8 8) u60 60) u72 72) u103 103) u124 124)
  have good : Claims4 f s29740 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3559,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z926,Z5292,Z926,Z926⟩,⟨Z1751,Z6428,Z1751,Z1751⟩,⟨Z2522,(R Z7406 u80 80),Z2522,Z2522⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3799,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R Z1169 u24 24),Z5746,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6664,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u120 Z2764 120),Z7527,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z486,(R (R Z4770 u8 8) u72 72),Z486,Z486⟩,⟨Z1374,Z6060,Z1374,Z1374⟩,⟨(R u44 Z2152 44),Z6850,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2982,Z7789,Z2982,Z2982⟩⟩,⟨⟨Z576,(R (R Z4903 u8 8) u72 72),Z576,Z576⟩,⟨(R u93 Z1496 93),Z6238,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),Z7120,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3280⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z983 u81 81) u84 84),Z5457,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1811,Z6512,Z1811,Z1811⟩,⟨(R u113 Z2556 113),(R Z7440 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3856,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1200,Z5800,Z1200,Z1200⟩,⟨Z1962,Z6708,Z1962,Z1962⟩,⟨Z2805,Z7559,Z2805,Z2805⟩⟩,⟨⟨Z506,(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124),Z506,Z506⟩,⟨Z1402,Z6102,Z1402,Z1402⟩,⟨(R u44 Z2197 44),Z6949,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R Z3023 u60 60)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z5009 u60 60) u124 124),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1530 93),Z6286,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2359 109),(R Z7200 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3323⟩⟩,⟨⟨⟨Z88,Z3679,Z88,Z88⟩,⟨(R (R u20 Z1011 20) u24 24),(R (R Z5556 u60 60) u124 124),(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨Z1828,Z6558,Z1828,Z1828⟩,⟨(R u113 Z2603 113),(R Z7459 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u39 Z318 39),Z3884,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1307,Z5960,Z1307,Z1307⟩,⟨(R u39 Z1993 39),Z6769,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7625,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z537,(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),Z537,Z537⟩,⟨(R u20 Z1424 20),Z6146,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u44 Z2243 44),Z7015,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z719 u80 80),Z5120,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1567 29),(R Z6334 u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2398 45),Z7278,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1120,(R (R Z5669 u60 60) u124 124),Z1120,Z1120⟩,⟨Z1854,Z6606,Z1854,Z1854⟩,⟨(R u113 Z2708 113),Z7490,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4749 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,Z6000,Z1348,Z1348⟩,⟨Z2083,Z6807,Z2083,Z2083⟩,⟨(R u49 Z2902 49),Z7725,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z558,(R (R Z4862 u8 8) u72 72),Z558,Z558⟩,⟨(R u29 Z1473 29),Z6190,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2299 45),(R Z7079 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3211⟩,⟨⟨Z776,(R (R Z5191 u60 60) u124 124),Z776,Z776⟩,⟨(R Z1630 u24 24),Z6378,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7344,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3577,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z5310 u60 60) u124 124),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1756,Z6436,Z1756,Z1756⟩,⟨(R u49 Z2526 49),(R Z7412 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3820,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1173 u24 24),(R (R Z5758 u60 60) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1937,Z6674,Z1937,Z1937⟩,⟨(R u120 Z2771 120),Z7535,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z492,(R (R Z4774 u8 8) u72 72),Z492,Z492⟩,⟨Z1381,Z6070,Z1381,Z1381⟩,⟨Z2179,Z6862,Z2179,Z2179⟩,⟨Z2992,Z7810,Z2992,Z2992⟩⟩,⟨⟨(R u44 Z581 44),Z4952,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1501 29),Z6254,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),Z7137,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z988 u81 81),(R (R Z5470 u60 60) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1815 u97 97),Z6520,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2575,(R Z7445 u80 80),Z2575,Z2575⟩⟩,⟨⟨Z283,Z3868,Z283,Z283⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (R Z5815 u60 60) u124 124),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1968,Z6725,Z1968,Z1968⟩,⟨(R u120 Z2817 120),Z7580,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z510,(R (R Z4815 u8 8) u72 72),Z510,Z510⟩,⟨Z1408,Z6114,Z1408,Z1408⟩,⟨Z2209,Z6955,Z2209,Z2209⟩,Z3041⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5036,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1534 93),(R Z6298 u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2363 109),Z7207,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3691,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1832 44),Z6568,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2613 113),(R Z7466 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z343,(R (R Z4734 u8 8) u72 72),Z343,Z343⟩,⟨Z1323,(R Z5970 u80 80),Z1323,Z1323⟩,⟨(R u39 Z2001 39),(R Z6782 u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2878 120),Z7691,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z543,(R (R Z4842 u8 8) u72 72),Z543,Z543⟩,⟨Z1440,Z6154,Z1440,Z1440⟩,⟨(R u44 Z2249 44),Z7036,(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z724,Z5136,Z724,Z724⟩,⟨(R u93 Z1582 93),(R Z6348 u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2420 109),(R Z7301 u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1131,Z5697,Z1131,Z1131⟩,⟨Z1863,Z6614,Z1863,Z1863⟩,⟨(R u113 Z2720 113),Z7495,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z455,(R (R Z4754 u8 8) u72 72),Z455,Z455⟩,⟨Z1353,Z6012,Z1353,Z1353⟩,⟨(R Z2107 u33 33),Z6814,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u113 Z2928 113),Z7742,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z562,(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),Z562,Z562⟩,⟨(R u93 Z1484 93),Z6200,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),Z7084,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3237⟩,⟨⟨Z783,Z5226,Z783,Z783⟩,⟨(R u88 Z1643 88),Z6394,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2490 49),Z7362,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3594,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z936,(R (R Z5428 u60 60) u124 124),Z936,Z936⟩,⟨(R Z1762 u97 97),Z6448,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2532 49),(R Z7417 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1180 88),Z5772,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1948,Z6682,Z1948,Z1948⟩,⟨(R u120 Z2775 120),Z7541,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z498,(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),Z498,Z498⟩,⟨Z1390,Z6082,Z1390,Z1390⟩,⟨(R Z2184 u108 108),Z6885,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2996 u124 124),Z7846,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z593,Z4970,Z593,Z593⟩,⟨(R u29 Z1505 29),Z6270,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2335 45),Z7165,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z997 20),(R (R Z5496 u60 60) u124 124),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u44 Z1820 44),Z6534,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2579 49),(R Z7450 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z293,Z3876,Z293,Z293⟩,⟨(R u29 Z1261 29),(R (R Z5860 u60 60) u124 124),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1973,Z6735,Z1973,Z1973⟩,⟨Z2828,Z7589,Z2828,Z2828⟩⟩,⟨⟨Z519,(R (R Z4820 u8 8) u72 72),Z519,Z519⟩,⟨Z1412,Z6126,Z1412,Z1412⟩,⟨Z2233,Z6982,Z2233,Z2233⟩,Z3045⟩,⟨⟨Z682,(R (R Z5048 u60 60) u124 124),Z682,Z682⟩,⟨Z1553,(R Z6310 u80 80),Z1553,Z1553⟩,⟨(R u45 Z2383 45),Z7238,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3726,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1091 u81 81),Z5606,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u44 Z1836 44),Z6582,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2617 113),(R Z7478 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4739 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1335,Z5980,Z1335,Z1335⟩,⟨(R u39 Z2032 39),(R Z6791 u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2883 120),Z7701,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z547,(R (R Z4849 u8 8) u72 72),Z547,Z547⟩,⟨(R (R Z1461 u84 84) u124 124),Z6162,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u44 Z2257 44),(R Z7068 u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3182⟩,⟨⟨Z747,Z5158,Z747,Z747⟩,⟨(R u93 Z1592 93),Z6360,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2449,Z7307,Z2449,Z2449⟩,Z3454⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3767,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u88 Z1135 88),(R (R Z5722 u60 60) u124 124),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z1868 u108 108),Z6624,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2743,Z7513,Z2743,Z2743⟩⟩,⟨⟨Z472,(R (R Z4759 u8 8) u72 72),Z472,Z472⟩,⟨Z1357,Z6020,Z1357,Z1357⟩,⟨(R u109 Z2121 109),Z6833,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,Z7757,Z2946,Z2946⟩⟩,⟨⟨Z567,(R (R Z4887 u8 8) u72 72),Z567,Z567⟩,⟨(R u93 Z1488 93),Z6212,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),Z7089,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3259⟩,⟨⟨Z790,(R (R Z5244 u60 60) u124 124),Z790,Z790⟩,⟨Z1712,Z6408,Z1712,Z1712⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7386,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨Z35,Z3615,Z35,Z35⟩,⟨Z954,(R (R Z5440 u60 60) u124 124),Z954,Z954⟩,⟨(R Z1789 u33 33),Z6500,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2552 113),(R Z7435 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z255,Z3848,Z255,Z255⟩,⟨(R u88 Z1184 88),(R (R Z5786 u60 60) u124 124),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1956,Z6694,Z1956,Z1956⟩,⟨Z2785,Z7545,Z2785,Z2785⟩⟩,⟨⟨Z502,(R (R Z4800 u8 8) u72 72),Z502,Z502⟩,⟨Z1394,Z6090,Z1394,Z1394⟩,⟨(R Z2188 u108 108),(R Z6941 u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3011⟩,⟨⟨(R Z612 u80 80),(R (R Z4999 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1509 29),Z6278,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2339 45),(R Z7192 u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3671,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1004 20),Z5526,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1824,Z6548,Z1824,Z1824⟩,⟨(R u49 Z2589 49),(R Z7455 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3880,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1287 93),(R (R Z5872 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1980 39),(R Z6749 u80 80),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 Z2868 120),Z7606,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z533,(R (R Z4827 u8 8) u72 72),Z533,Z533⟩,⟨Z1416,Z6134,Z1416,Z1416⟩,⟨(R Z2238 u108 108),Z6995,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R Z3049 u124 124)⟩,⟨⟨Z695,(R (R Z5099 u60 60) u124 124),Z695,Z695⟩,⟨(R u29 Z1557 29),(R Z6320 u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2394 45),Z7245,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1116 u24 24),(R (R Z5651 u60 60) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1847,Z6592,Z1847,Z1847⟩,⟨(R u120 Z2660 120),(R Z7485 u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4744 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1343,Z5992,Z1343,Z1343⟩,⟨(R u120 Z2068 120),Z6797,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2887 120),Z7707,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z554,(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),Z554,Z554⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z6174 u80 80),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z7073 u80 80),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,Z3206⟩,⟨⟨(R Z771 u80 80),(R (R Z5175 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1606,Z6369,Z1606,Z1606⟩,⟨Z2455,Z7314,Z2455,Z2455⟩,Z3460⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3793,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1146,Z5736,Z1146,Z1146⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6656,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2756 u56 56),Z7521,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z481,(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124),Z481,Z481⟩,⟨Z1362,Z6032,Z1362,Z1362⟩,⟨(R u44 Z2140 44),Z6842,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2970 u60 60),Z7774,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u44 Z572 44),(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u93 Z1492 93),Z6224,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),Z7093,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3264⟩,⟨⟨(R u20 Z894 20),(R (R Z5265 u60 60) u124 124),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1736 u33 33),Z6416,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2511 113),(R Z7401 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z927,(R (R Z5295 u60 60) u124 124),Z927,Z927⟩,⟨Z1752,Z6430,Z1752,Z1752⟩,⟨(R u49 Z2523 49),(R Z7407 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z194,Z3811,Z194,Z194⟩,⟨(R Z1170 u24 24),(R (R Z5750 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1924,Z6666,Z1924,Z1924⟩,⟨Z2768,Z7531,Z2768,Z2768⟩⟩,⟨⟨Z488,(R (R Z4771 u8 8) u72 72),Z488,Z488⟩,⟨Z1376,Z6062,Z1376,Z1376⟩,⟨Z2156,Z6854,Z2156,Z2156⟩,⟨Z2989,Z7803,Z2989,Z2989⟩⟩,⟨⟨Z577,Z4907,Z577,Z577⟩,⟨(R u93 Z1497 93),Z6242,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),Z7124,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z5461 u60 60) u124 124),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6514,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2557 113),(R Z7442 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3857,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u88 Z1229 88),(R (R Z5804 u60 60) u124 124),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1963,Z6712,Z1963,Z1963⟩,⟨(R u39 Z2807 39),Z7562,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z507,(R (R Z4811 u8 8) u72 72),Z507,Z507⟩,⟨Z1404,Z6106,Z1404,Z1404⟩,⟨(R u44 Z2198 44),Z6950,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R Z3024 u60 60)⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5014,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1531 93),Z6288,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2360 109),(R Z7201 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3680,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),Z5557,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1829 44),Z6560,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2604 113),(R Z7462 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3885,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1317,Z5962,Z1317,Z1317⟩,⟨(R u39 Z1996 39),Z6773,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 (R u88 Z2875 88) 120),Z7628,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z539,(R (R Z4836 u8 8) u72 72),Z539,Z539⟩,⟨Z1425,Z6148,Z1425,Z1425⟩,⟨(R u44 Z2244 44),Z7022,(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z720 u80 80),Z5122,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1568 29),(R Z6336 u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2409 109),Z7285,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1121 u24 24),(R (R Z5677 u60 60) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1856,Z6608,Z1856,Z1856⟩,⟨(R u113 Z2713 113),Z7491,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4750 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,Z6006,Z1349,Z1349⟩,⟨(R u45 Z2084 45),Z6809,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2908 49),Z7733,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z559,(R (R Z4863 u8 8) u72 72),Z559,Z559⟩,⟨(R u29 Z1474 29),Z6192,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2300 45),(R Z7080 u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3216⟩,⟨⟨Z778,Z5208,Z778,Z778⟩,⟨(R Z1631 u24 24),Z6380,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2485 u80 80),Z7347,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z5311 u60 60) u124 124),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1759 u97 97),Z6438,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2527 49),(R Z7413 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3823,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1175 88),Z5760,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1940,Z6676,Z1940,Z1940⟩,⟨(R u120 Z2772 120),Z7536,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z495,(R (R Z4775 u8 8) u72 72),Z495,Z495⟩,⟨Z1382,Z6072,Z1382,Z1382⟩,⟨Z2180,Z6872,Z2180,Z2180⟩,⟨(R Z2993 u124 124),Z7817,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u44 Z583 44),Z4957,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u29 Z1502 29),Z6256,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2332 45),Z7139,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z991 20),Z5471,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6524,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2576 49),(R Z7447 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z290,Z3873,Z290,Z290⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R (R Z5840 u60 60) u124 124),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1969,Z6728,Z1969,Z1969⟩,⟨(R u120 Z2818 120),Z7582,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z511,(R (R Z4816 u8 8) u72 72),Z511,Z511⟩,⟨Z1409,Z6118,Z1409,Z1409⟩,⟨Z2229,Z6958,Z2229,Z2229⟩,Z3042⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5037,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1535 93),(R Z6300 u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2364 109),Z7209,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3694,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),Z5593,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1833 44),Z6572,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2614 113),(R Z7467 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4736 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1327,Z5974,Z1327,Z1327⟩,⟨(R u39 Z2002 39),(R Z6783 u80 80),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 (R u88 Z2879 88) 120),Z7692,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z544,(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),Z544,Z544⟩,⟨Z1442,Z6156,Z1442,Z1442⟩,⟨(R u44 Z2251 44),Z7039,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3158⟩,⟨⟨Z729,(R (R Z5145 u60 60) u124 124),Z729,Z729⟩,⟨(R u93 Z1583 93),Z6350,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2421 109),(R Z7304 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3430⟩⟩,⟨⟨⟨Z139,Z3763,Z139,Z139⟩,⟨(R u88 Z1132 88),(R (R Z5705 u60 60) u124 124),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1865 u108 108),Z6616,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2731,Z7497,Z2731,Z2731⟩⟩,⟨⟨Z459,(R (R Z4755 u8 8) u72 72),Z459,Z459⟩,⟨Z1354,Z6014,Z1354,Z1354⟩,⟨(R u109 Z2110 109),Z6817,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2933 113),Z7747,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z563,(R (R Z4874 u8 8) u72 72),Z563,Z563⟩,⟨(R u93 Z1485 93),Z6202,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),Z7085,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3242⟩,⟨⟨Z784,(R (R Z5232 u60 60) u124 124),Z784,Z784⟩,⟨(R u88 Z1647 88),Z6398,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2492 49),Z7364,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z941 20),Z5430,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1763 u97 97),Z6494,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2549 113),(R Z7421 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3842,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1181 88),Z5774,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1949,Z6684,Z1949,Z1949⟩,⟨(R u120 Z2776 120),Z7542,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z499,(R (R Z4782 u8 8) u72 72),Z499,Z499⟩,⟨Z1391,Z6084,Z1391,Z1391⟩,⟨(R Z2185 u108 108),Z6887,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z2997⟩,⟨⟨Z594,(R (R Z4976 u60 60) u124 124),Z594,Z594⟩,⟨(R u29 Z1506 29),Z6272,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),Z7170,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z998 20),(R (R Z5506 u60 60) u124 124),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1821,Z6536,Z1821,Z1821⟩,⟨(R u49 Z2586 49),(R Z7451 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3877,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1278 u17 17),(R (R Z5861 u60 60) u124 124),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z1974,Z6739,Z1974,Z1974⟩,⟨Z2831,Z7591,Z2831,Z2831⟩⟩,⟨⟨Z522,(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124),Z522,Z522⟩,⟨Z1413,Z6128,Z1413,Z1413⟩,⟨Z2235,Z6984,Z2235,Z2235⟩,(R Z3046 u124 124)⟩,⟨⟨Z683,(R (R Z5054 u60 60) u124 124),Z683,Z683⟩,⟨(R u29 Z1554 29),(R Z6312 u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7239,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3729,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1095,Z5612,Z1095,Z1095⟩,⟨Z1837,Z6584,Z1837,Z1837⟩,⟨Z2628,(R Z7480 u80 80),Z2628,Z2628⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4740 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1336,Z5986,Z1336,Z1336⟩,⟨(R u39 Z2035 39),(R Z6792 u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 (R u88 Z2884 88) 120),Z7702,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z548,(R (R Z4850 u8 8) u72 72),Z548,Z548⟩,⟨(R Z1462 u124 124),Z6166,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u44 Z2260 44),(R Z7069 u80 80),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3183⟩,⟨⟨Z748,(R (R Z5162 u60 60) u124 124),Z748,Z748⟩,⟨(R u93 Z1593 93),Z6362,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u44 Z2452 44),Z7309,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3455⟩⟩,⟨⟨⟨Z176,Z3769,Z176,Z176⟩,⟨(R u88 Z1137 88),Z5732,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1869 u108 108),Z6626,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2752,Z7514,Z2752,Z2752⟩⟩,⟨⟨Z475,(R (R Z4761 u8 8) u72 72),Z475,Z475⟩,⟨Z1358,Z6022,Z1358,Z1358⟩,⟨(R u109 Z2122 109),Z6838,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2952,Z7758,Z2952,Z2952⟩⟩,⟨⟨Z568,(R (R Z4888 u8 8) u72 72),Z568,Z568⟩,⟨(R u93 Z1489 93),Z6214,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),Z7090,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3260⟩,⟨⟨Z793,Z5252,Z793,Z793⟩,⟨(R Z1733 u33 33),Z6410,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2506 113),Z7390,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3617,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z962 u17 17),Z5441,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1799,Z6502,Z1799,Z1799⟩,⟨(R u113 Z2553 113),(R Z7436 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z256,Z3850,Z256,Z256⟩,⟨Z1186,(R (R Z5787 u60 60) u124 124),Z1186,Z1186⟩,⟨Z1957,Z6696,Z1957,Z1957⟩,⟨Z2787,Z7553,Z2787,Z2787⟩⟩,⟨⟨Z503,(R (R Z4801 u8 8) u72 72),Z503,Z503⟩,⟨Z1395,Z6092,Z1395,Z1395⟩,⟨Z2189,(R Z6943 u80 80),Z2189,Z2189⟩,Z3018⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5005,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1510 29),Z6280,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2356 109),(R Z7193 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1005 20),(R (R Z5529 u60 60) u124 124),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1825,Z6550,Z1825,Z1825⟩,⟨(R u49 Z2590 49),(R Z7456 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3881,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1292 93),Z5954,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1983 39),Z6753,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7611,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z534,(R (R Z4829 u8 8) u72 72),Z534,Z534⟩,⟨(R u20 Z1418 20),Z6136,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R Z2239 u108 108),Z7003,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R Z3050 u124 124)⟩,⟨⟨Z696,Z5100,Z696,Z696⟩,⟨(R u29 Z1564 29),(R Z6326 u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2395 45),Z7251,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1117 u24 24),Z5656,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1848,Z6594,Z1848,Z1848⟩,⟨(R u120 Z2666 120),(R Z7486 u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4745 u8 8) u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1344,Z5994,Z1344,Z1344⟩,⟨(R u120 Z2070 120),Z6798,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2893,Z7708,Z2893,Z2893⟩⟩,⟨⟨Z555,(R (R Z4857 u8 8) u72 72),Z555,Z555⟩,⟨(R u29 Z1468 29),Z6178,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u44 Z2267 44) u60 60),(R Z7074 u80 80),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,Z3207⟩,⟨⟨(R Z772 u80 80),(R (R Z5180 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1627 u24 24),Z6370,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2459,Z7316,Z2459,Z2459⟩,Z3462⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3794,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1148,Z5738,Z1148,Z1148⟩,⟨(R u109 Z1905 109),Z6658,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2757 u56 56),Z7522,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z482,(R (R Z4766 u8 8) u72 72),Z482,Z482⟩,⟨Z1368,Z6034,Z1368,Z1368⟩,⟨Z2146,Z6846,Z2146,Z2146⟩,⟨(R Z2972 u60 60),Z7775,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z573,(R (R Z4896 u8 8) u72 72),Z573,Z573⟩,⟨(R u93 Z1493 93),Z6226,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),Z7094,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3267⟩,⟨⟨(R u20 Z896 20),(R (R Z5274 u60 60) u124 124),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R Z1737 u33 33),Z6418,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2512 113),(R Z7402 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z928,(R (R Z5300 u60 60) u124 124),Z928,Z928⟩,⟨Z1753,Z6432,Z1753,Z1753⟩,⟨(R u49 Z2524 49),(R Z7409 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3813,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1171 u24 24),(R (R Z5751 u60 60) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1934,Z6668,Z1934,Z1934⟩,⟨Z2769,Z7533,Z2769,Z2769⟩⟩,⟨⟨Z489,(R (R Z4772 u8 8) u72 72),Z489,Z489⟩,⟨Z1377,Z6064,Z1377,Z1377⟩,⟨Z2170,Z6855,Z2170,Z2170⟩,⟨Z2990,Z7805,Z2990,Z2990⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z4918 u60 60) u124 124),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u93 Z1498 93),Z6244,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,Z7128,Z2329,Z2329⟩,Z3293⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z985 u81 81) u84 84),Z5462,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6516,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2558 113),(R Z7443 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z281,Z3861,Z281,Z281⟩,⟨(R u120 (R u88 Z1231 88) 120),(R (R Z5808 u60 60) u124 124),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1966,Z6721,Z1966,Z1966⟩,⟨(R Z2809 u56 56),Z7578,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z508,(R (R Z4812 u8 8) u72 72),Z508,Z508⟩,⟨Z1406,Z6108,Z1406,Z1406⟩,⟨(R u44 Z2199 44),Z6951,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3037⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5018 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1532 93),Z6292,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2361 109),Z7205,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3684,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1051 29),(R (R Z5569 u60 60) u124 124),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1830,Z6562,Z1830,Z1830⟩,⟨(R u113 Z2605 113),(R Z7464 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3886,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1321,Z5964,Z1321,Z1321⟩,⟨(R u39 Z1998 39),(R Z6779 u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 (R u88 Z2876 88) 120),Z7688,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z541,(R (R Z4838 u8 8) u72 72),Z541,Z541⟩,⟨(R u20 Z1427 20),Z6150,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u44 Z2246 44),Z7024,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z721 u80 80),Z5131,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1569 29),(R Z6342 u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2411 109),(R Z7296 u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1122 88),(R (R Z5690 u60 60) u124 124),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1857,Z6610,Z1857,Z1857⟩,⟨(R u113 Z2714 113),Z7492,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4751 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1350,Z6008,Z1350,Z1350⟩,⟨(R u45 Z2089 45),Z6810,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2921 113),Z7735,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z560,(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),Z560,Z560⟩,⟨(R u29 Z1477 29),Z6194,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2312 45),(R Z7081 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3234⟩,⟨⟨Z780,(R (R Z5219 u60 60) u124 124),Z780,Z780⟩,⟨(R Z1632 u24 24),Z6382,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7351,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z933 u81 81) u84 84),Z5418,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1760 u97 97),Z6440,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2528 49),(R Z7414 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3824,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1177 88),Z5768,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1943,Z6678,Z1943,Z1943⟩,⟨(R u120 Z2773 120),Z7537,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z496,(R (R Z4777 u8 8) u72 72),Z496,Z496⟩,⟨Z1383,Z6078,Z1383,Z1383⟩,⟨Z2182,Z6873,Z2182,Z2182⟩,⟨(R Z2994 u124 124),Z7835,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u44 Z584 44),(R (R Z4963 u60 60) u124 124),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u29 Z1503 29),Z6258,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2333 45),Z7146,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z992 20),(R (R Z5478 u60 60) u124 124),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1818,Z6528,Z1818,Z1818⟩,⟨(R u49 Z2577 49),(R Z7448 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z291,Z3874,Z291,Z291⟩,⟨Z1254,(R (R Z5850 u60 60) u124 124),Z1254,Z1254⟩,⟨Z1971,Z6732,Z1971,Z1971⟩,⟨(R u120 Z2820 120),Z7587,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z512,(R (R Z4817 u8 8) u72 72),Z512,Z512⟩,⟨Z1410,Z6119,Z1410,Z1410⟩,⟨Z2230,Z6961,Z2230,Z2230⟩,Z3043⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5039 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1536 93),(R Z6306 u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2365 109),Z7211,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3704,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,Z6578,Z1834,Z1834⟩,⟨(R u113 Z2615 113),(R Z7474 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4737 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1328,Z5976,Z1328,Z1328⟩,⟨Z2030,(R Z6784 u80 80),Z2030,Z2030⟩,⟨(R u120 (R u88 Z2881 88) 120),Z7697,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z545,(R (R Z4847 u8 8) u72 72),Z545,Z545⟩,⟨Z1445,Z6158,Z1445,Z1445⟩,⟨(R u44 Z2253 44),Z7054,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3169⟩,⟨⟨Z745,Z5146,Z745,Z745⟩,⟨(R u93 Z1590 93),Z6352,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2424 109),(R Z7305 u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3451⟩⟩,⟨⟨⟨Z141,Z3764,Z141,Z141⟩,⟨(R u88 Z1133 88),(R (R Z5706 u60 60) u124 124),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1866 u108 108),Z6620,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2734,Z7500,Z2734,Z2734⟩⟩,⟨⟨Z465,(R (R Z4757 u8 8) u72 72),Z465,Z465⟩,⟨Z1355,Z6016,Z1355,Z1355⟩,⟨(R u109 Z2115 109),Z6829,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2934 113),Z7754,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z564,(R (R Z4875 u8 8) u72 72),Z564,Z564⟩,⟨(R u93 Z1486 93),Z6204,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),Z7086,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3244⟩,⟨⟨Z787,Z5233,Z787,Z787⟩,⟨(R u88 Z1650 88),Z6400,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2496 49),Z7375,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z942 20),Z5432,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨Z1765,Z6496,Z1765,Z1765⟩,⟨(R u113 Z2550 113),(R Z7422 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z244,Z3843,Z244,Z244⟩,⟨(R u88 Z1182 88),(R (R Z5776 u60 60) u124 124),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1951,Z6688,Z1951,Z1951⟩,⟨Z2778,Z7543,Z2778,Z2778⟩⟩,⟨⟨Z500,(R (R Z4783 u8 8) u72 72),Z500,Z500⟩,⟨Z1392,Z6086,Z1392,Z1392⟩,⟨(R Z2186 u108 108),Z6892,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z2998 u124 124)⟩,⟨⟨Z599,Z4977,Z599,Z599⟩,⟨(R u29 Z1507 29),Z6274,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),(R Z7173 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z999 20),(R (R Z5507 u60 60) u124 124),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1822,Z6540,Z1822,Z1822⟩,⟨(R u49 Z2587 49),(R Z7452 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3878,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1281 93),(R (R Z5866 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,Z6742,Z1975,Z1975⟩,⟨(R Z2839 u103 103),Z7592,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z524,(R (R Z4824 u8 8) u72 72),Z524,Z524⟩,⟨Z1414,Z6130,Z1414,Z1414⟩,⟨(R Z2236 u108 108),Z6986,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z3047 u124 124)⟩,⟨⟨Z684,(R (R Z5055 u60 60) u124 124),Z684,Z684⟩,⟨(R u29 Z1555 29),(R Z6316 u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2385 45),Z7240,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3730,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1105,(R (R Z5635 u60 60) u124 124),Z1105,Z1105⟩,⟨(R u44 Z1838 44),Z6586,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u20 Z2644 20),(R Z7481 u80 80),(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4741 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1341,Z5988,Z1341,Z1341⟩,⟨(R (R Z2056 u8 8) u56 56),Z6793,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7703,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z550,(R (R Z4852 u8 8) u72 72),Z550,Z550⟩,⟨(R (R Z1463 u84 84) u124 124),Z6170,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u44 Z2264 44),(R Z7071 u80 80),(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3197⟩,⟨⟨Z750,Z5163,Z750,Z750⟩,⟨(R u93 Z1594 93),Z6366,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u44 Z2453 44),Z7311,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3456⟩⟩,⟨⟨⟨Z182,Z3773,Z182,Z182⟩,⟨Z1138,Z5733,Z1138,Z1138⟩,⟨(R Z1870 u108 108),Z6628,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2754,Z7516,Z2754,Z2754⟩⟩,⟨⟨Z476,(R (R Z4762 u8 8) u72 72),Z476,Z476⟩,⟨Z1359,Z6024,Z1359,Z1359⟩,⟨(R Z2133 u97 97),Z6839,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2965,Z7761,Z2965,Z2965⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4889 u8 8) u72 72),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1490 93),Z6218,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),Z7091,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3261⟩,⟨⟨Z796,(R (R Z5255 u60 60) u124 124),Z796,Z796⟩,⟨(R Z1734 u33 33),Z6412,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2507 113),(R Z7398 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3618,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z979,(R (R Z5451 u60 60) u124 124),Z979,Z979⟩,⟨Z1800,Z6504,Z1800,Z1800⟩,⟨(R u113 Z2554 113),(R Z7438 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z265,Z3854,Z265,Z265⟩,⟨Z1190,Z5797,Z1190,Z1190⟩,⟨Z1960,Z6698,Z1960,Z1960⟩,⟨Z2802,Z7555,Z2802,Z2802⟩⟩,⟨⟨Z504,(R (R Z4802 u8 8) u72 72),Z504,Z504⟩,⟨Z1396,Z6094,Z1396,Z1396⟩,⟨(R u44 Z2193 44),(R Z6944 u80 80),(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R Z3020 u60 60)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5006,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1527 93),Z6282,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2357 109),(R Z7194 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1009 20),Z5531,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u44 Z1826 44),Z6552,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2591 49),(R Z7457 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z300,Z3882,Z300,Z300⟩,⟨(R u93 Z1293 93),Z5956,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1984 39),(R Z6764 u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2871 120),Z7621,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z535,(R (R Z4831 u8 8) u72 72),Z535,Z535⟩,⟨Z1419,Z6138,Z1419,Z1419⟩,⟨(R Z2240 u108 108),Z7010,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3051⟩,⟨⟨Z715,Z5106,Z715,Z715⟩,⟨(R u29 Z1565 29),(R Z6328 u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7259,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3738,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1118 u24 24),(R (R Z5660 u60 60) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1850,Z6596,Z1850,Z1850⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7487 u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4746 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1345,Z5996,Z1345,Z1345⟩,⟨(R u120 Z2073 120),Z6800,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u49 Z2895 49),Z7709,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z556,(R (R Z4858 u8 8) u72 72),Z556,Z556⟩,⟨(R u29 Z1469 29),Z6182,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z7076 u80 80),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,Z3208⟩,⟨⟨(R Z773 u80 80),(R (R Z5184 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1628 u24 24),Z6371,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2482 u108 108),Z7321,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3463⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3795,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1164,(R (R Z5740 u60 60) u124 124),Z1164,Z1164⟩,⟨(R u109 Z1906 109),Z6660,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2762 120),Z7523,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z483,(R (R Z4767 u8 8) u72 72),Z483,Z483⟩,⟨Z1369,Z6050,Z1369,Z1369⟩,⟨(R u44 Z2150 44),Z6847,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2978,Z7785,Z2978,Z2978⟩⟩,⟨⟨(R u44 Z574 44),(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1494 93),Z6232,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),Z7101,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3268⟩,⟨⟨(R u20 Z898 20),(R (R Z5282 u60 60) u124 124),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨Z1749,Z6420,Z1749,Z1749⟩,⟨(R u113 Z2515 113),(R Z7403 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3575,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z5304 u60 60) u124 124),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1755,Z6434,Z1755,Z1755⟩,⟨(R u49 Z2525 49),(R Z7410 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3818,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1172 u24 24),Z5754,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1936,Z6672,Z1936,Z1936⟩,⟨Z2770,Z7534,Z2770,Z2770⟩⟩,⟨⟨Z491,(R (R Z4773 u8 8) u72 72),Z491,Z491⟩,⟨Z1380,Z6068,Z1380,Z1380⟩,⟨Z2171,Z6857,Z2171,Z2171⟩,⟨Z2991,Z7807,Z2991,Z2991⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4934 u60 60) u124 124),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1499 93),Z6252,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),Z7131,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z986 u81 81) u84 84),Z5464,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6518,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2574,(R Z7444 u80 80),Z2574,Z2574⟩⟩,⟨⟨Z282,Z3866,Z282,Z282⟩,⟨(R u120 (R u88 Z1236 88) 120),(R (R Z5814 u60 60) u124 124),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1967,Z6722,Z1967,Z1967⟩,⟨(R u120 Z2815 120),Z7579,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z509,(R (R Z4814 u8 8) u72 72),Z509,Z509⟩,⟨Z1407,(R Z6110 u80 80),Z1407,Z1407⟩,⟨Z2205,Z6953,Z2205,Z2205⟩,Z3038⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5026 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1533 93),(R Z6294 u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2362 109),Z7206,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3688,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,Z6564,Z1831,Z1831⟩,⟨(R u113 Z2612 113),(R Z7465 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z340,(R (R Z4733 u8 8) u72 72),Z340,Z340⟩,⟨Z1322,Z5966,Z1322,Z1322⟩,⟨(R u39 Z1999 39),(R Z6780 u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2877 120),Z7689,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z542,(R (R Z4840 u8 8) u72 72),Z542,Z542⟩,⟨(R u20 Z1430 20),Z6152,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u44 Z2247 44),Z7029,(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z722,(R (R Z5135 u60 60) u124 124),Z722,Z722⟩,⟨(R u93 Z1580 93),(R Z6344 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2412 109),(R Z7298 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1124 88),(R (R Z5695 u60 60) u124 124),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1860,Z6612,Z1860,Z1860⟩,⟨(R u113 Z2719 113),Z7493,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4753 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1352,Z6010,Z1352,Z1352⟩,⟨(R u45 Z2090 45),Z6812,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2927 113),Z7739,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z561,(R (R Z4870 u8 8) u72 72),Z561,Z561⟩,⟨(R u29 Z1483 29),Z6196,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2313 109),Z7082,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3235⟩,⟨⟨Z781,Z5221,Z781,Z781⟩,⟨(R u88 Z1637 88),Z6386,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7356,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z934 u81 81),Z5419,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1761 u97 97),Z6444,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2530 49),(R Z7415 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3825,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1179 88),(R (R Z5771 u60 60) u124 124),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1946,Z6680,Z1946,Z1946⟩,⟨(R u120 Z2774 120),Z7540,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z497,(R (R Z4779 u8 8) u72 72),Z497,Z497⟩,⟨Z1388,Z6080,Z1388,Z1388⟩,⟨(R Z2183 u108 108),Z6876,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2995 u124 124),Z7844,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u44 Z585 44),Z4964,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1504 29),Z6264,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2334 45),Z7151,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z993 20),(R (R Z5491 u60 60) u124 124),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1819,Z6532,Z1819,Z1819⟩,⟨(R u49 Z2578 49),(R Z7449 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z292,Z3875,Z292,Z292⟩,⟨(R u29 Z1255 29),(R (R Z5851 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1972,Z6734,Z1972,Z1972⟩,⟨(R u120 Z2822 120),Z7588,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z518,(R (R Z4819 u8 8) u72 72),Z518,Z518⟩,⟨Z1411,Z6120,Z1411,Z1411⟩,⟨Z2232,Z6965,Z2232,Z2232⟩,Z3044⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5044 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1552,(R Z6308 u80 80),Z1552,Z1552⟩,⟨Z2382,Z7221,Z2382,Z2382⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3725,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),(R (R Z5605 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1835 44),Z6580,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2616 113),(R Z7477 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4738 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1330,Z5978,Z1330,Z1330⟩,⟨(R u39 Z2031 39),(R Z6787 u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 (R u88 Z2882 88) 120),Z7699,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z546,(R (R Z4848 u8 8) u72 72),Z546,Z546⟩,⟨Z1451,Z6160,Z1451,Z1451⟩,⟨(R u44 Z2255 44),Z7067,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3181⟩,⟨⟨Z746,(R (R Z5154 u60 60) u124 124),Z746,Z746⟩,⟨(R u93 Z1591 93),Z6358,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,(R Z7306 u80 80),Z2435,Z2435⟩,Z3452⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3765,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u88 Z1134 88),(R (R Z5714 u60 60) u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1867,Z6622,Z1867,Z1867⟩,⟨Z2742,Z7512,Z2742,Z2742⟩⟩,⟨⟨Z471,(R (R Z4758 u8 8) u72 72),Z471,Z471⟩,⟨Z1356,Z6018,Z1356,Z1356⟩,⟨(R u109 Z2116 109),Z6831,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2942,Z7756,Z2942,Z2942⟩⟩,⟨⟨Z565,(R (R (R (R Z4886 u8 8) u60 60) u72 72) u124 124),Z565,Z565⟩,⟨(R u93 Z1487 93),Z6210,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2317 109),Z7087,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3258⟩,⟨⟨Z789,Z5234,Z789,Z789⟩,⟨(R Z1655 u80 80),Z6406,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2499 49),Z7376,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3614,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z953,Z5434,Z953,Z953⟩,⟨(R u39 Z1770 39),Z6498,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2551 113),(R Z7434 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z247,Z3847,Z247,Z247⟩,⟨(R u88 Z1183 88),(R (R Z5780 u60 60) u124 124),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1954,Z6692,Z1954,Z1954⟩,⟨Z2780,Z7544,Z2780,Z2780⟩⟩,⟨⟨Z501,(R (R Z4799 u8 8) u72 72),Z501,Z501⟩,⟨Z1393,Z6088,Z1393,Z1393⟩,⟨Z2187,(R Z6937 u80 80),Z2187,Z2187⟩,Z2999⟩,⟨⟨Z605,(R (R Z4988 u60 60) u124 124),Z605,Z605⟩,⟨(R u29 Z1508 29),Z6276,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),(R Z7191 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1003 20),(R (R Z5518 u60 60) u124 124),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u44 Z1823 44),Z6546,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2588 49),(R Z7453 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3879,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1286 93),(R (R Z5867 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,Z6748,Z1976,Z1976⟩,⟨(R u120 Z2867 120),Z7599,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z531,(R (R Z4825 u8 8) u72 72),Z531,Z531⟩,⟨(R u20 Z1415 20),Z6132,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2237 u108 108),Z6987,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R Z3048 u124 124)⟩,⟨⟨Z694,(R (R Z5070 u60 60) u124 124),Z694,Z694⟩,⟨(R u29 Z1556 29),(R Z6318 u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2386 45),Z7242,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3732,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,(R (R Z5640 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1845,Z6588,Z1845,Z1845⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7484 u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z406,(R (R Z4742 u8 8) u72 72),Z406,Z406⟩,⟨Z1342,Z5990,Z1342,Z1342⟩,⟨Z2067,Z6795,Z2067,Z2067⟩,⟨(R u120 (R u88 Z2886 88) 120),Z7706,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z551,(R (R Z4854 u8 8) u72 72),Z551,Z551⟩,⟨(R (R Z1464 u84 84) u124 124),Z6172,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R (R u44 Z2265 44) u60 60),(R Z7072 u80 80),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,Z3205⟩,⟨⟨Z767,Z5164,Z767,Z767⟩,⟨(R u93 Z1595 93),Z6368,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u44 Z2454 44),Z7312,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3458⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3774,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1140,(R (R Z5735 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1871,Z6654,Z1871,Z1871⟩,⟨(R Z2755 u56 56),Z7518,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z478,(R (R Z4763 u8 8) u72 72),Z478,Z478⟩,⟨Z1360,Z6028,Z1360,Z1360⟩,⟨Z2136,Z6840,Z2136,Z2136⟩,⟨(R Z2969 u60 60),Z7770,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z570,(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124),Z570,Z570⟩,⟨(R u93 Z1491 93),Z6222,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),Z7092,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3263⟩,⟨⟨Z883,Z5256,Z883,Z883⟩,⟨(R Z1735 u33 33),Z6414,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2508 113),(R Z7400 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3619,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,Z5453,Z980,Z980⟩,⟨Z1801,Z6510,Z1801,Z1801⟩,⟨(R u113 Z2555 113),(R Z7439 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z267,Z3855,Z267,Z267⟩,⟨Z1193,(R (R Z5799 u60 60) u124 124),Z1193,Z1193⟩,⟨Z1961,Z6700,Z1961,Z1961⟩,⟨(R u39 Z2804 39),Z7556,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z505,(R (R Z4804 u8 8) u72 72),Z505,Z505⟩,⟨Z1401,Z6100,Z1401,Z1401⟩,⟨(R u44 Z2196 44),(R Z6945 u80 80),(R u44 Z2196 44),(R u44 Z2196 44)⟩,(R Z3022 u60 60)⟩,⟨⟨(R Z615 u108 108),Z5007,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1529 93),Z6284,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2358 109),(R Z7199 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3320⟩⟩,⟨⟨⟨Z87,Z3677,Z87,Z87⟩,⟨(R (R u20 Z1010 20) u24 24),(R (R Z5539 u60 60) u124 124),(R (R u20 Z1010 20) u24 24),(R (R u20 Z1010 20) u24 24)⟩,⟨(R u44 Z1827 44),Z6556,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2602 113),(R Z7458 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3883,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R Z1304 u81 81),Z5958,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u39 Z1987 39),Z6768,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2872 120),Z7622,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z536,(R (R Z4833 u8 8) u72 72),Z536,Z536⟩,⟨(R u20 Z1421 20),Z6140,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2241,Z7011,Z2241,Z2241⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z718 u80 80),(R (R Z5112 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1566 29),(R Z6330 u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7269,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3739,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1119 u24 24),Z5666,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1851,Z6600,Z1851,Z1851⟩,⟨(R u49 Z2682 49),(R Z7488 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z4748 u8 8) u60 60) u72 72) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,Z5998,Z1347,Z1347⟩,⟨(R (R Z2078 u72 72) u103 103),Z6805,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u49 Z2901 49),Z7722,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z557,(R (R Z4861 u8 8) u72 72),Z557,Z557⟩,⟨(R u29 Z1470 29),Z6184,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2297 45),(R Z7078 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3209⟩,⟨⟨(R Z774 u80 80),(R (R Z5190 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1629,Z6372,Z1629,Z1629⟩,⟨(R (R Z2483 u80 80) u108 108),Z7326,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3464⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z3797,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1167,(R (R Z5744 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u109 Z1917 109),Z6662,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2763 120),Z7525,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z485,(R (R Z4769 u8 8) u72 72),Z485,Z485⟩,⟨Z1370,Z6052,Z1370,Z1370⟩,⟨(R u44 Z2151 44),Z6848,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2979,Z7786,Z2979,Z2979⟩⟩,⟨⟨(R u44 Z575 44),(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1495 93),(R Z6234 u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),Z7119,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3274⟩,⟨⟨(R Z908 u17 17),Z5283,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1750,Z6426,Z1750,Z1750⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7405 u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3543⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29740 ok29740)
