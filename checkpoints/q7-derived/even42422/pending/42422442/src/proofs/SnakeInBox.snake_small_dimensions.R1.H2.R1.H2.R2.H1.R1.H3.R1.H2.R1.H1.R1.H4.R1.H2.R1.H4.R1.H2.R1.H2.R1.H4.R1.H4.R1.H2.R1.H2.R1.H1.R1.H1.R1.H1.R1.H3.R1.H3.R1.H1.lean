import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s32082 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440925) (lf 57349) (lf 57349)) (node (lf 972878684850667668) (lf 7084324435803647606824) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12685058205) (lf 107762072190996) (lf 12685058205) (lf 12685058205)) (node (lf 48934106505241) (lf 8781695115361749106744) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 84122371432583) (lf 3391829) (lf 84122371432583) (lf 84122371432583)) (node (lf 1035927981128999046) (lf 7822320306140008218676) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 126457260597382) (lf 8560172038198548529174) (lf 126457260597382) (lf 126457260597382)) (lf 106390194929471084095537232)) (node (node (lf 81604190059559036492267526) (lf 94567664025616) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015105872015) (lf 82472499068936) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551661581) (lf 127557845188696) (lf 59928551661581) (lf 59928551661581)) (lf 16577847527)) (node (node (lf 6641530511650192507012) (lf 92369446043676) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669479) (lf 9445705818034183798792) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430150867) (lf 9002947947960004640806) (lf 14430150867) (lf 14430150867)) (lf 134705544077493))) (node (node (node (lf 4630618117) (lf 3211559) (lf 4630618117) (lf 4630618117)) (node (lf 1302559) (lf 109962437656616) (lf 1302559) (lf 1302559)) (node (lf 1564855) (lf 108861583835156) (lf 1564855) (lf 1564855)) (node (lf 123709622493385) (lf 9002983993249698086980) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 6198790635083801870468) (lf 3490145) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335497) (lf 112162400469046) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120437257) (lf 140748495257636) (lf 44535120437257) (lf 44535120437257)) (lf 1153045214564942032)) (node (node (lf 44531361898509) (lf 112159850332176) (lf 44531361898509) (lf 44531361898509)) (node (lf 16308953267) (lf 6125057697579801018376) (lf 16308953267) (lf 16308953267)) (node (lf 130306155323533) (lf 7305658340891777351716) (lf 130306155323533) (lf 130306155323533)) (lf 7449976939)) (node (node (lf 100615582834835) (lf 7527136358968959959068) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558569) (lf 127552744914956) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311307530389) (lf 127556503011396) (lf 119311307530389) (lf 119311307530389)) (lf 16577650871))) (node (node (node (lf 1006706695) (lf 3211577) (lf 1006706695) (lf 1006706695)) (node (lf 10773348927599102173188) (lf 7527136367765052981292) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 140750441922748) (lf 90170020102166) (lf 140750441922748) (lf 140750441922748)) (node (lf 1810635) (lf 8781623070961850581072) (lf 1810635) (lf 1810635))) (node (node (lf 15944059559941) (lf 3211639) (lf 15944059559941) (lf 15944059559941)) (node (lf 15772000427) (lf 112163608428616) (lf 15772000427) (lf 15772000427)) (node (lf 119310502125705) (lf 1933420) (lf 119310502125705) (lf 119310502125705)) (lf 7047258149)) (node (node (lf 1204243) (lf 94568200896536) (lf 1204243) (lf 1204243)) (node (lf 134702322573461) (lf 108860778528776) (lf 134702322573461) (lf 134702322573461)) (node (lf 12322920488879407054862) (lf 7969885242734605287460) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 130307430383788)) (node (node (lf 7895918115861830975622) (lf 6420223629252828135454) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973658265) (lf 81373390077966) (lf 101716973658265) (lf 101716973658265)) (node (lf 1761367) (lf 130855843250256) (lf 1761367) (lf 1761367)) (lf 8657838145))) (node (node (node (lf 11208417415) (lf 3342661) (lf 11208417415) (lf 11208417415)) (node (lf 30239724216359) (lf 100067235512366) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026937276964864197) (lf 7674593214670058078230) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 14832803997)) (node (node (lf 112711552868493) (lf 7526974222785304559632) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304812884109) (lf 1835104) (lf 130304812884109) (lf 130304812884109)) (node (lf 8560262142083443769480) (lf 129755526299716) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15369543845)) (node (node (lf 86321931657363) (lf 116558433779736) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772796967) (lf 8707745983091911983112) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436448785) (lf 7231952430489609371686) (lf 5436448785) (lf 5436448785)) (lf 1657395038999380048)) (node (node (lf 10330573011789929414664) (lf 7822284265248361283614) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1548467) (lf 129751902421006) (lf 1548467) (lf 1548467)) (node (lf 118211661586583) (lf 140753461313646) (lf 118211661586583) (lf 118211661586583)) (lf 3244303)))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 1138821) (lf 1138821)) (node (lf 1286173) (lf 94569274638376) (lf 1286173) (lf 1286173)) (node (lf 4362592311) (lf 127553281785876) (lf 4362592311) (lf 4362592311)) (node (lf 53332287234073) (lf 8560181070686570725444) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 110511187370119) (lf 3178841) (lf 110511187370119) (lf 110511187370119)) (node (lf 22542605918217) (lf 112162266251316) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453701) (lf 8707800033984021921814) (lf 44535120453701) (lf 44535120453701)) (lf 12987084341976450662480)) (node (node (lf 96216999387271) (lf 98965710602256) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071961176664260774) (lf 91268592222216) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827939109294114897932) (lf 140751984918616) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16577781927)) (node (node (lf 7822230220957683957892) (lf 94568469331996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505322663) (lf 9003074032256896827400) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430134419) (lf 8707908129171172032550) (lf 14430134419) (lf 14430134419)) (lf 1103514964915290292))) (node (node (node (lf 9463472261) (lf 3326247) (lf 9463472261) (lf 9463472261)) (node (lf 1288081174635470862) (lf 116559507521576) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1581121) (lf 140747421515796) (lf 1581121) (lf 1581121)) (node (lf 1008925627905638600) (lf 8560226107782356140102) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 7379454317793767399558) (lf 3342691) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128105521160357) (lf 1490998) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333810761) (lf 108862791794726) (lf 57730333810761) (lf 57730333810761)) (lf 1594336947366314084)) (node (node (lf 1225023080250851340) (lf 123154966773776) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 29140480991253) (lf 8560027915313891016712) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854109071898132676) (lf 107763145932836) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040943819)) (node (node (lf 118208171548823) (lf 105563585773596) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953542169) (lf 90169349013516) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510599237781) (lf 135253084520516) (lf 121510599237781) (lf 121510599237781)) (lf 17249001695))) (node (node (node (lf 1543626759) (lf 3350935) (lf 1543626759) (lf 1543626759)) (node (lf 125905692598437) (lf 109962706092076) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953868503918762827780) (lf 114359276273686) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 122060556353738) (lf 9003056057440805912656) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 42334217805837) (lf 3449251) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053937981860438154) (lf 123158724870216) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 114912455598217) (lf 2097280) (lf 114912455598217) (lf 114912455598217)) (lf 7852564549)) (node (node (lf 14161191059) (lf 6715425574329711493144) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 129751499767816) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223437) (lf 8707908128071660404772) (lf 6510223437) (lf 6510223437)) (lf 16040911023)) (node (node (lf 7896026205551422750854) (lf 94568603549726) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864792845495992472) (lf 101164599672846) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 65426780905495) (lf 127557845188696) (lf 65426780905495) (lf 65426780905495)) (lf 3219847))) (node (node (node (lf 1122313) (lf 3293511) (lf 1122313) (lf 1122313)) (node (lf 10847144912192706764806) (lf 112161863598126) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1026937276964839556) (lf 114359276273686) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 6510338079)) (node (node (lf 112711552966797) (lf 7084261372214724771856) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062952877763674252) (lf 78074452492296) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 876619) (lf 118760544075846) (lf 876619) (lf 876619)) (lf 7047274567)) (node (node (lf 117108525670547) (lf 1245208) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633159703) (lf 8560181037701221892104) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510223377) (lf 7674728331454972461094) (lf 6510223377) (lf 6510223377)) (lf 16577896691)) (node (node (lf 84122774184073) (lf 7896107270340352737310) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466539) (lf 7674737325460087685134) (lf 1466539) (lf 1466539)) (node (lf 135804116066455) (lf 7674737348549831868472) (lf 135804116066455) (lf 135804116066455)) (lf 3490065)))) (node (node (node (node (lf 1204363) (lf 3490079) (lf 1204363) (lf 1204363)) (node (lf 1279072875734867980) (lf 7084360464600666636328) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 4228309023) (lf 7231862348601457147924) (lf 4228309023) (lf 4228309023)) (node (lf 12691792317210438467608) (lf 7969930296323065118788) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 110510650499205) (lf 3342681) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727112241161) (lf 7896071254737473241142) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852103) (lf 1343524) (lf 48933703852103) (lf 48933703852103)) (lf 141302345490641)) (node (node (lf 6420178585566483398790) (lf 100065222246416) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959233624260750) (lf 108860778528776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871749) (lf 140753058660456) (lf 130305886871749) (lf 130305886871749)) (lf 13282128667113555558440)) (node (node (lf 30238247673875) (lf 6715425576528734748700) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076653869361651925142) (lf 78074720927756) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135158341) (lf 118759604551736) (lf 64327135158341) (lf 64327135158341)) (lf 1684411689229664310))) (node (node (node (lf 10000375941) (lf 3359023) (lf 10000375941) (lf 10000375941)) (node (lf 104464276177038) (lf 95669054717996) (lf 104464276177038) (lf 104464276177038)) (node (lf 1441222253865320508) (lf 8560117993903508357140) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1008925627771322520) (lf 8707836089169320017990) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 9597722763) (lf 3309929) (lf 9597722763) (lf 9597722763)) (node (lf 1044936279962468516) (lf 112163071557696) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912455614661) (lf 129753513033766) (lf 114912455614661) (lf 114912455614661)) (lf 1925351)) (node (node (lf 114908697059469) (lf 85772107743256) (lf 114908697059469) (lf 114908697059469)) (node (lf 33538661720085) (lf 7231871349203642138632) (lf 33538661720085) (lf 33538661720085)) (node (lf 8707854107422429315212) (lf 129753378816036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1941613)) (node (node (lf 100615985488019) (lf 109961632350236) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719541) (lf 108861046964236) (lf 106115288719541) (lf 106115288719541)) (node (lf 121510330671253) (lf 127556637229126) (lf 121510330671253) (lf 121510330671253)) (lf 16577847519))) (node (node (node (lf 4765048839) (lf 3473729) (lf 4765048839) (lf 4765048839)) (node (lf 125906229502117) (lf 116559775957036) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 130851950936086) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510321693) (lf 8707908156658962727000) (lf 6510321693) (lf 6510321693))) (node (node (lf 95118293049483) (lf 3383707) (lf 95118293049483) (lf 95118293049483)) (node (lf 11068532865973856059404) (lf 117661435084876) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107668971721) (lf 118759604551736) (lf 128107668971721) (lf 128107668971721)) (lf 16443580645)) (node (node (lf 945853788350218387) (lf 7084369463003828371480) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702322458773) (lf 140746616209416) (lf 134702322458773) (lf 134702322458773)) (node (lf 663625) (lf 114360350015526) (lf 663625) (lf 663625)) (lf 7449976913)) (node (node (lf 48929945346069) (lf 7084360459103108497438) (lf 48929945346069) (lf 48929945346069)) (node (lf 516157) (lf 118756785979406) (lf 516157) (lf 516157)) (node (lf 135804250415315) (lf 135254426697816) (lf 135804250415315) (lf 135804250415315)) (lf 3449251))) (node (node (node (lf 40133852209157) (lf 3457357) (lf 40133852209157) (lf 40133852209157)) (node (lf 127005338443943) (lf 7084369478396991160372) (lf 127005338443943) (lf 127005338443943)) (node (lf 5839052807) (lf 130851950936086) (lf 5839052807) (lf 5839052807)) (lf 15101321431)) (node (node (lf 7527046286980976582794) (lf 6420223621556246741008) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 61026049777679) (lf 81372987424776) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772246155) (lf 135253218738246) (lf 15772246155) (lf 15772246155)) (lf 7449927719)) (node (node (lf 117108525703317) (lf 7895918118056491204636) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407757334) (lf 7969930263337716285448) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085524113) (lf 7674737338654227218470) (lf 123709085524113) (lf 123709085524113)) (lf 16309182643)) (node (node (lf 119307280507017) (lf 112160789856286) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362575917) (lf 8707836058382994440206) (lf 4362575917) (lf 4362575917)) (node (lf 9076770979996205891734) (lf 7969930289725995352120) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162391)))) (node (node (node (node (lf 2483101701) (lf 3260709) (lf 2483101701) (lf 2483101701)) (node (lf 120956816359564) (lf 100066832859176) (lf 120956816359564) (lf 120956816359564)) (node (lf 12953575583) (lf 7305658332095684329492) (lf 12953575583) (lf 12953575583)) (node (lf 119311441764505) (lf 9002947964452679057476) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 92919001391241) (lf 3375457) (lf 92919001391241) (lf 92919001391241)) (node (lf 57728185999369) (lf 8265042165009354391606) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166964745) (lf 114360215797796) (lf 48933166964745) (lf 48933166964745)) (lf 141302345441489)) (node (node (lf 783713206245908614) (lf 105562780467216) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12282405043) (lf 129751499767816) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323589) (lf 140753461313646) (lf 130306155323589) (lf 130306155323589)) (lf 128108541542568)) (node (node (lf 47832447049751) (lf 7084369465202851627036) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 1146892) (lf 1515577) (lf 1515577)) (node (lf 64327135043605) (lf 140749837434936) (lf 64327135043605) (lf 64327135043605)) (lf 16577880247))) (node (node (node (lf 13221666949) (lf 3391797) (lf 13221666949) (lf 13221666949)) (node (lf 999903581552427150) (lf 98967589650476) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 141300197728441) (lf 7969930269934786052116) (lf 141300197728441) (lf 141300197728441)) (node (lf 680011) (lf 8707908146763358076998) (lf 680011) (lf 680011))) (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 1044936279962452104) (lf 117660629778496) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 119311039013063) (lf 1622086) (lf 119311039013063) (lf 119311039013063)) (lf 1876069)) (node (node (lf 936828446616682632) (lf 6715371531134182948888) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101716973740197) (lf 8707610875103090622472) (lf 101716973740197) (lf 101716973740197)) (node (lf 7449747471) (lf 7305739405685070168100) (lf 7449747471) (lf 7449747471)) (lf 130307833233612)) (node (node (lf 118208171532423) (lf 116558702215196) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719513) (lf 7969885229540465754124) (lf 106115288719513) (lf 106115288719513)) (node (lf 9003002018649834406036) (lf 140750776959046) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140753998954686))) (node (node (node (lf 13355786375) (lf 3178821) (lf 13355786375) (lf 13355786375)) (node (lf 1026915284316102788) (lf 1409068) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 125907571875973) (lf 7305649325995941199894) (lf 125907571875973) (lf 125907571875973)) (lf 15101305045)) (node (node (lf 95117487743109) (lf 6346382602065745772560) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125901) (lf 123159530176596) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443769540) (lf 108864805060676) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15906676933)) (node (node (lf 46732801155093) (lf 105563317338136) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 7305793433487435923464) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 663569) (lf 130853024677926) (lf 663569) (lf 663569)) (lf 8657936489)) (node (node (lf 31337759285257) (lf 7379517371482252951582) (lf 31337759285257) (lf 31337759285257)) (node (lf 516139) (lf 101164599672846) (lf 516139) (lf 516139)) (node (lf 135804250415303) (lf 140753058660456) (lf 135804250415303) (lf 135804250415303)) (lf 3178761))) (node (node (node (lf 40134926082057) (lf 3440975) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 7822284277342989189172) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007083520135) (lf 7969822184643240591382) (lf 127007083520135) (lf 127007083520135)) (lf 14967038111)) (node (node (lf 25840603766799) (lf 8264898028930557345808) (lf 25840603766799) (lf 25840603766799)) (node (lf 11142328850567594819598) (lf 8559955857719852957704) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928820162629) (lf 129756331606096) (lf 59928820162629) (lf 59928820162629)) (lf 16040927463)) (node (node (lf 99516339626117) (lf 6641584557038233780252) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091751) (lf 9445669789237164769288) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159329734800) (lf 7969930279830390702118) (lf 123159329734800) (lf 123159329734800)) (lf 1675403390463148084)) (node (node (lf 119309428007061) (lf 117658348077086) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559221) (lf 90169885884436) (lf 12953559221) (lf 12953559221)) (node (lf 53332287348821) (lf 9002947957855609290808) (lf 53332287348821) (lf 53332287348821)) (lf 3424537))))) (node (node (node (node (node (lf 155653) (lf 3473693) (lf 155653) (lf 155653)) (node (lf 7969822186296669536392) (lf 7379472340983537303592) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12684992669) (lf 108861583835156) (lf 12684992669) (lf 12684992669)) (node (lf 53332287332425) (lf 8781713129760258621496) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 92918464454791) (lf 3424597) (lf 92918464454791) (lf 92918464454791)) (node (lf 1035927981531652230) (lf 8265042163909842763828) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1035945575462789254) (lf 7674737329858134196246) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 12986944728738600517712)) (node (node (lf 87420906365067) (lf 94567664025616) (lf 87420906365067) (lf 87420906365067)) (node (lf 131404458746023) (lf 7305586267904576503816) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114947140) (lf 129756868477016) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040911047)) (node (node (lf 7822122132367603810436) (lf 6641602571436743295004) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669463) (lf 8707908112678497615880) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309199059) (lf 9076734924254977064998) (lf 16309199059) (lf 16309199059)) (lf 134706416615636))) (node (node (node (lf 2483200005) (lf 3227943) (lf 2483200005) (lf 2483200005)) (node (lf 1288063580368977934) (lf 109962437656616) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12819226783) (lf 114359142055956) (lf 12819226783) (lf 12819226783)) (node (lf 123709622493337) (lf 9445705851019532632132) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 7379382255801213173892) (lf 3514795) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160359) (lf 116560447045686) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745221) (lf 1359910) (lf 57730333745221) (lf 57730333745221)) (lf 1153045214564909264)) (node (node (lf 44531361898505) (lf 116557896908816) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308920467) (lf 90169080578056) (lf 16308920467) (lf 16308920467)) (node (lf 130306960629957) (lf 8560036937906308562980) (lf 130306960629957) (lf 130306960629957)) (lf 16040960235)) (node (node (lf 118207768879251) (lf 7822284264148849655836) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558553) (lf 129751768203276) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704470319301) (lf 129755526299716) (lf 134704470319301) (lf 134704470319301)) (lf 135805189939383))) (node (node (node (lf 1543577607) (lf 3277113) (lf 1543577607) (lf 1543577607)) (node (lf 10773348927599370608644) (lf 7822284272944942678060) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 140750441922744) (lf 1228822) (lf 140750441922744) (lf 140750441922744)) (node (lf 1827027) (lf 9002983999846767853648) (lf 1827027) (lf 1827027))) (node (node (lf 24740957921293) (lf 3252619) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745452171) (lf 116561655005256) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147913) (lf 1949806) (lf 128106595147913) (lf 128106595147913)) (lf 7852630117)) (node (node (lf 1543675923) (lf 6641611576436974796824) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 114358336749576) (lf 103916265447589) (lf 103916265447589)) (node (lf 12322920488879407022094) (lf 8560181053094384680996) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 1957999)) (node (node (lf 7896026205551489900690) (lf 92369580261406) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288604825) (lf 7674521152677973508110) (lf 106115288604825) (lf 106115288604825)) (node (lf 65426915254343) (lf 134154378182736) (lf 65426915254343) (lf 65426915254343)) (lf 17248821441))) (node (node (node (lf 13355901063) (lf 3162439) (lf 13355901063) (lf 13355901063)) (node (lf 10846928735012546469894) (lf 105564793733166) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 954875284611965060) (lf 8560036930209727168534) (lf 954875284611965060) (lf 954875284611965060)) (lf 14832738461)) (node (node (lf 95118293049477) (lf 85771570872336) (lf 95118293049477) (lf 95118293049477)) (node (lf 846771849111306380) (lf 76974940848136) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560262142083443753096) (lf 134153572876356) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9003074085041038983332)) (node (node (lf 99516071190675) (lf 116558433779736) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772698647) (lf 9002893888271801679880) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510223433) (lf 7674674288259443916838) (lf 6510223433) (lf 6510223433)) (lf 1657395038999347280)) (node (node (lf 10330573028832560988180) (lf 7896071241543333707806) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548459) (lf 135249460641806) (lf 1548459) (lf 1548459)) (node (lf 135804116164759) (lf 7305793459875714990136) (lf 135804116164759) (lf 135804116164759)) (lf 3375377)))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 1204357) (lf 1204357)) (node (lf 1279055281468375052) (lf 95668786282536) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4362592303) (lf 129752305074196) (lf 4362592303) (lf 4362592303)) (node (lf 103971162662587912732344344) (lf 8707755023276515573828) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 110512261111943) (lf 3211609) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727112241189) (lf 116560312827956) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166964805) (lf 9076734915458884042774) (lf 48933166964805) (lf 48933166964805)) (lf 12987084341976316444752)) (node (node (lf 96217938927759) (lf 98965710602256) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071952929991475342) (lf 1114120) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912724082885) (lf 129757942218856) (lf 114912724082885) (lf 114912724082885)) (lf 15503777959)) (node (node (lf 7822230220957885309060) (lf 7822203199355556839452) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135801968320663) (lf 9445795890026731372552) (lf 135801968320663) (lf 135801968320663)) (node (lf 16309182611) (lf 107764488110136) (lf 16309182611) (lf 16309182611)) (lf 134705476960436))) (node (node (node (lf 10000343173) (lf 3391789) (lf 10000343173) (lf 10000343173)) (node (lf 10551960982613777367054) (lf 117659019165736) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1441187619047702584) (lf 7231952420594004721684) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1008925627905638552) (lf 8707800060372300988486) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 7379454317793767399556) (lf 3178857) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104447385737) (lf 8265042170506912530496) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933703852041) (lf 114360350015526) (lf 48933703852041) (lf 48933703852041)) (lf 1892581)) (node (node (lf 1225023080250851336) (lf 1179664) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 31339638464533) (lf 8707601867903835865096) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117504253868195217548) (lf 108862657576996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040943787)) (node (node (lf 100615582834823) (lf 7527172387765978988572) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339638497305) (lf 91268860657676) (lf 31339638497305) (lf 31339638497305)) (node (lf 134704738771141) (lf 140750642741316) (lf 134704738771141) (lf 134704738771141)) (lf 17249001663))) (node (node (node (lf 2617368583) (lf 3375425) (lf 2617368583) (lf 2617368583)) (node (lf 99517145063557) (lf 112161729380396) (lf 99517145063557) (lf 99517145063557)) (node (lf 11953940561512800755716) (lf 118757322850326) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1810525) (lf 8781713142954398154832) (lf 1810525) (lf 1810525))) (node (node (lf 86321394720907) (lf 3187075) (lf 86321394720907) (lf 86321394720907)) (node (lf 1417261) (lf 1638472) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 107764488110136) (lf 128107668906181) (lf 128107668906181)) (lf 7852564517)) (node (node (lf 12013723795) (lf 7084360455804573614104) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 130851011411976) (lf 134702591025317) (lf 134702591025317)) (node (lf 663629) (lf 101166210285606) (lf 663629) (lf 663629)) (lf 131407344877742)) (node (node (lf 1253401) (lf 94568603549726) (lf 1253401) (lf 1253401)) (node (lf 833265998702641304) (lf 107761669537806) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 103366625961301253300994070) (lf 129756868477016) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3260675))) (node (node (node (lf 13745036271623) (lf 3342663) (lf 13745036271623) (lf 13745036271623)) (node (lf 10847144912193109417990) (lf 117659421818926) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1630279) (lf 118757322850326) (lf 1630279) (lf 1630279)) (lf 778327)) (node (node (lf 6346382602072256233604) (lf 86871082516496) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 6124958618387998687240) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 614411) (lf 127556637229126) (lf 614411) (lf 614411)) (lf 7047274535)) (node (node (lf 117110136283283) (lf 7084261378811794538524) (lf 117110136283283) (lf 117110136283283)) (node (lf 93694038668630720082395158) (lf 8707754990291166740488) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709085556937) (lf 8560172046994641551398) (lf 123709085556937) (lf 123709085556937)) (lf 16443662547)) (node (node (lf 101715094462613) (lf 109961766567966) (lf 101715094462613) (lf 101715094462613)) (node (lf 104466222563498) (lf 8707800029585975410702) (lf 104466222563498) (lf 104466222563498)) (node (lf 9076798002144061571270) (lf 7969885253729721565240) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3522833)))) (node (node (node (node (lf 80273610948740) (lf 3522847) (lf 80273610948740) (lf 80273610948740)) (node (lf 103914386137229) (lf 7822230227550390878248) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228243487) (lf 7969732111551181389844) (lf 4228243487) (lf 4228243487)) (node (lf 12691792317210304249880) (lf 8560226106682844512324) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 92919001325701) (lf 3359067) (lf 92919001325701) (lf 92919001325701)) (node (lf 31338833158153) (lf 105565330604086) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874311) (lf 101166076067876) (lf 57729796874311) (lf 57729796874311)) (lf 123709890961617)) (node (node (lf 711647915559436422) (lf 7527136352371890192400) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3691421747) (lf 114358336749576) (lf 3691421747) (lf 3691421747)) (node (lf 112713566560397) (lf 134156257230956) (lf 112713566560397) (lf 112713566560397)) (lf 128108608430249)) (node (node (lf 30238650343447) (lf 7379508363183486566428) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 81373255860236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327403610181) (lf 127555697705016) (lf 64327403610181) (lf 64327403610181)) (lf 13798700558169410289718))) (node (node (node (lf 11074117765) (lf 3457327) (lf 11074117765) (lf 11074117765)) (node (lf 122056462221454) (lf 95669054717996) (lf 122056462221454) (lf 122056462221454)) (node (lf 1441222253865320504) (lf 7674737328758622568468) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 778333) (lf 8781623065464292442182) (lf 778333) (lf 778333))) (node (node (lf 11476770955) (lf 3285391) (lf 11476770955) (lf 11476770955)) (node (lf 1044928033423917192) (lf 112163071557696) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119310502125765) (lf 134151559610406) (lf 119310502125765) (lf 119310502125765)) (lf 1990887)) (node (node (lf 114908697059465) (lf 86871619387416) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987297813) (lf 7305658325498614562824) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898083468) (lf 130852890460196) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7315497005)) (node (node (lf 118208171532435) (lf 112160655638556) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107974313) (lf 127552744914956) (lf 101717107974313) (lf 101717107974313)) (node (lf 134704470204565) (lf 129755660517446) (lf 134704470204565) (lf 134704470204565)) (lf 16577847487))) (node (node (node (lf 9597689991) (lf 3506497) (lf 9597689991) (lf 9597689991)) (node (lf 125906229436549) (lf 117659287601196) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840344261) (lf 135249997512726) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241820749) (lf 8781713147352444665944) (lf 6241820749) (lf 6241820749))) (node (node (lf 112710479093899) (lf 6198790635077291409424) (lf 112710479093899) (lf 112710479093899)) (node (lf 11068532865973856010252) (lf 123158993305676) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119311039013001) (lf 127555697705016) (lf 119311039013001) (lf 119311039013001)) (lf 15638241477)) (node (node (lf 1220629) (lf 7822239225953552613400) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 7305739390291907379208) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436416017) (lf 118758396592166) (lf 5436416017) (lf 5436416017)) (lf 8657952873)) (node (node (lf 31337759301641) (lf 7896017198347805163550) (lf 31337759301641) (lf 31337759301641)) (node (lf 499763) (lf 127552879132686) (lf 499763) (lf 499763)) (node (lf 119311441748119) (lf 140751984918616) (lf 119311441748119) (lf 119311441748119)) (lf 3482023))) (node (node (node (lf 22541666230281) (lf 3490125) (lf 22541666230281) (lf 22541666230281)) (node (lf 100616656707719) (lf 7896026217641687826484) (lf 100616656707719) (lf 100616656707719)) (node (lf 12027736550504451858438) (lf 140747555733526) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 1843423)) (node (node (lf 7527046286980775231620) (lf 6715371526736136437776) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11142112669538808283150) (lf 81372987424776) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128656552321162) (lf 140750776959046) (lf 128656552321162) (lf 128656552321162)) (lf 7986798663)) (node (node (lf 99516071190661) (lf 86871887822876) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957927) (lf 8560226073697495678984) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159329734856) (lf 7969885243834116915238) (lf 123159329734856) (lf 123159329734856)) (lf 1108019665060905138)) (node (node (lf 119309428007063) (lf 116558836432926) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362575901) (lf 82473304375316) (lf 4362575901) (lf 4362575901)) (node (lf 9076798002144061472918) (lf 8560226100085774745656) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3277079)))) (node (node (node (node (lf 4630585349) (lf 3309861) (lf 4630585349) (lf 4630585349)) (node (lf 120958896808084) (lf 100066832859176) (lf 120958896808084) (lf 120958896808084)) (node (lf 1581247) (lf 8560036929110215540756) (lf 1581247) (lf 1581247)) (node (lf 123709622509769) (lf 9445669822222513602628) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 110511187435657) (lf 3408225) (lf 110511187435657) (lf 110511187435657)) (node (lf 101716168335525) (lf 109963377180726) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259986953) (lf 118758262374436) (lf 57729259986953) (lf 57729259986953)) (lf 9445746397716005191888)) (node (node (lf 783713206178758790) (lf 7527172381168909221904) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12148170899) (lf 130851011411976) (lf 12148170899) (lf 12148170899)) (node (lf 114912724033677) (lf 91270471270436) (lf 114912724033677) (lf 114912724033677)) (lf 1049465172316979368)) (node (node (lf 84023517438318590189256710) (lf 7896026204447548293148) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737953558581) (lf 107761535320076) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762089264516544363790356) (lf 108864805060676) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 135805995245751))) (node (node (node (lf 13221798021) (lf 3424565) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 7084369473998944649260) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 8560226080294565445652) (lf 106115624304824) (lf 106115624304824)) (node (lf 1558297154291384394) (lf 9003056051943247773766) (lf 1558297154291384394) (lf 1558297154291384394))) (node (node (lf 13624500363) (lf 3195253) (lf 13624500363) (lf 13624500363)) (node (lf 3154485291) (lf 117660629778496) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035271) (lf 1704016) (lf 128107132035271) (lf 128107132035271)) (lf 7315726437)) (node (node (lf 114358941237388) (lf 7084306412609045069848) (lf 114358941237388) (lf 114358941237388)) (node (lf 101716973740181) (lf 9002758780282980319240) (lf 101716973740181) (lf 101716973740181)) (node (lf 7449665551) (lf 8560118002699601379364) (lf 7449665551) (lf 7449665551)) (lf 130307833233580)) (node (node (lf 118209782210711) (lf 117658213859356) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107875993) (lf 8560181039900245147660) (lf 101717107875993) (lf 101717107875993)) (node (lf 9002984002601856041108) (lf 118761215164496) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140753462083774))) (node (node (node (lf 10134610055) (lf 3195205) (lf 10134610055) (lf 10134610055)) (node (lf 1026919682362613892) (lf 98967723868206) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 125908377247941) (lf 91269531746326) (lf 125908377247941) (lf 125908377247941)) (lf 15101305037)) (node (node (lf 112709673787525) (lf 6641530507245635469328) (lf 112709673787525) (lf 112709673787525)) (node (lf 103915460010125) (lf 1736788) (lf 103915460010125) (lf 103915460010125)) (node (lf 7969930299079227113608) (lf 114362363281476) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906676901)) (node (node (lf 46732801187861) (lf 7822320290746845429784) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 7674728314962298044424) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5436448841) (lf 134151559610406) (lf 5436448841) (lf 5436448841)) (lf 7315726417)) (node (node (lf 48929945329673) (lf 100066161770526) (lf 48929945329673) (lf 48929945329673)) (node (lf 417835) (lf 107761669537806) (lf 417835) (lf 417835)) (node (lf 119311441649815) (lf 130857722298476) (lf 119311441649815) (lf 119311441649815)) (lf 3211529))) (node (node (node (lf 79790579942186610048679940) (lf 3457359) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 819750800968704134) (lf 7896071253637961613364) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 127008023044231) (lf 9076626829067826954262) (lf 127008023044231) (lf 127008023044231)) (lf 1826975)) (node (node (lf 2080514063) (lf 92368640737296) (lf 2080514063) (lf 2080514063)) (node (lf 96218744414351) (lf 8707529810309797806088) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 130855843250256) (lf 44535388872717) (lf 44535388872717)) (lf 16577798375)) (node (node (lf 117108525670533) (lf 7527028272577902870556) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015777091735) (lf 8560262102494514708488) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159329702032) (lf 8560226090190170095654) (lf 123159329702032) (lf 123159329702032)) (lf 13724904574675183108148)) (node (node (lf 119309428007049) (lf 123155906297886) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953559213) (lf 91269397528596) (lf 12953559213) (lf 12953559213)) (node (lf 48934106603545) (lf 9076734934150581715000) (lf 48934106603545) (lf 48934106603545)) (lf 3490073))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3490077) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 972878684850667656) (lf 7527046293573482151976) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 864795044384964764) (lf 114359142055956) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 53332287332377) (lf 7674737355146901635140) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 110510650499207) (lf 3359063) (lf 110510650499207) (lf 110510650499207)) (node (lf 1384489) (lf 109963242962996) (lf 1384489) (lf 1384489)) (node (lf 126458200121478) (lf 7969885235038023893014) (lf 126458200121478) (lf 126458200121478)) (lf 12987084341976450695256)) (node (node (lf 96216999387275) (lf 95667175669776) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384938639) (lf 8707538817509052563464) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827885064449117683724) (lf 130856380121176) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16040911015)) (node (node (lf 7822230220957885309074) (lf 7084324429206577840156) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135801968418983) (lf 9003056017858387312648) (lf 135801968418983) (lf 135801968418983)) (node (lf 14295916691) (lf 8560262118987189125158) (lf 14295916691) (lf 14295916691)) (lf 134706416615604))) (node (node (node (lf 4630683653) (lf 3260711) (lf 4630683653) (lf 4630683653)) (node (lf 1288081172555022350) (lf 112161460944936) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1564847) (lf 118757188632596) (lf 1564847) (lf 1564847)) (node (lf 119311307448473) (lf 8707908145663846449220) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 7379454313395251101828) (lf 3539297) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 117659958689846) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166948361) (lf 101166210285606) (lf 48933166948361) (lf 48933166948361)) (lf 1153045214430691536)) (node (node (lf 44531361882121) (lf 116557896908816) (lf 44531361882121) (lf 44531361882121)) (node (lf 1089971177462849682) (lf 6789140484234552836104) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 121509793800333) (lf 8707610890496253411364) (lf 121509793800333) (lf 121509793800333)) (lf 15906726091)) (node (node (lf 87421443301511) (lf 7896071240443822080028) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772715033) (lf 140746884644876) (lf 31339772715033) (lf 31339772715033)) (node (lf 117112149942421) (lf 130855037943876) (lf 117112149942421) (lf 117112149942421)) (lf 1112522164304265398))) (node (node (node (lf 2617319431) (lf 3473723) (lf 2617319431) (lf 2617319431)) (node (lf 99517413531813) (lf 105564659515436) (lf 99517413531813) (lf 99517413531813)) (node (lf 140750441906360) (lf 101165136543766) (lf 140750441906360) (lf 140750441906360)) (node (lf 1827019) (lf 9445705857616602398800) (lf 1827019) (lf 1827019))) (node (node (lf 42333143965709) (lf 3277175) (lf 42333143965709) (lf 42333143965709)) (node (lf 15772016811) (lf 116561655005256) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013061) (lf 1998964) (lf 119311039013061) (lf 119311039013061)) (lf 7315693637)) (node (node (lf 10134659219) (lf 95667712540696) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 118756383326216) (lf 103916265447573) (lf 103916265447573)) (node (lf 1712209) (lf 8560262117887677497380) (lf 1712209) (lf 1712209)) (lf 909359)) (node (node (lf 7896026202252887867526) (lf 92369580261406) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7084382990303170461848) (lf 7969669057857863204878) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 48934106488855) (lf 135253889826896) (lf 48934106488855) (lf 48934106488855)) (lf 17248813248))) (node (node (node (lf 13356032135) (lf 3211591) (lf 13356032135) (lf 13356032135)) (node (lf 10847144912193109426215) (lf 105564793733166) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1026932878649892996) (lf 101165136543766) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 6510338135)) (node (node (lf 112710479093893) (lf 85771570872336) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062952877763674276) (lf 76974940848136) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663051) (lf 140750642741316) (lf 1663051) (lf 1663051)) (lf 7449944167)) (node (node (lf 117108257235091) (lf 117657945423896) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424767508519) (lf 7674737322161552801800) (lf 65424767508519) (lf 65424767508519)) (node (lf 53331750363153) (lf 8560118003799113007142) (lf 53331750363153) (lf 53331750363153)) (lf 1990771)) (node (node (lf 10330573028832560988168) (lf 105563719991326) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564851) (lf 7674674275065304383502) (lf 1564851) (lf 1564851)) (node (lf 135804653068487) (lf 7674728341350577111096) (lf 135804653068487) (lf 135804653068487)) (lf 3408145)))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 1138823) (lf 1138823)) (node (lf 1279072873654419468) (lf 95668786282536) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4362592287) (lf 134150351650836) (lf 4362592287) (lf 4362592287)) (node (lf 12691792317210438565912) (lf 9002902928456405270596) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 84122371432581) (lf 3277145) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833174537) (lf 117659824472116) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259987013) (lf 8707836062781040951318) (lf 57729259987013) (lf 57729259987013)) (lf 123710025179345)) (node (node (lf 96217938911371) (lf 7084369458605781860368) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071961176664260750) (lf 101164197019656) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306155323595) (lf 130857453863016) (lf 130306155323595) (lf 130306155323595)) (lf 1908841)) (node (node (lf 1237015) (lf 95667980976156) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 9445804897225986129928) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1089988771796639890) (lf 108863999754296) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 2023543))) (node (node (node (lf 11074084997) (lf 3457325) (lf 11074084997) (lf 11074084997)) (node (lf 105014031999119) (lf 1376296) (lf 105014031999119) (lf 105014031999119)) (node (lf 11806492703664705601592) (lf 7305739396888977145876) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 977398781112287384) (lf 9445669823322025230406) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 1006739467) (lf 3211625) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160329) (lf 109964048269376) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874249) (lf 118758396592166) (lf 57729796874249) (lf 57729796874249)) (lf 1925349)) (node (node (lf 1225023080250834952) (lf 7379400274593406222360) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 64325255864357) (lf 91268592222216) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707800064226900869260) (lf 118758262374436) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15772246187)) (node (node (lf 118207768879239) (lf 7822320292945868685340) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953443865) (lf 7231871351402665394188) (lf 35737953443865) (lf 35737953443865)) (node (lf 119311307415701) (lf 114362497499206) (lf 119311307415701) (lf 119311307415701)) (lf 17248936159))) (node (node (node (lf 2617434119) (lf 3408193) (lf 2617434119) (lf 2617434119)) (node (lf 125906229469349) (lf 112161729380396) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953940565910847266820) (lf 127553416003606) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 6510321749) (lf 9003074071839315427408) (lf 6510321749) (lf 6510321749))) (node (node (lf 95117487743115) (lf 3219847) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403915789) (lf 116561923440716) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502109321) (lf 108863999754296) (lf 119310502109321) (lf 119310502109321)) (lf 6778560549)) (node (node (lf 14161207443) (lf 7379508360984463310872) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 134149546344456) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436448785) (lf 107763280150566) (lf 5436448785) (lf 5436448785)) (lf 7449976937)) (node (node (lf 13745439023113) (lf 95668115193886) (lf 13745439023113) (lf 13745439023113)) (node (lf 864792845495894168) (lf 108861181181966) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 103367511432038939215151126) (lf 130856380121176) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293443))) (node (node (node (lf 40133852209159) (lf 3375437) (lf 40133852209159) (lf 40133852209159)) (node (lf 100617059377319) (lf 123156980039726) (lf 100617059377319) (lf 100617059377319)) (node (lf 5839069255) (lf 127553416003606) (lf 5839069255) (lf 5839069255)) (lf 6376054815)) (node (node (lf 7526974222789667537028) (lf 86871082516496) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062952877763625100) (lf 78074452492296) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15772262603) (lf 129755660517446) (lf 15772262603) (lf 15772262603)) (lf 7986864231)) (node (node (lf 86321931657349) (lf 7526983236581629083676) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855638) (lf 9002902895471056437256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912724066449) (lf 9002893904764476096550) (lf 114912724066449) (lf 114912724066449)) (lf 16577880275)) (node (node (lf 119307280507029) (lf 109961766567966) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548349) (lf 8781587005880947834894) (lf 1548349) (lf 1548349)) (node (lf 8191327264458147414166) (lf 8560181064089500958776) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195157)))) (node (node (node (node (lf 1089541) (lf 3178789) (lf 1089541) (lf 1089541)) (node (lf 121506572181645) (lf 98967321215016) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575607) (lf 8560027921910960783380) (lf 12953575607) (lf 12953575607)) (node (lf 123709622509781) (lf 8707800059272789360708) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 110511187370117) (lf 3391835) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728185999397) (lf 105565330604086) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120453641) (lf 107763145932836) (lf 44535120453641) (lf 44535120453641)) (lf 141302345474265)) (node (node (lf 783705509597364358) (lf 7822284257551779889168) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3691405331) (lf 118756383326216) (lf 3691405331) (lf 3691405331)) (node (lf 130305886871693) (lf 135255768875116) (lf 130305886871693) (lf 130305886871693)) (lf 128108474212521)) (node (node (lf 47830836387863) (lf 98966515908636) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651826838) (lf 82472767504396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972254741) (lf 129754720993336) (lf 48933972254741) (lf 48933972254741)) (lf 13798700558169410289718))) (node (node (node (lf 13221601413) (lf 3506479) (lf 13221601413) (lf 13221601413)) (node (lf 122058542669974) (lf 7084360466799689891884) (lf 122058542669974) (lf 122058542669974)) (node (lf 1441222253865304120) (lf 7969885233938512265236) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 761931) (lf 9002983994349209714758) (lf 761931) (lf 761931))) (node (node (lf 13624254603) (lf 3375473) (lf 13624254603) (lf 13624254603)) (node (lf 8560118005452542083208) (lf 116561118134336) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147973) (lf 1507384) (lf 128106595147973) (lf 128106595147973)) (lf 1990891)) (node (node (lf 114908697043081) (lf 86871619387416) (lf 114908697043081) (lf 114908697043081)) (node (lf 93089501971846011145191444) (lf 7674593206973476683784) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7449747527) (lf 134151425392676) (lf 7449747527) (lf 7449747527)) (lf 130307900154029)) (node (node (lf 118209782145171) (lf 112160655638556) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107974297) (lf 129751768203276) (lf 101717107974297) (lf 101717107974297)) (node (lf 9003002018649834406084) (lf 130855172161606) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140753999085790))) (node (node (node (lf 10134560903) (lf 3522881) (lf 10134560903) (lf 10134560903)) (node (lf 810742502202318980) (lf 123156845821996) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 112713432342661) (lf 140747555733526) (lf 112713432342661) (lf 112713432342661)) (node (lf 6241820701) (lf 9003074076237361938520) (lf 6241820701) (lf 6241820701))) (node (node (lf 112711552835723) (lf 83572547584016) (lf 112711552835723) (lf 112711552835723)) (node (lf 95119232770189) (lf 1671244) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035209) (lf 130854232637496) (lf 128107132035209) (lf 128107132035209)) (lf 15638241445)) (node (node (lf 29139004497941) (lf 100065759117336) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759972) (lf 7674674271766769500168) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 794705) (lf 127554489745446) (lf 794705) (lf 794705)) (lf 7449944145)) (node (node (lf 48929945346057) (lf 98966650126366) (lf 48929945346057) (lf 48929945346057)) (node (lf 499755) (lf 90169483231246) (lf 499755) (lf 499755)) (node (lf 122610110881991) (lf 129757942218856) (lf 122610110881991) (lf 122610110881991)) (lf 3514795))) (node (node (node (lf 40133852274697) (lf 3539277) (lf 40133852274697) (lf 40133852274697)) (node (lf 127005875314855) (lf 100067638165556) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023060679) (lf 7305739397988488773654) (lf 127008023060679) (lf 127008023060679)) (lf 15101321375)) (node (node (lf 7527046286980976582788) (lf 7379454313390888255504) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11142328842320922066958) (lf 7305577260705321746440) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1679437) (lf 118761215164496) (lf 1679437) (lf 1679437)) (lf 7986798631)) (node (node (lf 117108257235077) (lf 86871887822876) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957911) (lf 8707800026287440527368) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008921229187940496) (lf 8560181054193896308774) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2007157)) (node (node (lf 101715094446217) (lf 116558836432926) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094074909) (lf 82473304375316) (lf 4094074909) (lf 4094074909)) (node (lf 9076798001593970114710) (lf 8707800052675719594040) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326231)))) (node (node (node (node (lf 1409392645) (lf 3326245) (lf 1409392645) (lf 1409392645)) (node (lf 120958896808076) (lf 105564391079976) (lf 120958896808076) (lf 120958896808076)) (node (lf 12819292335) (lf 101165002326036) (lf 12819292335) (lf 12819292335)) (node (lf 123709622509721) (lf 8560262135479863541828) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 110512261177481) (lf 3440993) (lf 110512261177481) (lf 110512261177481)) (node (lf 92919941079177) (lf 109963377180726) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933703852101) (lf 127554355527716) (lf 48933703852101) (lf 48933703852101)) (lf 1013431976714764496)) (node (node (lf 1187857) (lf 109960827043856) (lf 1187857) (lf 1187857)) (node (lf 16308936883) (lf 134149546344456) (lf 16308936883) (lf 16308936883)) (node (lf 130306960662733) (lf 6789149506826970382372) (lf 130306960662733) (lf 130306960662733)) (lf 128108541313192)) (node (node (lf 84023517546404981246148614) (lf 100066027552796) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772813353) (lf 108861046964236) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311307530437) (lf 114362363281476) (lf 119311307530437) (lf 119311307530437)) (lf 16577781975))) (node (node (node (lf 7231862348606289805445) (lf 3359031) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140078370853) (lf 100067101294636) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151800) (lf 8707800032884510294036) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1827037) (lf 8560262142076933308496) (lf 1827037) (lf 1827037))) (node (node (lf 909820592747806859) (lf 3277173) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11745468587) (lf 123158187999296) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614601) (lf 1769560) (lf 114912455614601) (lf 114912455614601)) (lf 7852597349)) (node (node (lf 114358941237384) (lf 92369177608216) (lf 114358941237384) (lf 114358941237384)) (node (lf 134702591025331) (lf 101164197019656) (lf 134702591025331) (lf 134702591025331)) (node (lf 12322920488879407054918) (lf 7305793448880598712356) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 1067481769849749676)) (node (node (lf 118209782145159) (lf 117658213859356) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288703145) (lf 8707800028486463782924) (lf 106115288703145) (lf 106115288703145)) (node (lf 9003002017000365523092) (lf 127557308317776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 135255903944894))) (node (node (node (lf 11208351879) (lf 3260741) (lf 11208351879) (lf 11208351879)) (node (lf 1026919682631049348) (lf 98967723868206) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 117111747289221) (lf 7231871356900223533078) (lf 117111747289221) (lf 117111747289221)) (lf 15101304989)) (node (node (lf 95118293082253) (lf 7084252365015470014480) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304812884133) (lf 123159664394326) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560226109437932765320) (lf 118760409858116) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16443547845)) (node (node (lf 83418980732527781374738436) (lf 109961363914776) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424645268) (lf 7969876220142187741192) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510223437) (lf 135251071254566) (lf 6510223437) (lf 6510223437)) (lf 8657936465)) (node (node (lf 48932092846101) (lf 100066161770526) (lf 48932092846101) (lf 48932092846101)) (node (lf 1414164371881738282) (lf 108861181181966) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 135804250415255) (lf 140753327095916) (lf 135804250415255) (lf 135804250415255)) (lf 3293449))) (node (node (node (lf 79791760605864921497911300) (lf 3490127) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035927981531660455) (lf 105565196386356) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 126458200129735) (lf 7305793441184017317910) (lf 126458200129735) (lf 126458200129735)) (lf 1843297)) (node (node (lf 3154255887) (lf 92368640737296) (lf 3154255887) (lf 3154255887)) (node (lf 131403384971431) (lf 82472499068936) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162573) (lf 134154378182736) (lf 59928820162573) (lf 59928820162573)) (lf 15638257863)) (node (node (lf 117110136348821) (lf 7822176177757792567324) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802505339063) (lf 8707836055084459556872) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728595) (lf 8707800042780114944038) (lf 1728595) (lf 1728595)) (lf 1675403389523623988)) (node (node (lf 828746454143238280) (lf 1294366) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559197) (lf 1212436) (lf 12953559197) (lf 12953559197)) (node (lf 53332287348809) (lf 9076770962947600744504) (lf 53332287348809) (lf 53332287348809)) (lf 3375389))))) (node (node (node (node (node (lf 1106053) (lf 3522845) (lf 1106053) (lf 1106053)) (node (lf 972878684850651272) (lf 94569274638376) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564735) (lf 118757188632596) (lf 1564735) (lf 1564735)) (node (lf 48933972287513) (lf 7969885260326791331908) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 92919001325703) (lf 3424599) (lf 92919001325703) (lf 92919001325703)) (node (lf 31338833174565) (lf 112162266251316) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 8560181045397803286550) (lf 1646665) (lf 1646665)) (lf 12987084341976450695248)) (node (node (lf 87420906365063) (lf 7084360451406527102992) (lf 87420906365063) (lf 87420906365063)) (node (lf 855780147877691534) (lf 90169080578056) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939109294114947084) (lf 134154915053656) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16577781959)) (node (node (lf 7822230218758660702340) (lf 94568469331996) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135801968418967) (lf 8781713103371979554824) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309215443) (lf 8707836071577133973542) (lf 16309215443) (lf 16309215443)) (lf 134706416484532))) (node (node (node (lf 4630814725) (lf 3309863) (lf 4630814725) (lf 4630814725)) (node (lf 1288081174635470870) (lf 112161460944936) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1564831) (lf 127553281785876) (lf 1564831) (lf 1564831)) (node (lf 123709622395033) (lf 7969930297422576746566) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 7379454317793297612932) (lf 3309923) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716168319113) (lf 123157516910646) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 107763280150566) (lf 57729259970569) (lf 57729259970569)) (lf 942181)) (node (node (lf 10035389073414974177288) (lf 117657408552976) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1482805) (lf 7305649318299359805448) (lf 1482805) (lf 1482805)) (node (lf 130305886822541) (lf 101166076067876) (lf 130305886822541) (lf 130305886822541)) (lf 15906726059)) (node (node (lf 100615985504407) (lf 105563585773596) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953542185) (lf 6125057699778824273932) (lf 35737953542185) (lf 35737953542185)) (node (lf 134705007239381) (lf 134153572876356) (lf 134705007239381) (lf 134705007239381)) (lf 17249001711))) (node (node (node (lf 4764803079) (lf 3506491) (lf 4764803079) (lf 4764803079)) (node (lf 95119098552453) (lf 105564659515436) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953940565911115726917) (lf 108861718052886) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1728715) (lf 8707908152260916215888) (lf 1728715) (lf 1728715))) (node (node (lf 42334217707533) (lf 3342711) (lf 42334217707533) (lf 42334217707533)) (node (lf 15771984011) (lf 117661166649416) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035269) (lf 2015350) (lf 128107132035269) (lf 128107132035269)) (lf 7315693605)) (node (node (lf 12013707411) (lf 95667712540696) (lf 12013707411) (lf 12013707411)) (node (lf 134702859493557) (lf 127552476479496) (lf 134702859493557) (lf 134702859493557)) (node (lf 5436448841) (lf 8707836070477622345764) (lf 5436448841) (lf 5436448841)) (lf 16040943791)) (node (node (lf 7896026205551489900678) (lf 7084324430306089467934) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 864792845495992488) (lf 1163278) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 65426915254295) (lf 140751448047696) (lf 65426915254295) (lf 65426915254295)) (lf 3195139))) (node (node (node (lf 7305658333200028598407) (lf 3260743) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10847144907794660253702) (lf 112161863598126) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1026937276696404100) (lf 107762206408726) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 794719)) (node (node (lf 112711552835717) (lf 6198817656675055681552) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 8707493781512778776584) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 630859) (lf 114362497499206) (lf 630859) (lf 630859)) (lf 7986815079)) (node (node (lf 99516339626131) (lf 123155503644696) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508503) (lf 7969885227341442498568) (lf 65424767508503) (lf 65424767508503)) (node (lf 5436416017) (lf 7305793449980110340134) (lf 5436416017) (lf 5436416017)) (lf 7986913395)) (node (node (lf 10330573028832560971784) (lf 105563719991326) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564843) (lf 7674728318260832927758) (lf 1564843) (lf 1564843)) (node (lf 122609976533143) (lf 7969876246530466807864) (lf 122609976533143) (lf 122609976533143)) (lf 3457297)))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 1204359) (lf 1204359)) (node (lf 1279072875734867988) (lf 6715425583125804515368) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 4228309039) (lf 140747421515796) (lf 4228309039) (lf 4228309039)) (node (lf 12691760790363645214744) (lf 9445624786226239815748) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 92918464454789) (lf 3293529) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728185999399) (lf 1474612) (lf 57728185999399) (lf 57728185999399)) (node (lf 40136939708425) (lf 91270471270436) (lf 40136939708425) (lf 40136939708425)) (lf 141302345490649)) (node (node (lf 96217938911367) (lf 100065222246416) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071961176664227982) (lf 107761266884616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912724082829) (lf 134155988795496) (lf 114912724082829) (lf 114912724082829)) (lf 7047028777)) (node (node (lf 17044108140563) (lf 95667980976156) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653869361651925158) (lf 78074720927756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 114361557975096) (lf 1744981) (lf 1744981)) (lf 1684411689229664342))) (node (node (node (lf 13221568645) (lf 3506477) (lf 13221568645) (lf 13221568645)) (node (lf 122606218043535) (lf 7084333445201925619756) (lf 122606218043535) (lf 122606218043535)) (node (lf 11806492703664705601592) (lf 7969822183543728963604) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1008925627905540248) (lf 8560262136579375169606) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 2885804043) (lf 3260777) (lf 2885804043) (lf 2885804043)) (node (lf 828755251310133384) (lf 7822338327135587500096) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333745161) (lf 127554489745446) (lf 57730333745161) (lf 57730333745161)) (lf 1990885)) (node (node (lf 79724190736521) (lf 85772107743256) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864341) (lf 6789149491433807593480) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898132620) (lf 127554355527716) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1071986469458493610)) (node (node (lf 118209782161559) (lf 109961632350236) (lf 118209782161559) (lf 118209782161559)) (node (lf 11511025036863824265240) (lf 107761535320076) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 134705007206597) (lf 118760544075846) (lf 134705007206597) (lf 134705007206597)) (lf 17248936127))) (node (node (node (lf 4764917767) (lf 3440961) (lf 4764917767) (lf 4764917767)) (node (lf 99517413499013) (lf 116559775957036) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940565911115702276) (lf 129752439291926) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 6510321741) (lf 9076870055333542608976) (lf 6510321741) (lf 6510321741))) (node (node (lf 112709673787531) (lf 3416479) (lf 112709673787531) (lf 112709673787531)) (node (lf 11068532857727317475340) (lf 116561923440716) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595131529) (lf 114361557975096) (lf 128106595131529) (lf 128106595131529)) (lf 15906709733)) (node (node (lf 14161436819) (lf 98966247473176) (lf 14161436819) (lf 14161436819)) (node (lf 103915996881045) (lf 135249057988616) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223433) (lf 108862791794726) (lf 6510223433) (lf 6510223433)) (lf 8657952877)) (node (node (lf 31337759301653) (lf 95668115193886) (lf 31337759301653) (lf 31337759301653)) (node (lf 864792845361676440) (lf 114358739402766) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 119311441748167) (lf 134154915053656) (lf 119311441748167) (lf 119311441748167)) (lf 3350935))) (node (node (node (lf 40133315338245) (lf 3391821) (lf 40133315338245) (lf 40133315338245)) (node (lf 96218610196615) (lf 1425454) (lf 96218610196615) (lf 96218610196615)) (node (lf 6912925767) (lf 129752439291926) (lf 6912925767) (lf 6912925767)) (lf 778271)) (node (node (lf 7527046280383705464964) (lf 6346436645261274316816) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 8707502788712033533960) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 134153707094086) (lf 13758980235) (lf 13758980235)) (lf 7449927751)) (node (node (lf 99516339658901) (lf 7822131141761518780444) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104703966975552176150) (lf 9445624753240890982408) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709085556881) (lf 9076680881059448520742) (lf 123709085556881) (lf 123709085556881)) (lf 16577880243)) (node (node (lf 101715094462601) (lf 112160789856286) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362575925) (lf 9076734911060837531662) (lf 4362575925) (lf 4362575925)) (node (lf 9076798002144061571222) (lf 9076689898154307928120) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3277077)))) (node (node (node (node (lf 872488965) (lf 3195173) (lf 872488965) (lf 872488965)) (node (lf 103364630315148) (lf 7084369471799921393704) (lf 103364630315148) (lf 103364630315148)) (node (lf 12953575599) (lf 91269397528596) (lf 12953575599) (lf 12953575599)) (node (lf 119311441764553) (lf 8781587035567761784900) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 110512261111941) (lf 3318163) (lf 110512261111941) (lf 110512261111941)) (node (lf 57727112224777) (lf 7896107283534492270646) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745223) (lf 108862657576996) (lf 57730333745223) (lf 57730333745223)) (lf 141302345474257)) (node (node (lf 783713206245908618) (lf 105562780467216) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 7717969971) (lf 127552476479496) (lf 7717969971) (lf 7717969971)) (node (lf 121510062301381) (lf 140753327095916) (lf 121510062301381) (lf 121510062301381)) (lf 128108541542600)) (node (node (lf 47832447000599) (lf 98966515908636) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 91268860657676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327403610133) (lf 130854232637496) (lf 64327403610133) (lf 64327403610133)) (lf 16577880279))) (node (node (node (lf 11074183301) (lf 3522863) (lf 11074183301) (lf 11074183301)) (node (lf 122058542669966) (lf 98967589650476) (lf 122058542669966) (lf 122058542669966)) (node (lf 141300197744825) (lf 8560181044298291658772) (lf 141300197744825) (lf 141300197744825)) (node (lf 778315) (lf 9445705852119044259910) (lf 778315) (lf 778315))) (node (node (lf 11476787339) (lf 3457393) (lf 11476787339) (lf 11476787339)) (node (lf 1044936279962468488) (lf 116561118134336) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 110514274869385) (lf 1605700) (lf 110514274869385) (lf 110514274869385)) (lf 133056612319460)) (node (node (lf 79724123619464) (lf 6641584554839210524696) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593337364) (lf 8560036922513145774088) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436399631) (lf 140748495257636) (lf 5436399631) (lf 5436399631)) (lf 130307497500845)) (node (node (lf 100615985488007) (lf 116558702215196) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719529) (lf 135249326424076) (lf 106115288719529) (lf 106115288719529)) (node (lf 8117540287063797563540) (lf 134153707094086) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 140753999085758))) (node (node (node (lf 11208302727) (lf 3547567) (lf 11208302727) (lf 11208302727)) (node (lf 1026919682631073957) (lf 123156845821996) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 117111478853765) (lf 6125057705276382412822) (lf 117111478853765) (lf 117111478853765)) (node (lf 6241755165) (lf 9445795934007196483672) (lf 6241755165) (lf 6241755165))) (node (node (lf 86321394720901) (lf 83572547584016) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739125925) (lf 117661971955796) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906121) (lf 140749837434936) (lf 128107668906121) (lf 128107668906121)) (lf 16443613413)) (node (node (lf 46731190542357) (lf 105563317338136) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759956) (lf 8560117987306438590472) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223377) (lf 129753513033766) (lf 6510223377) (lf 6510223377)) (lf 8657952849)) (node (node (lf 48932092846103) (lf 98966650126366) (lf 48932092846103) (lf 48932092846103)) (node (lf 516147) (lf 91268994875406) (lf 516147) (lf 516147)) (node (lf 122610110881943) (lf 130857453863016) (lf 122610110881943) (lf 122610110881943)) (lf 3547567))) (node (node (node (lf 40134926016521) (lf 3359055) (lf 40134926016521) (lf 40134926016521)) (node (lf 100617059360903) (lf 7527136372163099492404) (lf 100617059360903) (lf 100617059360903)) (node (lf 118210990497927) (lf 7674674279463350894614) (lf 118210990497927) (lf 118210990497927)) (lf 1827031)) (node (node (lf 1171471) (lf 7822176171160722800656) (lf 1171471) (lf 1171471)) (node (lf 11142328850567594852366) (lf 7674512142180183867400) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 42336231399437) (lf 127557308317776) (lf 42336231399437) (lf 42336231399437)) (lf 6912794663)) (node (node (lf 117110136316053) (lf 6346436651858344083484) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669491) (lf 8781587002582412951560) (lf 135802102669491) (lf 135802102669491)) (node (lf 114912656949392) (lf 8781541983078813581350) (lf 114912656949392) (lf 114912656949392)) (lf 1675403390463279188)) (node (node (lf 119307280490633) (lf 117658348077086) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094009373) (lf 8559964871516177481748) (lf 4094009373) (lf 4094009373)) (node (lf 1777753) (lf 8781587028970692018232) (lf 1777753) (lf 1777753)) (lf 3408153)))) (node (node (node (node (lf 2483134469) (lf 3162407) (lf 2483134469) (lf 2483134469)) (node (lf 990895282651824268) (lf 105564391079976) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12819292319) (lf 107762072190996) (lf 12819292319) (lf 12819292319)) (node (lf 119311441666201) (lf 8707836088069808390212) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 110512261243017) (lf 3473761) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402149) (lf 112162400469046) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874309) (lf 134151425392676) (lf 57729796874309) (lf 57729796874309)) (lf 1153045214564942040)) (node (node (lf 9346855575561) (lf 112159850332176) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282388627) (lf 140746616209416) (lf 12282388627) (lf 12282388627)) (node (lf 121510062301325) (lf 7231871364596804927524) (lf 121510062301325) (lf 121510062301325)) (lf 128108407095464)) (node (node (lf 87421443301523) (lf 100066027552796) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772813337) (lf 114358605185036) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704738771155) (lf 118760409858116) (lf 134704738771155) (lf 134704738771155)) (lf 16577781943))) (node (node (node (lf 1105927) (lf 3424567) (lf 1105927) (lf 1105927)) (node (lf 10773348923201055662084) (lf 100067101294636) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1153027620231151800) (lf 8707836061681529323540) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1810643) (lf 8707836094666878156880) (lf 1810643) (lf 1810643))) (node (node (lf 1155085) (lf 3162487) (lf 1155085) (lf 1155085)) (node (lf 11611234443) (lf 1572928) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906183) (lf 1900648) (lf 128107668906183) (lf 128107668906183)) (lf 7047258181)) (node (node (lf 114358941221000) (lf 94568200896536) (lf 114358941221000) (lf 114358941221000)) (node (lf 99517816152213) (lf 107761266884616) (lf 99517816152213) (lf 99517816152213)) (node (lf 12322848423588385046542) (lf 8560172045895129923620) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 130307833036972)) (node (node (lf 6715326495144419672198) (lf 1277980) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288703129) (lf 8707836057283482812428) (lf 106115288703129) (lf 106115288703129)) (node (lf 9003002018649834291348) (lf 129756331606096) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2105473))) (node (node (node (lf 13355835527) (lf 3293509) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 100067235512366) (lf 1368103) (lf 1368103)) (node (lf 125908377182341) (lf 7305658333195195957270) (lf 125908377182341) (lf 125908377182341)) (lf 14832804045)) (node (node (lf 112710479126669) (lf 7379400270195359711248) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739076749) (lf 1753174) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262138234951729288) (lf 127556503011396) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16443547813)) (node (node (lf 83418980840614172431630340) (lf 112160387203096) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 8560172030501967134728) (lf 1499191) (lf 1499191)) (node (lf 53331750395921) (lf 140748629475366) (lf 53331750395921) (lf 53331750395921)) (lf 8657903697)) (node (node (lf 48932092846089) (lf 7527136360068471586846) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564861) (lf 127552879132686) (lf 1564861) (lf 1564861)) (node (lf 135804116164807) (lf 135255903092846) (lf 135804116164807) (lf 135804116164807)) (lf 3211535))) (node (node (node (lf 79791760605869319544422404) (lf 3539279) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1035923583082487942) (lf 105565196386356) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 117661167575174) (lf 7674728322658879438870) (lf 117661167575174) (lf 117661167575174)) (lf 70925010280529)) (node (node (lf 3154370575) (lf 7084324422609508073488) (lf 3154370575) (lf 3154370575)) (node (lf 131403384971407) (lf 6124994647185017716744) (lf 131403384971407) (lf 131403384971407)) (node (lf 59929625468997) (lf 140751448047696) (lf 59929625468997) (lf 59929625468997)) (lf 15638257831)) (node (node (lf 117110136283269) (lf 92369446043676) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107859607) (lf 9002983960264349253640) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839167571) (lf 8781587019075087368230) (lf 5839167571) (lf 5839167571)) (lf 134706483601589)) (node (node (lf 972861642219094152) (lf 6420241649148895789096) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12685058221) (lf 101165002326036) (lf 12685058221) (lf 12685058221)) (node (lf 53332287348761) (lf 8707908139066776682552) (lf 53332287348761) (lf 53332287348761)) (lf 3391773))))))
set_option maxRecDepth 524288 in
private def p32082 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c0df4ffd800e07027fdc6eb009a09a27fcc8250fe722cc3f9435d80be12021acc35d07c20d627fbc6591feb19c434e488780ca221a7f9c1a90cf217ba7f8c5d908f93fbe2b5878a9fdb131c36987169fd70fbc1f88a389fd318f47f3c4210f71071e0e38bff03b633420e3c1d903be301a0e1c1c7001e070a7f2c3a717e53f8e7f18fe5193a0a4c6694fe5852e0a646494fe3962e2c3414a8b069fc32bc458e8333160d3f7e01982549fbb10343348f5892a30eac1ce83a712a12fce4a783ad14f9073e5f98c0719a2073c6254bf39fba2ffc0eb8bf29fbb07740e88c449fb705140c0478b8cb2188434e47878f161abc3c347418022034c751473f8e821ab439f4fd98d3e134c3504fd78ad6196c299482d917220b27eac6730d393f4e37487109fa30aec17b4fcf8dc209727e6c5a50c913f2e05880ea9f931da43c24fc78ed21b743c24fc587be3f0e33a823686fb0df41bb83ea9f83107c21182829f7f10741c64fbd828a07027ddcdf31bee1d346fa4fb98db23b5a7dbc01f059a08fa7dac145030d3ece05880ee9f631dbc1924faf9b7e37043a68dbc9d5f3abc3244fa782d23e9a7d6c70905053eae20b8efe9f53196432d84688d4b0f8c1f384408d471a9431e86a2907f232441f4fa78cc2086a7d2c2e505da0afc0764fa38cea1a727d0c0b101d93e7e2c187729177233445d4f9d8162044a7cdc2bf00253e661b282689f2f105c21d4f9585de1d2a7c9c05108e522f640c88b311793e4618c83ea9f1f1c1435b4f8d82321f627c5c14d0ba616327c4c2a11f0f1c147c2c05704fd205e40b8f83919a1f6a455c11911553e06007801102253dfe2128f7d857a0c1a441c8c911053dee2668f79805e119a7bbc6f90e313dd677082429ee718843e24f71881610b27b7c8cb10c53db66488cbf0516328a7b5c05501453da637c87169ecf1afc24f844a9ecb1d2c15e83ea8ed71dac3244f6386561b0401182409ec305140c14f5f884e08d27aec1a90cf208e207ac67b084e1eea078c0f1001203d27adc55f02513a6e20f8e9a9eb33d343424f578cbe11442954f558cee1e843dc4f538822064c1134f51882603fc1144f4f8d0e3d3621885099142228c42944458ce61112282c5050c6a1422222c7c30887106c3dd418b8cda065411285cd0fa220320c2c1850016062a055c44507be110a054c0ab000e02a27a5c03908c51f26008800f0cf2044a3e3c0050f921f1a7a4c72909e53d1e0318f468ff323243fc4f478bd23be27a2c4250f793d0e36984609e830dfc15182808b5f168c2d78648822302dc17d81109e7f1b4438c4f3d86420faa79dc65f0a5d3ce618c838e9e6f00e40c348419e4a210279ac01103813cce46588aa9e6339a44d980c7130d3cbe0a281c4908722cc4214f2d8b021922795c6d90a4611a23f6c8cd0fd93ca6370803b08c9217e44b885e9e4f222c792c8cd102d3c8e3b487a49e430e6c49b4f1f8bb612e423f4f1d8dfa120240ec14707d51f3e3e7881c9e3722bc446c8b311193c6605c81129e2f1c0c38583089027091c00947d790261a1c3eb88a49e0b00440e448099e0a202229fc53f1e2b1f4c4074f1385061c1438487bc9e231c2c2404f0f8e120a02786c14b037d3c2e0a281be9e1315ac34e4e718cba39c2783c4031cc53c16468889882f705ec0b480129e0705940ba80129e031ad43c24eff857a0c32731c6611cc53bf632f85b69df70e6421e4ef98e0e121277bc3c31d9d3bd638584849de71c2c1414ef187fa1102777c65b0ad614aa776c5810b7921de46888768fdf22cc3f74eeb8ed21e0a774c65b0a553b9e466885a910f1c2c140488591a2221243dc7e911351f4e3e9887a9057233c41547d18fa2221a772c6631dc70ff410e4ee190be225c40d4edf87f63b1a307c60f1dbb216c466888a9ce7198c7394edb8352081276cc2bd1d6522b642d88cd11593b5e391873a9dab0af41844ed38df61c5a768c2bd0e6e0924172471f8da21e1435987168e3b1c74355871e916f1f4c45b4ecf87f610ea766c3c308753b2e1df8e7886230e5c1f483109d93039410e4ec7857a0ba2762c4ef0c913b0e1f183089d8307fc19d82049d7f014c052800902253af602d81129d4310247504ebb81ee3ae63e987e702511ffe42687e9919e1ffa3eac85302521f543f44eb787fe0af41228eb30a420b9275ac3c919693ace12283ff05c53ac608782369d5f053411a4839919e20e2756c57f0b993aae18c8ea69d530fcc4d84ea7857a0ffc1f54ea5880205bc10d4ea3843a086420081869d430c4c1b64e9f8776081274ec177040d3a6e0d382349d331b4438b4e978dba119a74ac8150233232c40f4117822e003408c48558fae215241bc7d7106d20ce45c8832906323444184e93828a004a748c5810b713a3e2b58aca9d1b092c15a4e8b80a6044a744c40d1d0f10c4742c2291d07212c740c8d11011204645188109cff0af41fd80bf05d139f631a85409cf70ef473cc3f9087539de15e8e7587fe0b92739c0e91ce3100c10e4e6f81860844736c1291cd71ffc46787e49cd339a452580c5120139a606180c9123d399e2aa8e658cce1a1a731c171043510d635a86b1046a06a40d387a4886710d41e884329cc319441f9820e9cbf19a420682269cbb027c1034e5b8e8a1d8a345c4ed0a511a2634586330d1139661d184090865) (ReplayFast.packedGroup 6 0x9fa886c343221944ae02b80a69ed707c47b5512986c62862893c02506560902824c04d2091449636f825aa24718f42f751218d56120288fc6ab04b144761ff8ec6a237068c0a8511980aa07bc05351178daa096288ac4171cf5444e321869ca22321843e78240a21f0ab4053510d85b60952885c02d05cd4426366823f1dc21132883c6ff0daa4416140827f04b6211c12c51038dc2096a880c3e705d143fe01784c9014943f63708258a1f700b412a505580b2415287cc7ef103143de0b784010cc6086a299c7c5086e1ef2296c52d0c8214ca87ac927125217e449148ad8d7e22b401050f3860a1c1414150f1828a42347de50ef860a3a82876c41f072141ae2c5876f02a116a62d4906aa1bf0ee421d42d985b21c9c86f50eb882a10f23e5c6850f96226a874c70904fd22be44988aea1cf17fc49350e5858a1ada871c5c70f2543863588738a1bf02cc16450dd8836110286dc4190881436637c90d4a1af198c85c50d58d9e1c62869c42107d5434642383cc90cf406c2e18866a19f0f8c10e50cd86ea0712431c04d10c5216e42d8856a1971c0c24250c98cb216da863c427218b19ec11b505b8cb614a254bc16b02a10086010905a93d31b2422649d993b227a40c98a9693b3065c0ca89d8a187065c23950c187be0e5a85fc02f217b1b4c23250bb8c8a1a8285cc3fd0435219e433888d0c2142b68568c96a16f02d40764eb186360542693ceb11a4d42d601086e920b6219423950b38cbe16dc858c6470a5542be322869ca15b326c2e28c408b6716cc74b50ab80b211fa468c05911a123e62a788f8a15313bc05e4311883a0c42847c7cd104d34fe69f8d43093e34f2841c869203d41e63678716a0b713ec7b34d3f8926122469f50058db211927f2c0cb00253dce20f8fc29d93197410c4eb19a5e0a3c68d4ea18e0a09fa737c70b0905234637e8482919f1b5c7b948c989364012462c3f71cdd22e6375908e9167018483c48a980a2416a453c4291fc9228e3318ec891430e6c750489788463ac242bc4a32105201e42b88068fd7215c3f548959146228243ec8a310f921ce45188728ff7228c3fd47cd912e1f32447c897111d21c645c88708fcf22e43f3483b919220ea3e5c8cf0f9521be467886e8c77234431d483d91a220f2449c8b311891aa645486a8908b229c354463b912618ea3e5c8950c750f7642283dc800b1f2c00247cd8f9a0012853c70308f9429632e8fa29fef18547fb501f80a2407a7dbc6c71f6d3d463378f509ec70a547b150a3882e3b3a78fc0631e3d044602e81109e1f018478750698e0e41a27a0c0611e813d562108f549de7019477950a18a36119284fc3e907ce0e3a84ec5810bd5426e0cf8012a11b040c00942ed8dd6423413442e785ce0f8c1765099896e120284bc05909093fe6026906d1ff23fea849c2e107d5420e0129082a08301647e9c70309013e2626085d920013cce3918738903f1ba440f8f331fa53aae36c9040908f10747554805900a0f74451884686070a8402b8f890e0a0bf41819092a0f3051484b484980ae0a848174829909220a2431c28f20f1207e40f886304d211cc1af85c10389425e1c581c4a12b13bc2975093850242461b983eaa00700bc2669002a11f0a3c7cc908d91561c42845c0a100120452787c38b1e1d1fd63fa819ca1130e041e6508787024216384827c8e83198c3a04ff18e0e3fc2440c8cf1101420e35f9008a1031ffc215507f829a163277ac0651de941f60a486489f9b16c47e6507b85e2099a83cc6eb20913eb6030838b1f5941de36b8eeaa0eb1c2c8385073816a1922838c05f090940be384902ea0df1c9432448ad915a3f4a03fcf8300fd41b60a181d1033940f62f2903ca0d71684324506980c617a4241506780b21202832c60312c1411e0f99046a03b1b4c80e50638ce61a8280ec5ad203940c637e9030a0c3050c0e88595004a057a82fc3ff06b540d63679034a0bb1ad43a5505b86c6407a82cc1f720af00ac05150558dfa130c240503b8f2640ec41445bf805602822ddc5bb0c7e16fa3fac7f510922242829c6610431414638c904f8d5a1d2a826c6fb0e31412e1f4830691970f8c18347f191961fc2824c36304d1410601a9040a08f17741c181c286770d1419d83ea919b1d9c3c8485b90b61654466888b0c2541160a1819ca0871614324501186ea0faa434d01110d141062938464a07f14942898648a0631b4c818503d8bbe19221c2c38507120faa81dc849118d3dce7b98782917f232c45f5039802203ca81bc0451f331bd47cc50358e461cf2819c42507d540c625a8716a05f0e04140502d8e461d2a797c1eb1e5d40ae37c874aa01f403c39c50298fd2202a813c2c507d53e0e7c1885aa04b084c0c450238dea0da413450218da21e2280ec0392039407e37b82689e831bfc7a0501d8996119a80dc6f30b8611ca80cc427202f19ec11a5015800e1b742d5846690cb3b9c43250138f4a1c042225011912e209a2ebc6450a51174e2eb85d30c91403e35a87828be71b242c9844c8be317c432185f29e230194788500d8c32402e2c085eea013165422650078dba16ac7bd50059fa6011c458807f0fbb225c3ee500383e2015405350018e0e0e5602c848287270e4c1f28394918700a40978fb28e371b4438d482388363b2a3f0c1011046230c3f04fff8016)) (q (ReplayFast.packedGroup 6 0x8c2179c3db081210ac1b082f287af00cc16f825c86e31444291864886df0dc41eb836e8a7f19bc29f8224a5a71c2c24286791f833f0411a503980321b0446450258062084c81c9024a56712f495952d1804e1b3422652cf80aa05140f481c4a59b2bb45ef829117ad4b2e5ea8bd705122bb2807c6d7201d0bb61b182eca593016c08d52c58d9a4b124f4c6cd004e27a2962c027258927a64f4833322213e5637b805102323e5413352c7804e1b3411f50798dfa41e2962c44b1dc208fa961c2a321a9449e3669126a5830b2c07952bf8e0a40b295cc03325714af63d08396a57706bc10052b98db60b7c12c52b789ae1c7295ac7010e9543e6365833321f14ace09a802901494ac637e8718a55f01841bf827aa55b189c30e847ca557001c08d52a980ba046a953ce83085d44b6032912c9cd339a447152a582121d2a27bc4f70c754a3e36c802f09924a3a951c4d50e3940ae391902aa5430f04157529f8dfe1c6294ec6fb0f794a6637f9298a5371bf438b4f019e021cea94cc2a30e3148fe01b923e853f0a7c38c52978c32120a94ac03703113e3e3918f8ea5271b9c3885291849e0b8a947c51908c94a3637c8fec9f07112c7c1807ca51719a492350458086073482252898dfe09fa943c3f3250b10342175283896e12d41595281832a089293fc70b00ca441293ec34b04ad49ee0648210a4f309b41dd82b6a4ef05dc1e08202a4eb180c48e52738db21b5c2da527188120dac217926f907e213a936c7290c9149ae32891ac837306cc0dc8012a4d317c42fa85810c6148fe1a8923ea4cf0b0c18652658c9e47fa931c0730259498620f8679037608d23c4c6b30d561e2292fc4e309b61bf4242525d8ca2490a92dc41f034e08c292cc679035208ca92bc679035208d292ac41f036e08c2929c87b0d0949462ab8667249f1944921887b0d0d493607d85570452202434447eb8fd62292925c0e5043d492632386450bdd491e11482d390121a12167c2d307aa0b3a922c6192471490e1fb80c3042149067098b73091e38a28e9c72509e535261f183df04de474a692cb2b1a920a44692523f8dbe0972187c6770f710c2e18783e7061548f60b89052a42b100490a523b84da0e4a90dc7a1243548e60b885b6a46f1074136909fa13e0c2291ac1ad040948ce36a825ca46310943dd522f8cba3a92916c0df043148ae338861d0d3948a6879813ca44f1efc0555225883610ea911c58902a1488620b8ecca43f0ff486f521d87f20efc21f521b835e0e4290cc6730d3d485e33b8442a42b05bc10b483785ee20dc2a05213882e3b2a908c26f04ee0f2a907c76d0b191dbe3b79168a41b0fe48d150638f86418a408c81105ed482e030827aa4131b6c12b4811902220d28c9c6592325481e28386370d01481641882f6a407037c772520185760b428ffc4e70a0d47f633886a0a3f719cc3de51f984ee3efa8fbc08d027d47d62b9813ea1bf105486f51f38806037410b816102da020404c8f9b239d47be2b7865b0d39164606c91ee8a07139c31d85910a0547c61228352a3df033400951ed8fa615028f5c6450a5d47a6277852f0a56479e36c8466a3cb191c29751e38cba39c410d803101a2058400951e1907e20328efc6dd08c94776382827ca3b7197410d51d1880647428ecc58502a1475e1448d54a3ab09dc8e9c109060d474632e9188a39f037410b82e905c605b48e5422b8cde03fc11551cd85c6472e36d825aa3930f0c0438204a38f09141aa51c587f6468a8e1c5810bd9470606e8216a37f19c430e869ea37b139c2a051bb80ba004a8bfc6af22fd46e62bb86a2a36f014c08d51b59e2a15028d9c6751d35467e211919ea3631c1c23e51af87f6469a8d6c155041d46ae1ad91a987d20b928d3c41b0f86110282ed0130e0241728d2c17d043543761fc90dca347105c220459f8b3e19228d0c65d2171464e3389192a33f042c7e1519d8c46466e32c869ea3330f0c05551978f86465620d8ef0a327185434f4837906e21fa8c8c8711005463e3839066a31b1b7c12b518b89e619228c4c0dd04391fde3f487f6a30f0b8c8c2c2c10e71460e01c9004a3031b5c3c2917f8d6a1ce273cc415076239e28bec03704a945ee1368306a2f31b5412b51778cba3b8a8bac65d04393d6e031847e9667031c07c82291eb62c0e3f3880e95ff45d45818051009e2bfa581d175166601345815175808601140238c5e9f7b07a47de5173805a0962468c4c311a145c689c832d108145be0188189042a19228b6c74b0d5a1c5a749c05b1d2545ae37b8266a2d3051c19250f380ba43ca8b3c2f710660f728b2c6730f7117ce02f8fd280ff01fc2f95163806604fa4f4c59913d143be02e90eea2c31bac388515f80623f940c4515d87fa10ea8adc6b320b9451e3709146a2b319e411b51578daa3dda812c03120494416370803b22094556030837f0501454e01b86df06a2096a8a8c03508c5453e370803b08d1453620a8ecaa29702d47a451498e560b228a3c03b08cd45162ea85cf0c9143e687c8240a28716b47a551418da6131c85045b3807216ca850c0352141441e14f9106a27f0d2412d5139865a44e289ec0631e3944ee366844aa25f1bf489751398d96090289bc4ed0e5d44d618c8390a2671bf41ae484190820eba87cd0f902bd44c6268871ca25f12ec1ae512d8e16) (ReplayFast.packedGroup 6 0x492aa22c7e924854e7621381bb2739510e2c48648a8830fc4218543f901a50f63fc81e2a6df4694200866321ee228c3a0936f260550ee1a986df06ad4c5e18c9316a6e30aec9b8543985620ae402b8282a6d74dac1f5543797c20b345ea48118e862042a1ac02b03050b4641682d0a7a705cc9e95433874610aaa18c05b037d50be02980a0a7df0c649f7542d883208daa15c65f0a5150a62b3812c83c320043fc81e0a84f19e40dd8238a6e31d149b8542588323b2aa11c2951aa92f665768bd905262f5259bcb2f16420a5459b54218c7a16da657ccaf161a32941488cd2a53b1be494e541b884a3a9a8ebc7ff085d39ae67a8cfd0b26336a697ce6b02591fde3fb81e69a371954a0d4b23964634bc8eb8b4696472c8c14882971a35507e20892e2a83b19541f9941b82ae083aa0cc05300ae0c1a8fcc1ab23f14e9e07c93a6a82f2d446af82891a6d503e1ff8339281d2c8e591828b16595056062820ca82712345b2541186320e3299fc055267d30a661481cd18e5503e16b83eaa81b08d402d8236a817328c5e382f119854cc601480a08f531e943d49330a8133ddc94e8718a80f0fa417154058052028aa01cfff00aa0282a00c58d0c912c1e5838293051a323a583cb09050e2c1a657ccaf051e0a3458b4caf995e0a6458453ff9a0634143a68d00a7fb1bec3d286af0e310cfe19f83eaa7f71b5c1ac508b80a6422a9fcc055038946a612891a8a1d3015c87453f7861a0c1c38293f580ae0a02388c4870e214dd62129374a7e7108c75353f181c60b8a756c5fb1d594fbe0dd8390a7db064c1b64ad99592181c56c417d8cc205f213dd0851de609ec03085f0a7d710241d1842ea7d3064c62153e781f619bc971477b917a1dea9c2c67b084e4e129f2c3e906b54f8e3d087bca7c30fac33d9392a7bf0f5421553dd8e923d129edc57b179d4dd63a4874726e94f662ac933501f63ae29ebd38b07b54f5681483daa7a7092c1ac53d1884a1d2418493cf8e124c9a9e6c0c51cd94f2e2ac81289d1303e474453c981f62e3a96cc26d25b14f1e1f983daa78b1d0c3c69326a78718fc2f653c183e608d29dfce81277b103499a53bb9e2217c29dcc1ad08ee17c29dbc63f0c8e14c29dac46d19714ece0bb831b275547ae31e91eaa763192c75253af85820faa84dc1a521354eb602980a4843f03a410f50c5884e03dc8624eb99d72203a9d5c19f23b14ea6103820100aa02929d3c117178d4e962098228a7470c6c75353a18bee08129c0c10f27014e7e3e292daa73b1e841c8524b82f2492a9cdc0f908264c7a416c82d10054e6607b8360a72f08dc058934ea72b018413f4e9b8cf63a6a9c9c237016e4d3a9c8c78306ad4e3e0b3817900254e361f48308a7171ffc21853398cbe4ce29c4c1b904694e1e277934ea70b3c4c02e90c4a09f1aac82753838e6e4c3284bc453212d4e060868012a6ff058c009537d846a3abc0e2537b8f8a33229bcc31d0ee51fee3fd88529a3334643a68d10a6ef0c6c00953759d4e0c7435b53738cbe114498885b4a6e33d442098810843f198c10f53238f3e4c8a9b7c16700254db6184936106194dae27684ef05914da667b8c99051632aa9b3c03509c5445e0199116a6cb00cc7e5536380ba40ba9b0c05d05014d7e10e821b00623eca9aec7ff08654d6e0928b98a6b30fac19c82e2a6af0c741f553558d5e1aac3d242eb85d60d6a9a9c3eb05821ada995c3ff26554d460308f12a69f08d411b805b02294d36741842aa69700d423453498022071274ace9504814d1e3b686b6a68b4ad496d53438af233fa9a0c5210af14cfe0298360a67b15e465d509789c6425c26c533b80ae09ea99cc4510a514cde05b82c8a66b03ec3378228a6674b6c95a80f4a663185c8e1532f849e0b9a996c4510c4a16ea995c2e526530ce41f553278cf6109c3de417d82fa087a992c7490d6d4c8e3cc86b6a5e3198497853218a9a47fa89bc2c1226d48e63129238a63f19b4114531d8cde4c6e07d8e88a63321542185317883e0faa98ac2c10e5d469620091a4a62706643368226a623191c294530f849a0ae2986c4530dc50bae1f482eaa6170cfc175530980e60792983c831109543b618c90eca60b05bc200821ea607100410d5301857a0b92931c0c724c52cce2098b32a3e74bbc8f9524d8cce4932456c493115942d624990b490b7128c42d474180121d0296ec66525b94b4e03292d2a5271af4949521b8842486a922c581248949962a49264a50319b494051ad87ea46b28e3c3ff238d44260139108a013009480450cd8296433297fc3f724f54ace02c92b2a277009c89d516b80a245aa93ec6df24f93ef602a8fbca313100c8c451a58cc24692886c03322194bf620c8fc2a5f70ff473143d78db60f5a87ec03b21f942fe26790be9cdf01947374fcf80763f3a97cc41924ad4bde32792f58aba1a1a93dc65724f54bce7948eab05c54bc610d821d016205ea139c27300a60aca7dfc26d1f7d3f9e3398fe687b7195c1ed51e38806478a977c0dd24294bb606f923ca5d71f1407a52e98cca194434252e787ce4b961ef82e4a5c708a4581812aa5c3100473152df8cda065411352dd8bf23ab28bdc41d22f54b6e33d84270f714b660d3841f071946ee184830d016246ea8d4c3ff23520d5296bc56102514b56331821c87b703141084361884e))) (q (q (ReplayFast.packedGroup 6 0x563e3698466ab1b193455b558b9d065102175c03b05d556264f985f913ed34b66968d5305122d12ac3c125250956160c682d2a9db0f040bb94ecab0719a43eb8224ab03036c009557f863210841c64a9786362a5a88dc31b223555f60e18150aa87194432789b49f3f1dfc7cf50e7aa8617fc3048ac68b4f439c46a459f8b4e167aabdd327084e41a411a557987fe4d4aabbc77f0b7155d632889b98c9a26e2ab9c09d027955c61f989bea6ff00c49bf556f8fd24bfaab6c3b3057155ae7138e3d09362dc2aa6c4210f7946ae1ff91aaa9ab1b64230534b8db24d2a994c02b06b5434e4f2954d13852b8e210879929a904961f983f11311048e1ef8352824304940908b9f023e2c4a090c12102462b8a742c059005a02925c7c809044d04965e78b8f024a2ba23bccbc70ef232ea169c66905a6089a6b2c40d1d0934ee01693ac9a3b0d0c9944b378632434a594c1ff06920812176c04d05d92c965948d1d164a0a2c14b8b369a3b2ca414c828f166d2c9659282911a392ca65948d3b050e0a4c59b4d3b9aca0a245ab4b299a76348c1468b2895af177411a42eb87fe00d401c82ea92c32b5c4b285f912c155a61f483e306b54d6e65d935b16155516aa28ab8aacf1acc2c653e58daa1b447d282e705ca00c49f255658c0a182456155638352187c2f655618c9e2b52aafc64f15655576200955ba6ee0faaaacc059027949d693a8922a1eb19f487a55578d661aac3c14933926618144f952d581be4b52aaac669081a554e34388090451554620086b5266e4d5aaa7cab50c062ab2aa6c3a113b5552e4ab860515695526209928aaa8f102ca2089ca959f193c3268aceaa8b17e455a52478cd21034923554392ca17f44ae543b86ae1da49c8d43b272130966358b45039a309256bc5ff0c0a2b5aaa0c3f1120554fe2ff8ab8a69300349a4553d8cc24622a9dd4a520524c4aa9cc00f000e0622a9bd2ff0ffe5102416c0c90e6620b2a9ac2e9006e472aa99d0fd24123f7c296553182b6526ca52552f835609dc1c9552d9fbe45f410b552b87d60dcc18354f5882253d2922c661248954a6330821caa4f016c0e05525870e0faaa91c6cf05614fc612393f0aa431d6c6e3551f81c605b410b550987060f221c3c3872a11228620488a0aa3b2e64585811f178d51260049448aa3707bc11a55198012001c089551784b6003c3578324aa2b52549fc5513805a0282a88c6770f754d1e9a38648aa1f137c2bd550d85620abc04f8716aa1719dc918550982963ec2a83c3c10496024c1574bbd8af22ef2a7cc66302da53e2a5ac1a1296954161dc80aaa71319e49c4421f8806087aa81c2911abd540633c900aa9ff46349048fdf1f9e53f68be947ca9f708f464854f981ca0862a7bcb45168e125c5a053878c8a4e1aa7ac80d107e4fb6189839f27d941662699058a8731aac36d9438866f0e7c19b54f387fa518a569c3fd21b5295e569873314ad53c61d4935d235953be12394d8a7ab4f5499a534d87364d32a76c6251cb922861cd88a0a9c3197c29894e10a5d53ae3a98cbea9d30b8c39186db0e71539e6608cc30e9a32faa72c579179d538e008800f02291e464498790a9c311442bd54c188365302a6fc65f0c92144c2de54dd881e0c4c40254db8f424032a6cc0e705c5535e3b8858906495356190838ea9a709b4a68c41d1da9533e25e80a2a99b162c3b9527186260e6c93854cb86460faaa64c011001603b29ebc3f327ad531e273854d0a81531601480ec9d9b10647664391863e0e42a61c41929830fec22054bf832a078a3eac7d5086552f607d9280a977055410554b78cae4c829f1c42127c5518e20a83b70879509e01982aea4f7107ca13482da40220b493d538d84da45ec18583e928c5423e028908f22d548eea5b917a9f7f08940c6923b1f7e1e9c9c654b981ee0c1aa5bc3e91f7d50f6a1e8800a96b0c7c7df514985fe4522a59c3b7015552c607a92db086a4ad2780c6d71e010be636d82f8a95f0af476382e5006652b636a825a85f300b412d42f585f20f6417a54ab8da21c643598784a9531b54173526fa8d6191c7ab48a1a4de2282a53c6ff26c149be937842aa94b0fd432a815b041d528e204842ea627104498954a1833e0c92a4fc7e9041d527601d9102a937200441d8334a9331b443c25497882e10f2a4ac00b001e0282a49c2e905ca00cc8925491897a17b2a47c6450a551df628d8cca8ef3048c58546a78efa1a9c3bc548d8db2137a992c74726494b661e092d8a9172d0c3af8b46a9133e7402f805309b9521e0038182a90b1d446cb548380560abaa40c30d061201747ce547f88461102a3ec65f0a62191c2de513ba8ca00b41a94ad9890e44ea4b3cad912cd51ee3598718a8f30fe47cb547788ea1382a3ac2c301a642a2a39c409085551c636a86d106b1507e33780fb0ab2507aa37c6b50d621e92a36c6170b0251ae2288efca8d31b5c39d546780c20c2aa31c7a728c5478633b87bc86d747841b5546586a650ec12c546385fa0e3aa30c5810c2e197c22885b4a8bf03ec2ac8eb928a95176367871928b71ac439d41b7836e06c40095459a89e515e0308306a5b30c6496c545588224cd2a29c58103895146018803306b1513e1868307289b1c14140544b8cbe3cb2a24c0070229452605b9148a73306349cc5447a67e028a925c6630802) (ReplayFast.packedGroup 6 0x44761f483e306a5440e01d90fd223a440a69fcd3f19310b3e11e82ceab03033cac04fe581ae3f92b51c93d142a0ea450e493792f224dab50c6db1f1d3ff60058ffcad3f2b8c992569d874e10ca8f8c16f23e1496e085925aad371034926569987de0ea421756978cf2588ab4ac6730f695a4e21087baad2319f43e2568f8cee470ab46c6770bd55a2e3df94c0ad13172465c567b882a59eab43c3b11e715a1620b8ed4ad070fec910568181ba0b8ab3fc1932b7959f61fb8d1aacf70ec489a55f5882e4572a22cd952bea2d22a11c07325c5352ea22889a9a4f349c6a58287284559e63878cbeacef07ec0f785f0aceb124c2568b58ace7038429555cbab9632626a5cd4b0516364a86dc3f921b559c6b1e926aabdb1814af64ecd87f63b32b11c10b2c4559be27d84f9174559b62069440acd70f0c8ae56698f8a33fa181c3fb0605599e20584308a03336c2808cf8abc7578c3445161a2c222ac13243039efa0c0c851482d87ee20b275cceb90451599620683f30861598e08590c6aca31944b285661832a3152b2fc65107e63dd2b2ec31928c9596e24d8b5a8fef346c0ab87f6acb31424217556faade226ab2bc87b1a3559563a18540aca7194446256518d06593e43d926aac9b2024341564b8cbe16f2b24c4210cf608d496d8383015557a620995e8a3ff152c8ff5647981a301ab22c3bd015543ae1d890eaac7f0fe4b1f5643884e495a916c6632459558e33c9562ac83026c103563f86320ec41ab563d90f61a22b1dc2a105013296a6388770ff92c1e5838ca4abdb055caf65639831a073411c80f7024d37466e88daeac6f19c42f651598cee17b2695c41922b12ec66d98d2b059a2ec27bec4171ef958d633a96338cba1a7ab18c305022958be31e821aa0931bc4824538d88424e323c8c79110495666acc8499095e1294704562d8cee1922b15c48b092e2d7a70dc0271c3558a62518b68ac4f3374674848f162956f633484112b7958963d38d14ac47108c11b56218d2a1922b0fc6970c91504e2539412ac37108c11a48839002220c2cd536787f2110227ec4fd19c1430e323942aa12300a49b34dd19ba21724635437986f24242509c7230e4e0c3239ec6ab0d621cf24bcc15902aa25f249bca1312f2055c49b4f6f823e01ea134c1191ede430c13454218b0250848e155b983de4fe28d1c3fd234556d633a869e99e356e4ada4ce3ac36340467a849319d1314e6298c470b8e33c2629c5c50b86314a606cce31802164c6064ce38b2e165467151df8b6e477c2dc561d9e52038487e561bac3633dc24b8ce6ac3712a42488ceaac33196434e5617997e0a5465a56158ce615eab09c89b1ccd58460fd80a6a27f00dc89f5037851a40da354c76706d21aa4414826aa1070f5c09f4f93a1063e4ab07c14503da0712b06c61d21551b0e2ed8f5a888f1b0c2c984f9088d582e8a3856b229d582602b82a10149581e3499144ac0b1b747484fc186fe3f02b01c733124158061fe8216a6e31be438282b2a163197c85885bc9eeb10343348f4e9c8b03fc9b84e3781f6155caaa4e2d8cea106411a4e2383263d4c1cf943e9c371b347ba4b8187fe3a9c5bcd3af0e9517962f291b096df2dbc5bc8e37092a39125bcc499095638b25b7cb8116f212445b74e0f9c3638b4707849d1c6d386e70d8e230912391270dc46b0922386aaffc4ed0a5d57f602980a29f271bdc7c94e1b9c36122c71646a7804e164c19686a7227138661968e18994b324c65282891619090e0138242a7174e2c73055fb967e122c5a055f987fa54a2afbc6470c8216d2afac2931a6157ce32f85b49eeb3dd42275487801e521aaf8c0e105cd57be01391391dc2113a21fc3f906aa10fa45ec73314111a9e45e86a6abdb083443d8682abd710649c45273832610441694e918cb21854748506fa4e641bc39c55e9a35a40a496f55e787f6437aaf2c4230cf6431c11a819f2701578e3b088b7113d578632888e28f6f10943db55df8dfa11f28dac0ff236957761fa820eab7356e4253849b1b35576e12a8257000e1aac14054158cae505291cc661247140e614b9038ab9f0fccae754b5877652d29e9c3c127a54eae0b293aaa4d70fd493554cd86465332aecc0191931207e028881ea39f100c8e750f180b643c2aebc457152e004a8ebc3f323ad46a636891a8aba7574c0794b5d96ba127c5bd55d5927e17fc52950658c124192ae9c011030557461fb8210ab9f0fdc52355cd801a001c07951d7a3ae084288dc1632235572e5a182891aa1567e369959eab9336745a1848f1b59571e36e8468ab8b03e4aa455c3881a4b7a3bfc31d0efe1dca9d2c0f92749570618c81c8ab7f003400380eaab7b2e3c343534b8a4e4d2aaddcf0f0bd51cbe163872eab7336842478db0ab375664acd55b787e63d3aacdcb5d2b362deaadacb47167e12345a055b38c8e19042dc435587ca0f7c1aa55b18a1210caad7c011001603ba280c501173d56b60a48182ab570fa418c936cab53002c18d816b28c905f6200817c952f161454b55a78b0a0722ad2c07503c9568e5858cbf0522328a7cfc31d1f3d38462538e10ab434e3c10d559f806a119aacec3f304215666acc8e1d091e38baacdc48d16cd566624d84a71c0d446e2c4911aab2f434c219559599ee0a6458955939e5211847a586dd06b1564636886d506a9)) (q (ReplayFast.packedGroup 6 0x118c230800722415ec610d821d229616a2bb2d76508c55d5e1f99756af5f19742018e712da6086abd6c1bb0f425402441c65502ae220ca0e57ab860a0e5abd4c319076a486abd3c6750cba1a82bd2c6210d3d5e8e42a966caf43202c3f4941caf3f197434e57218cb65c82784c65b1e115e7604d81feaf371e842f8579986c635cabcbc7c30d3d5e562a286a2a40b19e48e1463387f23e421eac0fd0816155c33386331e9e5aac1ea920511315e4e16a8d1c84734e0411c4c2998522d42453c8a72d455e463e0965ea19f100c06e8ec6929f253c1cf83a314f9253e4a7839b12ad2e6e7f290cf017913f627e8b9aa5a305847f2501b850e3e62432c0510916406c43292d0ad5b19d4a94c1b70469446628c94d4a223009c8884c7bad5a192263cd75d223131d62e385c318e92a0616180bc935b004c0c0818701a254a24c9c4251da9256e2b4924e929b31d463d85c318f124b64a68993125a056c4ad499382aa05644d6494d932625340ab8a808ef70ccc3bd50e38ece438a3bdc77b048144ae0979330853b0a74895578f8dae1c9435b578dadb20962888d2d10d9a4442811c04d20455e2e651828916155e260e881db160143e62cb802321f15e1e2b6813eaf0b197491557838cb218b26c4c42926f5349669297831b120a245c15783852e0a2c59c578188024b52b37c5550e8a03fc3199554a69b0fbc9a64b9bacde2e6a27ec5012cde13f26afcd5f19415dfe1ff8b36aefb3e2c3245743884a5d0abbdc7c51a2d5de62c086150bdd4c061249300aeef075c0e98b14aeeb43f401b85baab77221cadd5773a3ba42143da4ff58c363fd2bb8c24f26ed5dbe15b802d0561447e00982c31f36447c13f42ed8d7a0bb2b17d62f04695db678882b6aed70c7c911510780ca441abb4c6ab08c94afe18292beaecf132c38e50f9828643e2bb2c00708fd5d8e05a850f1e915b3e11982310c7a5b3abb0c46508ce5d7e28b850b224b1674324407f8696449200dc01b094a01fabaec00b000e0712895c02d22555d6e935887b25d15d661f98f58a9b719dca6d5757909610c28e7d2ef239d5d1e2ab97469d5f19ec75756c98cc65b22b53c6552d4d58ae24c962aa827127ca094447893a111aa6dc1af29b52cce3348b32ae571964b95509d8c2a4272baac3fb292d5a1e20a9686ad531964b5442438d9a090aba9c6d11f915b0e28a96c2a26f1cd489b552b897a41029bed40d26f90f4e20e952a85e70f4c17955a188025682ad5c3e52b5522861f788a0a4e30fbc93854398d9e50e2abdc67b2af546a636791a8a7db10449f657518cee5ba43dc56ef86421dca80bd0172dde431a98cc5850b6d18ce20586330c6a150441b887f07aa4c62b2cd6590d095b7eb6f8898ad03100cb40574f8ae2189c7d1574d8d9a3e0a6afcd5f051637629a6c40d269a4c4aba5ce7326795d263338f4ea7170fcc9c5574781fa594aba2c3f507b55d0e33987baae8316348c553cd8ac24f349e3573f883a0e5ab9ec69919915cee2b4965eae731554b2f573787e6195c107435387fe0d4ab9ac7bf1ea93ce61d98f38ae67054ca4f57318c361a8a5d1d71917465c5eb8b8b98ae5f0ccc51c572d8cd23d4ab95c6710c2a1a6ab65c6052d955ca626d82ad09b15c9e3338682ae4b19a49d257238b3a40fa6e8c5710f15314e6298dd0ac4f2eac5728289175134d669a8d5b05122d32afdd5fb2c4d4f2e07d93caae4315ac34d571f8c0e1fdab8ec56b0d4545863759160ae3707a47ed484186563d8c0ee88408a1314242194d659aca10cab8cccc12e2f0b34648438d87be0e32b8ac79d2dc55c4e06880e300255c462a591bcae1f024c12382aeac071bf48384f3984da3ce2481d60312055c361868f8f060d1fae09587eb0d0d2d66b158b5880831adc02086f909b15c2e006800701d94a9e9538226adf3003400396f8ae1319d4b635707881654dab82c4231f85329665283daae0719ac2a9970188da150ab7fc1950bfe0b4ab7ec423021608c2b7dc4232dc15be633a909b020e08cab7bc6d11dd55bd63f5812aade717fc34256f18e861112b77c1031d255b9e1fe865d22ea5b9c10d56ed846e503497856eb8cca5b2ab74c79d0f2e1ada974c5ff25d114262848684adcf38b4b6992fcad430af41838ec72d420b8a3fdc6730f86106c3dc442f83ce1fec21748978cea225ab72c0bf1ce15b8e33b87b4adc319d47e18e93046950fea1f8226adbf3a047a851b5a36a3d4290cc65d24315b762b886a2adb70dfc99d56d985ae0b741f556d7a2721d9c40a88bf0f255b5604a8089002558c602e96309f07006c25080451f055b4e05880311d255b4611b96cf87be0872b66d35d24854b9615e92e51da93dbe02f847e80831c8c38186b6802f010400b8f6ead9719343424eaf884e3abab64c45501ca14aa84ec67121395b1e32d856f0d412e3e3348b8f0d055b1659b87a4ad871c94b60c0b509e55afe24086b109e54eb609993aca133016484c55fbabf6129424c8cd8ad7b16b479b56bb8276028ab5cc02f08c5528e1cd94a2ad6f463c2f64fc78f0e3f1c2db4a3995121ccc51c56b58d9e1ceab59c6ff054a4fd2433c0470932219ab08c2a12c215ac678583b31fb55abe015805503d2028ab56c1491d5e0f7c10d56ab8aae3992b54c5810c2a16d2b53c1570419204e17482e50162204ab52c41b23c1) (q (ReplayFast.packedGroup 6 0x21fe43f86512d56229442a889b0fd24f1c4a98e5f0c2e39840a9946d150e528cbd68a9e92a721fc32896ab11361fa445288551cbe2a3ca52926b2946254c30f86512d56229442a94a311361fa4a52926b12a606a444c88770cce19e486380f715461e849f192850be121fe33e988b1cbe62a430b97ad0b0261ec333887f0f8a431c07b989d01ea4a14ab1487f90fe2154a51899eb15361ecc4589b70c9a5aac452885529460f542198399074e25fc4ce898d04da06ec3d08392b0f7622c4ca54c78e86531a4a9d26112a54a163a1846b0a85397eb3489170aaa622cb3495e130f619a4aaa868701ee22644528e8110aa397c0c6890907de528c942890f07320e9c07f88fb24762412c3dd66911d662e4c45966911c661ecc5d8581315162ee93a868911361fa4a528922b0f719f42bd987ab17359a448449b9937238dac5bd4a5156962d61f7931ab16719444d458b18ca219344d158af891a33cac56cf9d3157039cc3058a98c32629ebd990c6b14b451c17357b3835219e4bd98ff2b1471b5438b587d8bb261f2c3dd26130f559a62b4867d1c1f15ecb344b6f96de00bc70758a1956203144d3589f8bba4062c4ed2610792253c66b589b99ce33dc246849b19b600bc589445788ae137ac4cc02f2009625e2c38734b12b00bc01c81feb1270fccbfc5861b0c20354009589189c2136c3698468b11f4ad4816988d85820ba2c45d74b125562262aa8686a0670af481958878d5611a2c42c7c51a11620e3cb8f65064a4ebcb7458818cce5c427b2c6ab0d5e1ab41928f64b0ff100c10d55538cd2554ac3ed3270be60d82c3dc94f0792333aba5c5570cfa5d2ac3cc72930df02e4279494fb0de253c5495877a56a1eeac37c94f30dd61d60de81b5002561ce3e28f54b0e303ec4e7586f92aa0ea453a586d95520e8c4b453438f8a4d0a891c63f2245235646a8922a6170fa4985586b86320e5a39ac7370e6a1adac30d8610025235630288d4b0d3193449256f5a95a527426f565badea1a22920d2412826596c70258679f3602f211cc423047161969369136b0c7116caf958619f3642a2c2fc64101794fc615e93f0b0bb3c442f98ed48ee7161c3b9585b802216248c553f188064fc2a51c3ef294561560d69854b0b306b42f6805903fd533e02c94ceb0af0f9ca068f9aa77319e42118237046a06cc9c051dd8c3e4ee2842d1dd210a5a92a57d4af253a4352c2ac1a30025614e2ae891ea46b187c91a58519f360faa91ac0132daa48d2c27c4770bd9461617182e70d9e4612c26d18f0bdd47c620191f0951b463c80547d78cd21f5cb92496592ca49ac546584b801e001c0c35849a64a5202c23c50d0af15cfe13c973ea7b3030c9ec58458ad6114431084da9acb03ec6b258438aae1a22c20d1370d6d60fe1f88f58b07b0c7c1cb583b82b2078ac1cc7451fa160de03983ab03c95fee4b097fab06b199c07e98338e8a5c42b17c19f02c258bac18d51f2bc960bea3792b4b05b0fd4108582b8cb61a44324582980aa0722c13c02f040d609615e83fb1dbe0b8c36d913f293a16eac11d70b1f3946068c09492b043189c784581f88ba16eac0ec6232c31606e22a852caa3f100ca8f5819b02a0c92422c7cd10892026b55880928a9605e20c915ca05340a492e58158d661ad49efc74b264d0bce0b680e32c01088e17982230f1a203c74096951066212c3a193de85e710341d181930446203c4068e81106620fc42582f2b0270ffcb62581182a2004ab7dc65d2df5404622b85ba8a03105c1fd82bd2022428a27ec4fd0a01329633780fb194950a603a9428b01f131c2da580da2a23d2c764580b99ca602634c8cdcb00f4e04a3a43d58f821d141ea53dfa7be0bdac02d3a3108e0712c01c4510c5e56cab62d3572d8929ce4b0862b1979266e4cd91ad14e53efe136938d01ee3efac00c5692b79508e07c8413284549e604f92789f87107cb5680b11f855ffe20a83b722b95ff6337874501fe3d4478a9710a9eb53d47a957fb8c563422bfcc40b1e9d5fde206958b1ea15fd612a918d2ee955beab792f6afe7160ca4c57eb8e0e5faabf8d3790d6d5fbe36e8460afdb1efc22057eb890a3d1cbf4c05f06c15f9e1d89478afcb423411b57e388421e643de57e1881a475a9bcc58726f15f7e20593d6afaf106433c97d71a5557de04994b5010e004a937c56d24dd039606980e500254eae228856d2bee14aa80bc427202d398e731923d07c20f7c06b80cb27555f1691680df0cc653e40b097c4afbb05bc88d92151fca06b404081fea0e719e42c0866104665b4483981b8afb73b94b6990b8a383100c8e057d986563342bebd6d304694fbe21387a127dd5f569cb8ee49d6316240d981671d615f4e0d081ab1fc94eae9d5908d213608c2b67d08d2d9d5f1610e83df211a08c4b6881a52f8a426a846c10721195f46211938104615f3e84d9018af9b495420f8661046208dc0d886451fca2e6cbe35255820e4952be5c7bf15a50bce179836caf930e648ae57c782f6414abe2c64517355eee08397baaf870ff420c96ecaf8315bc7d157bf81f24b5a7fcc3691ff15ef694e8716aaf7431c2f9957aaf77040c0bd922c9d1f196c747869caef319c4bbc57b99e06004c22e85b6af6f11f423f86ab000e1192bdac4652d515ece2f6870706b95bee2018e7101a2086c07196faa243) (ReplayFast.packedGroup 6 0x513c12d800f1ec90de615e8ed104de4c94a65986086e719dc3d385f4864721fc04583230cfa3adc33b93e30e9239e420b83fb21460edca578e7324c20af43df8f3d06e60f4c1bc93250e6a114cc5e949329123e74a3085452832568cc718a1486473adc43f808b07f6105c8518a87057a0c8c9958d1d26ae1cdcc2482e286470fec819841721462a1c33b82bd29ae0f2c76894ef13725a94992832316f214042fa85ef30ba017c25c84c11f3a4d6a5bccf7d24226182543c2bd277253bc07393590795147e18283928a03016c78643039f560c0c3bc437d93d2336a1b9d0a3057a0fec1be850107a60de493485f32d09022e43f808b25f2045cc65861f319215143df83fb0cfa19dc20d85791ce610ec1b995751cca226444d8e810fd2147c54384bd31c92a1e0ff8153150d147e0d681a303de6184073951c86e7187c2c0946d02ea05940f5984f30c1022e045887f07f60dcc08b94e3289219e420c939731b2615c9ac843a86e721fc1fd851f082a10ecc64867d0af2632c045867727c61e848ad8a2d210a0dcc3828b78a10b1344b9d81bd311e039ca8e84d50f53544c7b6451f90fe34acc64867d0af239ccc65808b07f619dc20d908508760f2c51684d12682500c89b96a52dd21e5c3ce873704a23db4c2382e70976147c07394430f525bdc0c191aaa8071e9c8ad973aa68319dc2bc8e7328065474ad19341253a1c6412886d128c259a48d544d189a61344ad156878f425a1abcdc1af2f35611e2bc98470a1e0b9aaf6c6512bd9639604480950bda1624c3058e3927a181451454a98d9e52a22ebc63d0bad6386657912d09c1637e31f863d0bd96236816988cb1bb19dc9f158db89c2136c3698f76b1b3106497c9261079610ea50ac93d12fe59c450a408b90fe0fec0459224b1af3e9cb8958d58b026344a9180a2b1a70afc05e58d1805e00ac2db588db11a1d2aa91c05500b2470a789c029000e091c78982e72a46461ac67c651137d633615b929d12852a1eaba8a87041e0f4499a89fcb1471e6c35b530d8b0e4c32bb5c4d30c613eb67d685ecae9711dc03356ef85d262f439c55eb9e22463c1c9538389b6138401a871508d14d4e0da976aa61b1e6cb774f69a8723cca4a1c2b731460aba28ec2b7055e10de36a8f688117022c21b8617319510de04598c910fe0f0c33e863109a610dc2bc851d022e54749a08677078619f431884d32a3a143c073851f09a210dc1de83b707f6510cc3089430f0e14cc4dc82492619250ea2184b909a6174c3248f6500ce1c149a9451d87f619e4695940d046a06cc9cb94491f3657ac28e82e8841b2aa44fe927312d1022eba5887f086e0ef41e1867d041a1604c64857b0af251ac0458117289219e47ed8234811719f443f83c3041a63242bd85810af251ac1db8d2b1286022c25e8f0b22b1250e2c0865f2a3a143cb16420d841a045c10698c910fe10dc1de83b707f619f433c8579269e4e5c15f80b929ae0ba428e8648841b632cc6485452e9621fc1de83c30cfa34ac2bc820d0116025c26a84bd054e61842c486770bd61e1c9c189b8841b1efcaba8cbd2a3a24cc05f86690fae1a1c44c889b1d021fa45438211041a0f441fa822703a2250ac65d8c90cfa15eac64c5571975631e6c88dc9051e354ac62c3eb29ae3ec42f755eb883219e411a95eb0172174a8e6c2bd07f6473476f4af1838e2bc458681dd1629116622c9186a1c31aac87058c3999e2c4c1468caab1832d140eb8b008b33591c683859919b9284e20b82bd07f63b7cc5e8a130e71461e8c382e6ac9b19a4b269724b17f0b8c89f98bd85d21b6c17158bb9e7a1cd2c5cd4cb0e69535ea6b83eab16f004cb8980bca6a7161ca6b9352866f0c4c0aa8336b15f12bc2518b5ab1531f0455f487f957e1f0443f58a1b15e344243fc87f157d627e07f9552847319e40d48238adbf5b7c733589d8af233d2988c63f2621623e0de81b530c1618ec4f92da90ff21fc49557ad99ca4424650573ba24649242f885ef288611dc23a98610e6a039c22a93b6acd33ffc7b055978e0e1bec27049b98f4e26e299ec78130c5254e2c085eb00c6402a43fc9531d6e13d42c0858f10fe0c9c165867d0f8a59a4a30845119ca386c30b946b06a2328275bc67d0aae4cf272fd277013e463a4a9d7ad0cfa397c4a986512e7621fcc4785691cca229442a87c51eaa33fc75b9596b11f397c4a9973b311e226c3f493c713dd623e328973b13de157c73257ad9cbe254cb9d83f32f5a254c328988b90a62254b5557adacce273272fc9530ca25aac44d87e92b3a02fc72f887f057a0ffc8639033021e0434bb882e29cbf49844a983f32f5a397ac3dc1b920315eb633e887f12a6194442687e92b3a02fcab1c3ff0f8a4b6c07a879d311d536637e85f09cbf10c4204840b14bd254ec4589532ac621fc72f8423057a0ffc86390332746043c08693812ee25362ab1c67d0aae4d0a72fd88b07aa2632543c98d2e4a25ca4dcd1372dd121fe4958e5f2ac626e443f988b150e19441fa96ab11361fa4aee821102a651b4c505563937221fc54386512d56226c3f498b6950f622c43f89a6937329f443fc5691cbe622c43f89b90ca25cec54395632d56226c3f493c71cc2054ca3689eeaac71944b9d96ab250b226c3f494a513e52a1eb9d89d49373265c1f78667263625ca4a9c9b912e5))))) (q (q (q (ReplayFast.packedGroup 6 0x9d441784171de206f43df864f135a2ef20dec66904ea105c4178ef107fa5ffc73c92012a5a06f43df864f0e7e1404342889b10de2964399971924c906f620b8fa704ee06f4084830707d24af24d6c41722ba160433095f91f4e58b4065921102123d24185487f87fa0af406e887f20665a045198a132c02051c12381091359481e51c8cc0a40339e4bff82bd14653e9e1fe95f91f4e3f925dec501041921fe06e9358905f27f441782750f7e105c33b8f550f721e34a1687bf241920be4fe882f137d21ce2ae967e907f55bc52c482f84ea20bc32785552cfe2aa2417d7e70cd22a3cb2792f68f9715743e5882f24011f2e327889510e6481a13ac27514dd0dbe33e80f10e662ef213ac27515a90b4697f80c905a109d613a87bf10fe0dbc4fe94c314b22b4c3e5436f90fe09d433b87bf08361ee43c68f5512d250b41fc86690f7e2aa47a98193101a10f441f8399077a0dbc1308a2ca85b19a454794f515512cde04782b294670ff406e96812a6a58024a3c49b1a0109d613a8ad4905b02fcafc42758aba09d231bc89b0cce1a1213aca6f0c9e21fc13a892b0fae18ec06389fd0cf250b407b81290fca1f9c437889f0d0e141e31b87330a0d1f2e41689be8c77022c52c4617927e1814527453d9f6a085a281cba3146109d613a8a6e87a7226c43788990c9e199c28189f284eb09d443f89fd1a5603dc1d8c66725ee1d1444c8877310109d6519864f0cd21a1c44c8e8104ea25141e985f70c9e19a434388990cee63743d0874310ee139c29e846b0c7617aa13aca330c9e09d44a343738c9e251a13ac87f146663743a187a10cee193c3348687113221dc59b84e7310214f407b846b06e606f40da87cb0afa17ac13a8fe5026e134c09d42758f42637443f8a5d04ea0ec21b9cf550f426374b3d85f106e6297430b863f0b120ff410e90b930963f92519c64f14650f4e33483d2a72b04ccad14947928e49cc53051358c6232f2396c72d09e50ec620d83b12d0e44d43829394966f19f42b98cba84eb0fe4b4382750e961cac59b5857926a61464eb967112e9613e585984997fa073462158478e66272ac1fc733147d29764a3898d2ce22972bc6c57319fd3eb67d685eaaacb19a4ab7472d8e5a0faa832c66725ed2576ab2906512b92b5e56b8d08a18b4314c40555f8a96557a9a0c557268146f620191bcae9b3e6cc5b53ab8cbe4eaa63cc1ef18f15d26144974ca25b1b6cbc646a9809a1aa2134c04f04d109ee896827aae77100cc6b56eb8bb661f219bc3f5066d0d3e2ab9852867f0d3c19f530b87fe4c2a8f8c3c123e15b6e2fc96ea914f10a44534633882a18cab56c41f2d590bb614782ecac23015cb085699b1522b82b34c08b15bd44ae029912aaac70af48bd556185425b6a79cc41d1e714d6685182bd082e0fec9ac40418e460102953c40d254d1aa637a86a884d31bdc1344841852a210249bc1cb126d555614a9170a7d7194434153e38c9a60fa839c40b081a273243fc55520e61f0453190730f822ac4bfe887f13c941ce537956120e54bd67aa8aa8a0e741cc9f192f48c7715f431d53e381fe555297ac87f13f91fbe15f82c109e500163f780049ceb094473a507394c62ac443f864f0cce1a1c44c8e811ea22792519c413313d285630289b690ff28543e08ad510fe285483989470c9e199c97a8899114a21dc42a93e3146629841f893eaa0e721fc50a90730c9e199cab192f507e22264452887710aa4f8c72c8a3ea0e7193c33392f5114a2154b50894090ff2854839887f2cd2193c33392f511361fa44c792ff146559a609295638816193cba4487f94de193c33392f5114a215443f951d0cfa102cb3496992ac62a3ab34c64f0cce59a2b50c40b288159a6c49892eaabf1d14b3450738cfa41cc43f4a159562557c50a551d81b20334c3d53e38cf24f8c93d87432a392856333867d0f8a62a407a92f50e86226443b90c5142959a63998760a10b0fc47b85073a03206cc33c8427046e498420187c521093ac6330867920e6035cb6842378cf23ac411b80d7019642340dc8232846f19e475881792d9e06e48468236aa3b03dc50a4179880205e410b53418a92244a11bc23707ce617cb68472f89e21cba75bc67d0af23adc9a0551785620adc01680a2a9df545ca27451f8cee4f8c3d0851ea927524c47554cb8dfa17aa3d4c7a92b45524e07f8904a91303dc0c69582a25b44b4843837f0be134de14b8d36a80700bc2344fb19f6261429dcc5551975022e045892aa6af19f42aa857b19754bce79492f305c94d06c298cbaa4d31d14c404f13848e4e1478982aea37b087c07498bea26f146c37150858f72620c3dd4b79812e115426e4a8781fa61c250ac667237926e67cd82e28d4b0fec35282e28a03181456d408b8116530443f43d39ea6297a191c1ef03d600f4c2a430fa56a0c3a190c3c3056d022e43f808b06463adc19092f9057a0fec1e9968500ba3e74c5e89b92d490f4e045887f06463adc190830524264be420b82bd07f619dc3d395190a02473406a985507a6535c1dc83928a0321fc045968306450f4e2fa85ef0c3e6172190cf7d1f56105c1fd83d3077209dc90d8321063e62acb5043d387f6105c7d58f7d06f21c1415e83d30e6a161ca278887035a0dca1bcc2bd29de0de21e9cfab1efa484c20b82bd07f63b7c17280e706f2) (ReplayFast.packedGroup 6 0x19f441f873f0c76611c8d2862b1a0518ee41f85ff037a19f40ca863a90e7106c7df94968c7746943158c4b1cf2070a1e9c67d2ff50dd6106837507a61cfc33e8a470e665dea1e9c1bd0cfa0f4c33d97c30e7e25843158d030e6629621e9c3fd0e7e0ec44398f970732193c33285ff0d0a226c437887f07a6611c31d487f8c9e19942ff8685113a1fe439f81bd0cfa2a440a990b90cc218ac6818a390e66056452848738c9e19942ff8685113e22dc537864f1a96557c4e443b1837a2b7a1bac20d037a3e9c4df4373a032431cbae90f1042d08361ba8373041a193c0de83b115be24342ff927311d2109c33d9019281a4d24c02934e87630ec421381bd10e60af408589d306c121ce1d881bd0cfa1f1496d982f01e914f67919326876306f433e81c310fe1f14b3089e6841b06f433e953708360ffc0de867d041a0ec429e82bd28f24f449f98d1d26560b8c1de8579069e56ac86c970b11fa0a049b4453d837a08341d893850cf6106c1ff853d077a09147898fa528721ce47b487a9a8de4c9a29ec8fd0cf6106c29e940d0f5114f61ff929d21aa4f9438c43b19222249a106c41b07fe193c0de83b10cca17fc3428899113a21dc3fc820d0cf6598c9c28e7b218e406421d940d01ee06341cc90cd03ca4ebc034853d2b4649a4506453d8cf64a749fe93de841b0ec432785ff04190ec60de83b12cc614f21d8c1bd076206f429ec87313ed0dce1ba864f037a0dcc4d2840312ca19942ff8685113a1fe429e890d120e065c93992bd11d22454213867b2dd914f632785ff0a7a2a5493989e692cb2694493887f0a7b037420190192a7a5d7429e487f8c9e15244f1437386ea0dcc4b2887f1255244647685ff0c9e49cc488496592ca25c453d499b8536472a4b8d6630c9e19942ff868511361fa444c8e8114565bfc939928107a203dc50980bf0422267a4b2c1bd124e598c333887f0c9e4bdc44c889b1d021fa44cd8f5312e10dce1ba81bd06e62594495864f0bfe1994342889d0ff20fec20d915d154a03741cc821702a62a440f1819713b90dce1ba81bd12ca193c2ff86650d0a226443b83731456431c52e80f7306528ae2ff855d30ad0dce32785ff1a960dca4b2c87313f20ec686380f7076229aa1bac375108e25941ba81bd15720c641ff84210cfa28ac9d792eb0f8a4d12515c64f14552fce8468360945729944d6cd4b13cd259673c83758c9e0dd44b289ad145619942ff868511323a0448b8bf301ee042c94089e6945706f455d49ada40224aa4b2c1bd12ca26964d689a492cb0dd40de89651456598c53d4a2b8bfe1994515854928ad28ae32785ff0cca1a1444c8e81057a0fec2108a2b250203dc1838a1304ee54fe2c8831f206528ae2a4985086eb0dd45158abf08425f22515c375145654fc4d65549836e4062a9fc39908423b3a52ec55d14b928ae0de896486eb0dd45158abea85b03fcaa44a2b837a24ac33e80dd2bf229ca1bac1bd285a28ac1ba4a7b8c9e19942ff868511361fa4485926b11c528aea1685ff0c9e1994342889910ee28ac4d644f78afe5a9c0ab84f6935b193c33285ff0d0a226c3f489ad14f928ae21083fb218e406421d80f707064c9c3a1988086eb249c1ba89a5934a29eca9f85492ce10dd633d842107f6431c80c92550876040c0d8837506fe0e0c1db81b70b224ebc993874b0d564a748c3802d2b4628aaa16c965285a193c33285ff0d0a226c3f48973235a2752a16c64f0cca17fc342889d0ff2352c5488a5b02aa50b24b2d06511361fa44b289baa7e34fc49c09562aa6f4694539435787d20f8c1ab553591fe4bfc46e550b903a061aa5fd1a50b3718acc4e44f789ee166aa2bc8e32ca2242a548c5ff297d278e4f1967f15212a9620c80dd2312580431e915d281a3cbc11a49d3a8ae6012439c64f10e62a924b8c971235a274aa63c10b28b25bf2a16c98d1376352c4b94fa795be4ba444d87e925fe29626a5c4132dfd0f66039965a837b06f456a436f9a961a220dec3d9037909d63e08956837b19f47d3969904ea06f433c962301163e9c3df8a591256031c569873f06dd4af61cf983a85a31ccc1684fa79f4e0f661ec834ea4c756c47334fa78cfa0f647d3842926853e9e7d383d90cfa15e404581bd04ea431c07b92630e7e19f42bc873319f1498e0458a47011619e421197c30c2e08d467a89010d12177444c8f450cce21dca634fa787b2022c41fc667107e26fa51fd8791f4e13ca1ecc1bd0cf2588c13a42d187e254dc1ec82d0905b027409f463b905a49920dec96913fa28fc33e9699147e1efc13a81bd069e19dc21287b90f1a542c3a18f550c761efc495942d07f24af49318a2d077a525a95ec7e310ee54d231dc1bd0c7528fe4fe86690c9e4af42af8687113621bc51f80c70e66499251fc1bd01164af4334864f0abe1a1c44c88772c9e19a4327855f0d0e22647408f53147d593ec6e87432a6b03ecc4052bd837a24aa7c8c41d1f21433e20180dd1d8e1ce420182bd01ba62f27d3c2c506113996082810900252fce20e8403057a03748678f3d317a5c320dec1bd0cfa5a645f94cd7acda260a5f9c1bd14652ef61e690d319ad28ce33e937a935b49ac4d3482f8052029a280d6a307562fca0dec1bd13f90f4e3c3864f0aba611c73283d31a2506f60de8275105e105c77887bf0c9e14048d28bbc8a03)) (q (ReplayFast.packedGroup 6 0x257c974c17d12d1257e4af867b084e10a433e8e730f8a03d433e84292d321f142058969137e0fcc9c5843102ae214c56d88952a6e4ba456f495f885219f43e280f525b654a40de895f02f260baa94d7812a5154dea2584ed061d54a6092867d08525a6420589bf0ca210c4a92c853112a399a4afc7c102fa24c44af970712814fbe2b68107211a5604c0d527bab0204fa0ddc42724f663749f787a1037661ac1d990eea9d70afc85443d587aa29ba902c651132d3fce33385552ff10f561ea892a9cbf160430c81a9240a397c7f954c794b249744df53e394b24f8c56d54bf8cfa439ca58c62f1a110dd61ba9018a92f0fc44a054578ca25d629f9c5572e4d0b2686682c907d534c690193f30e7e34c29bfc42701ea4b6c863937f203108ae209822aa87b439418454398cbe5ee29f9c3fd2a593b5e04681f530210e4681686ab1dad0dae0d0839084c30c4c130931303320daa9d5c45127563d5a9f8c75b19a54eae276852d28d24eaa758d7bb1d614f9620f952896bb4dec5ae50c187c243029efc3e102a14e4e005800703914dfe8a49524a6f74decc578926a6f7127425484ab16bd2dce6818b1903b6302a5b8c05b1e6a4b225b2cb732ad6125c5b24b5d96ba2dc2949c03908c91e3e5be8e510522361a373c6e70ece1e3c94952ab80124aaa908c091010a004a56ed21115b92fd6612978917ea0754579532f81b24cba9bcc28b1ab122be00381808f1f22bc3c75345840207f404d8628835706ac0d085908a7b018410243e58e9614f2119d09b0c7e18f411a823307ca041c846937f02a14d0e06d813ea65707f404c913aa62f220424052f7820a499a1c6c3e107194bc618f816523b14af6a219580a4e7026c3128206a4db15b4ab9526981323a7a932c56d0a59496e3b58772a42318045645201813615b409c51cb8aa25c028d6d15b2fc5468e2778012a3231c74669511187d60bf41cb504ba0960e5a862c3e51fd30fa418e970c9f4b0af47d291ce9d770ed475d4f91857a3e427d3c0dd211a5b3c0d2974c9f4b100ca8f80dd042e38f40b08e649f2f03342c8985501020812515c3f3145539761e08e5c9f235bf492d84230216067c0d294c70b2238f275ac26d296a558c1dd8eb49ed31f147894f23ad324dea790c08100253c4e33d842729613aee97083191d4a05bc200943b1fd13ad608481052e1e004a72bc0ff306538f604c81369c27058c0b9801296b35ba49bc4abba33e11143fd87c30e02456cb2487a4954b61e49934a918f761ee48ad8701256a1e942e8926c929303dc09e493992720e84790493992720e9c4a445b98cb216e253dc3a112a929ae9918fe694bb0b7c159490d921a11f20b3c4012606059c7f2821c945752941d3908094273eaca4095192399283632b873301924bfc8c891fe93ef4c8c3de49e386320d6a4e9d4eb198526960c688511d760d824b8c6572b39259665e8cbf094632da493ce131c7a12945b9491589020d74aac4911879e3e441e6490d9ede2202483cbfd0b2a32f2453d59b2b322d62440c7031e220c2a43fc4e30dfa136a439c8a712ad21164a78eb48fff1ffcb9b483f880640ca3bdd7131ce1141e1d585068d970e7c283c50723590b2643f82c88cc31b2c3bd4179a032495486381b11fca05e4846463ba0660c7c9f84471876e21ca237c46f08e221120bec17d15a9166e2cd87fc8abf00c4ae9417d82fa157cc54459b910a3ab22afc59b02fa5f2c2af459b8b3605f433e969913fa15540de817d15be06542ff864f171e104c3df91a314dd166e0be98a90abf157c0de8adf14b215542ff86650c9e1a0c44d87e925fe26fa2afd68b02f9141e0aa943c82f74954be6810325e25f1c0bd83e101ae3f940db91d88a0b1994b7943b187e215747ba4373880603741b943038aba141cab7417d837a05f456f864f0cca17fc34288991d02570c4fe84290cfa1f1407a8743113221dc862420d87fe4c5a0becabf060619ec0be855f023a06f433e83b10bfe0834be1859a841b083441f44f78cf6109c9c9437586ea4d3a106c20d02fa19f42af811d26850db6207836c86eb0afcbbf9348841b05f408e96690bfe0c0c33d855f037a19f42bc820d06060dd40be811d0cfa15e432796690bfe157c3328683113a1fe444f87e71136220443787e9113219ec21389bf057a0314a0a974509ee58e4547947907324cac68e95a503ca1cc464c807322221412106d7c304190dd60be811d2cd229bc32785ff0abe1994341889910ee60d2181c17d06060ec41ba89e686070c0c39f811d037a2b7c2af867d0af20dd4c238cf886eb193c2ff855f0cca1a0c44c8e8129790c0e181811d2cd217fc2af81bd0cfa52fc181811d2cd217fc1fd855f037a19f42bc8cf519fe18acafc973b06ea18ec85192112d0918ee2af811d022e2a1c5e743758cc21eb4bd8430386060dd21e8c3d107b50c0e08e855f0cfa15e431d8bcf06062a1a31dd519022e3e849ac4375823a193cb3485ff0abe199434188991d0252f4c28420d8c5633d20bec63b06ea08340de8907037a2aec2ff864f0cca1a1444d886f0e7e291c33e87c50bfe1ccc9328e57017e05f431549078c9e2aec33285ff0d0a226c4d487e925fe291a31dc375041a18ec0de892b0cf60fe420d9663218e4064a0681031cf25d74aad933710ff45243d4463b86ea08341d885ff037a) (ReplayFast.packedGroup 6 0x24d431749598ca2436a49ac65f1eae1914548450592561efc2b494232c8a28b21eec41b02fa17040e18195082617fc33e862b15b6141490183dc8a0b045c07f8bc4867b0c3c537806b13fa352c328833d234a26fa19ec9811a9509d61878a6f00d609d44b4867d2d32141419e966f0bfe1994205945712e9141619e98b3135909d61878a6f00d6258c282827512b2102c092843110963a047a889348a0b258c33e96990a0a19444b798b31312104cac595c28a0b352c2824963a0a209d479d841312b23d648d289629eb3199432685f9292e3d62828cf3b0cfa4694b4c841325be3a0444c884b1a965b6cac696a114a13cee49a8f3b0a0a469443d4f3b8f82279a282c505114a215477dd54713cd20460ca8c4288df1704237430f861e2b7a341c13d02760204ac0430fa7e6208c1874609a23605bc90a80cb01ae3f94c2a808103f90d063eb88e4861f4fcc7a6830f06810f763df89bf1552055c33481931df650fa187ca6f10220fe43df81bd240619a420d8677242e25a43dc830f0f3a13b43918f5110163a043f48899137e41443418adb0c120f7456546838ca241443418adb0a8a3cec86dc0bf01c2574452c5051acfa5a9c52c80bf311922d67228a58902306f49019051037a19dc20988110b02197cc3288b50bee03fc86d48b58b0219dc99e96e9116a5a9286dc66904523a0444c90b38aaa1a22828d6df0ca239144c44811aaea5b7a1a0d3f314de01ac0de86771022106c1fc808b0cfa045c07f944b26d60d042aa93da868351b41a094609023022c828808b082619a43df892b14b2485c9d280f905762042828c4130cd203fc1148e81113241447228a50a0a35b2c4b44f21811a3c827d6d6d30409272e47689cb26fe25d273ec8ed1cfa272a7a6c06b13f939f692889749cf73bcc7d64ab7873207f2518c5652c9927d692698689303193456d496f8ca225d24a0c13f0276014c053493f90a62254c2188ea926304ec8db813e91931944326896e90f719344fa47cb87ee1ccc06487ca8faf15a43eb48378aaa371a3b8c09b2f0d1d8e18c840102de4854be9932a8ec310347a647379c26081a35dc3992cb118ce16b82d50a59150e3f4961280d701ac5374459931a497451843e590f649721b9c03b08b1071e33d8427281a5604bc3417b8cf6109c32f81c726f904e60bd97bb02d208c49fc813885eb3a6c80c819f084e19eca0690c709ee51241f58fb13031030617a87630ec2150c06086bb05222322192c771064901ae0358a8e867b39cc0be43179a4e43ec657406b884e01ac76591c0849f5fac865932683cb29144d38a9305760fdc3a2840f22cd05e6863867b084e4cdc8a48435264d01ae33d8427062e01ac80c940d02f20ffc127833d1cf639e421d90cd275e07944b442378cf6109c9fe9051264d079680c84270cf650340e2814d1e5e0e64bae8373270a530c3df818d0cfa05f4070846f0cbe19240e383e500fe4a74af883710a1a42cc09f85f700d208dc32881e50cce1fe444e868488df19f4539433d82f2093c1ff867d0f8a4e42127d0c7020619ec21381bd037611bc9c493851cf64cbc39b9409049e0b267b68a2c846f25fc2aa936882f325a4213823702f20fe473d8e79218e040c213867b281a4064bae82c9202e4ddca324179846e19f40bc969902fa4064863867d0f8a03d445c839103624fbca5f4179846e05e433e96990c6505e68638103084e19eca068178846f431c08184270cf606f49c4883707f208dc32f944b0b0205fc22e936b0b7a0cf421d4237884e0fe40dd8237218e03dcbf695751262399c44d87e915b659f452c4931942a199c3a2855510fa20d44c38e7d133d20de0dd81bd046e19f441b87c5117120de33e9699218e03dcaa598b1106e26144cc87450aaa199c207983911af21f441a446f8cfa06f43e2846e917319ec21380f525b654dcc174837948a199c342889b0fd259f455a4633b16226a4ae78ab72cae399a0e3c647038d0dd64a0937f126101ae9f9867b084e01ac0458374838f197cc0185bc80d754a433d8427218e406427b934f29c6512431980b9269206f4a25818321b61efc03588d511ae1efca9e406b927e431c07b84270cf6503480c8569106e185cb2d868907b201ac03a8899113e260441888b7077a071c2ee85db264e331c3a195e305ea1d8c35d88b9103e333249fc93f2e8e24ba41bc745106e1814ba389b6906f15a4344889b0fd249744cf840f106d54f6af0890111c60fdc333868511361fa468d8922a0a34a74828498194125d1c4c0552987f219ec21390c721724064a0684f729c618cc0e253f38cfa3c8a9c8c42701ea4b6c95a870105825b1273ec40f307120de15d866701fa155c7e88837106a18d444a93f290fb225443e8e7d0d014e2e2fc89b6a17306f433190b92fae08729bfc5692c7a497299cc565249d470633e8f689f4f10149bf4e5ba3824624a8f81610c823e9a4afc65107e63fca18bc317151d22d63a587030bd513ae8ad9879280113a62aa95b6862f0c5c537446f81c20ffc96d80f50e0262321eec56d267105e60bc938f0cf6109ca0690192eba4ddc8638401234a5544164939087ab023c09f431792be0f5218ac1250cce102c4c389bb133a0aec3a28555307220dc41a8833106213a4275887d116a0f742a18e5b0ec20c5418b86bb08dd257e214867d1ed2))) (q (q (ReplayFast.packedGroup 6 0xd2e2fc8ada840719941a5820306af5634b4d9868840719941a586851132229474088552626080c549434b90f61a14452885504062792174c93f0865094ea3c8a328473016ca33420388660e8455441bbacc6431c33e82e9273e039c1298271267e19ec211951b021a384c1ab81a9037608e41a5879d012600a4017802d231e5ecc9fa820328425bdc77586d7276e15d469387c516de28821abc253267e039c0868e130cfa0ba49cf82710cf6108ca8d862b25b2024c9aa909b27020f4c8358eeb0f4a0d5c9e8462b85d2094c99f80e7021a384c33e939f0cf6108ca8d862b26aa45cc1ac911d0ed21c6a315ce9b01cd0bfea63892a84e307c480c4253a18e039c12983c10cfa0ba49cf936308461f1497582ff1a3a505c516425381ce094c863810d021e1cda129c0e71d3619f4174939f0cf6108c07393c104a618acaf293d30ed21e9494e82708c57397c11c93d31dd65bdc98742538cfa0ba49cf80e7218e043c0868e130cf6108c9e0825306b244743b4862b0e374f443d2462ba18e282433e939f0cf6108c9e0861f0c321e742ec871b1dd62c9436e857b0c55094e33e82e9273e19ec211825326aa502407390c7141219ec21193c1195e28b2129c0e7218e282433e82e9273e108c11c87970f3a094c317d325287918ae47a85a7a482288229fc26f056908e688d823887a74ecc84d8013010e49da101c17304060d2c69d83588697187c04a820285fb54d448942e988463b2c0734111998e31242e48ce681cf25a408898a901cd044629f80e782220c9c13a884701cd05ee21293a307fe0ba481940e7864e09d433e80e70f8a044421293a302fa13d41ff82cb02f640cc1749669011620dc0e183d308a231542c78ce5032a386c5de824519410ba61ff82bd01c2033c4ac82e9317a0bf400940e782220c9c13a8425274605f415e817b0cfa51e48e283bd237a4d6407080e701aa46ecb34808b00261e9c3a485ff038650642d38f9f06961cd473a45a7830618ac612453f8f7e0c9c90682748a770fc452c450d883a09dcc3544d19d0659b2088d2e902221efc19382750cfa4834b4c4111822233220bfc87f09c61c6436886cf26e5044633e81111cf21f12088c67d0f8a169c19382750222033c0bd867d222a05fc0e18a9706ea439c317871d09a2312c680935508b624346638cdd19d212342e48ac6819f0b0c08284ef019e02f2268c42503862a5c1a592f706ea18bc65e43758ada484409e813f0212560217ec1091fd105fe19382750cfa0dd42d385810cbe044419382750cfa1f14a3c82fd09a21e0422d871d1dda05fc0b583490dc658b427785150a1a004c084813a85fb14ec29f8f9f05f9169e2d3811112ba15b49dc48d3910e4fd438485f0902301141448e9504c5169e08893b90cfa15b489a453f884a1e9c3cb8a148a771d243ce96a48223332433e8111234a14fc29d8adf0b4e575433285ff0ad2493c497453f8cfa14fc3e24617a6aa1cea29fc17b0a7e39e40e1811115be46944b48811139514fe33e853b8f8a0c9c13a811128f24d5c268d461069a51b21eecf812a4d0bf699296a4822333241938275084a19f417e87c507f210ec88a98e311aa05ec49986170cc64c0c47380fb06760d245e381111922014cbc542fd864e09d433e82fd06eb44543e242fd8cfa0dd4331924b2606239c3e28401064e09d4212843b06920cec73c817b0cfa29cc65e8c9111a618c423b8cb905fa50bc088978a85fb39e44698401064e09d4212843b06762f1c1ee82fd0a76330a1eec67d0aaa13421bac53f073219f42aa868911fa226c44e87e90ff20f744b4837500e6079c0c68153197a32ecbb5984e89a332f465d84d10c6114fe19382750cfa51e43e244e58cee17bc2f5962d031a11ac272853e91e736345a082991b61234e0bd85550d12226474089c50cd2234c07d82290822286a473c6630e825682469c8d311e63d4c47343e587ca4faa695d49f1135229eacd88a72b3258acb144bc5a18616f25c7cf1720e12b5e24a8e2e952318fc8f24a15a1ca4db241bc67d0af620da503c2bd237926b66ec8d3716a1258e0169328924b2d44a818dd891f35334992477f80ae0282389c3f70ca2083a237c7130e2a1ada0bdc17b0cfa11bcb4c8cc888df05ec19389ad04e90f76492896886974c942c1877e82f705ec1938275218e042c75b417b8cfa05ec3e2422f8496520c88e417ba0320c9c13a90c7021644541938275218e043c9b7822f07f20f742e084230cfa10ec73c8f2f219a5d74a8a902708de28240bd90330f020d2ca348fcb28122e8cad18a0688df11bc1ee477f8f4e1dfc99248f58cfa155c47c88f487bb0c9c13a966315be0f749dc492591ca2404b3e892487bb0f741fc90b92cd215144b180f712562964b2989be94130c149e7936091fb185c344889b0fd223f44bf925d14110dd69848374935b0fe4a3f496f9e22545a4b1cd2b07b909c61388e8c8c2f235430b9251142a24ba3f0c7e104d5256615e83ff252124d6031824e8a0b0b0c85443dd92d20c9c13a8adf0cfa06f43e296990cf2108c11a951125b61d1c56b85dd0bc65d44302933d15b50cf69c7821684eb25a419e87bf04ea0fe4875830f14de01ac13a833d0b82070c4fe841325be202c0ca85ff07f219941ee8505234a106c0be87e908261efc33e89bf0ca22e3c2a2895918d6) (ReplayFast.packedGroup 6 0x40c781909b011a1174ac0803d0a12297c22c8935038e2a743a2846d19e210dc6da4509a18e03dc80c819f0206426c04684e7038e2b2c2fe853a89cf598c5374459a4b2041c0818f0303521864bce8581314d0bde56d867d05ee116474d96430a3e05e42848adf2032063486380f7084e19ec092939709ce0ff4b0083eb22d20e1cc0a44e789ce1522284c51f0cfa0bdc80c819f084e19eca0690c7211a3f940b696011ed1139e035862b0bf21994326855709ce1422315c6650c9a139c53445498cca193427389208a13193434088a5149a2acc55088550a11147e33e82f708b240640c69643024a598caf28adf02da17e43c3851f07fa488439f8579069e54b464c981703e630e471f972f1c85147e33e939f0f1a4b743e8889d2db5116680c819f084e19eca0696432f8a198c17f938701ca1924771920f273d0bfea7c82ff033e601c84d42ff88465f4411a81612c5e190c9ef42f785fe0bdc491845924a2293a22cc9b705ff0bdc17f84590a3e4be448b92511489147e22c82f70c9a147c03594a50fd2213444d96ab0c56241228fc45905fe0bdc863864d0a3e1524a5285758fd2226cb55454981ee155cb298125146d147e0d486bb294a1fa442694a308660e6428f890e88b30bfc97c89a70a9201ac17b88e30c9a5aac1f7889b114a1fa442a84588a930bdc32682ff218e06a447185750a92622c21945498732147c2a44575824a260c2ba83f10cce5aac7a788a5081221544c884330732147a22cd66708b10bfe56f96db11361fa417b82fe8ec7494451a46bb824a242217bcadb05ee598c0358683a94a1fa444d864d1ccd0bde86380f72cc6590c74d82f7131d15261cd899c8a8304944ca44e78bf215242738681113221dc4428541278a4b722bac55711b514ee20786650e8a155443e88353072296217bc9890576199c4de899f0e8a15542fc840f05ed14261cd9084862b0c544c642f791ae0bda1bac17724e50d2e9c995cd1e0a03ca174c173012a081a129c0cf06e906660678683021256048fb8012824b066419381251e990666092819914de2964bfb8abe83330c9c0928a6f0826039c0cc8177061e170403592fb07f20efc17485f7319e094c29d820101320204ad495c12275094e0cc832701ce04941878a6f25f6633c2098a5904a61424471425384a624aa174c0e703324becc67880883330c9c092830f0cca17040358a6f0332562443d8685114a215477d882301cd06661938125061e039c47a834b05d215d4193812514de104c35d830f0cca039c34282d3114a066442a89bf0ec62a54b508a3c8c575a8448045758d760c9c092830f0b82039c1df82e90aea17dc31585fd0bf205bcb208ac28aeb0ba419380e711ea049453784130d760c3c2e0867d05a606340cc857502de45344ce42e9864e039c47a86bb024a0c3c53782e9101123d69d8957485d3170431582e921ea17e487b8b3315992026092942d14dd1aee193812500d627f41938125061e0d2c0928a6f0826194407f928a8aeb0efc9a24253a0524e6a092c25301ce0494970857514b21034a208853112a633c73346098ad224020ddc40913b9049609284291465049609281ba8a77081c0fe85f72b09049633e8d890a7617dc40480e7024a484cbee9544824b049488a8abe8a7719a4073880902de19f4304853b0852103435d83f10f8a23d47528d090c9618a416996590136063455b48f58a7623d435dc53b08521824334880901ce19f448987c50d0a22647408ebb11fa28f229dc0e7101205bc33e853b0d76484c91687c50e7e2acc3998d168d77039c404816f0802049449783c1063250ec79c46098cd220240738933081a29641f888f51d4a182432586ba91eb10344fa88f49267039cbd4880902de19f44979213245a5f743e285550c3e5e32497c125222a245c926841115291d8e1da87629227193452848fda626294a168c2d113dd23d6334868511ab5e8c452480984a620244df4837813e0812404c0e724265ce455f462ba71626ea174c2e914a50496092857584062afa29dc20314890ba62fc8a4e8407484c07341bb8376039c90989e4824b04948d281bb024a14ec17488eb081a19a4aa0820301ce49d4c348f750862212c740822901ee43d488d96d528ea614a29dc125234a094c4c08e3685d304948d282e9081a19a49f142e981ce04940b784010852080c0dd82e90732434c18c913a824b24ac092931d04a50d5e9df884a84a706ec4fe420381ce094c1da83bf073206ec10185f706ae05bc75290f703fe192c0c689fd0a762a4c9a095bc8a7719a429d92a686af080c2fb80e704a60ed41df839906ae19a42ba817703fe0634315891701ce05dc0ff818d31661c6cc00925113311c6e4048a3a8c570494953457586ae080c0738253076a0efc1cc95750c5655d433485f7024a561c953884d031a1fa40ff81531cc238dc471435781ce094c1df8399037615d2101c20301ce094c1df867d06ae1864c4243578e36039c12983b5077e0e641ab471b81ce094c1df839903760ba44f3457592e619442ba43d38b3a0dc2101c0e704a60efc1da839903762b7c5168203234a633c2ba83d30c572a4c40489168aeb25cc47589e52d9a2722284c55701f6554a1abc3570cd21a1444c8e810a12245ca2a8a928a1319a428443d38cca38dc487954103324a9a101cadf0406)) (q (ReplayFast.packedGroup 6 0x43c09288e307ee23ac484864d02b608a218ac81d03110c0e7d6820685fb026c7d69640841f0bf4181800507860494002820f05a10c0e00282fd07fa489217ecadb05a219342a189be85a719342a189ae85a30494547420fa4062b545168733041d08a63348d2b0d09084651c8d16841f08f4698415f8cd255d44df8adb24a65292064c9bf15b62b7ca9d8aa8800b2afc0028a58809306bc74f4005800a147c32783b0800b2b5455f8005009210341ab80c88093012429440c9824a3fac21840058092001448040498a3e0fc449580058092291c024810f000a0b444f3400580920014916816129f2037c092867d1cca38f48be8315143e08f43e28ca08093001496a83e3245a0584a7c80df25da198c0878049081a0324489815f01ee3994aa985450ee204fc04091e90235032696a83e3245a0584a7c80df081a19a4064815e8093043c00292ed10f64b541f6922d02c253e406f80491fe6273a024c0cf1cca01220afd0a90093004c0408136800b2afc024820f0cd2001407b840d04523a04bab40498a520124107810f086d01261078005009210341f9866901ee3a1a064c0f709a208a2024c20f009214a4087815f019227ba0f2c1a125e10126107800500921944a9286511cce0494087810513aa0424328889b250a1fa4781959d017e1524b4e94a303ca0e644ed89c3013209b428e89430f3e48da107c4e90cd2001407b840d04523a04425966d130d00160878005041e0c0c9a0866705a61944343889b0fd20bf492182112e8a2902169c0f111ba26144b589a1018e4f22108c1250ec5083e087867d000a0494181853b0ca20b4c2a788ff146a1c6c30487d71cce03ec1fa8a2f11362f3cac187e90af60634a528211041e290c05f81530c4a4bc428296d503fd153e92889168a77269c181c00506065ce40878529086f49444754303824a13a4334830311b262d44c143f189a24ef2181c3f1081a19a4b36855510963d3c74093bd2bc10b4e4e3925111d1057e0af89730a765672168ce4514c9001655f80052e7226fa024c10f05a201244e442d18ca2399a002c00509d214a408782d0800b0c0c002810f09d214a41698409086e17f44fc94db13b510de328854f1ccd0b4e32895252881057e328864f12d9012608788a510aa5a844e640058606147c0028651009242cc1f787608093049466b8853112a42ca002c58f0cd21a14452885511361fa420682d3248e072c21b8049024a335c730959d003a050c0af80ad0009153e44d87e9021e13a4730959d13d6054c05f85498c4a49ba294c10f1391147e08789fc8a13104c07f854f2aa51016b6f8a6e860714240878405060627844d18a432aca2aba181d8b1024a269c28f88030fd221c444d83030cd26222181c9c713be0324181451f8a3e14a2202c509316210142a489a3024a29e4733889b0fd260b4aa780bf2401152628498b1134e04942ab9612880b142455a85093162049408784050a9219a4342889b0aaf1fa4a528a7c8a93269c284c5092e7215222a1c543294915264c3850911aa55d4733453b8fd2226c83289ee8a13043c28488c909d24a147334529a94a28d228fd2ff0e262abc0ad8a76880b62c44e884050fd218da284c12513a913a60878972886f0fbc7ee440592d652944f04315824a29fa17bd07d0311071e01e917919e1069e0d28b9e821f043c0e38eb6834b3cc4734410f821e40640cf867b084e50348638e9b25f20bdc0e381a5024a19f449a81a7081e191c18a95e51f9653841c89327086a185a18ac5830c8e05d422e85bb29323c049db84e92855069e80c82f70cbe109c33d81c70cfa18940f681a7270e4e5c324859f0b3a15ec85841a7821e40640f6867b084e4f0417b862504e24be449a81c7218e3a6c32f81250cfa57942bd845d034e10d49aa8fc90e762f120d3c67d0af6155499383050a3a630c38e85a6821f0bdc0e3867b084e0694092867d021e0c5486341a5a47a0bfc9cb410f821e15a40d2410f880a043c56f82f70cfa4e7cbf587c5117236e46e981a70b8a31ca202c1c705ee19f43128e0e821f04940e382f70cfa043c9cf97eb080a109c33d8508821f049456f866505ee19f42fb90c7021a043c9cf8f030d12147c44c41a58aaa06921c3d3b71df906960d28437024a10140e39019084e0e1c9f041a5886e049420282f7084e14a480c81a7034a0e1c9aa83eb1f920b0c781981f213514a609281c715be10dcaf0866505ee17dc8638681021a043c44c8f030a3f221480c878d0cbe06340d3909b0b9a4d5422e857d1f9216f2284d0190cbe06940cf8387081e409c1f5864705863c0c84d845d0b765d4ca3494e10a5213a6014950e88b3069ca504437ad224b6a207c65f0c9213bca1c4315862a18642c08679035217b4bd9805f022a518427780b11e02538218ac6190b0219e40d485ed08463d74bd9805f021a3c0ca3541e58ca2498a0e3c2f7038e116456f41c785ee398c0e38e9b03ca103c2748437133a0c5451e44e9933a257c549440f83ca598c74d8a5e83cb598c17b8e6308b2431c08190192136071c00a806b01ee3a6c27381e5086e26fc52c831595aa2b2c2fe87ca83cb0c4c0f2840f0cca0c5432884e8886f4064863810321360234213867b281a3c0c22c89352cc63a6c312927308ae0f0c11b41c785ee3a6c213867b281a40640cf9663218e) (q (ReplayFast.packedGroup 6 0xaee3df830f15a626fc064892b14de13a455482bb2982296215dc3f524ba0aeca6e44e98f7e0c3c56989bf019224ac74d8f5512d22b7c2ff86650ad25942187c0c9125627f418784e912d215a4064892b2cd217fc0be86690f7e59444df821f02a6388c55494f3145a508c5378a072ea913a6187841b019224ac4fe96690cd21efc2b485072eaa0ee47788aa9137e13a49894507819224ac2b489fd2cd219a433e8a6f022e5c9407c84e9137e39cca7244e99d02226440587e9019224ac193865127d65d14a5285fd15b62b2c0928ad486db03ecb2a430f88361efc1878ef1137d0c3e52c89fd019224ac2b4865101f6231211ec3cb015508661f7947282b73f7c8be821881931efc06498a9061e2a3cc54815b0f7e106c778919909d208f44b489bf0cee2aa493587b906260e7c3fe878d107a4fb44fe9697203229bc0c6836c861f4834187415b82b6489cc54415b864e056c1e5823d8f7e3d54274415bb1520ee41cc83270f7e28b4554841b06265304778844114b226fc1f6823d0ca213a433b87b90f3a056c2a0815315b6160430c97f530b2326c817867f1eda32647f697530b7513a60648ade84c3326cbec8c0682b7526caee40c9819262a40ad80e7151d056e064826124262a3a064c261084a62a4b3185cd0192056c4b485ff0a0d056e13083270f7e19f48cc91c5145a056ca7d8a588193173413098a92cc610942e080c912c2141a064c4e90b821efca8280c913f9141e328826109d21efc4b4839d13fa065493585070ffa28b4740946304da4a041f194b88b9b13a44df42618b9a62a4130827509d21efc4b489bf14de2a3c32895e92c9227f22e6c26104ea2a3c13084e9073b25a455489bf0ca20e72130d8a904c2579c74d857d93fa22d453742618f7e62a420d921d151e62a43df8f13233229bc51689fd04c22aa21cec5ff0af908ae72b8f15045509861ce826088273db4510426188260982118c47f1eb6017c11845a78d5641c22bec1970d951596855847f0a9f017c09b44e98f7e4654c544437842e25a2202ceaf0b1904e696a83df245a037c09c4373a5d2085e2028669042e00141b982bd086e194427483fb2146484cb41856523021554343889b0fd22a3cc1694a5017e2b6c312982489d3155455f82172cbe1016002854f06e7085c1b9865108090dce002843709d20dcc4fe456581c21dc21b9c3fb083610ec77b95e70136431c80c9643020608dc84d893503e6137c06c845506e5158e0d481fe8aaf0f1c1034549a1364b2221bc437159514263d385ee886f085c32880050a12109433385572bce484cb41871d0a9202fc21b889b0fd260b45474557842e155c55f85632cbd1576208840d1525155e00285090a9f3e444fe454987f60af476f82e304ae0be4a4e985d19e11426002850908363bdc38e96791459142627482170ca215242848a628a93085c27485632f2113a633e84e91ed22792274c217238213a44e644378ac61a1a12bd3f7026d085e12b800507f619f44df91f324060374977821705e604dc09f81610ae6106c8ae8ef703f2473c7cd805f2dea461c8c2948d05cd095e00289bf1cb646247d2864b04ae10144f34257937e00147d28437137e00148c4864b1ce63e949778e5b13ae0fbc4f7855d139a199c12b451d8e8a18d428e4437886e29ba2a1c01910210c5e14283168a830fd4a98453b883a427a294c66b2395147e201863a8a3b19bc8da4229801a08a2282d1a511cd13a63e0895e89a317dc9bd44c58d5e2d6221bc7c12cdd0fde4ae8966864b03644ac4275864e09d2187c327061d053e0a7832481ab0354a75417d839605f21d8c425295d0e1e2128fbe86f30fa4a77436f860a0de217ec28531c1095e3e097f8845300445cd420f898a5d820e3c1eb2d6105fe0118660824b189422895dd305a054c05f8125265a1b5c1c3400594b2083c28f866912b6001449541258c4a4cb4a3585830f09043e928892a800b001428f810f024a083c0bf86690aaa1944343889b0fd24bfc56a417f813618942b6817f27560f0c17e926c82ff15b4228817e824b049410781c724a224720e3c51f0cd2083c99c892b024b001428f8669024a0f0c04c820f0ca2071c2a2813f027a02fc07b95d10ffa1fa4740889b044a1a140c693a0838f1944334868711361fa438995d102a602fc0fe9489026d049638e820f1596147c3288669021e04942b1868711361fa4ae88713017e054c54782291f9e095412b90fb2fea071c00386ab252d083e002810f25f626fa0adc15b041d0b4e09993f6859f3c447b6415b84aa3f7c87d918d02b65dd409f86250ae5083e7e792091fbe43ec8be918d28fa04fc939857282b73f3c93e92091fbe53f2087ca5915b6049428f820f021e056c1b78a8f0c3e19a400283fd0c9a15a43eb8687113620ac16982cf0786027c9108205031a06bcade8a60859f2b545168733018e0b3a169c6690c9a15a4169868686df0494002820f0a3e056c56f85f90c9a571454783fd06de4884537436f800a0ff4092952d29f628b2169c89f0fce3b9405f93ca841f147c334820f12b626fa107c20f0d761a0c471410f9596056c087864d0c06147c518800507fa04945478a6f244254b438e8229945a057e11e870f1939056e107892a821f0494087860305a62a12087cacb021e19342b2836f09d2057c2a0410f841e) (ReplayFast.packedGroup 6 0x495a21bc15f15be590c21b44578f4e1cbcb74443782be2b7c094861d0ce2197434f87bf00ce24ac55f89fd1fd64c72216d31d13f90fd621298dd0f425eaa1f2c66f1ac90f6633792a6873b146c8a842f396ba1344179892709423872179c4ad1c2103060028ac880cf0bd4179815f15be4be42018067057a105c910921f238a535c8e680d130aa0e7406083b18cee14221cec15f15be0e1e30e812880cf0bd41798e7302be2b7c97c81290c3a197491591e3035a47242bb815f15be06b4007800d23ba11dc0449235022e019a1bcc77904050bb665a8ca3188632fc4b282ed1989019e843806686e745a441f42f585ea0af4791815f15be19c432e861d23c639cc915840302be2b7c0d6800f084a0dccc6242f588063c8c32e815f15be478c0d6800f001a547c739922b03960bd449583730aee045c23b8089246a5d2c1e382a305362a1c5768bd517ba40e45ef43738f4247742bb42ff800a2a9a0afc15f042f48bc094417d8c4e5c720afca8f042e1efc094865d02fa1704339842524324594ba186a10c46189c3a4874705fe15dc9aa8e7329f209749a387170a1e13bc764816103ee07e4009853f145a2b2c0af8a5886db1a3432442ff82fa04a43c3865d0b8219cc90c8fe72e861a8431387990aee4c9473994f905fe1c740ad836d1d9245d40b081f907c2483c8fc91a30c910db6290913685ff53e4339865d296a0eec1b986490a1e13bc8ba83790025085e0949197042e04a432e86231faa0bfc1b68abf15524d344fe42ff825248f4783862302e205f42e082ff2e0a225caf285771186093c01a84570b765fcc91c421786da05f455f83ef15522b6c495839b081210b4426886f269a27f4c1882ff14b22b540638733042d0de61f091f886e752d413683bb15c616321b6c92b025246cc55f83ef13fa19b498d436b800a29521a0c00513f505f60be8129245e296c09485c106820dac094922f02fa4e9c4ea436b825248bc0be8908869f0f7c9af417d82fa04a42e08341a032067c21390c70cba19d49cb934f247a02e4324920f302a1632168c7bf2f2909d60028a6c842f194c990417d94de27f4495817d07de04a4839866d1d124e6c9a687bf101e20cc07c865d155219cc21087bb0d421d0c2a28fd11d725b9452c4203800a24a20ddc005157905f655f8139a32e04a60028ae0824b0f7c11a410f9d6204e2064d8750bdd022e4858a89278e265a002c00527e501ae20681ba800b0324035800506e6043c0bd808b151d043e06482d10117022c0648005042e0dca045c0c9086e00160358203151e0014045817d024a043cb3480c902fa04a4092d0c70cc65f6c80c410f819226fc0878a5881170e74002806b064e0af49e883fb0cf625a474d8ecd2032431c8519361145a07bc1d895a2800b0014045966901925d6c0be8e73137d022e13a8adf1256001404589fd0ad203243348125155253d4b9681930f1a203cade96a50fa618d41b6412582fa198c1fe87a101f604942fb860509ca160456d41258cd201ac064868907b222640928a2c84eb24ac2b480c9000a17fc344889d0ff22264740808b13fa00142ff866507fa01ac0ca972d306e2aa42388a2c824b3a04238408b9256022c0648e7c811719a406489bf12b62962002c39d011600144b4806b107e0af41fe8327083619f4179966b1de2487c8c091cd029e52048a5834f0af21eb467e8649042a30141998c9904b60de47c08f6481170014739839c800b022c4b4954301920014b348125113624ac4df87e92e8a2b52092c66501920d3c343408b92d227f403580c9000a0fecb348665064e022c2fe85f9319e09d476883c3068224ac2b486871132226c74087e926262a6c4ce812515450d06a69826d2d3d09d606480052cd2633c332892b0ad21a1c44c8e81262609d2045c06b0192001404596690cca24ac2b4868911323a04989827507860e1c554427580d60324002808b064e106c06087490f4e2aa41dc952f06d662b415e83fb31763b7a060c2bd1425022e0648005238a01ae06081cb04ea022c1a0806b14de05f4901920501925b7c4eb4341818205f40458217a40626fc93587e9113619440648e668117106c060817d011619ecbea892b00d626fc06486510aea49aa094d75b137d022e2be80c10192022c56f85ff125615a434488991d0227f4b928a6e818325a4060806b064e0e741fd841b0192085c74d9019033e19eca0690c709ee51241f58fb1302a1162060c969073a030453792fb1ce62b3c06481290fae27f2094c0c9042e24aa060ca6f0192085c1ce808b15be1994064855507ca03f41a086510fd61a1c44c889f106221dc3f388b70e8a030409443418aaa03244ba851d06810f9606488ed2bc25b7a1cec0c9000a25a2073ca872925032633e9699083603243df921d01cd03260648a8e866f1bfc1c9421987360862187cbef178617245f4422581f604a45818224857739b4c1641bd80aa0702064c67d2d321efc18780c929862962064c0c912561efc15d856907ea2aa41878ad3137e4974061880310021f9c41d839d15be4be44b481bd066e1dd4a148667159657b4a308ada873b032449587bf0ad20fd4193830f15a626fc96d867b08361704332839d26aa0f94af28fc90bee17e42fe940d00122b6c5658f0320210fd63df830f15a626fc74d8f5512d22b7c2ff86652ca1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31ecbb18ec8800b001443343f5800a295a1bec00510b50db6002860a84e700143064269800a1842111c0050c2507960028a9883a3001455541c7800a2a0a07cc3a30326103407c8222836f48f40b881e50c46032cbe98f2103fd06063df97432d3104361e796a3021724dc5ff40dd80c6015426e409789ba1a6426f408b85960d7c142826d2ac6534c04585cd038e121c04b80dd0216060493c8969036e0b9c15882b304e63ccc36b84d3099212f409981d1070604347c08cc70382170416d8c0d06da09a48848f93194d0db664f86e719390b6e6838c9b19ba27a460341d19e661ae487086d70e460f84177835f07ea2b7c16d81d122c2354c2e285fb18ba442462b41d1a2c235cc60c81d118bd0b6e16d836d0bf238221b6cf95102a21641be85c506da2fda1bece1d258e35121b6c5c52012320216dcc1b18c607446c2426999de33644f48c02836f071c0c092790216558ca6980dd04da022c04b85cd07f60f84124969f036e43043cc9324836f61e41c1810d036e4d4c73285790ce209a434b925b264909a69a98e651fce15e20dbc05b04d20702086c10d036d0606a69826d01160602085d4d304da022c0858181a952150417382a92d3d042eab194d30116173413681c7012e0374085840307f60af47599279030209a67c085711e45042e085810d2d5a15e206ed4d3011609b40e380972ac60374086954881bb071c04594d3050a0b2c13480dd054e0b9c79986d91976121c5cc8cb7192213ec96240dd84d20eec13694d3011617341fd82bd1d66558c2cf8249027e0372123c4e105b6137206ec3e10e8e4c947c093232182016c0e098731fee037204bc247012e167a134c26d0116534c13494a92d3d09a613694d305620924b4f41c78116534c2fe808b29a617341b682692ac617cc20183fb057a3accc3c826d06fa0b7413982b305620eec051810b1cca071c28f85850b6a33243d696210f8916d63df96991eaa18120e3cce3038e33243519698838f0ac41dd87a70f5a1f148609619038e151e4968bfc86fb022ca69826d05ce09241be83bb2d3d0df604582e71e52534c1b68269057a558c1be813f29a6022c173824904da0a9cb4f437d883a0df4a0c80a286fb17cc67884fd26b6246a134c36d2ac6534c04585cd08060fb41f082bd1d660b2c12382e704da3ccc36782b3012625a4bb783990056023c03486d90d721b5c39190e1002a17cc14282ef06be0df41fa8adf04d2151c2da85ff0c0634a411f881502323534131916b009a31f2301d109089a216408c86031f2a2e9c4568d228c0717e46908ffb18b117fe2fd87f68bf330dc71d89e91a8516d669f971f047e205440d811910be16d4244849f089e13ec5dd45b58b6a382463e8ffb1acd16d6249901f1ad509a664c823f102a046413485f9203e16d46b445f9990638a47fd8d708b6b407c2468d7a84d309a4884858f0bf618b44968c3884d331fc6b482691c090df615980070056024c005828517fa16d4c4d8c9906fa33f22daccb9194632fc249881e86db022ca69956304da15dc099836d048e167e2fc82e686db558ca6985771d6a04cc084810b0ae6022c2e6840307f60af4759987904da39942ff82b3056e0924794836d2182071c0a6859f0b6a43243c345b591f2534a2cfc51f0d1a1a4c2cf85bc86db54247e48603030a052432c836d0b69180e83593248bff534c2fec6f929521c5a2a9c10d2d59151e2a988df0a8e23822a9c54d0aa626aa28fc18526a618b216dc621229d03763c387728117022c20e8403057a3cf406e94d32ac64c9428f8f9d04924c0436782728117558c05894d330f209b414282cb0bfa0fec1ff82db0bfe0acc1579371077625a40458109026203642c886030c121c540848747264a4c8c86094cd036a43c43c38617099616bc3d68b1f181e076c68446178b1e121c92f859f0f5a5eb2304c3e10e2e1c7c369860930ea0fd2304c5f30c121f143d387ad218243c40a686490cb21a5466395fb125a2fe46008c032c8e301c4328bfa8c1300143028add2961181633986a32f061a82301c7bf2d323d5429086a30ce61d1c3cc86a108de5e0a045c26d0bfa0b6cab185ff055e0eec1ff83fb01161efcb4c85212a124064c11408baac617f41fd83ff05b609b42ff82af157e0eec4b4839907da02fc301935d0115180e05f80f7136a23942b087d48bff02c409794c4811752ec04545fda9a6558c13682bd0bfa0424a9f45fd81625c2ca648fa1298a204c12385f99e661b3c15945cd857a53a4763457d8cba3a9421b40c98f420322115c66f045515d63ce93dc8ad3186c3388f088aab43941864545af5e40622a0c6cf1e6514fe8cf93328a530fcc840941c8187030c4bb80c712f5030e06180c5140914862129164853f1b5414f451d87be44020b7c11d00ce057c1e091f102de2b7c18d92152a3e0344b899855010e07f2284c65d2605141e3e186a283770e6c0dd44f79eb611fc855953903fd13a632d97c089cb1ccc66044d180be432a1cdcadf000a2b8454783ef09a246cc33a919f155229bc78990c707361efc07b8f710cd61d144258877306614a456a98211595134654789bf13fa19cc2728a6f09a215c4565890d27691396268856f2ffa2b52268c40d303a2b6ca528a2b0ffa28b4740809912924c7a238d6631ed1116632d9672869f057c56f9259069e) (ReplayFast.packedGroup 6 0x1a4c346882d054618ec18483071cca61e48ec94430c5920b618686028fab3c5c24046038cbe180c65f463b8f82084420b823d061a11041f1936701564714151863b060d180e3ac8c288a8f25a43e084170882084411e8d49061a0f8c9b380ab238a3bc48cf87d5020a20b409f80f31ffe20c41518f1d061240d42a3865920c5151e2a3865f0c061d74ae44831827e1f5408280f30066467c7ff8969166e3c44314873f188627648c982ca905b105c055844107c6084411e87d5061a0f848cf808f1cca20b48c981c323b120b620b84410d460f84055862d2446411c3fd47d5860e0a8409e47c1882e1104108823d1a920c341f091c51de21f048cf809d0ae25cc409e813f0386041401a801301e6054432196c68f83105c2208211047a352418683e1233e1f043ea80cf0cb615bcb63801323fa190cabe47d58f82084423284630d5e1aac8c987a50ff51f061088417047a0c3405591c5233e00240478fff006a04fc09b856f12d21cfc5fa86930d1a1f548c9859d121a1924c3c8a3f054632fc3e089d913a631523eac211082e08f40478035027e0c348cf8fff0ade25a48e2873f026e4d9c7e78ef11e862cdc8798f11197e0b2c3e0c7c10936104e62381cd18050c3620b8211047a105c7789367030a196422083e301565d0c33990632d8e20b4c3c8307061a0a84bb1813686ef18a420942cb925a1f52108c41702520b2c3df844107c6207c0558381060e04141848377070652cc8e28ef12a0a084473c87a10ce65b1c4b49879105a20c4419883522624e5241ac7bf0ce65b1c4b4873f20c62044302863f02a24844ae5875d0cbd20ce3df86732d8e25a439f880b1066418c32c8979181520ce099865e9063141c0998bf4905b06142d4919a859704a43e18cc88423084441682cb025239e43df86732d8e1cfc903482d9cf208443df91c5146d08460948e790f8646bc33996c70e7e0842181c6270ec6026c181813c9057585c649481f8ff604a2409cdd50ea2375a408c2551fbe00b409f480b917a289a404d61719211ff620e91d48fef065463647eb883a412a3e5c7cb2f691bc6378907a8faf2e5c08f8b0882b305540ac89b68fab303c605875918111f2eb5480391d211f063e08b870ea62e2a3e0c74d0eb22e323d6c75119851dd6a02910a80031bd400047738d26174a372c6e50dd21bac6bb4771923a2b044d793cd1559167e2ca859e8adb15b44164763813615c409f476195be5cac56d47378e3221fc38e471f9f761c7c701875b1c011c7e7dd871f0eaa37fa38fc7511f751c6e394852e8e271b2c2498b7a8dcf5a4cbb946cb8d121aec254849116d11aee25684ab15ad0e3e991838e8d132d94ab584af093238a2343ccf70ea2342a342c6991fe25a5222cc56f08b11a0e26090aa8d0318fc88946518ca2287233fc3ff13c50d6e1ad8319079919f67fb8ff508cd19a61e6977f079d199e49c89511295199663a8dee8cc710844fb410d830a0432314c6292482504cb3a465f989e197c58c46618b56571a32fc1cd1815194e1d683a5152519461d683a3143118a69208629094212245b4462996be125470446259fe2429cb4a45498c8242ea28bc39b157d13c632090ae89d7448c91544718cb6523c8f742bf857e033405e84f12ddd10ee040808d026a04ccc338f20886b5e84ae142c18ce60f9c15e82c130ee4592113c3f3081a4a9c113839910165ccc10343f5a45e25a20ddc6732f2d061e2c08589030d067e3e18f5482f310048ba8509218e5b4c80c414f9bba54846ec403d829e2b2c21a867b084e598c86390192af63a6cb21938504e250349e08103033e07b4be7817908e206ec21d862907f60fd4ac0845d007a6334a7f43f58ae615441fa873f027e38ac5ba8035091e3852238d7c51fca47d20bcd663086a50947b4414f886a2b2c33d8427218e4064a068103033e3c84238814f077e1cda0a7d57b2032067c86381031e425f3cb318e9b270a590c0a78207007200dc45382af046d053eabd847109d640640cf90c702063c84be796431d36598c213867b08720f0c11b88a7007600d409f85730a16146428b95f10c9205e40a744ebacc63c4a21acacb09d6189486381032032067c79096432af65be48cf86751e26152421a865d0d2a0e6c7098207078219422a4d0c7020640640cf8f21233e15248d993852c8655ec73186230736541c328c71d0c9f53dc3278daf095e36c2327c499128d189686381032032067c79096f90c4913ae31a8abe886b40640cf90c7084e10d42759326886b10d4907918a82db5be433a865d25a205b484696d0847b4d9c11e4635957618d42b8861b0a0d18d631a8aba8c9b5354c52463b826204cc01e9179055202ac34c8af08c6f28a43038a208c6b4bf4716919f0f8611143fd93332af65c248c987010bba1ab423086a30e2e04cc315c8a7159518962b7927a8c2f111482e87fa8c2719d46e846118cb25e92307c40928650c0e09783028a7b4fd429e8280829f053c1f5460d8d56516a305d84713e10b1eb7381288577031432b8561057508be11782c70025093612697f08c130ffc1f5955b2ee203642ff460399e62c7c2478ce48bff0f84a0345fd83de3b5a2fcc4cf1ef116d60ee837c80030d943b396d70f26000446388292035167e251860f10ad15e63398fa90d39147e68085c519d5134e33a865d2f4e)) (q (ReplayFast.packedGroup 6 0x1d5c6cb4831920e32da39bc73705e520b6c60881183be074c63547fd89b61f66afd8aca8fab1c2c37f84dc89c70044007811a85e70bcc2718aca8f832b2c38e82f28ab7156c56542a7854e363a329cd930ebe363a2dbcd3316960a246ac43ff99820afc65f42cb99820b2c66142bf8eb632ea153c7551b2d03560168059215619c415380d507fe091405280a723de446c15f8012854f1a6430e96ba81ab419c355802d04b60a9c855867100b2463c73886530d3a1dcc2db80d50ca7190434b912331a604ecc2a865281ab19c47e98e710d3a1f0432980d524920bdc10040d5b0aa03542bb47c18ade43843dbc51d0f7916de32c85812ef25c6c2db47739e52451c285944a8ee30aac38e47499596628467247478db23dea389cef520e20c1a236c46d15951b2e2fc846901be04fa329cf1d12dd194688182e689c313843298a7b12ad1386328893c80f301e4565423d89c208f456546bb86e24012344c063219518a66788aca89bb13743148aca8d0f3b8c21b459b8b36346a2bac59d262114f665d8755198510fe122843e8a0b0314a5b440b8b0241ba1fbccc907d71d6465f43d988165a849839838874b1cc43a68686867b19cc19e43798ba218b219ec7c32d8d07862fd815703c2346a192c47f001a003cba042f597ea25a216dc3a514e109ee322869e83a3474491782f4837f43cc05e40eb88ca581423140c1864a0dfc0308677018206fc2ba963b01d506fe33b8061270a39ec0a681be81d707441bf8061084a030413d8fff1e1606fc00893a305b604f419e81c701d63f549ad865b12d21cfc4818b72867b004420085052b5e0cf216dc42503a203041bf806104f606fc9d1814d00223c2c7868fff064a19dc2ba828105360a147a090f305f63d14aad955d0bd20d1c11e84e106f204fc0798e8f29be40fc1fb82da84f707441bf832504f63d0486390f3264e17a411e84e10252431c07b86772c464294747877086f310941f58ea7080204a4747873f12d203c45b9935b120509ee33b837f08360ef49a8857522a907460e881e58a0e04a20e8c0c106fe0f22060c3250cee3d041bf806104be06341cc81ef04f615d414083c3078203042f48f4521e604f43bc892a838f04f41bc40c1847a13840e387bf0d4603020e3d643038e48ac32e89ed155a3aa41ec41c783ca074493881c684f719dc12f827b05063bcc73d83c3078251dc3829715047a1a040e881c70f7e49c40f243259dea3d0429e84e1064a2b2a32bc061289a3c3c3db920a8c5f10948fd453d86fe07bc15095b92ac2070cb319494864b3d041bf8487047a0a8463c430383962f245e88bcb17a607d42cf8bc084a31974764821b280a014c7e2420b80be384c8d5417b8ae20c0a035c3ff064a10940bd82bd2746399477f8307057e1d1c3a48609219e09bca0c87fd00c20d84094806b133e25d410593e912d1082e1ff82bf0c120184032813d0ae226c49798cf1226214f419d81fe80d718bc3378129061a0c9421293a31cca0af4183817b07fe0afc304806106c21ff4a0c826f1dfe173405f8abf00d60fcc1288a2715420e84215884b109a3a043f48f532626082c4b48ad102a618ee30e81fe84a304a41868abf084a0c949d18e6502f60ffc77f85cd017e195c4b8880310e2109415e8325274639940bd83ff1dfe173405f91ff0e620b9412893748c5f0c9421293a31cca0af4183817b07fe0afc304806106c227f22fed01900b6431a2a3c219134a2282295c0bb07d513f6212862e86ef2204833430d8f860052169c2ad0e390b2e3a88cba84af02042fe423d8d121b2c35d871316cd0666c1f8a9e82eb023c8b1413189fa2e8c52541059a2a377c3a88dc4802b084420b8ef1238a02ac22083e107c600541e18105026206640b281751cca513cae682568333471420b80ab08820f8400a8105026207e439f83c32dba1c749b3917d03ea0f8c7788f4b2a7240943ea8cf1047904c6055841708820f8400a810507c60f0c9b391c5233e08440cc945903e607bc08496dd0faa1c740988cf10ce61a7c31f82cb2b76568c51142cba726288412a95a3135a43cc4e9423d97462922098d4590d4604c408487d5047a19cc8ce423d9f9e1cfc38e945908c21aac9b0864f17463db450141998156105c22083e1002a04141f183c3042206642b882d30e3a07fc30e8623121a08f4678846126aa459211ec01501560f0c2b8871d082e084422083e305a64d9c8e28a212b46576c54294fb14910666055841708820f8400a810507864d9c8e2821110221a8c30e86230c4e07ec486813d027e4544ba1871d21e60dda082c56f2d8e0664351864303e607e40a84015882e11041f0919f04220c3411e8d490f82005432d856f2d8e47f42a48643038614ac0a89580802b1f041088417047a0a14186844107c64d9c05591c51de2467c177811d12d20b2c243809d0ae25cc4b6e813d027e070c3108105171e1e1c07984dd002a00cc151873f15fe197c51c8fe1082601f43ec811922d632cc5fd8333191d0b2e1088417047a11041f180ab0a8e0b2c1508133060d0b2e20b844107c6084411e8d490a8e1f548e2873f0f820c349b380ab1de2467c31d81c31ffe06fc8c980110f0e03cc09b877319e20b2a3b9d193054628fc3b995fb125a591c562463ba38a105c2a3873f12d2084411e830d08820f8c1f080ab17ea) (ReplayFast.packedGroup 6 0xf9494782d1005e04a40fd83990aee582432d851b0d3e1efc1a1960b06ed0d0e16881fb02520c041f285770cb61a7c0f790ab15be314c28f850b0a3600bcb0493ad251e116c3d387bf0732148c1bb90fd06860ce4819940b0c32282a1bbc2e706ed148e3df8399293a0f1c1bb93150cc50f961f282d10e390f9618082d103f642ac373430185a204a40f781fb06021efc3f1430185a21c74094867103de07ec0fa83990f920c04017887d251e1c4c28d850b21fe5824a91960b0a460dde5d18f6d14020f94477430183f607bc09482d108561f2438e86710dce0164959918f1fa63c4483392490d56510c180808d0e2604cc21d931728161cf412c888486073db44ff430185a207ec38e86e71e2201647e985c104420e6475f8e8506060ddc18046e78fca1b9a44dc89b093e128c67a489b99ba12a466d4899893a33da44bc61911f522566848ce509463442180d40b1eda0c0447848859eda2e8c4ff487d805e03aa3f2c7e5092e128c66c47e599d2123466e47e3a37e10ae31f9123231e58da1abcbd1179a122c5e542d1813624ac09481fb0ce63c243f28adf04ae0e6403482d10fc60e640fd812904ae1f9456f82d107e610341ab842a85a319b403489a9081a03ec1f282d125c51f9612b812903de07ec1cc887d11021efc3f283e5134d1f962b48069110a1f8e5588127818a03ec2a681270fc61f9474087e907a30f4499a488591021efc1ab9286910319c43518fd9097a4f0a43ec09b125520b60178463102719648ef47c98ce21a04b5b84ea84f7190413d479b9cca2a02389c12903f61c3e2b786f18cb63f52373cda11b62122c6e44257825215f40fa865d04360f8476481fb026a032c34082568d0b1cfc5d58ba9176a2ecc145880a8a3f147c62644879aa6353c2458d4c80fb121c03e436d890e0db2134c48704d11136243844c8893121c224444b890e112a111c487044511ce243847280e301c456544a5894a2b2a30cc70f1595129e2538aca8947128c565407780ee2b2a037c06f159515462a88aca8acf159c56544a189422b2a24fc49f159501b60368aca895712ac56546018c022b2a24dc49b1595126624c8aca892f125c5654495892a2b2a249c493159512462488aca891f123c565448d891a2b2a245c48b159512262448aca895f12bc56544ad895a2b2a254c4a9159508963378224881f186420742a7854e364a33bcf170e250006143800089d7187427544b989721a12238c56f08e10e3e210838e819319dc0644687a60a1a1a21fc3bd087d19368a8864c8a0348c4373416d839614020b0c16102d9154e2a9970487ab03641ea410fa5da043a025c04b0de10a7e37f829e8ed704742be44c58d6a13122fcc6d30bf118d631a81288e5b03647cb467d883a44421b7c42506dd19e61d683a90746283a333c9390cce24ea327c65d1d9200ac75146078c421a04a3545e7801e22ba2d8cacb2bf63d0c327449d893a2b2a2d2d2ab09c6060a2c5cd8f27e23652297c6071595103e2c089532016068c20745238cb60b9cb05852e8a231cb4324430181f603f44e04203852e313203ac07515950596b818aca828f4c343cd876b249213bcc3a40e9828e03a478884b10e164264180813d0405051e01d8f110962441c0b28305028e0b72180c6e10076019478884b10e16077c24242dd9f5e220440941df9f5219f20a3c70b20e2051c8a785230a22059417d8301060a03a401d86e10e16162c81e8f450c8620b40ef825d05ba62e20efc31b067e488a0b2c147229e03a493f829b00763c4438586e11de6077c0b285a50a2241d481e85b10cf243b4324989704b916c60a385a5022e4d2c93f8f110ada453a2d2c6e124fe3c440748147229e077c0b284b109661c2c8388ef30e16169454891eb0a5e17bc27698a28b4b019405892d30235059632d852502c9077e779870b03be06d483841df8076051c8a780e91e2212c493f870b00ca004c05881df212a41c42c5c5e10bce0dc20efc65b02cb15b4101414781d200ec78884b10e1642640ef858b0b4a051c2d88e92828f162c2d281df00763c4407484b1096649fc14d86e10e16426488387c9060a0c0417d833f04ba20b40b2814712d120b603280131cca02e4101887f0c91051e0a396d9105a1c7a3e4c70b00ca00ec0ef858b0b4a121478880e9096249fc14d90991de616c4009811b063e4e722d8c0b10172192443f813f0405162e93f829b0e16426478884b310e1077e78884b324fe0a6c38590990b6221c2074cf1109621c2c84c80e926b505be5a18b470eaa2d2a074c1df023a49fc01d870b00ca1b8443e80b1002605bc07493650b1640fc3e484848b1716242c584d1308103a601d927f03be21f40b7852500ca02c407495a11f9d05be08e89691f6605bc7d048819f5e1d543ad8dda90ff1c2c0328671090921f638590991e2212c43bc41dfa4fe0a6c0ef8cb490f736440ea8c6483bf3c44258870b21321de478884b310f6077c65e487b90f63c44258870b21324d6a43dcf11096649fc14d870b21322bc4bbb96d315f9165e2cb8d0090ef01549fc8f73038121c61038af112d1219eab3886690df05240a6886490cf2b2c38b847d114d21960ff82f490b75b0c27980b9026d215e6718aca90ab002c00780a690a71644732813a8a7b14f465f483d8b2226e241dc0b9027520d63c484809067))) (q (q (ReplayFast.packedGroup 6 0x3d7c1c1937c8f9f113c42c886102321f3c13182411ab60ccc60b490b8e2a04a434c8521050a0ab41518693100a1a3436986ab0d5e15dcb319047161619242e887a5077618b44b485a10826241e2478cb6900b1b5436986cf0d5a09d44028cb7120e205408c890d12162d22486c48f1971242e5968b4122d60bbc3a7904f1695241e64892c71762123c5a48fb715c923fe34c8ff10a4123f681e91b091f32c4c2478ce691eb1a64478d6950a42413a477cb0f092a3362476cce1091233b2474c75111d1239647287511b4a12845a548e99b4a12246da48e78e2a1542472c8e5091212545b048e59c1612845b548e1913e1a6437348df8c4e580c26d46cb89b608f436986ca91bb4a4c7e688db8d56116c006848086b70d6c1e748d9941a2962198c8a706622c3c24f8b16866312b419848d795f2124c57a48d58942337a198ccdf09420cc2465c65d02cd2326315900511750c468d890a71eb60c423f1d0010fc5231e7ad862a9183429c8d887bc917b3e3400b48bb917622f424b849b16f922f65b584af1c6122ee5c18e51093238e245cc8b916fa2d842518b82917322e470f84af1c4922e625384a51ca114ae2958648916f1a0c44f48b5908e3892457cc992bb2009c5ad43b387660d62456d3492eba03ca259c49b1625116e356845b09e5120e259914301d6120a453c331162522965458157132d228658a84971621226e58b84ff162922568a896b9027d10ae450861d035e0ed421582048e27225434b889b0e25228673c8f22913f1fc444f8cdf091233aa44fc49f113b124c66c4899999a332c2468cd29113186465f488589de24c2423c4a3091638e240bc6b522d24eba127c9352fd2093a402cdab1b72123c5a847f199ce336c2468cf68fdb1a64c3147938ade2dc409e477783864d2420c86350cea4d3a3b2c65b2b691d1615e841d108e542a171c417057a0fec7d596852902546476382e31a3a266a2a1c3330a851bbe05484aa8ca317449aa45df87be232a2e1ccbd0b8632e22dcd05929210e7e328852c8217061408542db8cce0b6c50b839f14210b6e4a882da89ff128c58744ab8e3a18a21cdc71d0dcd0dae588848b161d0d0674895a70b71057e0af8ade867f0a8c19f4275816a09d219fc2a925c90cc667b84a719b50ca69aa8ed284e3159c1cd4215878205f20cdc61d1db5057619f818881ff109c33a862704e24f04c6640af8dce00e4c13407b8dde577c2e086ef095644bc3a286fd1922120489e8007007e01ecac780ff167e2d245768b01004e1b3410a8af317ea16540a182731116222477387ed0f8e1fc4227906102ba02b4057906d033613fc1948331305a104440242158dfa1c5c07f86fd0902001cac78b3f0d9a3c44596913d1602003435686d1169a164c1b582750bbe2d3c1a0903d03960854a4345df8b260da437a876721c6230445d877686d72d24a548ae5059a293a07fc6fd0902001cac78f11227a170489784a51b46319c5ed8d4d01fe07541448ed30d5a1b446d390f9183e0d045d78fb7102e005a1a0c5df0bca1bf4240800f001a09d48b7896905ff0f0438e42758a1e13ca07fc0191b46319c6a68da90d8e0a241b486f5204620844128f25112609048718793064e369c3b2902080f71bbc37e8481007e3c4489e84ab225e1d1458584a504ea5404bbc807b2282319c5ed8d4d01fe36a203dd7790b1e170417382ff06d6324400c82cd286e355c68a8c6f023e0a240ea807b1f1a408a17fd62717562edc5ca902303aa221441242758dde1d1458586fd0902001c0068f11227a324481884a50032163c2e08da318ce353436381d504ea0a244b48273248a222c7928fb7047e4b045d742758b0257cc3688ed281ff0da41a082ff01fe1fac13a44ab89561b4c94d86ee912320a44484745a0f21bba255c7450956127459f4745968612946ce46ef90ba32e424c848b167e1b4c377851921c21c5a377ccb9093221746488b490932122c59f914115ca1b4c9468b4b0dde1c5c38e86ff050a2cb47db8051102a04643a2826690bb21745a184991b59217624884ab16810db642e888d06d91fd63fa8268910b2234139444984463b74224487b8ce2512a416c02f08ca1aac83347fb813e05f2150c2a1253d1f8e73783928f87408c1b4903a8f37001c233473d892633a2389ccdf11323402378d0ab1ede04f21a1c3431a211a16ba7803c8ccb335458d81d318a116665c28e49092a38ea2c2c94d0b0a37ac2e48dfc8b0b1714332452390f62c32150c2a1054608f2283d0fd20b64ae477443e58cba057c8df8ade873711b46734343abbe33ca180c61d073505f61a18129017a0c04044809b012a0efc0fa91a1077207ec1f2817d0d46135422287fb0c2e51349aa91c504b603c40d2868487cb02f41bbc7c302510d0e09480bd03f607bc1a1430183f607bc09480bd06020d0e2228507037654ac31f9636860302f409481fb0602196c0dd4301817a04a418087fb0772404c22287c3002a456a180c0bd02521f0c0fd91b902510b4665f8cbd092e32e213fcc0d0b3102f60f7901913fa0b4438e83e505a204a40fd81f5017a1a04378882c84af19cc09440bd825202f43398342817b0b441f2802f275a4a3c1808257025207ec0fa80810e2604d4b5c84651e520b9c5d188130d561b7432385851e421e6c05e827f2ad23db41cd8a008687) (ReplayFast.packedGroup 6 0x5f14916813f07be1d0401596e081970b1c299812903a219d432e834f02c23b2410d80d70196426c0924533825214960bc85248a63138465a4325864a1acc23e42db8cf20b6a292c969058e0f3c65a82c702d9123e24c849709162c2c65f90bf196d121e32c80a32eba1854c6a443b83f6443a196c6f904cf1c7401f871684c73384685848d19d9097e29292bc81ab419c35590ab026a0164016917304b6029c06a911b0c3a09ec21d4115822a097c71c84891c8d097e24f848d1c5504567128e0b0926385203dc07b108e22d424b8e0a80f7387c728848d1c6101be1ac930b238d012e20693d6807f239c03786d30e2a121c12f86d511ce01bc64c807b0da61b3c36887150d560a1401f8df51c2a39346be80272272205408c811520ce0d745ba8beb206e5894025411580f6239c03786cf007e37d43688e4d0daa326414286d31c2a009c89c881502321c54298403f84be01bc03d88e70da204543d3803f1b1e35446e182851b5a37140288790807f045482782ef04be1e9c36a88e700de326403d86d30da21c5435586b9050a419caef8481227a22bc2e0803f04ce098c41088251e4a224c120832d1bf231dc6fd86f50ece0da43ca42679ac6360459a8c611b06074c1b3917084c7098c13386f51bf60d8c64541158daa239c0378c9900f61b4c36887150d561ae4142811520ce0d74aef913d115e170424785330af6012c5f28bed20922f0a2bdcd631b022cd46bf8c61094a35e47f88d830dda0d9cb6b404b80962ddc6fb9037094a393c7f88e408a6735a470b804b17cd123e4108f250482123c4108f2504820cb46fc8d6316aa37dc5f28c77094a1c8417886a91be23fc46fd432d865a33f208ac6d511ce326403d86d30da20a1429988211e4a0452299c07b11ce1b4c38a82850a63363c6ce8d511b5a122c02888a9203e36ec7cc8c6906be37142ee9354891f38646f2425f91ce01bc6e386ab0e2a01ec36a848f055e419c473806f19321b4c36786d1050a097c40a81191b7e1d3c6a88dad0a663702247c8e700de1b4c38a8487854a3c441b5c8f91b39097e14281159b3a009c6c791391b8503fe6d58db90916374a037c06f125603fc09a94a9022a1b54b8b8a58823f368c6d9848b1b9504563678cc081ff1c5407f8f110da6121a07fc07b0e2a1f3a037c07b0daa1b4c3688715050a04742bd85770cb6045407f825f06d614c424795df227a01bc5758075237e25a2037c6ad0b4201bc5988b3b165e1a9c590406f80de01d408f84a5175a35846b68d1f18ba09d481e917106ce35ba2d0c6ad195a1f5c13a9144891f123c65345319e22121e585890719710dae08a82a501fe2f5c07d90c713f9097e08a8715023a15ec36986ab0d32097c1529067090d097e34c825f195a2c242528ca684bf1a643df8f1106ad03fe38a811d0af61b4c355835d01fe1efc34c83570e2a04742bd80ff0d32097c08a82a51aa503fe03d8715023a0dac36786d301560a9436a86d101fd0dae38a836b0d560d7408a8531091f2c242478ca88a631c5408e857b0d9e1b4c298436b8e2a045436986cf06d6329c08e857b0a6315dc32d85312c62017407a85a086d7097c38a811d0af61b4cc04425f8d561c541ae811d0af61b4c36785f704be0dac3df8357022a1b4c1528d4c86d717dc2bb857b0cb6366c1b580530eca16821b5c499161d097e355871506ba04742bb84f500f61b5436986d10d720a14245825f094a17dc1b5877484bf1aac38a835d022a0a946a741158e2a04742bd807b0da61b4435585d50d32097c1ae81151b9e36dc2458da6822b1b3c369811d0aee15ec32d85310d560d7434886990daa1b443dc8c9100a6194419685a1022a108c11a96af06b22a3a3dcc6ab06ba04742bd86990f7e1b4c1ab436b8916164c59395ef16a50d5e1ab8b153016123c674435786d6129424c8cd884bf1c542ea811d0af61a6436986ab04be0d5c5e58ae9094a2f421abd06706ad097e38a86ab00f6097c3f689428f233e641b286f50ece1e423bac7b90ee91fb638a811d0af617548638a870d32097c03d86d30d56419c18586510f4e4e3455487c386ca331a318cdb51b4a122c6e64531817202c429845d58e2a04742bd86cf0da2097c2bb865b00f61b5436996150c6223c434f87c30fda03fc86388610c3a3d54c368abe81ff15ec2bb865b2c2a1a7c02985a120b203fca2383590ba9218603d871526aa5a4c827923b100b07c47fe8f6a8fdb1c5412f807b0f9f1aac4a147c380f632d2227c027089d1ee63dc8b6309162db23dcc499094a38323bace211c6a123c5bf46519b1636342458d908c6301ec05545d58eea09447d345a19f3a3c6429845738dea1f0a2a1c6f50ece1f0a299d16b05de413a03dc8e7197614cc15686d50e2a01ec65e45338da61b4438a86ab0a86577c2408ff10baa15cc82785a10d3214ca2d0c7150da21b4c2a186ab090215cc8278ff12dc6577a2b9d5df0baa173c7f888ff0af615cc21287b90f8a0f0c1de92030c62179cb2545438a860a1438a82ad054604a434c8693100a1a3482786492d2a5a4c328454385de0a1438a82ad054604a434c88050daa324436986d10a42109448584f50a860eec30e93548a871a3434986ab0d5e1ae43f6904715fe19242e887a50c5a0d7c2c785a10f9e2cfc6d38d4d0a86307a3e7c0270f9d1fb634686930fda)) (q (ReplayFast.packedGroup 6 0x1dae3b5812888b31164094495bb01a04a24acd6fb0251255ec15812892a760840944951b01204a24a6d6330251252e7e1812892935e9c0944947ad2a04a24a1cf09025124fe7fa8128927745940944939ae8604a249bd19d025124d6b958128926756d40944931adf204a2497d219025124b684e812892535b840944927ae3a04a2490d70902512476b63812892375c140944913ac6a04a2487d6a9025124368d781289217468409449079c5a04a247fd607025123e6b05812891cf4bf409448b59fce04a2457d2ad025122ae91581289153418c09448a3a2ea04a2449d1770251220e8c9812890e73f540944869a34e04a2430d1d10251216e7648128908f429409448459fee04a241bd013025120b67f78128903b3ea409448159f8a04a23c5cfd702511dee7d181288edf1e2c09447459fb204a2222c44502511a8e77781288ce319c4094468f8d1e04a2346c68d0251185630a81288c47188c09446218c4204a230dc61b0251196632c81288c4f189c09446758cea04a22b8c571025115be2b781288ad715ac09446a18d4604a234fc6a102511a7634f81288d371a7409446998d3604a234bc69902511a5634b81288d271a5409446918d2604a232ec6910251196e32e8128893b196c0944303893a378a040c081197903562448cdc810304a404091ef1972026c247408d811a339c2458cda811b124424e8cd88103415409491ef0136023404c808101aa1a8cc0e869d0f7e225438940d582524eb409a952b1e22419c98b90e101aa502c5d182e706051c9610081ff013205f238dc71b19ce12a4675471b8922125c67b44ff89fe367c2538b4489ff12bc27f47098e4a216a37cc1290ade54ac4168da30e9a3692339d73d0251199e09496930e4629aa329c68309a204f2317c6531b3118ae31781288c3b04a433998dd212e198a2fac1290e0a196c7c7871b0d6d0f4e094867307a5161608e8c91197632dc58597491945149e29a8cb881b704a4338856f027e036c09e84dd03be149c28986ab0d5a0b74952825e87a7109433d437387a6479a1b7c75526f10b6e5a08b2d04df014437b826a843f04a432d86f920561a2c3a5421b825215bc09f84d7099e11c20c3c6ab08cd05b678d871082d35264c0740d182da21ca033c1290cba100c10d812900ce100c15e80d1083a20743bd40d1843e019c06882810d660dca033c12923a2019c30e984b0272087c068827705b60f1402b806100ca05a42018969030e1884315892a830f2b7c333858482d304a4201865d043604a406891d100ce05a4003806500c2612c0c386152c6d05a6094877b0252087c06891d100ce100c005800f0b1205a40a2826f0e8a0a02137c1290ce21c2438585f4843f04a4201865d043604a410f84032066109433980d104de09b415e881d0ede5c4c2e68f44843f04a420190330ce60344136836f043e1dbc7a24811a3b604a2333c76f206518ae03a8b0c81a304a48e8806701a204e442246058c0a04a216dc2db0ccd17166688c450b8a333230ec1290806476a068c12908061974068821a8ab7159c2ad891e89bf137c31543939ce204a2071c8ab0e21034630e812901a2038c73840d19ce6034210ed8450251034609491d100ce04e41e781290806197410e80d1057a10748e8806706120c1c749987907261d143d387b10b521a7a381c7030fdb12042a7c0590a9d1f5e77a84dc8f9f1d546f047c590d211ca3dcd0e121a91e8e69382f9195d1e5684182b28f231bf448a477590ba2d1424a8dae8687371c5a884ad092a0d0a39ecd4d05122cfa390c6a9113d1bd6ac786a9805e1aa2376ccf50e7a340236fc08f0d51187e2578db081a70ff497d80d2825b01d42b3812c83cf01d430081e68b7307a42dc461d9ce6022a15bc2af056e00dc91941d5997a075462145fb80d22044291415f98a62b7a069cee521ae228c06981451f6a004c0d6815e817302e40588eee8a8b1b64a01442b8a8a431a1f0c07525c508a62bf85fb110507462c49636838f187c41b41af835e3d5436f87c521be0f8490d41af9eaa071c0d786710c3a1a5c0e88229085657ac95d91c32c6e00acbd4864705ee1a1c1ce83370dcd08a60e88f55038e1a5c30e81af040a01240ff83b507721c7421b94db2a721bd430e81ff0ce258dc3158647312a0bda0e8d4db0c3a19c48f781af045207fc7a581d084533d540e386970c3a19c40d7842b2f5204cc04695eb257658dc323858905ee08a479041d1835e071c19b861d1eaa49a433891ef0d2e08140ff862b076a0ee437686f52a7207440ad873f11721c56591880a8deb3f4cc6e43378e3a0eec01f83368ddb0e049dd41c7838e3d5236fc3b91e45071e1c381c6866f1b2c19b8716865f0cbc54741c7af3606bc0e395eb08570eec0be41c7835e3c440e38393077213ac3e241c78f461204215835d038d10ae0d7978524563fdc0ff842b2a711b2e38e803f1da51aa601a813e8a4b19ec38e803f084a3b4c29287b48d4f543401f82b08cf75ef433cc03f0e3917566488b912c4e0a5ca538bb2890f015424345a18dbe3f222bdcdb9091a36aa033d22f00cd14ce09f80d7027a07fc968805f0d9514ae02f84dc8a4b1be48b645118c4e188cac9407b80f61a6408a434f8a5614420b0c67b0c91032e09480cb058e043c29290f7086d04961e68530821f15bc06f92d5021e) (q (ReplayFast.packedGroup 6 0x2bb20b9c84500920e1c3388681115617ac24e96f702e617e48a782550d5200d4175935b033105ce1c3817305be51c401f821509b61f0216fc671070e1a042f586a12236012422b81b72daa136a0b9c3870ce205cc34085ed03d21ff412ac6d303bd08ae24e8ec4844f141443688751d02201c1e841eb9562245c09389a681db19c407641b78ce2099c36594ca835b16044b841a3a3a619220cdc2670d965362076c659081501261c388ab0d4212740f5831321c2099c02480b3035901261c388ab093a0c4c12a884503d606dc870826709b61b3c39b8049201e1cfc2a0864b0d0213c44b38205033606347a3822703460e1c33896d30e5a00c48b782df01da1a9c1aa92671de5089e350813f26b6247c3df88eb11c619bc11583770c56089c5314313915621140f581b7070e0bcc0f484eb20ee0e1c455849d108a0c4c56d8e6b0a9a2b52189c671070e0bcc040892a85c3007c1b1955485470d941d741eb83d62114455849d201d07ae0f58387115612744228545108a09fc56d4255a1c2435404f826684771efc38941eb870e07fc0d481eb108a22ac79586a92a3221149a58121125507ae1c38207073207fc06081a903461a0433898590d421efc455849d0c9621144b382f30d9e1504807873f21c21c6439c87172e520f0c15486b50bd213f48f083df080e461c05f8591022e1de408b891904fe475ca05898a835b19c41c38943035a1cfa0dbc0391e5506b61c387fb03d613acacb87a7115621144b3837731ba40643cb87ab078e06b41ea8031035506b61e381891e560bcc367846f054613f440b84e305c204f40d5d35b125502ce0f5867103f21a042f6847709d6250c0b981630f5602cc19d8f9b0e7d06665d18900816f1d8c058813c816707ac33881f90d0217b423b8e1302c605cc275894303ea0ec43d5833b1f3602dc059813d26b6240c6ed8dbf0a722f820b8c96112be12ecc6f4061870e19c404081ad040a1c9401e8f11035e54e4430894d02e20acc0304171870e00f42a78007035e09541eb8036819b260445c81eb007a5f745948ec1068a05cc0b1834d0dc605c441e84c5019905c67b6880a819b11ec2a795cd25ce55e2032c065130200f401b8725040a072c23f847d0aca1aac89f80cd07ea573497382571181033623e86b108fe001c00781890cb6095c1924065930200f401b8725040a05c40bb806508fe1594ae6890d078d0196441806186ee0f1a01bc061006e1c92030c981007a5db4834806307860f047e98f1109023d6c15986ab0ce2068c0d485e11e52018412e800900665afc09b86492592060438940618b221eda01bc03d130208141e083c300c21acc35587070e164a4c159803704ba21843c28065121e145a032c4f7031219c443785ee80c300f42408981040a0f0c1e0839902a600f4007800700ca0acc11d8f29117211f43388061031221844a68a39157e1efc0cc83ef06260cd441c884d29450186338890f0b42403201ec98109be3ca406682b907820f0c01e8f4b03d605c4b478516807b260426f8f29019a0ae41dd83c10e4a00f426f8f29056601840d593930392118c4378812835701842d88659068224b42c08fc6825319c42d740cd8252260426f8f29019a21c47a591831d3a22ec0d58fe3101506ae4c0820510e2051417392e70e5a3b3c28b40cd9302137c794823d036e193432c84910cba10e406688c91176625422f80351e6643848aa8739026e461c39383df06121a1495540cd8c9a3ca439882e72142033436e845b03563f3439241ab8e620b9c0f581ab23560f1a21cc981047a124432e84df036e1934794830d08724bcc3f78fcd0e4a4abc5918a2c8923260426f81b70c9a0c0e12b8936836f260439f88bb1112202a094c98109be085c4ad817125f606dc2ab40d5860604a2046c08d01a90c0e3188491060518c66f2848b1bd1047e47086a081ff18c408f874f01fd260612b80808df3128c37c497ba1c22452094cdeb1be212246f340d59b5e03546dd40b9817204a2215c42b025107460e881288907120c094435786ae04a2342c685025125e6b78812892ef587c09448f591ea04a2478c8f1025101ee03d8128890f121c094410f821e04a2465c8cb025118ee31d812891bf237c09448e191c204a2288c51102511c4e389812891032204094487d90fa04a24bad60d02510c06180812887cb0f9409445078a0e04a2409c813025125c6864812890f721ec0944341868204a23bbc77702511e4e3c98128837706ec09447658eca04a20cdc19b02511c3e387812890ff21fc09446078c0e04a22bec57d025115a62b481288c9f193c094487790ee04a23e4c7c9025125be774812892db416c094427b84f604a24b5d72102510cf619e812881d703ac0944967af0a04a23e5c7cb025109461288128861b0c34094417b82f604a200ac0150251134e26981288ec31d8409444eb89d604a225cc4b9025118963128128833f067c0944965af3e04a21fac3f5025111c6238812883bf077c0944961ae6204a22a4c54902510b0616081288d031a0409445798af204a2278c4f10251184630881288c27184c09447638ec604a24afd1bf0251185e30b812882f305e409440f981f204a2284c5090251154e2a98128812f025c09441b7836e04a2123c247025114fe29f812892bb47bc09444e989d204a2290c5210251) (ReplayFast.packedGroup 6 0x84c2bb90e1007a3c44240854f25720b22122c4ff1b4237242528b46842725a4134871d0d2e091458b8d0103b6084c8c18c08848b25a42bb869704d207d438e865d21c21c241ae847d1e2225dc09b85812b463aac31b8245113509a638e86973132438483386e684c3226c10984af048b129c4a842139a02129466f41f5914212bc0e8c49b19d106fe6868d05095e2c6a0d4c72505e9038e35490048127438413340818ce21964c6a406f800611ac1c38671093a254c01f858131a25a3c0b6892c808b0e1c26a81e4807f01bc0d7800308d60e1c01f82d32d66066c36581e9198e19444188045194500fe037800308d600fa037c00308d619c41c3802f0bf25ae48f3849d0d3a01bcb3b87a729cd01beb5c849d0ce222ac2859443005e451c2fc806f0026021c02b8d27145901be1c3802f2d7219c424e869d01c6024c455850b073a3a5c8a391e70bf2000c04081bf00de125c3d393fe80df0e1c0b68201093a19c4a218671070e02042be818900de32746858ba1059a29620b6c67130aa178c11540e3805e3a5c8a385f9035e000c2358671070e020403485f103d206a41ac816d01c630242cb8d0e81c7125c130890913aa507c53a4093ad72009e24e83870375000e33883870102000c0498027013e02bc23386ab20ce32e2057c845110616042bb804d8a16255a013c0270006013433883870102038c057809f035e590c034883102db27cc551941f1245038e338838701c618fc34e8377012619c40718647015e18fc1c380810afa0bdc0f481f5013e3c44158835105d9038e0f4809f0ce20e1cc2640af813e0e1c338858112e207a4546404d804e000c04f803f870e1b9a013c003007e027c38b86fd19b2000c04f803f0e2e1bf4365892d070e066c0f482a5055a06bc0138dae808b0d945514027998e300c6548ccd06ca16545514003804e000c02280490e1a0ffa022c2df008a337c1c3802700061a04338804d20aa038c2f5404da0aa0e1c338802700061a0416f817d0bd617b46f18d3d1e1e359c1438a2c808b0e1c338802700060b7c024868105c217040e5804d015e130c2f596f719ce33a4676804519dd038e36a904c815f01241ff404d870e009c00186a10f7e0b7c338869b07364154389402785be0e1c02c80890735000e16f817d070e072c00180950056009c0268c2d185630bc82a84a3186101362e091911996167c6684027870e05f4001802b040202540d7802d05be17040e58027110e17a482a804d015e038c0b68d27224e20644468d010b2a09ca0b6c32b0b3e0a547b18819108632b41518cc681c702bc66f8cdd10821f0c65340af9812301c2518c00809b01346088c150946304a026cc95193a167c64d4027805a325c0158c030ce20e1c04082df05c20254014802b035e009cb598cd90d9a216c6548ce9173a0a1c2ca912712fa23dc40d80c510be113a013c17d012a0e1c05740038ce20e1c04080a5097a13540018ceb05be33640e585c1070e07a4674859f1841000e16f8671070e020405284d5097a0b840be81cb0402009c8a9804d01c6000c66640e38ce20e1c04080a5097a456431f81d10be205f410088d30712447c1c2815d04261a1a026c04d1c121b2471d404d8d7e1af470640038b8232a40718e091c5e321c71d804d06c6164c13487f51116000c773844c81c71bac147816d190a038c43140278ce20e1c04080a509aa12f40be85c103960cd40138d211a82350c69c824518b1009e33883870102029425e817d067633341c3888105be12f417081cb066a009a19dc3870ce2020405284bd09aa33aa013c5f10b821e9c14a86c10dca05b47038e330676009caaa874d1c6a41dc718433baf32321219ac387097a17c43d088d285c319c41c380810cb221142c0952331a225c42dc80a485bf19c41c3808105be2114a9190fe85bf00bc16f86e111f2077a16fc671070e02041178c9705be19c41c38081045e05f466642df8bf219c41c38081045e33ac17085f90ce20e1c040822f005e05f42e081cb0d820a5419a93a92576080426482690d02223cadd88b105be1bac3884335852a19c41c38081045e07a48ac8681099243fc0d78057188e44a465442e18bf219c41c38081045e00bc0e58e2f066a30d40f49159190a1a0426490ff073a3a5c02b8bb91c6a0b846b943358ce20e1c040822f0bf238bc017817d02a64ea426480491c4e1d6c71842df9aea30646908f631e4e09a2126c0232aa905b60b68268848b218c4488268845f00bc02c84b7014907ae338864124921e9c34c4045808a111a0e3c40d27cd06fe004800d0149030e0f589e48167202c0618bb4803705cc16f84c308ee1bf488d88450092259c1c386a100362ca414f86d50bd21c641e08e5d0496091491a923f049a1cbc11787af02b9006e33883872f520b7c4a184f102e611dc37e911b0092259c00d8ef3050210941e081c702f60ba491a85e91cee03c416181bf23c1006e16f8173098612d437e801b050a1c6479f86b9070e17040e58d2d1a6a324439e80270b260db4226401b85be05cc26184b50dfa4a84338838712861a8402481cb0e323cfc00d880b235202cc8d5401b963233846588d030036344a022cedd04d1006e022801a864b161465b84f919810c4e6ab828916910bae07392ca82630b9c09842df82e6066637e8266800b039c5ee8be3000a))))) (q (q (q (ReplayFast.packedGroup 6 0x1abc3558357110601ec827825711e21a743d282830ae215bc01784650266005422d800d017645ec05340938ae203fc4708571026a0cb404941358ae21bfc13340938ae2018c07f856f012604cc01b830b026a1dc41738502826b04d403141378b0206da07fc571026e06bc07f857104c201ea0d7c56f0ae243841338571007a04de09b8015110600dc2b78571198243841a6902d0d5e1b3c36d833b11e2109417b87a50e7e17fc5c0808b079e098a09bc3f706421cc42b880ff069e19ca031c57100c600dc09b81af0fb201840df42618d1a14920dfc037026e06bc031829c835f005401b856f0ae207d42b286b130de0332031c2610ae2018c35586d30db207d40df869700f5018e1308037026e00542b7857125261194004800b000e06bc06682832f6e0cac0318266835f61bcb5f91d30d620cd434b826700f701ec0d78340866b56cc74c81be865715bc4328261002a19642b882f7038219d434e8093037f06fc19588ba8507196419a4261806e04dc00a856f0ae20a0cc3c82610e3a43bc1a88f2906c60d341738f290cb2095c324859d0e2a22ea1b1c56f30f2005432c845f209e399412b904286a30a0c2b884ab04c315c41968283006e04dc2b7857104c20c141598f29053909861418037026e15bc2b8904f053a3ca42329371000e0984955429d8ae218a200ac571002a0cb414e856f21c215c41338014853b005414e835106af1a5c2b8856f1972123c65e4351998233241a7c74f19850a7601b9055225e04da03dc1af1ba9005665f85710ade0054230807b0e62024c870834d053a07d42bd434d8ade3cca03dc07b198215c43ac834d050615ea1a6c5710d2e0a0c3f2407b8ae201ec0d7874d0d2e369425193fe80f715c41a0869700f622e437c93fe868337743a98dda86771b6c352873e853b1d4c6ed91191b4a129c2468b4b20ce36d20d7cd190e9e1d646eb403d93a61d2200ac03704ae0054355803d0f760f7c2b8856f0cf20f9cc5e873f29cd00f62b785710d2e024c0fa826727fe00f44b4852f15b5005600a8697035d005600a8691035f0a0c0d740158ae2413c00a81090ade00347a488f1001e109412b86af006e0a740d7813728320fa41f1834f0ba2163214ed03d214d00562b88fd306760cb43148571065a3f4c0d786970676005404c81fb04c70fdc51682630c32585c36d8c9c802b04cc2b8832d209e3f4c0d78697002a23d434880370676109412b86ad0ade18b4c2d8f550ba2193c324943509e602ec183829d109222641fb894f27f6098a0d7c1af0677095c2b7857108c600240038f491fa60d04324869106750d062b8856f08c6002c357858d0676174447a433b8ae215bcb5c85b0864315c419641af8ae20cb40d74283806e15c4381427b84ae1a7213ac2750932187a13acb41092e2d1a130c67505660ae47e0828283eb00dc2b887ec835f15c437341358266502a066c6710cb23cb2032c6b10d564c9c3318f0a80c31a340304063806e04dc2b786fb0dfa15c4993894707a64aac3df8697217a0d5a01bc571006e1a340fa81350ce2018caef87d880c700dc34681f5026a15c4122403783ea04d42b880370d221f640cc8244806f15bc01b914b00c612e403240b599920fac6604065806e09d4358813503ea15c4133862880c709d4358813503ea15c4031826709bd018e13d82750d621ab42b78135016a07d42b896bf08fa018c9248ed304c100de01b81f5026a15c413386fd0fb2018634b8524806f0cec32481f5026a15c401b896900c21a5c3148f1f228a11f423f86b3001e16342d4860280c307d409a857104c21a7201bc33b0c9207d409a856f0ae20d0443784df069a018401b847d1eb6429c35586b10cc6019201bc57103ea04d426f8f110ade17840d78865040a00dc06683c680c315c40fa813509be3c442b7886f06420d442c085e110ca0814066806122bd0d460fa813509be15bc43785710b1a11fc7ad92fb00ca579cae6434d8d5e160c2c3886686831a5c1a0876d068b251c290915a86830e1c31181f5026a15c42c6800f08fe18a219dc33b0ade43842b88266867715c42b790e103ea04d419d847d0c510cee2b8856f01261a740fa813511fe18a20fac56f0ae242848a886ad0cb209d40fa83358d1a44920fac5710ade0cd409a81f5026a15c42b79141066a2c5c680849919d50cd685086ad04ea4544bdb8671110616044bb432b8e864ffc3a68db109322d1a17bc56f0ae2188c01e42f58d420bb63118621126a1812170d76909050b7e6858cf9092633b2166c8e506d50b260f886490ba60534158c877211a06f2151cfbd259e00ac134c41f03625f92109cd9d113a36820d1c6f1113d024e13482130d1e1a4c34b82a30126068a151d89904d2024c47041a389ba5354802859d0012068a139d6c31076474a134c2130d2e25ec10986970ab609a4bdb90ab2bbe229a134c2130ab61a5c30a94d504d2016423d8267114d09a68708480842709cc87082670546084c83382f2842715dc15190e104ce1cfc48a906704d2084a151d0e104ce1b9c139cf2929aa460c802989905462194005800705620b24109809321c22cdc240837f04e600f4a2942c98aee0ac20e8cdc903a22d12158d4d5055b196443942a3a306626443842878c8e45fc20242738d2a1a5c32e906f223109a61ae8f1114ba04da109c6970e3a) (ReplayFast.packedGroup 6 0x1f603e88ee82b7084c244849f1b61050600a89408267005409941318a5a04c2049c377015500063118627002a1aa48f38e97228e07dc1ac800080fb12842448b10808f005432d869e8003006400a8001002e011c3ae875100fa0cb41338de10dfa0184472407d802e1d6c00a82dd168e128424a8da11b6201f485340478032000400a804705ba04f42f984dd228e024c03e82b30572036c3164115802a1d646de407d802a01f206dc015077648a2049c019228e005402382dd0002036c09f813d112a024c06f90ef0602572c4548a1c81b7005402382dd00320004316807d827a22542f980da808f00640008015065a099c37e86f50599000600c8015008e01f40a0811505a61b2c133871d0ee20a946fa8d150f12026464c8d7d1c9a18b42e08000822b005408a414180fa011c00c80150282045608a904105b9050603e80470032099c37e88ec820b00546df407d802a17e416e8019008e410416f4047802a011c2fc83fe808f006400a8787008e0b7403e875b1b4212248208db080fb00643c38047002a0b7482080ba808f005416986cb065a099c38e8771054a041437e809911d218b464c85c11b1e35440008dc28033189c6608019013a135c4b48a2d151e0eac023837707ed011e00a83cf0b15006631389691982186c3108015027e04f400c804700fa061401890f10cb62b7c43080df0196056c648880b0c160a240ca8c5b18d243bc3a88c7080fb0064313807d079e04a60688cb480fb011c00a813f027a02c431389690c3618d4c2481c304224b22023c0190c4e3304023801516861d741bb8b50808f0f3c0688b3c80332c2c313861b0c42005400c8175008e005409e813f030a218406f923304ba169c12340478032189c4b4801517fa076465a82a907fd00661428cc119221b1c00c8015027a186c08e82cb09a232e4023807d0fb63b9c792823f0e66112c1ff84cb196d03ae0ac88a480f70ea4547407984ae1a7a038c62712d1010e1448c90802f005c0218b19092a33e200bc01719d901b601a90bd2b1e15d481f40618d1e1bd409f86a90b3a40fc85e4043802e2c640218060803f1a443469143007216b428d850b041e1924357801f02920e1c2c6406199da126c68540439632005c0308ced0932340a00fc03902923a8cad64017802e066458c84a71a15005e00b8dd519c2007caef8f1d000e563c43d850b1089007e67097b70ce201ec0758009000e1204b5f86ab08c216bc3e540178e1a005c5b0801f16fa12a45ba8043171216cc57d8079093a142c0388f111a2a2ce403685c10ce21dcc3248d250bc23fe458240798dba5fbc2328009000e5edcb5f81288087007c5be84a916ea010c68a85e500e21c1c8d8807b0902001c0754071893a142c47e4043803e2df42548b750e1a1d9c021849d0a163c4459c806d0b8219c43b986491a4a17842a18b0480db2b7c7ad85c71609010e3868f29165644842c78f111a4a05fc57d97b70ce201ea00fc0430bb6007c8a1865f03a1007e0218615228e2cac36085db160a176468a85cf0ce21704386903f15ce3c4400f8b391a4a408c4108f2504820c9c2a18b89202a20d2021d7b7037e2dd47b78aef214e14e45c34017895a338400b804300da5edc0df81f50b5a30f40e686c3191101b600b84ad0bb601b40df8cf880db450c32f404399c212bc00b807500da01c42568e3f008619c47888d8700f22dcc03dc8dd1e9501e633885c1095e12b471f8079093a142c324903d0bc234546468573039a1d9c61f85b31ca9010e7378d870dd63d6cbdb8f6f214e323428d8bf11ca62efc17880ad00f5005e25684af0e1a010c71f80171cde1e3c7378d871eb646c4bdb8f6f191a345428d8bf1204622f45df4017895e12b40218e3f0ce21dcc6a38297002e19642c086490a16236c2328009000e5afa00bd1211e22361c1ce8bbf0ce2170424e850b0c9240f42f08d15191a0da48118825104e1fcc3ee9045002e30fc5f88039030e0d72021c4ad03a206fc11d82610b8218542ec85db228e34546448c992bb23c4402186c1052e35f41b490231042209479287f3048241140ce8327187a0504b5e426183a206fc11d8e6f1afa3dbc3618ff1214e2fac6448d151c960bc41b48945062225520fac47f03ea11f211dc3870c4622bc23f81f58d561e6a0e8c9690c460e1cbb241bf8d221a3428582830c92173c23f847d001e559a0d7c4cd2d71064602c802f05c1063e46b8af681df1964c3f9053207e03ba099c68f05e9047e08f8133026b0cb43658946823f005417a811e826700540318133070e068a099c01505ea018c3168671123a2254292889f066201648c78fd32dc5047e44a8257123902ee00a87f080cb126c2498af680c7018c05d90ab00ca005438d8063017642ac03280150dd904061e7986b0799019603280630e1e42fa07fc01510e502ee03180650ce202ec4ae96b8817700544224063802a019409f809300c602ec3ba801519e902ee00a885c8127196424e915080cb019400a811f0d4208ec031408d802a1a8203dc07b031e06443f0407b8f9a1f1c41387df04d6064c0804065802a1e440464063802a1a6c33886f0806f09d40e84015802a196401b856f0ae2018c03d846b03ea153c2b2952b231e000c33886150b02402cc688065102501ee03180150cb215bc2b88093217e00bc94782f708ca)) (q (ReplayFast.packedGroup 6 0xfe1dc8092804f208c01380450e3a0f0c1c3819b036e099c37f86810b1204dc0318577007e034c1579295040d01160138387008a196402688450b0212ec26381692d1a1da44874045870e011400a81e4808b04e404983c3145a009c0228093077e0f0c1dc817102d652b42b492f9028a03dc4868fa1034a175457241718dfe3d0414095390c7505ae013809307860efc004890d22f20ddc2b4838707ca1a840b880f1098e0c8a0a2c2eb0bbe21a2013c02701ff024c1e1817c804f009c07f8015125503fe013892b070e08f497c8063016e04f423b830d0235009e07f83bf07860514a4e8c91023a009c1c381cb161632f465f9039095e32e414184b11975051607f83c3145a03fc1dc83c3070e137c44395a281ff208c07f8387040a081c09c8145031200e426f85e9103d03fe1c38659037501363118177009a53b415580ff077e0dd474e82e901120acc87f816b035a0b4caf382d085a70efc1fc965d05a35094c1442b3809a188c07f83bf05d23a741fc8177055653b432c877b11560accb2e95a930510ace07f86230d02196416988ab2bce05b641b881e81ff188c32c80ff02d90aae43287fb040105b60b6892a842b32f410a8bfc82db188c32c82570d360134a76817702da3a7404490ff09aa32f45fe8cb5042b32fc2da8cb682db013431181770676085c1cc865904ae1a743df8abf086655c442687e9137e0f6c56a404d809a0d34311816d00de42ac16841ff9972125c65f416d82ee188c0ff8303009a0d3410a845d0cb221cc32e82ab02da103a155cf5b006d0136311865905fe09ec10a834d02ee188c32c8e9d05660aac1ac85a3009a21ca10ac1770c4625c42dd816b035a190c3c0834f042a080402a8351065a1c5c36586b1264e198c0e44351869e05dc31181ad215619644b8864311c21a721a7c62302ee06b410381ff07821c74463434d8c46018c2bb83418cb2188c439433b8ad6181a0bdc17b00c5035606a849d0c02148c03181cb15be19c434d8081039e00ac82b94cf001e521c6668ea309161df206ac5230c02018c0e580d501022b7a06ac5232d720cec29180630396035402c9057039d0cee0318576856f032c00a869707ca4064c3192db02f222cca8482b6866b00542bb425184a200acb5795fd06c10cae2c385830c590c8634b8b1e8103185404041f58b0206dc0fa431189ae250a129c62d00c5067600c862c829f005417a4035806a189c311819c806b00d430d86152b3e053a01ac15b04a600d40e1901d099618b407785ab0765056e9a586211d55053e30d861502b500d612981c3006a55b4077403584a600d4316814f0dba114c18896d302790c460e185090cfe0c0607995cd1e69094e01a8675027a02c402d96d3211a232c0a6903f01e619848d5414f9ffa1884234814f0d1e1e4c129814d207d053e0828015029d056e00a862d0bb613740ad915084eb005432d80df127e09d217bc8b512760f341aa42ed86e211a2173c61b1de908ce3b18627130202dc498823305c31aa492f42d38cb205dcabb42cd996e32fc2468cb8824f26344e68905024e299a159c063040e00bc9d44115822a331a126c36704990aa64fe89bf15aa4f5449542a5943a270c4bf8a2511f60fcc6524255847a136c01c8254853b03c401880b701e509d6c43907083a3074413a407d80fa0daa11dc627070e08ecaef8330852f032c09f813b10b6228c047810307be24a2141c54b0ab2247a0e8c1d1092a12b4675427599ce12cc67b426999fe34442498cf284c7003c003846708c61abc2859400822b5a246214105820a1d7c3ae8dd4820b04540824235883e09a411a42618b1a40fa12fc0350072216a12eccc7048e17242a88ce6848f311c62684931891090e20c81c28483005411fd451027d084e2368075162107d630a82f30ad61854122416b8cb205ac98c411395b23b84121405d80ba044a0bac17503ea37a42568dec83eb126c24a8df2831f196c4ad81f510b501960c78065186e125461d41f5806a144c23386af2ef90766077862c80cb063c03284ad186506ae2cc8cef09362c72098c1f503b204c480181aa841f2a9486341f5826203bc0ce41d98262400c077813f033b00d423386af1f16454412b903e82b7144c338813d00b6097a098c6c3113d03be0fa81d90c2a056c07786230c4202a43148897162e067409841f58c421c720ecc0ef0c4618840ad80a90c2a1c743778567114e067634b86248263235445341218daa04c2077c621033a1a5c311815b015203bc4b4855b16261c7403a889719ed03be0ad86230c4203bc090889700ea01dc49e4121833a188438e86970aa233da077c15b0c421c7431180a9162e0674347815b0c421a5c31180a9112e16742d6822b08ba03bc30a86211626076424981211ede2c420ecc59d0cb21924b9190b6833b067417641d1962e124c588419d8d1a5d7c0ce41cd963e1d6458b419d82b618842bb417f84ae19220bacb5516a6124c5ab415b802a18840ce815b02fe04cc09d972302e906fe00a8cbb1972122465b415b82fe0054310819d0c461c740ad87210281056e0998015025e5c8c26e40bb802a056c05d419d802a188430a86f082ff005430a86210de205fa0c3c015027a04ec02c882e82ff188438e8015113e188400a86230d52050432c81330b3a119435696c10c9105d600a871d113d) (ReplayFast.packedGroup 6 0x9c14282f309b202f4235804d0006021c0128c1d184e0a3c77a8c16810f009c2358003050a02f400f8ef5318d009600f8027050a0bcc05e804d0396012400f8027050a0bcc05e804d00ca13640e580871b4200942ca8449044613e427d888b1baa2ecc77392b9089a1b34648408788d6000c2da828f1dea3532032cdbb1b3a36f46c785b5184501360f480008093362c6c9837d183900fe01f80490f9e3762024c7570ebe375a01fcdbd1b821d4c6e3401b803e260400a813d00c61d8c00d823d05e6424401f8275016e1a040138873093a012402680c90a2d013600f8027002a21cc24e80491302006c179803f229e018c3b1823d269605ec1e3928301b60b72024c01f00c61d8c4c08015027a006c11e82f3212200fc13a80b701e6571c8a7934b041500fe00a83408037007c00a82ad003500c624e88728037007c01f8725002a260403185330ec6006c387829c8037006c00f80151302018c01f87250ec600c409e80e12c06624200dc01f00c61d8c01f8725006200544c08533016e1a8409e817b004e590c2b4804909d6095400d80f30f421e9c02f811b067e0f1a01fc01f13020054031813d0ec6009cb69803f0ac622ac4b3864b157e007c00a86a10f7e05ec1cc80630ec602fc4fe97e1137d00fe01f804d003e05ec03283b5042e00fc03187631302005409e96d310e6127411987b927260d2c8d598910daa4ac2032c03f003e260400a813d00b605ec03180b7004e0f1c0d080130d52237a01fc015003e018c3b18981027a1c3cb019382803f007c3138623070e019404a803f065a1b2cac79327272500fe00f803f0d2e189c311808703e602548a382b902610256313803f0d2e021c03e4065803e189c01f868f084219ec04386970d86074201fc01f03e6021c3138623007e01948a382b9012a007c78788b50cad0256311862700ca451c01f801f03e6021c15a8b251459019601f8095010e189c314403f807e1a343138524807f024c3138135012a007c0f981ed010e189c31184dd00ca144401f4095803e189c361403f82ea1e1c19781aa803f007c31381990129007e3138387007e1a5c312803f0d2e005404386270c4618a48a39119002e02640598177039a1d6464e892b003e01dc60481fd145a0ccc1e08a8e81671a5c36e87831dd60d1204cc099163d00fe313803f010f07c404340999a22126c67940018132000401ec25712a5000600080270afa021c04c87fb0402054c80c803d0f7e01a405989171562026c4d340b3816623ac48f88e30ffe5992059c0b3136625cc2b081c681672b5404dc561018a34bca0a4099813211ac00190aa813300f40438001013215dc0378adf0136314c47087a7251e539a04dc001013215dc0378adf010e1b2c6294099810e1f2404c86cb0165026604387c902bd021e3138387215600f434b8087113e02563658387023d021e1c38627215600f434b81fb03ee188c2fc90070e8e021c12340898f4e14f2043d0ab0bf22b7c16f9147039632440438cc70f4e0e942a88cfa810f17246018ccd19d609346774001930207ec04d80990e3a00041c38015007a1bc4470403d807a021c33a961a810f03fc088808700d202d401e8089013e02542b584bd09aa1fec49c862715be147c3a1802715be189c2e28c5305560f9406182a507420e9c14a82570f662aa454790ad0c22058ca08911f02b9044607f8087007a02d4088849d024e04dc311868d02fa3dec9aa816b04c643fa0bec0b50d9642ac166416babee52d4907822a826f044424e827a824f148401e411f822a2b7a088c0ff010e15da07fc0b5010e2b7c35086230c4e024c0d7855b023e03fc3658110823f1a0c35040ff8d42189c44f4087816a00544c0809b013207ec38e8001034500f601e809b023d00f601e8659004e021c05e80b515be0f9407f86a1040200ac0938f872a56314c38092b522b61ecc39587a5071a55fc18a4127810e406401e849d0c7a045c1f280690a02502c09340ff893a19643138691035e03fa01ec087016a095c34e87450d3e4a8c31181370f6a5a4c7c49355007904de311952b02d500f67bd86270079021e04380b5870e000c4af846b31bd021e04f808707761f8c043809f066e04dc35086e7251e02d2043c13715be021c04f82570d3a196424e96b902fa0ca480086e682fb251c7e98c52826f027c4ba809f0c4604d409b816b128d04de04f81350c4604dc9aa8f7b059904de04f8137026a1a34311969302d70b348278f7a826f027c3418137026a227a09bc623035e024e24e8078804f009c04940ff80fa1c7445b407d80fa0664198403f84760742013c03f0772009c30b403f807e03fc48581f92be903fe01f80ff0d2e466409b816b02fa07ec055417d807e188c34b8627004e18940b8c6970c5244640b8801682ef343c677849b039905c64958a2d00ee07320b5c417007e189c133871d065a1bfc761922081ff03fc0b4c49d115104de19e80ff861a243401f86270ab603c40d3803f0c4e15da026c0d329561b440268782816742ac42b4045893a1a6a01fc0ff004e011409b803f10460ddc09c8445103e06ec0f2890d01563ee49aa849d002a3f3c07883c3103a001ca26892b164602ca0a2c0150d52423209bc377004e011426f80ab0772106c434861707c619da069c6af28f5011640f8027007e4d541bb91992099))) (q (q (ReplayFast.packedGroup 6 0x324402e9368805b00b4037c285000600ec049402d867a00b202ec36f17be14e46eb402d850a000c01d8005004a00242668055008a0ffc142800300120214ac080e10d1e001424e88cf257214543068f850c9200b46934055910a25ba004c09900110116142871d00060a1401d84d700610096142800300761274338869b050a4adc0128003050a03bc30d803b0002227c8a38045005e021a022c0571ed900963388285000600ec022400980c602a2002c02500aa002401782850002000c002805d028201bcb0e880880df00bc42a8063010e0504b088e6501de405406f85df286a451c1ad405d80060a1401d8009099a00c202ac33d004b00240178285000602a43bf942f08a64c941854009850a000c01d849d115201540128001050a000c01d8005093a00242eb852d005244ac998877f0616037402e87eb0f4e1d1202ec3cd09c2162a004c055004a0004142800300760014177800900ba028402980b32a26108c6939369079a0d7c05e83e3068e0c2427a8c9100de2b6442c8119117e02e41458d4f1ab61ba43af8d5f0f4e23346ae40b9817236c205ec001050a000c01d8005004a136400480550142014ca898d270b7e03bc1ad86d70f050286001828500020014004805d00aa177c18580bd079a0c6406180a112c61b5c99240c3850a000c01d80250002001400480bd079a0c2c02e849d01ba14343d387b10e8902f6004830b00020a1400180051a4e1b6c992405d850a0f3c3d14009804a000414280030076001426c861b00aa2b7c004805d050a000c000800500aa015c1e795131011017602b85bf2a2601741ac911d0dae5c34862812280bb21241e6837f0229002614280030076015402b933112de19143bf80090b7e544c000800500ba0bec05e80c3079a09e47e040c386b24f44bc740bd850a000c1e780d11055015619e828500060494142800300760094067921101220004002841d063e015489683fe80ab0a140018001000a01547b640b984de3552037c06f1b4101560008285000600ec02a912b197632e405bc537178d01560128001050a000c01d800500aa18ac182813a80ab25a4108966309b2186c14288491e1e14f43d38c910c5e0eb414a8ab90fee2792012c28500060004002803b113d001601d8025000900ee00a856b0151009626785f9015203bc0314005800a4c94012830b2d661bfc20e8554804b44ac4b7864506221c72002c6cf0bae14b4895800500ae0c2c38e80550d9e25b42eb84d712d607ac3d3815e800b00a4050808709ae2572001c001003e02dc2b5800500061ff2002c01f016e15ac0008005000608f2002c001003e0014370803b050a43f405b8451017215ac012949d02e62b7c37d8257253a1474629907f05d902e605b8451000a0a14a4e86e1093a007c2b580010a26000c11e825702e6192456f904d0b1a053462940b584ae5022002c003000902ce05c8e8a800b000405b80b3003e02d43fe86d3050a413400f87fd0da60a1494f871931b612743bd801b039634b458380bd022e001205ec01b003e009c1858f81017a0f1c0b98adf18a608e40e440bd8616107418483e905863af4b9f40b7816e02ca05ac0b5016502de142871c816b0a142b5871c81670004001801f047a15ac01b409f8cc60f32037c28b1a9900b61e6814d029243041ad4001805a000404f806f0982250c43f8f6c80df0004037861b1dea2c8a037c02d0002027c4a1887f164500b604f86fd050a1c6425f84b50ad61b3c2eb8942804b127435b87352bfd00061428001013e02d403780e92b450006142809f016a00942b580b30d5611d423c913f016e4ae4351864709de02f41798001005a02848b9921105f213a418d8151281e0dec0e140bd8e161304ad140b7a27e15ac24e878b0bae25b498880330d3613bc12d8259003e004c19c979302a20dec12183cc81670a1404f856b016602d4012849d0d6e1b6c3c585d7221a1a6c00f84c10c36121483880b71dea02f43198f7d122102f636d878b0ad60a148869533069202f42b5813c816f027c142856b016a02cc05b86b6817b2044adf40b7850a15ac36d80b30e960b72059c49d016502d62b5849d0dfa12d436a86b7016713b434592b912dd009604f856b050a02d401280b701c202cc17e84b708e102de27885068167009400d80b5013e15ac14280e1073e1cd43858caf09e202ca012c09f0ad60a1405b8059096e0094a8940b7816a027c2b582f301d232ba05ac09f0982186c77a8cae816715ac2838059096e1164a89409f9e220664142809f2b46029e02c802d010d029607392cc813f06641674099803e0762037c05900dd021e053801b014901be11784b7005e006c05340658cda03eca5e818b101e18e48f6404da38a29ba024c77f1ed900f618c883e800700f40018099010e12a465f403d807a006c14180038132013400f8003042a000400f8099009a000c0e580491b21000e00184c91975000e001801f197a026403790ab03fd000e0008099009a007c001809f1b7636f40328497005e11946d686ab072900060f78000813f006c2bb40038132013400f800310fa11ac37340998036026456f806f013e32ec26a8576813f01bc00d8282813302642e088d108da32e204cc4d51976133c26a809f0b82234400d8283003e13c44b686cf209a02562e18cc6810f007c65e4025803e) (ReplayFast.packedGroup 6 0x14aa01ad863003e094434b86150ce2007c213867b2dd640640bc84dd031e06cc79b402d805e511a014c625001900763df801505ea0e6400e89690f7e02ac56d8257008e26fc56f802d005227f2016c25704a6005496d80f52cc614fc8ad86ad0e4651bc11a86a10f0606740488240805310d455f401d8f7e25a47aa839901562aa41d18abe802f19c430d896a801b0b3400f862d001a1efc0a78adf003a005c4b489fd032a00a440281cd00ea24aa014c7591899007600f800d0f7e181200bc01f0c5a1efc0a78adf0d1a25a44fe8195003a005c28c86d91e661ce4333946f128d00769478805189d0036014800d059a026436f801f0c5a04cc2ce86bb07fd003601482690d1e007c316865900521a7c1668adf03a2201401780a3001a00b41238099050a16b42d5859d29be0974afe80a300ae1e9c2a88ce7195630145e78b9f19f6050c00e80ad05e2423a016c01f0c5a19642ce855b08ca33fc356868f231500a600f862d059a0054346975f0aed009644f86e70d1a007c3168015004a242c44985a90a1e15da012c6e70132227c34b80ab077a0edc00f86910c5a005440f8837004a0cac2de85e720ae18a2012c769106d001618292a880070004357828501a6000c00f823d0e6e11540028b23093a21fc77a8147110d001600086af050a000c00f8737293a43f4069823d01d2115400d86b3195e01fc26290711efe0a1400080d3047a1abc39b80e90d66527426290710149000e142800101a61acc3578003004a00a487e949d005a456c002827c805b000418e941a805313741738736804b000c142800101a63f8c1e783cd06fe0c741c08025005a19f41a3930d1dea047a012c0250001000e142800101a632bc1e68003004b456c002c2572fc5000e002861b050a00040698caf079a0f3c20e80250202063412b97e3068a1a2404b8003060e0f7468e803480070a1415e8002804b1e640004005800a000414280d3195e0f3435a86b3004a456c30e4025a1a20f3a002c0010d5e0a1439b80d3000743f45914001800a00a400080430ad608f43fe86d30076000c142825731b61c6401286b1013d010e142871d005200040028036807700a424e81ba805300040028029008600ec2b58285000a03bc00a8029000205c201dc0030076186c02e828501de01bc0b684151cf212740c296bd07fa224c0a484410a261a3c324406f800a00a402e806f010e3f8c0448381103d022601d861b02da0172043c05d050a03bc01d861b08a652743c1963f02d901be00280292b45017601480052b4600ec0018285004a0f3430d8adf00020dfc8448114809319d411a4035827e00d457e8203188100ee014800500020742016c2572a9900a602482850e3a15acbb3803b000600941e68029000a108405a86cf00ba572c016821f19220c4c3a885b680bb0e046634049850a1c7430d803b15be000c01283cd0ad65d9c000878d04ae10843de821f005a3d0408a403b850a1c742b5816880530a7c01487310daa0a14bb3871d0e321e2c37d911705aa207c00182850cd20092014c03b000a00041428049005201746d980171baa15ac36a8f771b7e14d46ed4029800a00041428029195e1c742b598c300de0a346a785351ab1017614280050002017487e945d0085017614280ef00060b5c02e90d9088a19a202ec73505ae0a1400280030002010c6d888f91b7a14d46eb8701103e19a2024c03b000a0004142870d0c320a4465780430ad635446ab90fd293a1d543af940f0092356201dc28501de00145a4803b11f2451c87e949d09960b5c6578d1d02de522c024c7af124900ee0008005168200ec021c4dd0ad618a201dc2850e3a00ec2b58b4b0a6a2d0a01dc28521b23ddc5a48d570daa010a016c56b000a0a140018025079e0f3420e83191d4e000426e802d0a5a445c177835f09ea324439e8ad910b2046416d8289194500b60018285004a0f3420e80050ad6000426e86cf0169009601680250ad60014000803b0112012413c827700ba0a1404340898ad60014000828500521c1413b8087050a00a4877829f19222f641498d8f0a6e3632043c4dd220a3f8a02ec285053e4354a228c91052652146c74049883a32bc583853b06121b5437d90e4807700942b5800500060004142803b009232bc58386d50e321ac402e8319071d017614280d100dd0126012800500020874001828500924a7c944800f000e0174094406f9b1a363c29a8d9680bb0c64a3895910802060a024c03b005a0014000856b11e60a9c14c95950a6a375a01dc005000208742b5828531b600a482782570c363a847bb85f5001e098426e402d800a2c2a014c285195e455c5834025850a000c2984005893a000c142803b004a00a40549495000a422c49f887706c100a60128675000a0a14001803b000212743bd80290c360244016801127ca4cec80c804511520f32022c285007612743bd861b012200b40a586750546133426b8d27006244ac070881522760c5a018c13b0f1608b4896402d85622fca014c8550e3a04c45f9802f113d00961428003007600c402282850006009400484cd005a0174142803b093a1a7c2a485d70d4600a495c804880bb0a14001804500760224012802d15be000c1429495037a000408a402d850a000c0128009099a0114002803b005a43a403787a700aa44ac14282dd2572)) (q (ReplayFast.packedGroup 6 0x6c4b489610c36448c3d380070352073c04e803329a20f32003c00d002a186c42280190ad21cfc00d867112ca01ac0c2400580320024006801b002a01a409e813f008a001400986cf000e19c430d8569108a25940d4855f0b4a3ccc4c940078032004c00a8069027a00ec003800f008a580c02c86cf027e5b0c006801b12d20124310815b00b6095c02386b50b1a192432d85350306104a02dc013002a01a409e8019007604248158cc280930064009801500d204f401d80072c061b3c2bc87fc8077004c00a806900321b3c0028045001a00ec024925f0d5215e2024c015027a002409f80b10236012400a813f02b61b3cb618723008d012620e86cf06120fa41629323072d00ee00c801500d204f4004813f0162046c022803b02b6006400280130d9e012435a86b109f90126009801500d20064367813f2d86011e39c84590e7500ee00a8069027a002409f80b10236003400d925f269625a418695d7079217ea009c005008a0054034813f027a02c400c8009001a006c01d823d05e6424402f934b0db2077c009811b12d20c34aeb8ef9008e17ec3ca83c480770054034813d001204fc058801902b600ec08d800d0c3613743298ef90c55011e20e983c800b0054034813f0032003400280470c36056c3eb4047802a04fc006823d05e6424477a86d903bd0016022801900361bfc4b48005258617ea002c01b12d20064367801500d204fc09e80b100120014022800d097e4a6402c86650a6a311c0e98ccc808b0054034813f027a02c400c8009001a006c964803f0c36056c0e180450faa3bd413690d509b9011600c8069007e011424e8015027e5b0c00d813d00b60024006861b038205340bf4045802a04fc01f815b001a186c09e80b100124b24b6980450ca6150426e40458012006c0e1841d1ffa0c2476a83e310220c0201fc015027a04fc058800925925b4c006803f0ad22114438934b01820bcc2a089930e7d00fe00a813d0012016c006801b1ffa007492f4033818221248914019802a003465d8cc1006632fc00c809d099e130c01f8bc7025e1d4466181211eed00fe65c80150a6e32ea00cc019197a005409e813f161600fc0ea81db2da62ff2019ccc1002a0afa00cc01500320ffa018cb99025e2f1a00cc05900321eb46604019801a135c585800d09ae006402c84cb198232dc00a813d027e02c40048005023a1b141928ca31f061b541428f76803300342658cc100b213e465b4011802a14f2005c015101203047b640098012002c0248921001a15a424e96630cea006c00a85fd2032109c863824f038a05349be8019025e40fc04b821f002100660068009001601244908377203215a400d85fd038a052c00a9663270a405c274804700c6184c09f821b0ada133427083cd24ca00c4153804502160d4c1c84011802a5b0c165400b801a00540489342801300540048377103e0794c31853f2c9251ba004c00b002a00443498009027e018402480d90e7e005400580110d26002409f8061009200cc09e90192da6003400d801900da51441d9838305ed01b6008800d00c2002c30980150d26002409e80490d52186caab907109ba5bdc45a4061802a002c0088693001204f409f9019045a041c081800d0c36006c0319663115a07140a5806100320b04304406185b2424a008d0190022006cb31800d0c260054863810300c2027404884e1079a06e4127823709b211a42a2904f0e3d01868638427001a598c309801500c204fc12785e92da606cc8f08145209e456c3c1800d002a04fc030824f2a3a431c07b86a10f7e184c13f8abf14a20f642734011801a005492a804924c20244170400b802a1dec006800b00da0062005c06f001601240088015001a24fc75784f30e521ea2037c015001a24fc309801b00de17f480c90c7041e0714081908d30de0e0c3cc92110d5a1e0c11f406f802a003449f877b2cc6184c33a801b0bfa40640b08f8b235a0712036c015001a24fc3098273050e0582031c675001a005432d8847021e0a5c06580d7013a04f4083908d02ce31ec384801880c300543fe800d0c2613a4354989080b3005465d404780e2003201fc01b12d100be2e486f308e5007636c8578801b00bc00e800d010600547e98f1d0a7900360068015066200bc00a9133027900be00681be803b1c7400e8009002a003400d88e1030e17cc29e401d802a0cc4006c02f00c6011c00e803f002a016400686590b3a192409e987905b900be023801501c5003603180590b3a185432c8047003a00fc017819108ca0034356864930de431a02cc047002a2252023c01d007e018c00a86a906e600541ff403f80c6006c338813304a5007600a86f50e3a005400e86df217900760318133007e16741158267003a185400a806d008e00241a1404780c60cb438e86cb002a018409d8083264e0f4c08d403f8f7e149200ec37121c10026664808d00ba002400e8105002a00fc0a78747208202ea00ec083011e006c00e801508760cb44198d8e8013017400d8cc9003a005438e81050c5e023407787470036017442a80090ce2011ca1a80150e3a247444f900f0e7e01bc02c80a70b2217fc82f405d802a0174664875f197501be00d83cf0796105422083fb0e7d017604684d7197d015e28586910d1a007cbaf83790c91014e01389688087095cb49403b80a6) (q (ReplayFast.packedGroup 6 0x2aa40208abf081200744fe803700ca00e401e8e8114b202fc001884b058228b410c8eb3151d007600387bf15be3d545548409002e590c4b4986d0a522b6c3b08615019a142c00e4041800e1efc7aa8aa9157e2b5410483f30082012420487e901ee019c426925900da25a2037c8d915a901b61f9860e800b0014489406b800e1efc497403b951e004e009803a8023004401d4065a7b200ea016c06500750006000802c80d3089c01d406780020aa2031c21300750186000828280bf079c01d405d87c200ea02dc1650075016600082e280af151c01d4055857600ea028c00120b1013e07c803a809b089401d404ba97a00ea024d3cd0075011e652803a808b4f5401d4041a78e00ea01fc0011f0100f6a0f803a8073517c01d4037a8aa00ea01ac257088500ae07d803a804703f401d401f818e00ea00cc0c50075003e039803a801b231401d400b8ab200ea003c00d0016095c01382c7120e014c00380191cf2003c00f856b105a2a3c01d81590ab2301200fc0530032498456f8419003d003e12b803b1fb606140158039105a01f403a8041001d00660298907058e009c00c8021004e0614547815906ee303a00cc25700760004003882d090e159c03a8035163e2c4c56f86970c022c52005c00b157d00360058abf027200ec003800b001a2afc4df8a5913fa4f64208803f15510036005890d157d001e0038ad48017001c56a800b1ce6003401d8a5907e227f2006c25700160064011841f24c22b7c00f8943105a003200cc03b001600644b440238076002c00c8969000e2b5412b803b0852002c0118aa91cb2213c3fc83a3003215a44a1856b15be17dc0cb81e302a614241e48559199d008e0058aa9007601d400c842908120e8c72c88510fce04b405f88a310b60fb42008153079210bc2fb8044803f00ec300823108da09c4679869719d1000e01d8069000601da005c03b2ae210b412b80012ae226fc00f8aa90842001c56a8e9b203249844b4818d15be093c005806903c22b6c416867b005a008a005c03b2ae226fc00f8aa924c2093c56f8e9b12d2084c12b803b2ae226fc00f8aa924c22b7c86380f71d3625a480c8559000e2b54416856b00162b6c5898c050caa08a403981851ec22314a788113145a092c64c401f8076095c2ac800715aa1024218884b109a214474087e90fce51544fe90c701ee04ac034801f12d2507403a882d15b5007e12b8427003e254cabd867b006d001e01d8007008e01241c98067007a256405f8aa928be27f2024c4f50e7e139452c4047807629bc07e97fd13fa04e42158abf07b22962003c0070076095c00089bf14de0314bfe97df13fa2afc1bb841b272e2e92003c03b137e283452c890d157e012c9e6800713f9011601d800100ea334458696af01a90106190807c801f1f6400782448067095c1bb86590c220cd4454402186ee437200ec001006500160008004801b000412b8427003e1d049a7842b019617f480c92610362154c006824f01ca007412f802109da5ad43c5403f84ae207c3cf819f082a12740dd88a90ad611f433d80570599009640f8377004e1274483876511523d1c2ee87770ad6015c1e9802480770004495403584ae00042438615015e07d2019c08103e900c676c8066805f1854076402391c21d22010c56b16f100762b596c88037007c4994019804e1daa00ac001042e009c21b4013937e2b6ca5288030fce2b54062801313fa239c07b92d680270c9c07580c5004e0614bdf801306ee0132009c00101e22e4a008c0730135003e25d8198801b007c316400b937e055c56d40098002045a001c56b0005001e07b891a800b186c01a4001800e001400680151616021400084c3219614f2000c00d000a2c2c04e80190036005465c80091886013c0058cbd001e32fc367904d12d2331c0eb802f196a21ac86a82a110520002007c00b001a00145858091002a0064386801d09b1000600090231945002e65c80091886013c0028b0b002a32ec00c800d0c4201c43a384d7196e32fc0058197216a003a005ccb9002200340028b0b09ae32fc37480091886013c00a8cbb00160bbc1358ca3016e00340028b0b09ae005400583050a79004600680051616135c65f80190c421d1c65b8015197620847738021001f14dc0184009997200340028b0b0122021404e805d002a32ec00582ef000e0064004801b1f7a070c0e08bfd06be107418f912d1922008c00786210d1e1a4c3a384d7059232dc65f82732d861ba427a813b1ece14f442c92bf0232328c7b68264801f0024003801b03860d7c65c800b05de003465e800f196a0dfc1c18ca3012a014437b87c504d5003e0048007003600145858fbd17fa07744b4400b80320034005800f0022130c661852700b1004600a8019001614f4007c00d0012005481682570c1a43843b7894301c21d1c02a400b800a2c2a000c6b300024382003c015001a186c3388965108a0064004801b000e002c09e803f0b4a06a2005c019001a005430d8681013a002c30d86cf09864134b46400b801a001c00c856921c240b4008400780320054006856922fe1cfc00d89690c3619c44b28845061a001c01f809d0a8a003c02085410db601ac005810c801f003400c861b000e00fc04e856921c2021400a873f0122214c0da93f51325001e00a800d127e15a400c873f061a) (ReplayFast.packedGroup 5 0x489fd000a014c001849d004e22a42b580008007000c00489fc8007001c3df8005006a1d0c40f878d15aa000c335805311ce241c01980f7031a5c4443c87d11d5a2b6a004c003000a014c33680070f7e00ac025880f0fa6002402d971115aa249c2fb881f0f1a002c016400992f2001600280070f7e26fc00689fd00122b540078047008a1d0c021855c801f00144df83f3157d002624e800d000e000c2e087bf04f601e42b58008801b001c3df800d12d2006c24e8010801b001c3df80f525b61c0421381cb00020044007800d0582004c00a400d800e1efc0e58005000200440078adb00164b6c3c680030cd626fcae7800d14b1004600289bf002201ba00ac005137e000c4b48a8f02aa2b6c0c294a510022afc03d87f900be002c2b58c228027000c2e098128003000c2e0824f000e1efc09a82cd0002018a008c00715aa1efc16092db000a26fc00185c100224ccca37820d151e01540118a6e8023000c00387bf01ea4b6c2e0801115524d549ba8a8f000e00144df8ad5003201843df92db0f1a015c55f4011800e2b543df82c1000a26fc74d820d011625a45478a2d02aa0042006c6550b364e64006400f8c42249a002c0050196001c3df891312920b1c00a901902f24b6c21590c70bfa542400781b10716004c42d894b01ca230ca1340138bfa10ac1638051056d003e00285fd000e1efc07a90191226005400185c1038a583c269400593fa000c03585c1000e1efc0028009826a00a2002c0030b82001c00a8969009620343e8819500d6002c2fb8139005619b43df862115b615fc75685cb0f1a11ac29088b50012070c00e856b061d000e56f8003000e001409c9735004e1efc4b489fd004a0084441803a800b001452c80070f7e04e44df806508224bd2002c221000a0bbc0048023178d00161108027000a0d7c00f8053032600ac0078be118de00fca18400f803e003c02980050822001c3df800b005619bc02e8139002e2b540178069201e004c21f8994801f0884002841107f6001c3df800f00a6282c005802b0cde00e4baa805d017e016400b85cc801f009c007401f800a009c398801f0062003e4b4800f0079007e40f87970f3a007a018ca0b1cfe00e200fc0070f7e0b0420d873107f610f41728249053613f45374005800e1efc97a400395be001c3df8f55000626fc00a800512d227f42ae802b0cde0074005801700b900764fe801512d22aa40c9806115aa013401e801f001e28b452c8403000e2b54030801512d2064c3df801d009e29bc0268181017e173200ec04d2ffa02fc0188a628007001c3df8adf1eaa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32082 : (runProg 6 (evenMask 217) (s32082,get4 s32082 0) p32082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h62 h80 h88 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u17 := (R (R (R (R Z4721 u60 60) u62 62) u124 124) u126 126)
  have u81 := (R (R (R (R Z4722 u60 60) u62 62) u124 124) u126 126)
  have u33 := (R (R (R (R Z4723 u60 60) u62 62) u124 124) u126 126)
  have u97 := (R (R (R (R Z4724 u60 60) u62 62) u124 124) u126 126)
  have u39 := (R (R (R (R (R Z5835 u60 60) u62 62) u103 103) u124 124) u126 126)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u61 := (R (R (R (R Z6303 u16 16) u24 24) u80 80) u88 88)
  have good : Claims4 f s32082 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3454,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z614 u80 80),Z5316,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z7192 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2251,Z7719,Z2251,Z2251⟩⟩,⟨⟨Z172,Z3708,Z172,Z172⟩,⟨(R Z986 u81 81),Z5610,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1814 u97 97) u103 103),Z7356,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2456⟩,⟨⟨Z321,(R (R Z4810 u60 60) u124 124),Z321,Z321⟩,⟨Z1191,(R (R Z6767 u24 24) u88 88),Z1191,Z1191⟩,⟨Z1943,(R (R Z7468 u16 16) u80 80),Z1943,Z1943⟩,(R u113 Z2612 113)⟩,⟨⟨Z506,(R (R Z5086 u62 62) u126 126),Z506,Z506⟩,⟨Z1395,Z6868,Z1395,Z1395⟩,⟨(R u109 Z2110 109),Z7609,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2992⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z724,(R (R Z5379 u60 60) u124 124),Z724,Z724⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z7229 u24 24) u88 88),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2279,Z7751,Z2279,Z2279⟩⟩,⟨⟨Z188,Z3762,Z188,Z188⟩,⟨Z1023,(R (R Z5678 u62 62) u126 126),Z1023,Z1023⟩,⟨Z1831,(R (R Z7410 u16 16) u80 80),Z1831,Z1831⟩,(R Z2485 u80 80)⟩,⟨⟨Z357,(R (R Z4874 u62 62) u126 126),Z357,Z357⟩,⟨(R u93 Z1293 93),Z6793,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1966,Z7492,Z1966,Z1966⟩,(R u49 Z2682 49)⟩,⟨⟨Z541,Z5139,Z541,Z541⟩,⟨Z1418,(R (R Z6940 u16 16) u80 80),Z1418,Z1418⟩,⟨Z2166,(R (R Z7646 u24 24) u88 88),Z2166,Z2166⟩,(R u127 Z3044 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3582,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z907 u17 17),Z5455,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z7293 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u109 Z2315 109),Z7799,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z258,Z3852,Z258,Z258⟩,⟨(R u93 Z1077 93),(R (R Z5758 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1853,(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),Z1853,Z1853⟩,(R u49 Z2526 49)⟩,⟨⟨Z406,(R (R Z4964 u62 62) u126 126),Z406,Z406⟩,⟨Z1343,(R (R Z6820 u24 24) u88 88),Z1343,Z1343⟩,⟨(R u39 Z2001 39),Z7532,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨Z560,Z5194,Z560,Z560⟩,⟨Z1453,(R (R Z7038 u16 16) u80 80),Z1453,Z1453⟩,⟨Z2189,(R (R Z7663 u24 24) u88 88),Z2189,Z2189⟩,(R u56 Z3284 56)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z941,(R (R Z5530 u62 62) u126 126),Z941,Z941⟩,⟨(R Z1759 u97 97),Z7324,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u109 Z2362 109)⟩,⟨⟨Z289,Z4759,Z289,Z289⟩,⟨Z1141,(R (R (R (R Z5866 u60 60) u62 62) u124 124) u126 126),Z1141,Z1141⟩,⟨Z1869,(R (R Z7448 u16 16) u80 80),Z1869,Z1869⟩,(R u113 Z2558 113)⟩,⟨⟨Z486,(R (R Z5039 u60 60) u124 124),Z486,Z486⟩,⟨Z1362,Z6843,Z1362,Z1362⟩,⟨(R u56 Z2046 56),Z7578,(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u56 (R Z2864 u24 24) 56)⟩,⟨⟨(R Z587 u16 16),Z5261,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z7113 u24 24) u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2230,(R (R Z7684 u24 24) u88 88),Z2230,Z2230⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z671,(R (R Z5325 u62 62) u126 126),Z671,Z671⟩,⟨(R u29 Z1554 29),(R (R Z7196 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2260,Z7735,Z2260,Z2260⟩⟩,⟨⟨Z176,Z3725,Z176,Z176⟩,⟨Z992,(R (R Z5623 u62 62) u126 126),Z992,Z992⟩,⟨Z1819,Z7372,Z1819,Z1819⟩,(R Z2460 u16 16)⟩,⟨⟨Z332,(R (R Z4835 u60 60) u124 124),Z332,Z332⟩,⟨(R Z1196 u88 88),(R (R Z6780 u16 16) u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1950,(R (R Z7473 u16 16) u80 80),Z1950,Z1950⟩,(R u113 Z2616 113)⟩,⟨⟨Z510,(R (R Z5100 u62 62) u126 126),Z510,Z510⟩,⟨Z1404,Z6875,Z1404,Z1404⟩,⟨(R u109 Z2122 109),Z7618,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z748 u13 13) u16 16),(R (R Z5400 u60 60) u124 124),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1606,(R (R Z7237 u24 24) u88 88),Z1606,Z1606⟩,⟨(R Z2289 u124 124),Z7770,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z192,Z3774,Z192,Z192⟩,⟨Z1030,(R (R (R (R Z5705 u60 60) u62 62) u124 124) u126 126),Z1030,Z1030⟩,⟨Z1835,(R (R Z7414 u16 16) u80 80),Z1835,Z1835⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4895 u60 60) u124 124),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1315,Z6800,Z1315,Z1315⟩,⟨Z1971,(R (R Z7502 u24 24) u88 88),Z1971,Z1971⟩,(R u113 Z2719 113)⟩,⟨⟨Z545,(R (R Z5146 u62 62) u126 126),Z545,Z545⟩,⟨Z1425,(R (R Z6947 u24 24) u88 88),Z1425,Z1425⟩,⟨Z2175,(R (R Z7650 u24 24) u88 88),Z2175,Z2175⟩,(R u127 Z3243 127)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3613,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z922,(R (R Z5470 u60 60) u124 124),Z922,Z922⟩,⟨(R Z1734 u33 33),(R (R Z7299 u16 16) u80 80),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z7805,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩⟩,⟨⟨Z267,Z3861,Z267,Z267⟩,⟨(R Z1091 u81 81),(R (R Z5780 u60 60) u124 124),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1857,(R (R (R (R Z7433 u16 16) u24 24) u80 80) u88 88),Z1857,Z1857⟩,(R u49 Z2530 49)⟩,⟨⟨(R u65 Z441 65),Z4979,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1347,(R (R Z6824 u24 24) u88 88),Z1347,Z1347⟩,⟨(R u39 Z2032 39),Z7552,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u127 Z2831 127)⟩,⟨⟨Z564,(R (R Z5219 u60 60) u124 124),Z564,Z564⟩,⟨(R Z1462 u124 124),(R (R Z7071 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2209,(R (R Z7667 u24 24) u88 88),Z2209,Z2209⟩,Z3320⟩⟩,⟨⟨⟨Z141,Z3649,Z141,Z141⟩,⟨(R Z960 u17 17),(R (R Z5557 u62 62) u126 126),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R Z1763 u97 97),(R (R Z7335 u24 24) u88 88),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u45 Z2386 45)⟩,⟨⟨Z293,Z4773,Z293,Z293⟩,⟨(R Z1145 u88 88),(R (R Z6733 u16 16) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z7454 u16 16) u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R u49 Z2578 49)⟩,⟨⟨Z492,(R (R (R (R Z5054 u60 60) u62 62) u124 124) u126 126),Z492,Z492⟩,⟨Z1380,Z6850,Z1380,Z1380⟩,⟨(R u56 Z2050 56),Z7589,(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u113 Z2921 113)⟩,⟨⟨Z593,Z5271,Z593,Z593⟩,⟨(R u93 Z1493 93),Z7137,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2235,Z7697,Z2235,Z2235⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3465,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z695 u13 13) u16 16),Z5341,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1565 29),Z7205,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2267 u60 60),Z7741,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z180,Z3732,Z180,Z180⟩,⟨Z999,Z5657,Z999,Z999⟩,⟨Z1823,(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),Z1823,Z1823⟩,Z2469⟩,⟨⟨Z347,(R (R Z4847 u62 62) u126 126),Z347,Z347⟩,⟨Z1200,(R (R Z6784 u16 16) u80 80),Z1200,Z1200⟩,⟨Z1956,(R (R Z7478 u16 16) u80 80),Z1956,Z1956⟩,(R Z2652 u60 60)⟩,⟨⟨Z515,Z5115,Z515,Z515⟩,⟨Z1409,(R (R Z6889 u24 24) u88 88),Z1409,Z1409⟩,⟨Z2144,(R (R Z7636 u24 24) u88 88),Z2144,Z2144⟩,(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z771 u77 77) u80 80),(R (R Z5428 u60 60) u124 124),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R (R Z1630 u16 16) u24 24),Z7242,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R Z2294 u124 124),Z7777,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3799,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1037 u88 88),(R (R Z5722 u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1845,(R (R Z7418 u16 16) u80 80),Z1845,Z1845⟩,(R u113 Z2511 113)⟩,⟨⟨Z383,(R (R Z4919 u62 62) u126 126),Z383,Z383⟩,⟨Z1324,Z6808,Z1324,Z1324⟩,⟨Z1975,(R (R Z7507 u24 24) u88 88),Z1975,Z1975⟩,Z2734⟩,⟨⟨Z550,(R (R Z5155 u62 62) u126 126),Z550,Z550⟩,⟨Z1440,(R (R Z6973 u24 24) u88 88),Z1440,Z1440⟩,⟨Z2180,(R (R Z7654 u24 24) u88 88),Z2180,Z2180⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z927,(R (R Z5492 u62 62) u126 126),Z927,Z927⟩,⟨Z1749,(R (R Z7303 u16 16) u80 80),Z1749,Z1749⟩,⟨(R u45 Z2333 45),Z7818,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z281,Z3881,Z281,Z281⟩,⟨(R Z1119 u24 24),(R (R Z5805 u62 62) u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1861,(R (R Z7437 u16 16) u80 80),Z1861,Z1861⟩,(R u113 Z2550 113)⟩,⟨⟨(R Z455 u77 77),Z4991,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1353,(R (R Z6828 u24 24) u88 88),Z1353,Z1353⟩,⟨(R u56 (R u39 Z2036 39) 56),(R (R Z7570 u24 24) u88 88),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,(R u56 Z2843 56)⟩,⟨⟨Z569,Z5236,Z569,Z569⟩,⟨(R u29 Z1468 29),(R (R Z7075 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2218,(R (R Z7671 u24 24) u88 88),Z2218,Z2218⟩,Z3333⟩⟩,⟨⟨⟨Z156,Z3675,Z156,Z156⟩,⟨Z969,Z5587,Z969,Z969⟩,⟨(R u39 Z1783 39),(R (R Z7339 u24 24) u88 88),(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R u109 Z2409 109)⟩,⟨⟨Z297,Z4785,Z297,Z297⟩,⟨Z1167,(R (R Z6749 u16 16) u80 80),Z1167,Z1167⟩,⟨(R u109 Z1917 109),(R (R Z7459 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u49 Z2588 49)⟩,⟨⟨Z498,Z5067,Z498,Z498⟩,⟨Z1385,Z6856,Z1385,Z1385⟩,⟨Z2074,Z7597,Z2074,Z2074⟩,(R u113 Z2939 113)⟩,⟨⟨Z600,(R (R Z5283 u62 62) u126 126),Z600,Z600⟩,⟨(R u29 Z1502 29),Z7153,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2239,Z7705,Z2239,Z2239⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3493,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z719 u77 77) u80 80),(R (R Z5360 u60 60) u124 124),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1582 93),Z7218,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2272,Z7745,Z2272,Z2272⟩⟩,⟨⟨Z184,Z3758,Z184,Z184⟩,⟨Z1009,Z5667,Z1009,Z1009⟩,⟨Z1827,(R (R Z7403 u16 16) u80 80),Z1827,Z1827⟩,Z2478⟩,⟨⟨(R Z351 u103 103),(R (R Z4857 u62 62) u126 126),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1281 93),(R (R Z6788 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1962,(R (R Z7485 u16 16) u80 80),Z1962,Z1962⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z531,Z5127,Z531,Z531⟩,⟨Z1413,(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),Z1413,Z1413⟩,⟨Z2156,(R (R Z7642 u24 24) u88 88),Z2156,Z2156⟩,(R u127 Z3038 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z776 u77 77),(R (R Z5441 u62 62) u126 126),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1645,Z7265,Z1645,Z1645⟩,⟨(R u45 Z2306 45),Z7782,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1041 u88 88),(R (R Z5740 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1849,(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),Z1849,Z1849⟩,Z2522⟩,⟨⟨(R Z401 u80 80),Z4940,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1335,Z6813,Z1335,Z1335⟩,⟨(R u39 Z1987 39),Z7513,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z556,(R (R Z5176 u62 62) u126 126),Z556,Z556⟩,⟨Z1445,Z7002,Z1445,Z1445⟩,⟨Z2185,(R (R Z7659 u24 24) u88 88),Z2185,Z2185⟩,(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z932 u81 81),(R (R (R (R Z5506 u60 60) u62 62) u124 124) u126 126),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1754,Z7311,Z1754,Z1754⟩,(R u109 Z2356 109)⟩,⟨⟨Z285,Z4753,Z285,Z285⟩,⟨Z1131,(R (R Z5844 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1865,(R (R Z7444 u16 16) u80 80),Z1865,Z1865⟩,(R u113 Z2554 113)⟩,⟨⟨Z475,(R (R Z5010 u62 62) u126 126),Z475,Z475⟩,⟨Z1357,Z6839,Z1357,Z1357⟩,⟨(R u56 (R u39 Z2040 39) 56),(R (R Z7574 u24 24) u88 88),(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,(R u56 Z2851 56)⟩,⟨⟨Z579,Z5248,Z579,Z579⟩,⟨(R u29 Z1474 29),(R (R Z7107 u24 24) u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2223,(R (R Z7677 u24 24) u88 88),Z2223,Z2223⟩,Z3351⟩⟩,⟨⟨⟨Z161,Z3683,Z161,Z161⟩,⟨Z980,Z5601,Z980,Z980⟩,⟨Z1801,Z7346,Z1801,Z1801⟩,(R u109 Z2421 109)⟩,⟨⟨Z308,Z4794,Z308,Z308⟩,⟨(R Z1173 u24 24),Z6758,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1936,(R (R Z7463 u16 16) u80 80),Z1936,Z1936⟩,(R u113 Z2602 113)⟩,⟨⟨Z502,Z5075,Z502,Z502⟩,⟨Z1391,Z6862,Z1391,Z1391⟩,⟨(R (R Z2080 u103 103) u120 120),Z7605,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨Z607,(R (R Z5301 u62 62) u126 126),Z607,Z607⟩,⟨(R u93 Z1527 93),(R (R Z7188 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2243,Z7709,Z2243,Z2243⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3455,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z615,Z5317,Z615,Z615⟩,⟨(R u93 Z1534 93),(R (R Z7193 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2253,Z7723,Z2253,Z2253⟩⟩,⟨⟨Z173,Z3710,Z173,Z173⟩,⟨(R Z988 u81 81),Z5612,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1815 u97 97),Z7362,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R Z2457 u16 16)⟩,⟨⟨Z328,(R (R Z4811 u62 62) u126 126),Z328,Z328⟩,⟨Z1192,Z6770,Z1192,Z1192⟩,⟨Z1945,(R (R Z7469 u16 16) u80 80),Z1945,Z1945⟩,(R u113 Z2613 113)⟩,⟨⟨Z507,Z5089,Z507,Z507⟩,⟨Z1396,Z6869,Z1396,Z1396⟩,⟨(R u109 Z2115 109),Z7610,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3501,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z745 u13 13) u16 16),(R (R Z5380 u62 62) u126 126),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z7230 u24 24) u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2281,Z7753,Z2281,Z2281⟩⟩,⟨⟨Z189,Z3763,Z189,Z189⟩,⟨Z1024,(R (R Z5690 u60 60) u124 124),Z1024,Z1024⟩,⟨Z1832,(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),Z1832,Z1832⟩,(R Z2486 u80 80)⟩,⟨⟨Z360,(R (R Z4886 u60 60) u124 124),Z360,Z360⟩,⟨(R u93 Z1299 93),(R (R Z6794 u24 24) u88 88),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1967,Z7495,Z1967,Z1967⟩,(R u113 Z2708 113)⟩,⟨⟨Z542,Z5141,Z542,Z542⟩,⟨Z1419,(R (R Z6941 u16 16) u80 80),Z1419,Z1419⟩,⟨Z2170,(R (R Z7647 u24 24) u88 88),Z2170,Z2170⟩,Z3045⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3585,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z908 u17 17),Z5457,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u109 Z2318 109),Z7800,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z261,Z3854,Z261,Z261⟩,⟨(R u93 Z1082 93),(R (R Z5771 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1854,(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),Z1854,Z1854⟩,(R u49 Z2527 49)⟩,⟨⟨(R u1 Z408 1),Z4966,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1344,(R (R Z6821 u24 24) u88 88),Z1344,Z1344⟩,⟨(R u39 Z2002 39),Z7533,(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z2787⟩,⟨⟨Z561,(R (R Z5205 u60 60) u124 124),Z561,Z561⟩,⟨Z1456,Z7060,Z1456,Z1456⟩,⟨Z2197,(R (R Z7664 u24 24) u88 88),Z2197,Z2197⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z957 u17 17),(R (R Z5539 u60 60) u124 124),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R Z1760 u97 97),Z7326,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u109 Z2364 109)⟩,⟨⟨Z290,(R (R Z4765 u60 60) u124 124),Z290,Z290⟩,⟨(R Z1142 u88 88),(R (R Z6716 u16 16) u80 80),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1870,(R (R Z7450 u16 16) u80 80),Z1870,Z1870⟩,Z2574⟩,⟨⟨Z488,(R (R Z5040 u62 62) u126 126),Z488,Z488⟩,⟨Z1368,Z6845,Z1368,Z1368⟩,⟨(R u56 Z2047 56),Z7580,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u56 (R Z2865 u24 24) 56)⟩,⟨⟨(R Z588 u16 16),Z5262,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z7116 u24 24) u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2231,Z7688,Z2231,Z2231⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z692 u13 13) u16 16),(R (R Z5337 u60 60) u124 124),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z7197 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2264,Z7736,Z2264,Z2264⟩⟩,⟨⟨Z177,Z3726,Z177,Z177⟩,⟨Z993,(R (R Z5636 u62 62) u126 126),Z993,Z993⟩,⟨Z1820,Z7375,Z1820,Z1820⟩,(R Z2461 u16 16)⟩,⟨⟨Z334,(R (R Z4836 u62 62) u126 126),Z334,Z334⟩,⟨(R Z1197 u88 88),(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1951,(R (R Z7474 u16 16) u80 80),Z1951,Z1951⟩,(R u113 Z2617 113)⟩,⟨⟨Z511,Z5108,Z511,Z511⟩,⟨Z1406,Z6877,Z1406,Z1406⟩,⟨(R u109 Z2128 109),(R (R Z7633 u24 24) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z750 u13 13),(R (R Z5406 u62 62) u126 126),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R (R Z1627 u16 16) u24 24),Z7238,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2291 u124 124),Z7771,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z193,Z3793,Z193,Z193⟩,⟨Z1031,Z5712,Z1031,Z1031⟩,⟨Z1836,(R (R Z7415 u16 16) u80 80),Z1836,Z1836⟩,(R u113 Z2506 113)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R (R (R Z4901 u60 60) u62 62) u124 124) u126 126),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1321,Z6801,Z1321,Z1321⟩,⟨Z1972,(R (R Z7503 u24 24) u88 88),Z1972,Z1972⟩,(R u113 Z2720 113)⟩,⟨⟨Z546,Z5148,Z546,Z546⟩,⟨Z1427,(R (R Z6959 u24 24) u88 88),Z1427,Z1427⟩,⟨Z2176,(R (R Z7651 u24 24) u88 88),Z2176,Z2176⟩,(R u127 Z3244 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3614,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z923,(R (R Z5478 u60 60) u124 124),Z923,Z923⟩,⟨(R Z1735 u33 33),(R (R Z7300 u16 16) u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2329,Z7808,Z2329,Z2329⟩⟩,⟨⟨Z275,Z3866,Z275,Z275⟩,⟨Z1095,(R (R (R (R Z5786 u60 60) u62 62) u124 124) u126 126),Z1095,Z1095⟩,⟨Z1858,(R (R Z7434 u16 16) u80 80),Z1858,Z1858⟩,(R u49 Z2531 49)⟩,⟨⟨(R u65 Z446 65),Z4980,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1348,(R (R Z6825 u24 24) u88 88),Z1348,Z1348⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R Z7567 u24 24) u88 88),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z565,(R (R Z5220 u62 62) u126 126),Z565,Z565⟩,⟨(R Z1463 u124 124),(R (R Z7072 u16 16) u80 80),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2211,(R (R Z7668 u24 24) u88 88),Z2211,Z2211⟩,Z3323⟩⟩,⟨⟨⟨Z146,Z3651,Z146,Z146⟩,⟨(R Z962 u17 17),(R (R Z5575 u62 62) u126 126),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1765,(R (R Z7336 u24 24) u88 88),Z1765,Z1765⟩,(R u45 (R u39 Z2393 39) 45)⟩,⟨⟨Z294,(R (R Z4781 u60 60) u124 124),Z294,Z294⟩,⟨Z1146,Z6735,Z1146,Z1146⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z7455 u16 16) u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R u49 Z2579 49)⟩,⟨⟨Z495,Z5062,Z495,Z495⟩,⟨Z1381,Z6851,Z1381,Z1381⟩,⟨Z2067,Z7591,Z2067,Z2067⟩,(R u113 Z2927 113)⟩,⟨⟨Z594,(R (R Z5274 u60 60) u124 124),Z594,Z594⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z7147,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨Z2236,Z7698,Z2236,Z2236⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3467,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z714,Z5345,Z714,Z714⟩,⟨(R u29 Z1567 29),Z7208,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2268 u60 60),Z7742,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z181,Z3733,Z181,Z181⟩,⟨Z1003,(R (R Z5660 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1824,(R (R Z7400 u16 16) u80 80),Z1824,Z1824⟩,Z2472⟩,⟨⟨(R Z348 u103 103),Z4850,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1255 29),(R (R Z6785 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1957,(R (R Z7480 u16 16) u80 80),Z1957,Z1957⟩,Z2664⟩,⟨⟨Z518,Z5117,Z518,Z518⟩,⟨Z1410,(R (R Z6905 u24 24) u88 88),Z1410,Z1410⟩,⟨Z2150,(R (R Z7637 u24 24) u88 88),Z2150,Z2150⟩,(R Z3023 u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3540,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z772 u77 77) u80 80),(R (R Z5429 u62 62) u126 126),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R (R Z1631 u16 16) u24 24),Z7257,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u45 Z2297 45),Z7778,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3823,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1038 u88 88),(R (R Z5723 u62 62) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1846,(R (R Z7420 u16 16) u80 80),Z1846,Z1846⟩,(R u113 Z2512 113)⟩,⟨⟨Z386,(R (R Z4934 u60 60) u124 124),Z386,Z386⟩,⟨Z1327,Z6809,Z1327,Z1327⟩,⟨Z1976,(R (R Z7508 u24 24) u88 88),Z1976,Z1976⟩,(R u56 Z2750 56)⟩,⟨⟨Z551,(R (R Z5162 u60 60) u124 124),Z551,Z551⟩,⟨Z1441,(R (R Z6976 u24 24) u88 88),Z1441,Z1441⟩,⟨Z2182,(R (R Z7655 u24 24) u88 88),Z2182,Z2182⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z929,(R (R Z5496 u60 60) u124 124),Z929,Z929⟩,⟨Z1750,(R (R Z7305 u16 16) u80 80),Z1750,Z1750⟩,⟨(R u45 Z2334 45),Z7823,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z282,Z4735,Z282,Z282⟩,⟨(R Z1121 u24 24),(R (R Z5809 u62 62) u126 126),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1862,(R (R Z7438 u16 16) u80 80),Z1862,Z1862⟩,(R u113 Z2551 113)⟩,⟨⟨Z459,Z4995,Z459,Z459⟩,⟨Z1354,Z6830,Z1354,Z1354⟩,⟨(R u39 Z2037 39),(R (R Z7571 u24 24) u88 88),(R u39 Z2037 39),(R u39 Z2037 39)⟩,(R u56 Z2845 56)⟩,⟨⟨Z573,Z5241,Z573,Z573⟩,⟨(R u29 Z1469 29),(R (R Z7076 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2219,(R (R Z7672 u24 24) u88 88),Z2219,Z2219⟩,Z3335⟩⟩,⟨⟨⟨Z158,Z3677,Z158,Z158⟩,⟨Z970,Z5592,Z970,Z970⟩,⟨(R Z1789 u33 33),(R (R Z7342 u24 24) u88 88),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u127 (R u109 Z2411 109) 127)⟩,⟨⟨Z298,Z4787,Z298,Z298⟩,⟨(R Z1169 u24 24),(R (R Z6752 u24 24) u88 88),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z7460 u16 16) u80 80),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u49 Z2589 49)⟩,⟨⟨Z499,(R (R Z5070 u60 60) u124 124),Z499,Z499⟩,⟨Z1388,Z6857,Z1388,Z1388⟩,⟨(R (R Z2077 u103 103) u120 120),Z7598,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R Z2942 u125 125)⟩,⟨⟨Z601,(R (R Z5295 u60 60) u124 124),Z601,Z601⟩,⟨(R u29 Z1503 29),(R (R Z7173 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2240,Z7706,Z2240,Z2240⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3495,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z720 u77 77) u80 80),(R (R Z5361 u62 62) u126 126),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z7221,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2273,Z7747,Z2273,Z2273⟩⟩,⟨⟨Z185,Z3759,Z185,Z185⟩,⟨Z1017,(R (R Z5669 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1828,(R (R Z7404 u16 16) u80 80),Z1828,Z1828⟩,Z2482⟩,⟨⟨(R Z352 u103 103),Z4859,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1286 93),(R (R Z6789 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1963,(R (R Z7489 u24 24) u88 88),Z1963,Z1963⟩,(R Z2678 u124 124)⟩,⟨⟨Z534,Z5132,Z534,Z534⟩,⟨Z1414,(R (R Z6936 u16 16) u80 80),Z1414,Z1414⟩,⟨Z2158,(R (R Z7643 u24 24) u88 88),Z2158,Z2158⟩,Z3041⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z883,Z5443,Z883,Z883⟩,⟨(R (R Z1653 u80 80) u88 88),Z7266,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z7784,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩⟩,⟨⟨(R u65 Z239 65),Z3843,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1044 29),(R (R Z5741 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1850,(R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88),Z1850,Z1850⟩,(R u49 Z2523 49)⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4941,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1336,Z6815,Z1336,Z1336⟩,⟨(R u39 Z1996 39),Z7516,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z557,(R (R Z5180 u60 60) u124 124),Z557,Z557⟩,⟨Z1447,Z7003,Z1447,Z1447⟩,⟨Z2186,(R (R Z7660 u24 24) u88 88),Z2186,Z2186⟩,(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z933 u81 81),(R (R Z5518 u60 60) u124 124),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1755,(R (R Z7320 u24 24) u88 88),Z1755,Z1755⟩,(R u109 Z2357 109)⟩,⟨⟨Z286,Z4755,Z286,Z286⟩,⟨Z1138,(R (R (R (R Z5850 u60 60) u62 62) u124 124) u126 126),Z1138,Z1138⟩,⟨Z1866,(R (R Z7445 u16 16) u80 80),Z1866,Z1866⟩,(R u113 Z2555 113)⟩,⟨⟨Z478,Z5014,Z478,Z478⟩,⟨Z1358,Z6840,Z1358,Z1358⟩,⟨(R u56 Z2042 56),(R (R Z7575 u24 24) u88 88),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u56 Z2852 56)⟩,⟨⟨Z580,(R (R Z5255 u60 60) u124 124),Z580,Z580⟩,⟨(R u29 Z1477 29),(R (R Z7108 u24 24) u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2224,(R (R Z7678 u24 24) u88 88),Z2224,Z2224⟩,Z3352⟩⟩,⟨⟨⟨Z162,Z3684,Z162,Z162⟩,⟨(R Z983 u81 81),Z5602,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1811,Z7351,Z1811,Z1811⟩,(R u127 (R u109 Z2424 109) 127)⟩,⟨⟨(R u39 Z309 39),(R (R Z4796 u60 60) u124 124),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1186,Z6759,Z1186,Z1186⟩,⟨Z1937,(R (R Z7464 u16 16) u80 80),Z1937,Z1937⟩,(R u113 Z2603 113)⟩,⟨⟨Z503,Z5079,Z503,Z503⟩,⟨Z1392,Z6863,Z1392,Z1392⟩,⟨(R (R Z2081 u103 103) u120 120),Z7606,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R Z2970 u60 60)⟩,⟨⟨Z611,(R (R Z5304 u60 60) u124 124),Z611,Z611⟩,⟨(R u93 Z1528 93),(R (R Z7189 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2246,Z7710,Z2246,Z2246⟩,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3456,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z616 u80 80),Z5318,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1552 u126 126),(R (R Z7194 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2255,Z7733,Z2255,Z2255⟩⟩,⟨⟨Z174,Z3716,Z174,Z174⟩,⟨Z989,(R (R Z5614 u60 60) u124 124),Z989,Z989⟩,⟨(R (R Z1817 u97 97) u103 103),Z7363,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R Z2458 u16 16)⟩,⟨⟨Z329,(R (R Z4823 u60 60) u124 124),Z329,Z329⟩,⟨Z1193,Z6774,Z1193,Z1193⟩,⟨Z1947,(R (R Z7470 u16 16) u80 80),Z1947,Z1947⟩,(R u113 Z2614 113)⟩,⟨⟨Z508,Z5091,Z508,Z508⟩,⟨Z1401,Z6871,Z1401,Z1401⟩,⟨(R u109 Z2116 109),Z7612,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3503,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z746 u13 13) u16 16),(R (R Z5387 u60 60) u124 124),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z7231 u24 24) u88 88),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2283,Z7754,Z2283,Z2283⟩⟩,⟨⟨Z190,Z3764,Z190,Z190⟩,⟨Z1025,(R (R Z5696 u62 62) u126 126),Z1025,Z1025⟩,⟨Z1833,(R (R Z7412 u16 16) u80 80),Z1833,Z1833⟩,(R Z2487 u80 80)⟩,⟨⟨Z366,(R (R Z4887 u62 62) u126 126),Z366,Z366⟩,⟨(R Z1304 u81 81),Z6795,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1968,Z7496,Z1968,Z1968⟩,(R u113 Z2713 113)⟩,⟨⟨Z543,Z5142,Z543,Z543⟩,⟨Z1421,(R (R Z6945 u16 16) u80 80),Z1421,Z1421⟩,⟨Z2171,(R (R Z7648 u24 24) u88 88),Z2171,Z2171⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3594,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z920,(R (R Z5461 u60 60) u124 124),Z920,Z920⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z7296 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u109 Z2319 109),Z7802,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z262,Z3855,Z262,Z262⟩,⟨(R u93 Z1083 93),(R (R Z5772 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1855,(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),Z1855,Z1855⟩,(R u49 Z2528 49)⟩,⟨⟨(R u65 Z434 65),(R (R Z4976 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1345,(R (R Z6822 u24 24) u88 88),Z1345,Z1345⟩,⟨Z2030,Z7546,Z2030,Z2030⟩,(R u56 (R u39 Z2797 39) 56)⟩,⟨⟨Z562,(R (R Z5206 u62 62) u126 126),Z562,Z562⟩,⟨Z1460,Z7061,Z1460,Z1460⟩,⟨Z2198,(R (R Z7665 u24 24) u88 88),Z2198,Z2198⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z958 u17 17),(R (R Z5540 u62 62) u126 126),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R Z1761 u97 97),(R (R Z7332 u24 24) u88 88),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u45 Z2383 45)⟩,⟨⟨Z291,(R (R Z4766 u62 62) u126 126),Z291,Z291⟩,⟨(R Z1143 u88 88),(R (R Z6719 u24 24) u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1871,(R (R Z7452 u16 16) u80 80),Z1871,Z1871⟩,(R u49 Z2576 49)⟩,⟨⟨Z489,(R (R Z5044 u60 60) u124 124),Z489,Z489⟩,⟨Z1369,Z6848,Z1369,Z1369⟩,⟨Z2048,Z7582,Z2048,Z2048⟩,Z2893⟩,⟨⟨(R Z590 u16 16),(R (R Z5265 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1489 93),Z7120,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2232,Z7689,Z2232,Z2232⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z693 u13 13) u16 16),(R (R Z5338 u62 62) u126 126),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z7199 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2265 u60 60),Z7738,(R Z2265 u60 60),(R Z2265 u60 60)⟩⟩,⟨⟨Z178,Z3729,Z178,Z178⟩,⟨Z997,(R (R Z5640 u60 60) u124 124),Z997,Z997⟩,⟨Z1821,Z7378,Z1821,Z1821⟩,Z2466⟩,⟨⟨Z340,Z4838,Z340,Z340⟩,⟨(R Z1198 u88 88),(R (R Z6782 u16 16) u80 80),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1953,(R (R Z7475 u16 16) u80 80),Z1953,Z1953⟩,Z2628⟩,⟨⟨Z512,(R (R Z5112 u60 60) u124 124),Z512,Z512⟩,⟨Z1407,Z6880,Z1407,Z1407⟩,⟨(R Z2133 u97 97),(R (R Z7634 u24 24) u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3531,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z767,(R (R (R (R Z5415 u60 60) u62 62) u124 124) u126 126),Z767,Z767⟩,⟨(R Z1628 u24 24),Z7239,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2292 u124 124),Z7775,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3794,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1035,(R (R Z5714 u60 60) u124 124),Z1035,Z1035⟩,⟨Z1837,(R (R Z7416 u16 16) u80 80),Z1837,Z1837⟩,(R u113 Z2507 113)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4911,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1322,(R (R Z6806 u24 24) u88 88),Z1322,Z1322⟩,⟨Z1973,(R (R Z7505 u24 24) u88 88),Z1973,Z1973⟩,(R u113 Z2726 113)⟩,⟨⟨Z547,Z5150,Z547,Z547⟩,⟨Z1430,Z6961,Z1430,Z1430⟩,⟨Z2177,(R (R Z7652 u24 24) u88 88),Z2177,Z2177⟩,(R u127 Z3245 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3615,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z924,(R (R Z5479 u62 62) u126 126),Z924,Z924⟩,⟨(R Z1736 u33 33),(R (R Z7301 u16 16) u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u45 Z2330 45),Z7809,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z276,Z3868,Z276,Z276⟩,⟨Z1114,(R (R Z5799 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1859,(R (R Z7435 u16 16) u80 80),Z1859,Z1859⟩,(R u49 Z2532 49)⟩,⟨⟨(R u65 Z447 65),Z4981,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1349,(R (R Z6826 u24 24) u88 88),Z1349,Z1349⟩,⟨(R u39 Z2034 39),(R (R Z7568 u24 24) u88 88),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u56 Z2841 56)⟩,⟨⟨Z567,(R (R Z5232 u60 60) u124 124),Z567,Z567⟩,⟨(R Z1464 u124 124),(R (R Z7073 u16 16) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2212,(R (R Z7669 u24 24) u88 88),Z2212,Z2212⟩,Z3325⟩⟩,⟨⟨⟨Z150,Z3671,Z150,Z150⟩,⟨Z967,(R (R Z5578 u60 60) u124 124),Z967,Z967⟩,⟨(R u39 Z1770 39),(R (R Z7337 u24 24) u88 88),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u45 Z2395 45)⟩,⟨⟨Z295,(R (R Z4782 u62 62) u126 126),Z295,Z295⟩,⟨(R Z1147 u88 88),(R (R Z6736 u24 24) u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1905 109),(R (R Z7456 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u49 Z2586 49)⟩,⟨⟨Z496,Z5064,Z496,Z496⟩,⟨Z1383,Z6853,Z1383,Z1383⟩,⟨Z2069,Z7594,Z2069,Z2069⟩,(R u113 Z2933 113)⟩,⟨⟨Z595,(R (R Z5275 u62 62) u126 126),Z595,Z595⟩,⟨Z1500,Z7148,Z1500,Z1500⟩,⟨Z2237,Z7699,Z2237,Z2237⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨Z35,Z3488,Z35,Z35⟩,⟨Z715,(R (R Z5349 u60 60) u124 124),Z715,Z715⟩,⟨(R u93 Z1580 93),Z7209,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2269,Z7743,Z2269,Z2269⟩⟩,⟨⟨Z182,Z3735,Z182,Z182⟩,⟨Z1004,(R (R Z5661 u62 62) u126 126),Z1004,Z1004⟩,⟨Z1825,(R (R Z7401 u16 16) u80 80),Z1825,Z1825⟩,Z2473⟩,⟨⟨(R Z349 u103 103),Z4852,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1266 29),(R (R Z6786 u16 16) u80 80),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1960,(R (R Z7481 u16 16) u80 80),Z1960,Z1960⟩,Z2670⟩,⟨⟨Z519,(R (R Z5124 u60 60) u124 124),Z519,Z519⟩,⟨Z1411,(R (R Z6920 u24 24) u88 88),Z1411,Z1411⟩,⟨Z2151,(R (R Z7638 u24 24) u88 88),Z2151,Z2151⟩,(R Z3025 u63 63)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3542,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z773 u77 77) u80 80),Z5432,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R (R Z1632 u16 16) u24 24),Z7258,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u45 Z2299 45),Z7779,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3826,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1039,(R (R Z5735 u60 60) u124 124),Z1039,Z1039⟩,⟨Z1847,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),Z1847,Z1847⟩,(R u113 Z2515 113)⟩,⟨⟨Z392,(R (R Z4935 u62 62) u126 126),Z392,Z392⟩,⟨Z1328,Z6810,Z1328,Z1328⟩,⟨(R u39 Z1983 39),(R (R Z7509 u24 24) u88 88),(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2770⟩,⟨⟨Z554,(R (R Z5163 u62 62) u126 126),Z554,Z554⟩,⟨Z1442,(R (R Z6977 u24 24) u88 88),Z1442,Z1442⟩,⟨Z2183,(R (R Z7656 u24 24) u88 88),Z2183,Z2183⟩,(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z930 u81 81),(R (R Z5500 u60 60) u124 124),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1751,(R (R Z7306 u16 16) u80 80),Z1751,Z1751⟩,⟨(R u45 Z2336 45),Z7824,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z283,(R (R Z4748 u60 60) u124 124),Z283,Z283⟩,⟨Z1127,(R (R (R (R Z5814 u60 60) u62 62) u124 124) u126 126),Z1127,Z1127⟩,⟨Z1863,(R (R Z7440 u16 16) u80 80),Z1863,Z1863⟩,(R u113 Z2552 113)⟩,⟨⟨Z471,(R (R Z4999 u60 60) u124 124),Z471,Z471⟩,⟨Z1355,Z6831,Z1355,Z1355⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R Z7572 u24 24) u88 88),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,(R u56 Z2846 56)⟩,⟨⟨Z574,(R (R Z5244 u60 60) u124 124),Z574,Z574⟩,⟨(R u29 Z1470 29),(R (R Z7083 u24 24) u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2220,(R (R Z7673 u24 24) u88 88),Z2220,Z2220⟩,Z3337⟩⟩,⟨⟨⟨Z159,Z3679,Z159,Z159⟩,⟨Z971,(R (R Z5595 u60 60) u124 124),Z971,Z971⟩,⟨Z1799,Z7344,Z1799,Z1799⟩,(R u109 Z2412 109)⟩,⟨⟨Z299,Z4789,Z299,Z299⟩,⟨(R Z1171 u24 24),Z6755,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1924,(R (R Z7461 u16 16) u80 80),Z1924,Z1924⟩,(R u49 Z2590 49)⟩,⟨⟨Z500,(R (R Z5071 u62 62) u126 126),Z500,Z500⟩,⟨Z1389,Z6858,Z1389,Z1389⟩,⟨(R Z2078 u103 103),Z7599,(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z2946⟩,⟨⟨Z605,(R (R Z5296 u62 62) u126 126),Z605,Z605⟩,⟨(R u29 Z1506 29),(R (R Z7176 u24 24) u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2241,Z7707,Z2241,Z2241⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3496,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z721 u77 77) u80 80),(R (R Z5370 u60 60) u124 124),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z7227 u24 24) u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2275,Z7748,Z2275,Z2275⟩⟩,⟨⟨Z186,Z3760,Z186,Z186⟩,⟨Z1018,(R (R Z5670 u62 62) u126 126),Z1018,Z1018⟩,⟨Z1829,(R (R Z7405 u16 16) u80 80),Z1829,Z1829⟩,(R Z2483 u80 80)⟩,⟨⟨Z353,(R (R Z4865 u60 60) u124 124),Z353,Z353⟩,⟨(R u93 Z1287 93),(R (R Z6790 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1964,Z7490,Z1964,Z1964⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z536,(R (R Z5135 u60 60) u124 124),Z536,Z536⟩,⟨Z1415,(R (R Z6937 u16 16) u80 80),Z1415,Z1415⟩,⟨Z2164,(R (R Z7644 u24 24) u88 88),Z2164,Z2164⟩,(R u127 Z3042 127)⟩⟩,⟨⟨⟨Z87,Z3572,Z87,Z87⟩,⟨Z894,(R (R Z5451 u60 60) u124 124),Z894,Z894⟩,⟨(R Z1654 u88 88),Z7267,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 Z2313 109),Z7797,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z244 u77 77),Z3847,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1070 93),(R (R Z5744 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1851,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),Z1851,Z1851⟩,(R u49 Z2524 49)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4949 u60 60) u124 124),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1337,(R (R Z6818 u24 24) u88 88),Z1337,Z1337⟩,⟨(R u39 Z1998 39),Z7522,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R Z2783 u120 120)⟩,⟨⟨Z558,(R (R Z5181 u62 62) u126 126),Z558,Z558⟩,⟨Z1450,Z7011,Z1450,Z1450⟩,⟨Z2187,(R (R Z7661 u24 24) u88 88),Z2187,Z2187⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z934 u81 81),(R (R Z5519 u62 62) u126 126),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1756,Z7322,Z1756,Z1756⟩,(R u109 Z2359 109)⟩,⟨⟨Z287,Z4757,Z287,Z287⟩,⟨Z1139,(R (R Z5854 u60 60) u124 124),Z1139,Z1139⟩,⟨Z1867,(R (R Z7446 u16 16) u80 80),Z1867,Z1867⟩,(R u113 Z2556 113)⟩,⟨⟨Z481,(R (R Z5018 u60 60) u124 124),Z481,Z481⟩,⟨Z1359,Z6841,Z1359,Z1359⟩,⟨(R u56 Z2044 56),(R (R Z7576 u24 24) u88 88),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u56 Z2854 56)⟩,⟨⟨Z581,(R (R Z5256 u62 62) u126 126),Z581,Z581⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z7109 u24 24) u88 88),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2225,(R (R Z7681 u24 24) u88 88),Z2225,Z2225⟩,Z3357⟩⟩,⟨⟨⟨Z164,Z3686,Z164,Z164⟩,⟨(R Z984 u81 81),(R (R Z5605 u60 60) u124 124),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7353,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2435⟩,⟨⟨(R u39 Z310 39),(R (R Z4797 u62 62) u126 126),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1187,(R (R Z6764 u16 16) u80 80),Z1187,Z1187⟩,⟨Z1940,(R (R Z7465 u16 16) u80 80),Z1940,Z1940⟩,(R u113 Z2604 113)⟩,⟨⟨Z504,Z5081,Z504,Z504⟩,⟨Z1393,Z6864,Z1393,Z1393⟩,⟨Z2083,Z7607,Z2083,Z2083⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨(R Z612 u80 80),(R (R (R (R Z5310 u60 60) u62 62) u124 124) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1529 93),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2247,Z7716,Z2247,Z2247⟩,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3458,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z617 u80 80),(R (R Z5324 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1553,(R (R Z7195 u16 16) u80 80),Z1553,Z1553⟩,⟨Z2257,Z7734,Z2257,Z2257⟩⟩,⟨⟨Z175,Z3719,Z175,Z175⟩,⟨Z991,(R (R Z5622 u60 60) u124 124),Z991,Z991⟩,⟨Z1818,Z7364,Z1818,Z1818⟩,(R Z2459 u16 16)⟩,⟨⟨Z331,Z4827,Z331,Z331⟩,⟨(R Z1195 u88 88),(R (R Z6779 u16 16) u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1948,(R (R Z7471 u16 16) u80 80),Z1948,Z1948⟩,(R u113 Z2615 113)⟩,⟨⟨Z509,(R (R Z5099 u60 60) u124 124),Z509,Z509⟩,⟨Z1402,Z6874,Z1402,Z1402⟩,⟨(R u109 Z2121 109),Z7613,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3505,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z747 u13 13) u16 16),(R (R Z5388 u62 62) u126 126),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z7232 u24 24) u88 88),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2286,Z7769,Z2286,Z2286⟩⟩,⟨⟨Z191,Z3773,Z191,Z191⟩,⟨Z1029,(R (R Z5699 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1834,(R (R Z7413 u16 16) u80 80),Z1834,Z1834⟩,(R u49 Z2492 49)⟩,⟨⟨(R Z375 u16 16),(R (R Z4891 u60 60) u124 124),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1307,Z6797,Z1307,Z1307⟩,⟨Z1969,(R (R Z7501 u24 24) u88 88),Z1969,Z1969⟩,(R u113 Z2714 113)⟩,⟨⟨Z544,(R (R Z5145 u60 60) u124 124),Z544,Z544⟩,⟨Z1424,Z6946,Z1424,Z1424⟩,⟨Z2174,(R (R Z7649 u24 24) u88 88),Z2174,Z2174⟩,(R u127 Z3242 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z921,(R (R Z5462 u62 62) u126 126),Z921,Z921⟩,⟨(R Z1733 u33 33),(R (R Z7298 u16 16) u80 80),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u109 Z2322 109),Z7803,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z263,Z3857,Z263,Z263⟩,⟨(R u93 Z1088 93),(R (R Z5776 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1856,(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),Z1856,Z1856⟩,(R u49 Z2529 49)⟩,⟨⟨(R u65 Z440 65),(R (R Z4977 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1346,(R (R Z6823 u24 24) u88 88),Z1346,Z1346⟩,⟨(R u39 Z2031 39),Z7547,(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u127 Z2828 127)⟩,⟨⟨Z563,Z5211,Z563,Z563⟩,⟨(R Z1461 u124 124),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2199,(R (R Z7666 u24 24) u88 88),Z2199,Z2199⟩,Z3319⟩⟩,⟨⟨⟨Z139,Z3647,Z139,Z139⟩,⟨(R Z959 u17 17),(R (R Z5556 u60 60) u124 124),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R Z1762 u97 97),(R (R Z7333 u24 24) u88 88),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u45 (R u39 Z2384 39) 45)⟩,⟨⟨Z292,Z4768,Z292,Z292⟩,⟨(R Z1144 u88 88),Z6726,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7453 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u49 Z2577 49)⟩,⟨⟨Z491,(R (R Z5048 u60 60) u124 124),Z491,Z491⟩,⟨Z1370,Z6849,Z1370,Z1370⟩,⟨(R u56 Z2049 56),Z7588,(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z591 u16 16),(R (R Z5266 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1490 93),Z7129,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2233,Z7690,Z2233,Z2233⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z694 u13 13) u16 16),Z5340,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z7201 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2266 u60 60),Z7740,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z179,Z3730,Z179,Z179⟩,⟨Z998,(R (R (R (R Z5650 u60 60) u62 62) u124 124) u126 126),Z998,Z998⟩,⟨Z1822,(R (R Z7398 u16 16) u80 80),Z1822,Z1822⟩,Z2467⟩,⟨⟨Z343,(R (R Z4846 u60 60) u124 124),Z343,Z343⟩,⟨(R Z1199 u88 88),(R (R Z6783 u16 16) u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1954,(R (R Z7476 u16 16) u80 80),Z1954,Z1954⟩,(R u56 Z2647 56)⟩,⟨⟨Z513,(R (R Z5113 u62 62) u126 126),Z513,Z513⟩,⟨Z1408,(R (R Z6886 u16 16) u80 80),Z1408,Z1408⟩,⟨Z2136,(R (R Z7635 u24 24) u88 88),Z2136,Z2136⟩,(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3533,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z768,Z5420,Z768,Z768⟩,⟨(R Z1629 u16 16),Z7241,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2293 u124 124),Z7776,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R u1 Z206 1),Z3797,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1036 u88 88),Z5718,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1838,(R (R Z7417 u16 16) u80 80),Z1838,Z1838⟩,(R u113 Z2508 113)⟩,⟨⟨Z380,(R (R Z4918 u60 60) u124 124),Z380,Z380⟩,⟨Z1323,Z6807,Z1323,Z1323⟩,⟨Z1974,(R (R Z7506 u24 24) u88 88),Z1974,Z1974⟩,(R Z2731 u125 125)⟩,⟨⟨Z548,(R (R Z5154 u60 60) u124 124),Z548,Z548⟩,⟨(R Z1437 u60 60),(R (R Z6972 u24 24) u88 88),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2179,(R (R Z7653 u24 24) u88 88),Z2179,Z2179⟩,(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3616,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z926,(R (R Z5491 u60 60) u124 124),Z926,Z926⟩,⟨(R Z1737 u33 33),(R (R Z7302 u16 16) u80 80),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u45 Z2331 45),Z7813,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z277,Z3875,Z277,Z277⟩,⟨(R Z1118 u24 24),(R (R Z5800 u62 62) u126 126),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1860,(R (R Z7436 u16 16) u80 80),Z1860,Z1860⟩,(R u113 Z2549 113)⟩,⟨⟨(R u65 Z452 65),(R (R Z4988 u60 60) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1350,(R (R Z6827 u24 24) u88 88),Z1350,Z1350⟩,⟨(R u39 Z2035 39),(R (R Z7569 u24 24) u88 88),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u56 Z2842 56)⟩,⟨⟨Z568,(R (R Z5233 u62 62) u126 126),Z568,Z568⟩,⟨(R Z1465 u124 124),(R (R Z7074 u16 16) u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2217,(R (R Z7670 u24 24) u88 88),Z2217,Z2217⟩,Z3328⟩⟩,⟨⟨⟨Z154,Z3672,Z154,Z154⟩,⟨Z968,(R (R (R (R Z5584 u60 60) u62 62) u124 124) u126 126),Z968,Z968⟩,⟨(R u39 Z1782 39),(R (R Z7338 u24 24) u88 88),(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u45 (R u39 Z2397 39) 45)⟩,⟨⟨Z296,Z4784,Z296,Z296⟩,⟨Z1148,Z6743,Z1148,Z1148⟩,⟨(R u109 Z1906 109),(R (R Z7458 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u49 Z2587 49)⟩,⟨⟨Z497,Z5066,Z497,Z497⟩,⟨Z1384,Z6855,Z1384,Z1384⟩,⟨Z2071,Z7595,Z2071,Z2071⟩,(R u113 Z2934 113)⟩,⟨⟨Z599,(R (R Z5282 u60 60) u124 124),Z599,Z599⟩,⟨(R u29 Z1501 29),Z7150,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2238,Z7703,Z2238,Z2238⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3489,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z718 u77 77) u80 80),Z5352,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z7215 u24 24) u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2270,Z7744,Z2270,Z2270⟩⟩,⟨⟨Z183,Z3756,Z183,Z183⟩,⟨Z1005,Z5666,Z1005,Z1005⟩,⟨Z1826,(R (R Z7402 u16 16) u80 80),Z1826,Z1826⟩,Z2475⟩,⟨⟨(R Z350 u103 103),(R (R Z4856 u60 60) u124 124),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 Z1267 29),(R (R Z6787 u16 16) u80 80),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1961,(R (R Z7482 u16 16) u80 80),Z1961,Z1961⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z522,(R (R Z5125 u62 62) u126 126),Z522,Z522⟩,⟨Z1412,(R (R Z6933 u16 16) u80 80),Z1412,Z1412⟩,⟨Z2152,(R (R Z7639 u24 24) u88 88),Z2152,Z2152⟩,(R u127 Z3037 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3543,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z774 u77 77) u80 80),(R (R Z5440 u60 60) u124 124),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1639,Z7259,Z1639,Z1639⟩,⟨(R u45 Z2303 45),Z7781,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1040 u88 88),(R (R Z5736 u62 62) u126 126),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1848,(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),Z1848,Z1848⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4939,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1330,Z6812,Z1330,Z1330⟩,⟨(R u39 Z1984 39),(R (R Z7511 u24 24) u88 88),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2779⟩,⟨⟨Z555,(R (R Z5175 u60 60) u124 124),Z555,Z555⟩,⟨Z1444,(R (R Z6980 u24 24) u88 88),Z1444,Z1444⟩,⟨Z2184,(R (R Z7657 u24 24) u88 88),Z2184,Z2184⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z931 u81 81),(R (R Z5501 u62 62) u126 126),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1753,Z7307,Z1753,Z1753⟩,⟨(R u45 Z2338 45),Z7826,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z284,(R (R Z4749 u62 62) u126 126),Z284,Z284⟩,⟨Z1128,(R (R Z5840 u60 60) u124 124),Z1128,Z1128⟩,⟨Z1864,(R (R Z7443 u16 16) u80 80),Z1864,Z1864⟩,(R u113 Z2553 113)⟩,⟨⟨Z472,(R (R Z5009 u60 60) u124 124),Z472,Z472⟩,⟨Z1356,Z6833,Z1356,Z1356⟩,⟨(R u39 Z2039 39),(R (R Z7573 u24 24) u88 88),(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u56 Z2848 56)⟩,⟨⟨Z575,(R (R Z5245 u62 62) u126 126),Z575,Z575⟩,⟨(R u29 Z1473 29),(R (R Z7095 u24 24) u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2222,(R (R Z7674 u24 24) u88 88),Z2222,Z2222⟩,Z3339⟩⟩,⟨⟨⟨Z160,Z3680,Z160,Z160⟩,⟨Z979,Z5599,Z979,Z979⟩,⟨Z1800,Z7345,Z1800,Z1800⟩,(R u127 (R u109 Z2420 109) 127)⟩,⟨⟨Z300,Z4792,Z300,Z300⟩,⟨(R Z1172 u24 24),Z6756,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1931,(R (R Z7462 u16 16) u80 80),Z1931,Z1931⟩,(R u49 Z2591 49)⟩,⟨⟨Z501,Z5073,Z501,Z501⟩,⟨Z1390,Z6859,Z1390,Z1390⟩,⟨(R (R Z2079 u103 103) u120 120),Z7601,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R (R Z2967 u60 60) u62 62)⟩,⟨⟨Z606,(R (R Z5300 u60 60) u124 124),Z606,Z606⟩,⟨(R u29 Z1508 29),Z7182,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2242,Z7708,Z2242,Z2242⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3498,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z722 u77 77),(R (R Z5371 u62 62) u126 126),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1591 93),(R (R Z7228 u24 24) u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2277,Z7749,Z2277,Z2277⟩⟩,⟨⟨Z187,Z3761,Z187,Z187⟩,⟨Z1019,(R (R Z5677 u60 60) u124 124),Z1019,Z1019⟩,⟨Z1830,(R (R Z7408 u16 16) u80 80),Z1830,Z1830⟩,(R Z2484 u80 80)⟩,⟨⟨Z354,(R (R Z4873 u60 60) u124 124),Z354,Z354⟩,⟨(R u93 Z1292 93),(R (R Z6792 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1965,Z7491,Z1965,Z1965⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨Z539,(R (R Z5136 u62 62) u126 126),Z539,Z539⟩,⟨Z1416,(R (R Z6938 u16 16) u80 80),Z1416,Z1416⟩,⟨Z2165,(R (R Z7645 u24 24) u88 88),Z2165,Z2165⟩,(R u127 Z3043 127)⟩⟩,⟨⟨⟨Z88,Z3575,Z88,Z88⟩,⟨(R Z906 u17 17),(R (R Z5452 u62 62) u126 126),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R Z1655 u80 80),Z7273,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2314 109),Z7798,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z247,Z3850,Z247,Z247⟩,⟨(R u93 Z1076 93),(R (R (R (R Z5750 u60 60) u62 62) u124 124) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1852,(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),Z1852,Z1852⟩,(R u49 Z2525 49)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4963 u60 60) u124 124),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1341,(R (R Z6819 u24 24) u88 88),Z1341,Z1341⟩,⟨(R u39 Z1999 39),Z7525,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨Z559,(R (R (R (R Z5190 u60 60) u62 62) u124 124) u126 126),Z559,Z559⟩,⟨Z1451,Z7017,Z1451,Z1451⟩,⟨Z2188,(R (R Z7662 u24 24) u88 88),Z2188,Z2188⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z936,(R (R Z5529 u60 60) u124 124),Z936,Z936⟩,⟨Z1758,Z7323,Z1758,Z1758⟩,(R u109 Z2360 109)⟩,⟨⟨Z288,Z4758,Z288,Z288⟩,⟨Z1140,(R (R (R (R Z5860 u60 60) u62 62) u124 124) u126 126),Z1140,Z1140⟩,⟨Z1868,(R (R Z7447 u16 16) u80 80),Z1868,Z1868⟩,(R u113 Z2557 113)⟩,⟨⟨Z483,(R (R Z5027 u62 62) u126 126),Z483,Z483⟩,⟨Z1360,Z6842,Z1360,Z1360⟩,⟨Z2045,(R (R Z7577 u24 24) u88 88),Z2045,Z2045⟩,(R u56 Z2857 56)⟩,⟨⟨Z585,Z5259,Z585,Z585⟩,⟨(R u93 Z1484 93),(R (R Z7112 u24 24) u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2229,(R (R Z7683 u24 24) u88 88),Z2229,Z2229⟩,Z3384⟩⟩,⟨⟨⟨Z165,Z3688,Z165,Z165⟩,⟨(R Z985 u81 81),(R (R Z5606 u62 62) u126 126),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1813 u97 97) u103 103),Z7354,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2452⟩,⟨⟨(R u39 Z320 39),Z4802,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1190,Z6766,Z1190,Z1190⟩,⟨Z1941,(R (R Z7467 u16 16) u80 80),Z1941,Z1941⟩,(R u113 Z2605 113)⟩,⟨⟨Z505,(R (R Z5085 u60 60) u124 124),Z505,Z505⟩,⟨Z1394,Z6866,Z1394,Z1394⟩,⟨(R u45 Z2084 45),Z7608,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2982⟩,⟨⟨(R Z613 u80 80),Z5313,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z7191 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2249,Z7718,Z2249,Z2249⟩,Z3452⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32082 ok32082)
