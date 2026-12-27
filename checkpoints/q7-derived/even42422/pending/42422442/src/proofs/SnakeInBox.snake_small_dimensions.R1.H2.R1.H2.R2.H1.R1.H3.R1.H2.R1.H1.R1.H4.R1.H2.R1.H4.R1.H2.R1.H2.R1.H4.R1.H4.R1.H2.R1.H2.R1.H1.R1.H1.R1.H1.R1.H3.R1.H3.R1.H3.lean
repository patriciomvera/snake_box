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
private def s29669 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577880247) (lf 57349) (lf 57349)) (node (lf 10330573028832560988168) (lf 107215269249088) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564851) (lf 95668786282536) (lf 1564851) (lf 1564851)) (node (lf 1761367) (lf 108861583835156) (lf 1761367) (lf 1761367))) (node (node (lf 22541129293831) (lf 3359007) (lf 22541129293831) (lf 22541129293831)) (node (lf 88859811084653856798556166) (lf 7822194185559232315408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840344261) (lf 116560312827956) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810643) (lf 2097280) (lf 1810643) (lf 1810643))) (node (node (lf 112711552966797) (lf 3539279) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062952877763674276) (lf 95667712540696) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119310502109321) (lf 6124994647185017716744) (lf 119310502109321) (lf 119310502109321)) (node (lf 1990887) (lf 134151559610406) (lf 1990887) (lf 1990887))) (node (node (lf 117108525670547) (lf 810737553325326360) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508519) (lf 100066027749430) (lf 65424767508519) (lf 65424767508519)) (node (lf 53331750412361) (lf 78074720927756) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726091) (lf 8707908139066776682552) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 1335435) (lf 140753327849660) (lf 1335435) (lf 1335435)) (node (lf 972878684850651272) (lf 1008918473160097859) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548461) (lf 7896161319033439420456) (lf 1548461) (lf 1548461)) (node (lf 135804116164807) (lf 114359276273686) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 84122371432583) (lf 3326247) (lf 84122371432583) (lf 84122371432583)) (node (lf 8486322024707295297670) (lf 864770298527350800) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 117659958689846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 14832803997) (lf 127556637229126) (lf 14832803997) (lf 14832803997))) (node (node (lf 43433863536647) (lf 3391835) (lf 43433863536647) (lf 43433863536647)) (node (lf 105015105872015) (lf 918817892102406168) (lf 105015105872015) (lf 105015105872015)) (node (lf 15772262603) (lf 6125057697579801018376) (lf 15772262603) (lf 15772262603)) (node (lf 7315693605) (lf 8707908129171172032550) (lf 7315693605) (lf 7315693605))) (node (node (lf 7822230220957683957892) (lf 100066498150454) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 100617327796375) (lf 116558702215246) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709085556937) (lf 7674674273965792755724) (lf 123709085556937) (lf 123709085556937)) (node (lf 1067481769849749676) (lf 9445669823322025230406) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 11074084997) (lf 2105569) (lf 11074084997) (lf 11074084997)) (node (lf 122056462221454) (lf 6420151563962208682000) (lf 122056462221454) (lf 122056462221454)) (node (lf 12819226783) (lf 1008900880974069804) (lf 12819226783) (lf 12819226783)) (node (lf 53332287348761) (lf 8707800033984021921814) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 6198790635083801870468) (lf 3391803) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168319113) (lf 116557896908816) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 117660629778496) (lf 40136939708425) (lf 40136939708425)) (node (lf 1826975) (lf 140753058660456) (lf 1826975) (lf 1826975))) (node (node (lf 783713206178758790) (lf 3309929) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308953267) (lf 864778000343236638) (lf 16308953267) (lf 16308953267)) (node (lf 114912724082829) (lf 114358336749576) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986815079) (lf 114362497499206) (lf 7986815079) (lf 7986815079))) (node (node (lf 100615985504407) (lf 1597596) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558553) (lf 7084333437505344225310) (lf 35737953558553) (lf 35737953558553)) (node (lf 16309215443) (lf 127552879132686) (lf 16309215443) (lf 16309215443)) (node (lf 1657395038999380048) (lf 9003074076237361938520) (lf 1657395038999380048) (lf 1657395038999380048)))) (node (node (node (lf 2617434119) (lf 3260681) (lf 2617434119) (lf 2617434119)) (node (lf 99517413531813) (lf 6198817656675055681552) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 109962840309806) (lf 565315) (lf 565315)) (node (lf 123709622493337) (lf 107763280150566) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 42334217707533) (lf 3162439) (lf 42334217707533) (lf 42334217707533)) (node (lf 8633859947400709554314) (lf 6641539518842936737816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745161) (lf 1008923970718318670) (lf 57730333745161) (lf 57730333745161)) (node (lf 141302345474257) (lf 140748495257636) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 94568469610540) (lf 103916265447589) (lf 103916265447589)) (node (lf 8707854107422429315212) (lf 8707745983091911983112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577781959) (lf 140753058660456) (lf 16577781959) (lf 16577781959))) (node (node (lf 7896026205551489900678) (lf 819750800632234030) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288604825) (lf 105563719991326) (lf 106115288604825) (lf 106115288604825)) (node (lf 117112149942421) (lf 82473304375316) (lf 117112149942421) (lf 117112149942421)) (lf 1675403390463148084)))) (node (node (node (node (lf 548871) (lf 16577650871) (lf 548871) (lf 548871)) (node (lf 101715094462601) (lf 12886237248) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548349) (lf 100066832859176) (lf 1548349) (lf 1548349)) (node (lf 65426780905495) (lf 7231952420594004721684) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 13745036271621) (lf 3522847) (lf 13745036271621) (lf 13745036271621)) (node (lf 96218610196615) (lf 783705505234534416) (lf 96218610196615) (lf 96218610196615)) (node (lf 125908377247941) (lf 864791189248278582) (lf 125908377247941) (lf 125908377247941)) (node (lf 1728715) (lf 118759604551736) (lf 1728715) (lf 1728715))) (node (node (lf 7527046286980976582794) (lf 3391829) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062952877763625100) (lf 7896017195049270280216) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107132035209) (lf 90169080578056) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925315) (lf 7674728331454972461094) (lf 1925315) (lf 1925315))) (node (node (lf 117108525703317) (lf 89620398850072) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407855654) (lf 12215091254) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53331750412305) (lf 129751768203276) (lf 53331750412305) (lf 53331750412305)) (node (lf 1071986469458493610) (lf 7969885260326791331908) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 7158066364012550996100) (lf 17249001663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 120956816359564) (lf 639043) (lf 120956816359564) (lf 120956816359564)) (node (lf 4362592303) (lf 123156577386536) (lf 4362592303) (lf 4362592303)) (node (lf 122609976533143) (lf 135249997512726) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 110511187370119) (lf 3522861) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112241189) (lf 7527172381168909221904) (lf 57727112241189) (lf 57727112241189)) (node (lf 118210990497927) (lf 7822338327135587500096) (lf 118210990497927) (lf 118210990497927)) (node (lf 1826911) (lf 140750776959046) (lf 1826911) (lf 1826911))) (node (node (lf 87420906365067) (lf 3375457) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071952929991475342) (lf 963853888912998424) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1679437) (lf 8560027915313891016712) (lf 1679437) (lf 1679437)) (node (lf 15906709733) (lf 118759604551736) (lf 15906709733) (lf 15906709733))) (node (node (lf 30238247673875) (lf 107215269888064) (lf 30238247673875) (lf 30238247673875)) (node (lf 135801968320663) (lf 14228357204) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159329734856) (lf 7969885229540465754124) (lf 123159329734856) (lf 123159329734856)) (node (lf 16040943791) (lf 9002983994349209714758) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 13221601413) (lf 3162371) (lf 13221601413) (lf 13221601413)) (node (lf 303139) (lf 7526956208386795044880) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 117659287601196) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 53332287234073) (lf 8707836062781040951318) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 7379454317793767399558) (lf 3408193) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 828755251310133384) (lf 756690509506084888) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333745223) (lf 1008916274136858696) (lf 57730333745223) (lf 57730333745223)) (node (lf 70925010280529) (lf 91270471270436) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 44531361898505) (lf 3375473) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638464533) (lf 1008893188419354654) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510062301381) (lf 130851011411976) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927751) (lf 140750776959046) (lf 7449927751) (lf 7449927751))) (node (node (lf 118209782161559) (lf 918821190502998046) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339638497305) (lf 95668115193886) (lf 31339638497305) (lf 31339638497305)) (node (lf 1744981) (lf 107761669537806) (lf 1744981) (lf 1744981)) (lf 7986913395))) (node (node (node (lf 10134560903) (lf 3375377) (lf 10134560903) (lf 10134560903)) (node (lf 125906229469349) (lf 7526983229984559317008) (lf 125906229469349) (lf 125906229469349)) (node (lf 1614019) (lf 11677581358) (lf 1614019) (lf 1614019)) (node (lf 1008925627905638552) (lf 127554489745446) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 95118293049483) (lf 3293511) (lf 95118293049483) (lf 95118293049483)) (node (lf 11068316684945203691532) (lf 8264852997332330070040) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595147973) (lf 123159530176596) (lf 128106595147973) (lf 128106595147973)) (node (lf 1153045214564942040) (lf 8560181053094384680996) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 11544002604) (lf 134702591025301) (lf 134702591025301)) (node (lf 61028331806735) (lf 9445624753240890982408) (lf 61028331806735) (lf 61028331806735)) (node (lf 1908841) (lf 7674728341350577111096) (lf 1908841) (lf 1908841))) (node (node (lf 31337759301653) (lf 11677491246) (lf 31337759301653) (lf 31337759301653)) (node (lf 864792845495894168) (lf 8265060166213724373022) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 134704738771141) (lf 107762072190996) (lf 134704738771141) (lf 134704738771141)) (lf 16443662517)))) (node (node (node (node (lf 1204357) (lf 17248985309) (lf 1204357) (lf 1204357)) (node (lf 119307280490633) (lf 109956397858883) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953559221) (lf 7822320299542938452008) (lf 12953559221) (lf 12953559221)) (node (lf 119311441748167) (lf 7969885233938512265236) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 40134926016521) (lf 3260709) (lf 40134926016521) (lf 40134926016521)) (node (lf 127004935774343) (lf 7527082309176361648144) (lf 127004935774343) (lf 127004935774343)) (node (lf 7822338331541218279556) (lf 109963377180726) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510321741) (lf 114362363281476) (lf 6510321741) (lf 6510321741))) (node (node (lf 43431850270731) (lf 3408215) (lf 43431850270731) (lf 43431850270731)) (node (lf 11142112669538808283150) (lf 8264961083723387158552) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8560226109437932765320) (lf 107761266884616) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1597603) (lf 7969930279830390702118) (lf 1597603) (lf 1597603))) (node (node (lf 99516339626117) (lf 13087473688) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957911) (lf 963875883843240000) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510223437) (lf 101164465455116) (lf 6510223437) (lf 6510223437)) (node (lf 13429720636300764741676) (lf 7969930296323065118788) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 2483101701) (lf 16577847487) (lf 2483101701) (lf 2483101701)) (node (lf 1302559) (lf 14228676692) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 7084369473998944649260) (lf 4228243487) (lf 4228243487)) (node (lf 9076798002144061571222) (lf 7674593214670058078230) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 110510650499205) (lf 3522863) (lf 110510650499205) (lf 110510650499205)) (node (lf 31338833158153) (lf 109960827043856) (lf 31338833158153) (lf 31338833158153)) (node (lf 963880284776317062) (lf 954868679756595264) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6376054863) (lf 130855843250256) (lf 6376054863) (lf 6376054863))) (node (node (lf 96217938927759) (lf 3490145) (lf 96217938927759) (lf 96217938927759)) (node (lf 1466419) (lf 116558433779736) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947140) (lf 7305658325498614562824) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443613413) (lf 108864805060676) (lf 16443613413) (lf 16443613413))) (node (node (lf 47830836371475) (lf 10940022862) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076626847213796245654) (lf 7084306415907579953182) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159329702032) (lf 82472901722126) (lf 123159329702032) (lf 123159329702032)) (node (lf 8657952877) (lf 8707836094666878156880) (lf 8657952877) (lf 8657952877)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400995) (lf 774704907478728720) (lf 1400995) (lf 1400995)) (node (lf 1441222253865320504) (lf 7896026214343152943150) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 12691792317210304249880) (lf 101166076067876) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 11476770955) (lf 3522881) (lf 11476770955) (lf 11476770955)) (node (lf 1044936279962452104) (lf 864776900563173400) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729796874309) (lf 123158724870216) (lf 57729796874309) (lf 57729796874309)) (node (lf 12987084341976450695248) (lf 8560036937906308562980) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 1225023080250834952) (lf 3277173) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 93091568025198314593337380) (lf 954855490448949288) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130306155323533) (lf 7231952413996934955016) (lf 130306155323533) (lf 130306155323533)) (node (lf 6912794663) (lf 130855843250256) (lf 6912794663) (lf 6912794663))) (node (node (lf 100615985488007) (lf 954849988058832926) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107974313) (lf 7527091324072197799966) (lf 101717107974313) (lf 101717107974313)) (node (lf 102762974726248130400632900) (lf 135249460641806) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577880275))) (node (node (node (lf 11208351879) (lf 3522833) (lf 11208351879) (lf 11208351879)) (node (lf 125906229436549) (lf 6346436645261274316816) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 100067638165556) (lf 1613893) (lf 1613893)) (node (lf 778333) (lf 1622086) (lf 778333) (lf 778333))) (node (node (lf 95117487743109) (lf 3391821) (lf 95117487743109) (lf 95117487743109)) (node (lf 11068532865973856010252) (lf 92369177608216) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912455614601) (lf 8707493781512778776584) (lf 114912455614601) (lf 114912455614601)) (node (lf 942181) (lf 101166210285606) (lf 942181) (lf 942181))) (node (node (lf 29138736029715) (lf 79170072240144) (lf 29138736029715) (lf 29138736029715)) (node (lf 9002857885867424759972) (lf 11678220334) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 100948774286038799349235726) (lf 8781587002582412951560) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 128108474212521) (lf 7969930289725995352120) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 48932092846103) (lf 13087703092) (lf 48932092846103) (lf 48932092846103)) (node (lf 499755) (lf 1008893184392675358) (lf 499755) (lf 499755)) (node (lf 121510330671253) (lf 129752305074196) (lf 121510330671253) (lf 121510330671253)) (lf 16443416757)))) (node (node (node (node (lf 1204359) (lf 16443613405) (lf 1204359) (lf 1204359)) (node (lf 972861642219094152) (lf 112155421147203) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12685058221) (lf 112161460944936) (lf 12685058221) (lf 12685058221)) (node (lf 122610110881943) (lf 9445705824631253565460) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 79791760605864921497911300) (lf 3211559) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6715398561535624495238) (lf 7527091316375616405520) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630279) (lf 954863182198456374) (lf 1630279) (lf 1630279)) (node (lf 1843421) (lf 135253084520516) (lf 1843421) (lf 1843421))) (node (node (lf 43432789811215) (lf 3277145) (lf 43432789811215) (lf 43432789811215)) (node (lf 11142328850567594819598) (lf 7896071238244798824472) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1663051) (lf 127552476479496) (lf 1663051) (lf 1663051)) (node (lf 7852597349) (lf 9076734924254977064998) (lf 7852597349) (lf 7852597349))) (node (node (lf 6641530511650192507012) (lf 95668451639342) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802505339063) (lf 13423050824) (lf 135802505339063) (lf 135802505339063)) (node (lf 53331750363153) (lf 127552744914956) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906676941) (lf 9002947964452679057476) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 4630683653) (lf 140753462083774) (lf 4630683653) (lf 4630683653)) (node (lf 1288081174635470862) (lf 15033172035) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1581247) (lf 105564659515436) (lf 1581247) (lf 1581247)) (node (lf 1777753) (lf 129752439291926) (lf 1777753) (lf 1777753))) (node (node (lf 92919001391241) (lf 3424567) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716168335525) (lf 112159850332176) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 7896161332227578953792) (lf 1646665) (lf 1646665)) (node (lf 1843423) (lf 129756868477016) (lf 1843423) (lf 1843423))) (node (node (lf 711647915559436422) (lf 3342691) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12282405043) (lf 774706007795662878) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939107644646129676) (lf 8707610875103090622472) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16443547813) (lf 129755526299716) (lf 16443547813) (lf 16443547813))) (node (node (lf 87421443301523) (lf 123155772080195) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558581) (lf 774706002561171486) (lf 35737953558581) (lf 35737953558581)) (node (lf 5839151123) (lf 107761669537806) (lf 5839151123) (lf 5839151123)) (node (lf 8657952849) (lf 9003074071839315427408) (lf 8657952849) (lf 8657952849)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (node (lf 88255274414894044227608610) (lf 85771571281936) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1153027620231151800) (lf 7822284274044454305838) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123709622509769) (lf 118758262374436) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 909820592747806859) (lf 3227973) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11611234443) (lf 1008892088639291416) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 116561923440716) (lf 57729259970569) (lf 57729259970569)) (node (lf 141302345490649) (lf 118758262374436) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 79724123619464) (lf 3252619) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025331) (lf 810742501396086828) (lf 134702591025331) (lf 134702591025331)) (node (lf 8707854109071898132676) (lf 7305793433487435923464) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257831) (lf 127557845188696) (lf 15638257831) (lf 15638257831))) (node (node (lf 6715326495144419672198) (lf 13087522846) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107875993) (lf 864777995108745246) (lf 101717107875993) (lf 101717107875993)) (node (lf 119311307530437) (lf 7969930266636251168782) (lf 119311307530437) (lf 119311307530437)) (lf 2007157))) (node (node (node (lf 13356032135) (lf 3277079) (lf 13356032135) (lf 13356032135)) (node (lf 8412526037914533249156) (lf 92368640737296) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 7896125296833490157620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778315) (lf 1933420) (lf 778315) (lf 778315))) (node (node (lf 112711552868493) (lf 3359055) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460010125) (lf 94568200896536) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311039013061) (lf 81372987424776) (lf 119311039013061) (lf 119311039013061)) (node (lf 1990885) (lf 118758396592166) (lf 1990885) (lf 1990885))) (node (node (lf 86321931657363) (lf 9664225296) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424645268) (lf 954862087518715956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 44535523156041) (lf 9445705818034183798792) (lf 44535523156041) (lf 44535523156041)) (node (lf 128108407095464) (lf 9002947957855609290808) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 48932092846089) (lf 12215148598) (lf 48932092846089) (lf 48932092846089)) (node (lf 1414164371881738282) (lf 123155906297886) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 9003002018649834406036) (lf 91269397528596) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1684411689229664310))))) (node (node (node (node (node (lf 155653) (lf 135805995245751) (lf 155653) (lf 155653)) (node (lf 10330573028832560971784) (lf 954868679756505152) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564843) (lf 98967321215016) (lf 1564843) (lf 1564843)) (node (lf 65426915254343) (lf 114359142055956) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 40133315338247) (lf 3440927) (lf 40133315338247) (lf 40133315338247)) (node (lf 88859811120682653817520134) (lf 94567664025616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713432342661) (lf 117659824472116) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810635) (lf 107764488110136) (lf 1810635) (lf 1810635))) (node (node (lf 6346382602072256233604) (lf 3178833) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062944631225090188) (lf 6715425574329711493144) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128106595131529) (lf 82472499068936) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892547) (lf 140748629475366) (lf 1892547) (lf 1892547))) (node (node (lf 117110136283283) (lf 819744752580083736) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424767508503) (lf 954863187030343734) (lf 65424767508503) (lf 65424767508503)) (node (lf 5436465225) (lf 82472767504396) (lf 5436465225) (lf 5436465225)) (node (lf 15906726059) (lf 8781695115361749106744) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 1597579) (lf 134156258083004) (lf 1597579) (lf 1597579)) (node (lf 103914386137229) (lf 13690830915) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548445) (lf 116559507521576) (lf 1548445) (lf 1548445)) (node (lf 118211661586583) (lf 118757322850326) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 92918464454791) (lf 3391789) (lf 92918464454791) (lf 92918464454791)) (node (lf 1384489) (lf 7822284257551779889168) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 123157516910646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1810637) (lf 129755660517446) (lf 1810637) (lf 1810637))) (node (node (lf 43433863667727) (lf 3440987) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403384938639) (lf 7822338305145354944536) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980235) (lf 90169080578056) (lf 13758980235) (lf 13758980235)) (node (lf 7852564549) (lf 107764488110136) (lf 7852564549) (lf 7852564549))) (node (node (lf 7822230220957885309060) (lf 107214598799414) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135801968418983) (lf 117658213859406) (lf 135801968418983) (lf 135801968418983)) (node (lf 114912724066449) (lf 7305793435686459179020) (lf 114912724066449) (lf 114912724066449)) (node (lf 1957999) (lf 8560262136579375169606) (lf 1957999) (lf 1957999)))) (node (node (node (lf 13221568645) (lf 2105537) (lf 13221568645) (lf 13221568645)) (node (lf 122058542669974) (lf 6641512492847125954576) (lf 122058542669974) (lf 122058542669974)) (node (lf 1564847) (lf 11543363628) (lf 1564847) (lf 1564847)) (node (lf 48934106505241) (lf 8781587010278994346006) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 7379382255801213173892) (lf 3473723) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160357) (lf 117657408552976) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933703852103) (lf 123158187999296) (lf 48933703852103) (lf 48933703852103)) (node (lf 1843297) (lf 135255768875116) (lf 1843297) (lf 1843297))) (node (node (lf 1187857) (lf 3342697) (lf 1187857) (lf 1187857)) (node (lf 16308920467) (lf 918821195871780894) (lf 16308920467) (lf 16308920467)) (node (lf 130305886871749) (lf 118756383326216) (lf 130305886871749) (lf 130305886871749)) (node (lf 7047274567) (lf 118760544075846) (lf 7047274567) (lf 7047274567))) (node (node (lf 118208171548823) (lf 774708756708950046) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772715033) (lf 7822203200455068467230) (lf 31339772715033) (lf 31339772715033)) (node (lf 14430134419) (lf 90169483231246) (lf 14430134419) (lf 14430134419)) (lf 1657395038999347280))) (node (node (node (lf 4764917767) (lf 3293449) (lf 4764917767) (lf 4764917767)) (node (lf 95119098552453) (lf 6420178585559972954128) (lf 95119098552453) (lf 95119098552453)) (node (lf 581699) (lf 112161863598126) (lf 581699) (lf 581699)) (node (lf 119311307448473) (lf 108862791794726) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 86321394720907) (lf 3211591) (lf 86321394720907) (lf 86321394720907)) (node (lf 1417261) (lf 7084261376612771282968) (lf 1417261) (lf 1417261)) (node (lf 99135164195684672269221896) (lf 14362001486) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 141302345441489) (lf 7305739405685070168100) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 954857689472204844) (lf 103916265447573) (lf 103916265447573)) (node (lf 8707854109071898083468) (lf 7674737322161552801800) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577781927) (lf 130857722298476) (lf 16577781927) (lf 16577781927))) (node (node (lf 7896026205551422750854) (lf 864786796906020910) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864792845495992488) (lf 109961766567966) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 134704470319253) (lf 82473304375316) (lf 134704470319253) (lf 134704470319253)) (lf 13724904574675183108148)))) (node (node (node (node (lf 77978150488493595035746308) (lf 135805189939383) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 119307280507017) (lf 12885450816) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362575925) (lf 7822284270745919422504) (lf 4362575925) (lf 4362575925)) (node (lf 103366625961301253300994070) (lf 7305739396888977145876) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 40133852209157) (lf 3178789) (lf 40133852209157) (lf 40133852209157)) (node (lf 127005338443943) (lf 8264925050528321617936) (lf 127005338443943) (lf 127005338443943)) (node (lf 117111747289221) (lf 7896071254737473241142) (lf 117111747289221) (lf 117111747289221)) (node (lf 122060556353738) (lf 127555697705016) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 7527046286980775231620) (lf 3424597) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433647) (lf 98966247473176) (lf 1433647) (lf 1433647)) (node (lf 128107668906121) (lf 91268592222216) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925283) (lf 7969885243834116915238) (lf 1925283) (lf 1925283))) (node (node (lf 99516071190661) (lf 963877532842246168) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855638) (lf 918839887569453120) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5436465169) (lf 140746884644876) (lf 5436465169) (lf 5436465169)) (node (lf 1941613) (lf 8560181070686570725444) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1089541) (lf 17248936159) (lf 1089541) (lf 1089541)) (node (lf 120958896808084) (lf 1597518) (lf 120958896808084) (lf 120958896808084)) (node (lf 4362592287) (lf 95669054717996) (lf 4362592287) (lf 4362592287)) (node (lf 135804116066455) (lf 140747555733526) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 110512261111943) (lf 3359023) (lf 110512261111943) (lf 110512261111943)) (node (lf 31338833174537) (lf 900799095546380304) (lf 31338833174537) (lf 31338833174537)) (node (lf 127007083520135) (lf 7896125303430559924288) (lf 127007083520135) (lf 127007083520135)) (node (lf 6510338135) (lf 118761215164496) (lf 6510338135) (lf 6510338135))) (node (node (lf 96216999387275) (lf 3408225) (lf 96216999387275) (lf 96216999387275)) (node (lf 1071961176664260750) (lf 1008889885857792024) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928820162629) (lf 8707601867903835865096) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443580645) (lf 127555697705016) (lf 16443580645) (lf 16443580645))) (node (node (lf 30238650343447) (lf 109964250284104) (lf 30238650343447) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 1008923974744932438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008921229187940496) (lf 8560181039900245147660) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16040911023) (lf 9445705852119044259910) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 11074183301) (lf 3195139) (lf 11074183301) (lf 11074183301)) (node (lf 319523) (lf 684626313432203280) (lf 319523) (lf 319523)) (node (lf 11806492703664705601592) (lf 123156845821996) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 12691792317210438565912) (lf 9445705825730765193238) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 7379454317793767399556) (lf 3440961) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1044936279962468516) (lf 783712107270357016) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933166964745) (lf 13422411848) (lf 48933166964745) (lf 48933166964745)) (node (lf 106390194929471084095537232) (lf 6789149506826970382372) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 44531361882121) (lf 3457393) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864357) (lf 10604478494) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306155323589) (lf 134149546344456) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927719) (lf 118761215164496) (lf 7449927719) (lf 7449927719))) (node (node (lf 100615985488019) (lf 89620801503262) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953443865) (lf 7084360459103108497438) (lf 35737953443865) (lf 35737953443865)) (node (lf 64327403610181) (lf 108861181181966) (lf 64327403610181) (lf 64327403610181)) (lf 16577896691))) (node (node (node (lf 11208302727) (lf 3408145) (lf 11208302727) (lf 11208302727)) (node (lf 99517413499013) (lf 711647911196475408) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 116559910174766) (lf 1630403) (lf 1630403)) (node (lf 977398781112287384) (lf 130853024677926) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 112710479093899) (lf 3342663) (lf 112710479093899) (lf 112710479093899)) (node (lf 11068532865973856059428) (lf 86871619387416) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 110514274869385) (lf 123159664394326) (lf 110514274869385) (lf 110514274869385)) (node (lf 1153045214564942032) (lf 8560262117887677497380) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 14161207443) (lf 107212853870608) (lf 14161207443) (lf 14161207443)) (node (lf 103915996881045) (lf 864786796436258862) (lf 103915996881045) (lf 103915996881045)) (node (lf 43435743043599) (lf 7969930263337716285448) (lf 43435743043599) (lf 43435743043599)) (node (lf 7047028777) (lf 7969876246530466807864) (lf 7047028777) (lf 7047028777))) (node (node (lf 48929945346069) (lf 819754099167117364) (lf 48929945346069) (lf 48929945346069)) (node (lf 864792845361676440) (lf 112160789856286) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 119311307415701) (lf 108861583835156) (lf 119311307415701) (lf 119311307415701)) (lf 134706483601589)))) (node (node (node (node (lf 1335429) (lf 17248985277) (lf 1335429) (lf 1335429)) (node (lf 119309428007061) (lf 109964249645128) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559213) (lf 7896107275837910876200) (lf 12953559213) (lf 12953559213)) (node (lf 135804250415315) (lf 8707800032884510294036) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 40134926082057) (lf 3309861) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617059360903) (lf 810727102998806544) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 918834384776822838) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6241820749) (lf 118760409858116) (lf 6241820749) (lf 6241820749))) (node (node (lf 17043571204103) (lf 3424599) (lf 17043571204103) (lf 17043571204103)) (node (lf 11142328850567594852390) (lf 100065759117336) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8560262138234951729288) (lf 108860778528776) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8929278100447367282850) (lf 8707800042780114944038) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117108525670533) (lf 89620802142238) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669491) (lf 1008911880117026880) (lf 135802102669491) (lf 135802102669491)) (node (lf 53331750395921) (lf 107761535320076) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906726093) (lf 8560226106682844512324) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 4630585349) (lf 140753999085790) (lf 4630585349) (lf 4630585349)) (node (lf 1288063580368977934) (lf 14362001475) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953575607) (lf 100067101294636) (lf 12953575607) (lf 12953575607)) (node (lf 9076770979996205891734) (lf 107762206408726) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 92919001325701) (lf 3391797) (lf 92919001325701) (lf 92919001325701)) (node (lf 57728185999397) (lf 918813494055895056) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035937878814244998) (lf 963875879145553984) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6376054815) (lf 134154378182736) (lf 6376054815) (lf 6376054815))) (node (node (lf 96217938911371) (lf 3514795) (lf 96217938911371) (lf 96217938911371)) (node (lf 3691421747) (lf 117657945423896) (lf 3691421747) (lf 3691421747)) (node (lf 100344237589254090412032012) (lf 7674593206973476683784) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676933) (lf 114362363281476) (lf 15906676933) (lf 15906676933))) (node (node (lf 47832447049751) (lf 13087506510) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 8264898036627138740254) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008921229187940496) (lf 82472901722126) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7449976913) (lf 8781623070961850581072) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 1466531) (lf 810733704497758224) (lf 1466531) (lf 1466531)) (node (lf 1441222253865304120) (lf 8264961095818015064110) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 123709622509781) (lf 107763145932836) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 13624254603) (lf 3547567) (lf 13624254603) (lf 13624254603)) (node (lf 1400875) (lf 918820096091717656) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 1008918473160114252) (lf 44535120437257) (lf 44535120437257)) (node (lf 12987084341976450662480) (lf 8707610890496253411364) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 114908697059469) (lf 3309941) (lf 114908697059469) (lf 114908697059469)) (node (lf 93091568025198314593337364) (lf 963862689703706664) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130306960629957) (lf 7305739390291907379208) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040927463) (lf 134154378182736) (lf 16040927463) (lf 16040927463))) (node (node (lf 118208171532423) (lf 1008893184392585246) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107974297) (lf 7896026205547059920926) (lf 101717107974297) (lf 101717107974297)) (node (lf 102762089264516544363790356) (lf 140747018862606) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577880243))) (node (node (node (lf 13355835527) (lf 3195157) (lf 13355835527) (lf 13355835527)) (node (lf 6641602578041397330052) (lf 6420223621556246741008) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412161093) (lf 105565196386356) (lf 46734412161093) (lf 46734412161093)) (node (lf 761939) (lf 1704016) (lf 761939) (lf 761939))) (node (node (lf 112709673787525) (lf 3440973) (lf 112709673787525) (lf 112709673787525)) (node (lf 95119232770189) (lf 6641602569237720039448) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906183) (lf 78074452492296) (lf 128107668906183) (lf 128107668906183)) (node (lf 106994141370981130044981282) (lf 107763280150566) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 46732801155093) (lf 1008895936393117712) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 819754098697355316) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 100949364644900102929465358) (lf 9445669789237164769288) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 128108541542600) (lf 8560226100085774745656) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 31337759285257) (lf 864791194952532022) (lf 31337759285257) (lf 31337759285257)) (node (lf 516147) (lf 10603839518) (lf 516147) (lf 516147)) (node (lf 134704470204565) (lf 7231862348601457147924) (lf 134704470204565) (lf 134704470204565)) (lf 134705544077493)))) (node (node (node (node (lf 1335431) (lf 140753864851676) (lf 1335431) (lf 1335431)) (node (lf 972878684850667668) (lf 112163272900684) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12685058205) (lf 954855485617061928) (lf 12685058205) (lf 12685058205)) (node (lf 135804250415303) (lf 1228822) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 79791760605869319544422404) (lf 3227943) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8486322024707362447522) (lf 819734302253563920) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 47834058006599) (lf 963870381587415094) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101304989) (lf 140750642741316) (lf 15101304989) (lf 15101304989))) (node (node (lf 43433863553039) (lf 3293529) (lf 43433863553039) (lf 43433863553039)) (node (lf 96218744414351) (lf 8265006119719660945432) (lf 96218744414351) (lf 96218744414351)) (node (lf 5302231115) (lf 129751499767816) (lf 5302231115) (lf 5302231115)) (node (lf 7047258181) (lf 9445669805729839185958) (lf 7047258181) (lf 7047258181))) (node (node (lf 7822122132367603810436) (lf 98966986522676) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107859607) (lf 112160655654988) (lf 101717107859607) (lf 101717107859607)) (node (lf 5436416017) (lf 129751768203276) (lf 5436416017) (lf 5436416017)) (node (lf 15906676909) (lf 8560262135479863541828) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 4630814725) (lf 135255903944894) (lf 4630814725) (lf 4630814725)) (node (lf 105014031999119) (lf 15033983072) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292335) (lf 109962706092076) (lf 12819292335) (lf 12819292335)) (node (lf 53332287348821) (lf 7674674279463350894614) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 110511187435657) (lf 3211577) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104447402149) (lf 954842291477528592) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120453701) (lf 8265096213702441074752) (lf 44535120453701) (lf 44535120453701)) (node (lf 15101321375) (lf 130856380121176) (lf 15101321375) (lf 15101321375))) (node (node (lf 783705509597364358) (lf 3178857) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12148170899) (lf 783713207050420254) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114897932) (lf 101164197019656) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15369543845) (lf 134153572876356) (lf 15369543845) (lf 15369543845))) (node (node (lf 100615582834835) (lf 1277987) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772813353) (lf 7822194193255813709854) (lf 31339772813353) (lf 31339772813353)) (node (lf 14430150867) (lf 108861181181966) (lf 14430150867) (lf 14430150867)) (node (lf 8657936489) (lf 9076870055333542608976) (lf 8657936489) (lf 8657936489)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 4764803079) (lf 4764803079)) (node (lf 88255274378863047984037892) (lf 954848892573876240) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140750441922748) (lf 7896071250339426730030) (lf 140750441922748) (lf 140750441922748)) (node (lf 123709622509721) (lf 127554355527716) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 1155085) (lf 3260741) (lf 1155085) (lf 1155085)) (node (lf 15772000427) (lf 10470227992) (lf 15772000427) (lf 15772000427)) (node (lf 57730333810761) (lf 117661435084876) (lf 57730333810761) (lf 57730333810761)) (node (lf 141302345490641) (lf 127554355527716) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 114358941237384) (lf 3277175) (lf 114358941237384) (lf 114358941237384)) (node (lf 99517816152213) (lf 819749700650844204) (lf 99517816152213) (lf 99517816152213)) (node (lf 8117504253868195217548) (lf 7674728314962298044424) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577847527) (lf 135254426697816) (lf 16577847527) (lf 16577847527))) (node (node (lf 7895918115861830975622) (lf 11274838056) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288703145) (lf 7822284265248361283614) (lf 106115288703145) (lf 106115288703145)) (node (lf 134704738771155) (lf 8707800029585975410702) (lf 134704738771155) (lf 134704738771155)) (lf 64329148440629))) (node (node (node (lf 7305658333200028598407) (lf 3326231) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8412526040113556504708) (lf 6641602564839673528336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 112162266251316) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 680011) (lf 1949806) (lf 680011) (lf 680011))) (node (node (lf 95118293049477) (lf 3440975) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304812884133) (lf 7527055291976643887128) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035269) (lf 81372987424776) (lf 128107132035269) (lf 128107132035269)) (node (lf 1876163) (lf 127554489745446) (lf 1876163) (lf 1876163))) (node (node (lf 99516071190675) (lf 13087408144) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 12080873524) (lf 1499191) (lf 1499191)) (node (lf 53331750412365) (lf 8707908112678497615880) (lf 53331750412365) (lf 53331750412365)) (node (lf 1925227) (lf 9076734934150581715000) (lf 1925227) (lf 1925227))) (node (node (lf 10330428896601853558792) (lf 12214362166) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564861) (lf 6420241649148895789096) (lf 1564861) (lf 1564861)) (node (lf 9002984002601856041108) (lf 7305658332095684329492) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 13798700558169410289718))))) (node (node (node (node (node (lf 155655) (lf 16577781975) (lf 155655) (lf 155655)) (node (lf 84122774184073) (lf 1008911876090257472) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466539) (lf 7084369471799921393704) (lf 1466539) (lf 1466539)) (node (lf 48934106488855) (lf 118757188632596) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 22541666164743) (lf 3473695) (lf 22541666164743) (lf 22541666164743)) (node (lf 88859811120685952352403462) (lf 7084333429808762830864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111478853765) (lf 123157382692916) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827027) (lf 108863999754296) (lf 1827027) (lf 1827027))) (node (node (lf 7526974222789667537028) (lf 3244369) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062952877763674252) (lf 7527082313574408159256) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107668971721) (lf 7305586267904576503816) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892515) (lf 7674674288259443916838) (lf 1892515) (lf 1892515))) (node (node (lf 86321931657349) (lf 878301993096364056) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633159703) (lf 963870386285101110) (lf 65424633159703) (lf 65424633159703)) (node (lf 44535523123217) (lf 1146892) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040943819) (lf 8781713129760258621496) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 1335443) (lf 17249001711) (lf 1335443) (lf 1335443)) (node (lf 121506572181645) (lf 13691805772) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564735) (lf 8265105207707556298792) (lf 1564735) (lf 1564735)) (node (lf 135804116164759) (lf 127553416003606) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 110510650499207) (lf 3440941) (lf 110510650499207) (lf 110510650499207)) (node (lf 31338833174565) (lf 8265006115321614434320) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217821735768159698950) (lf 109964048269376) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 14832738461) (lf 134153707094086) (lf 14832738461) (lf 14832738461))) (node (node (lf 81604190059559036492267526) (lf 3473755) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 855780147877691534) (lf 112160387203096) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15772246155) (lf 6789140484234552836104) (lf 15772246155) (lf 15772246155)) (node (lf 7852564517) (lf 108863999754296) (lf 7852564517) (lf 7852564517))) (node (node (lf 1237015) (lf 105564056289344) (lf 1237015) (lf 1237015)) (node (lf 135801968418967) (lf 123155772080206) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709085556881) (lf 7969876222341210996748) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449927759) (lf 8707836089169320017990) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 10000375941) (lf 17248821441) (lf 10000375941) (lf 10000375941)) (node (lf 122058542669966) (lf 7084234350616960499728) (lf 122058542669966) (lf 122058542669966)) (node (lf 1564831) (lf 116559775957036) (lf 1564831) (lf 1564831)) (node (lf 53332287332425) (lf 9076734915458884042774) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 7379454313395251101828) (lf 3350935) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447385737) (lf 123154966773776) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874311) (lf 112163608428616) (lf 57729796874311) (lf 57729796874311)) (node (lf 53332555800657) (lf 135256305746036) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 9346855575561) (lf 3244397) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929043885775664726162) (lf 86871888216094) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 112713566560397) (lf 127552476479496) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047274535) (lf 127556637229126) (lf 7047274535) (lf 7047274535))) (node (node (lf 100615582834823) (lf 783715955963707422) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953542185) (lf 7895990176750040891422) (lf 35737953542185) (lf 35737953542185)) (node (lf 16309182611) (lf 91268994875406) (lf 16309182611) (lf 16309182611)) (lf 1657395038865129552))) (node (node (node (lf 4765048839) (lf 3211535) (lf 4765048839) (lf 4765048839)) (node (lf 125905692598437) (lf 6641539514444890226704) (lf 125905692598437) (lf 125905692598437)) (node (lf 614467) (lf 963865983540903982) (lf 614467) (lf 614467)) (node (lf 123709622395033) (lf 114360350015526) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 95117487743115) (lf 3227975) (lf 95117487743115) (lf 95117487743115)) (node (lf 24741897609229) (lf 711652309242986520) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614661) (lf 15033172046) (lf 114912455614661) (lf 114912455614661)) (node (lf 9445746397716005191888) (lf 8560118002699601379364) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 12013707411) (lf 3219847) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 963864888726962220) (lf 101716973625493) (lf 101716973625493)) (node (lf 61028331806791) (lf 7969885227341442498568) (lf 61028331806791) (lf 61028331806791)) (node (lf 15503777959) (lf 134156257230956) (lf 15503777959) (lf 15503777959))) (node (node (lf 1253401) (lf 1008901984982138926) (lf 1253401) (lf 1253401)) (node (lf 864792845495992472) (lf 7822338308443889827870) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 134705007239381) (lf 1212436) (lf 134705007239381) (lf 134705007239381)) (lf 1675403389523623988)))) (node (node (node (node (lf 1106053) (lf 1112522164304265398) (lf 1106053) (lf 1106053)) (node (lf 119309428007063) (lf 13087801408) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362575917) (lf 8265006128515753967656) (lf 4362575917) (lf 4362575917)) (node (lf 103367511432038939215151126) (lf 7969822183543728963604) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 22541666230281) (lf 3195173) (lf 22541666230281) (lf 22541666230281)) (node (lf 100616656707719) (lf 95667175669776) (lf 100616656707719) (lf 100616656707719)) (node (lf 125908377182341) (lf 8265006136212335362102) (lf 125908377182341) (lf 125908377182341)) (node (lf 1810525) (lf 135252279214136) (lf 1810525) (lf 1810525))) (node (node (lf 7527046286980976582788) (lf 3473749) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 25841409253391) (lf 7084369463003828371480) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443769540) (lf 1114120) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1990851) (lf 8560181054193896308774) (lf 1990851) (lf 1990851))) (node (node (lf 117108257235077) (lf 10939990040) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104703966975552176150) (lf 105563585888320) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53331750395977) (lf 90169349013516) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315693613) (lf 9002902928456405270596) (lf 7315693613) (lf 7315693613)))) (node (node (node (lf 872488965) (lf 17248936127) (lf 872488965) (lf 872488965)) (node (lf 120958896808076) (lf 1008922871206674499) (lf 120958896808076) (lf 120958896808076)) (node (lf 4228309039) (lf 810742496161595436) (lf 4228309039) (lf 4228309039)) (node (lf 9076798002144061571270) (lf 7305649325995941199894) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 84122371432581) (lf 3457327) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728185999399) (lf 7822320286348798918672) (lf 57728185999399) (lf 57728185999399)) (node (lf 127008023044231) (lf 8265060184905422045248) (lf 127008023044231) (lf 127008023044231)) (node (lf 6510338127) (lf 127557308317776) (lf 6510338127) (lf 6510338127))) (node (node (lf 87420906365063) (lf 3440993) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071961176664227982) (lf 10201186328) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535388872717) (lf 91268592222216) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241477) (lf 129754720993336) (lf 15638241477) (lf 15638241477))) (node (node (lf 47830836387863) (lf 112161126056012) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 14362574934) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 114912656949392) (lf 8560262104693537964044) (lf 114912656949392) (lf 114912656949392)) (node (lf 131407344877742) (lf 9003056051943247773766) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 1351843) (lf 7822104113566684741648) (lf 1351843) (lf 1351843)) (node (lf 11806492703664705601592) (lf 98967723868206) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 12691760790363645214744) (lf 91270471270436) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 1006739467) (lf 3473729) (lf 1006739467) (lf 1006739467)) (node (lf 1044928033423917192) (lf 810733705034629144) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259986953) (lf 116561655005256) (lf 57729259986953) (lf 57729259986953)) (node (lf 12986944728738600517712) (lf 7305658340891777351716) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1225023080250851340) (lf 3482023) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 64324987297813) (lf 864783497901375528) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912724033677) (lf 135249057988616) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798663) (lf 127557308317776) (lf 7986798663) (lf 7986798663))) (node (node (lf 118208171532435) (lf 86866653634590) (lf 118208171532435) (lf 118208171532435)) (node (lf 11511025036863824265240) (lf 98966650126366) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 48933972254741) (lf 127552879132686) (lf 48933972254741) (lf 48933972254741)) (lf 16443662547))) (node (node (node (lf 13355786375) (lf 3457297) (lf 13355786375) (lf 13355786375)) (node (lf 125906229502117) (lf 8264852992934283558928) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 117659421818926) (lf 1663171) (lf 1663171)) (node (lf 1008925627905540248) (lf 1507384) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 112711552835723) (lf 3375433) (lf 112711552835723) (lf 112711552835723)) (node (lf 11068532857727317475340) (lf 6346436649659320827928) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311039013063) (lf 76974940848136) (lf 119311039013063) (lf 119311039013063)) (node (lf 1153045214564909264) (lf 8707836070477622345764) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 945853788350218387) (lf 864770297789153296) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702322458773) (lf 918829991964803118) (lf 134702322458773) (lf 134702322458773)) (node (lf 61028197523471) (lf 8560226073697495678984) (lf 61028197523471) (lf 61028197523471)) (node (lf 13282128667113555558440) (lf 8560172056890246201400) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 31337759301641) (lf 864790095440904244) (lf 31337759301641) (lf 31337759301641)) (node (lf 516157) (lf 954849988058923038) (lf 516157) (lf 516157)) (node (lf 134704738771093) (lf 118757188632596) (lf 134704738771093) (lf 134704738771093)) (lf 16443547861)))) (node (node (node (node (lf 1597573) (lf 17248919773) (lf 1597573) (lf 1597573)) (node (lf 119309428007049) (lf 13422362691) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953559197) (lf 8265042157312772997160) (lf 12953559197) (lf 12953559197)) (node (lf 119311441748119) (lf 9445669795834234535956) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 79790579942186610048679940) (lf 3326245) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875364007) (lf 98965710602256) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 7896125297933001785398) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101305045) (lf 127556503011396) (lf 15101305045) (lf 15101305045))) (node (node (lf 25839664226311) (lf 3539287) (lf 25839664226311) (lf 25839664226311)) (node (lf 11142328842320922066958) (lf 864774696573861912) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8560262142083443769480) (lf 114358336749576) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1876069) (lf 8781587019075087368230) (lf 1876069) (lf 1876069))) (node (node (lf 117110136348821) (lf 107212988186654) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015777091751) (lf 12886179904) (lf 105015777091751) (lf 105015777091751)) (node (lf 5436448785) (lf 108861046964236) (lf 5436448785) (lf 5436448785)) (node (lf 15906726061) (lf 8707800059272789360708) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 2483134469) (lf 140753999085758) (lf 2483134469) (lf 2483134469)) (node (lf 1288081172555022350) (lf 14362894422) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12953575599) (lf 864785691690139692) (lf 12953575599) (lf 12953575599)) (node (lf 9076798002144061472918) (lf 114359276273686) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 110511187370117) (lf 3424565) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112224777) (lf 7822338300747308433424) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486466154191170060422) (lf 1008911876090347584) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6375989279) (lf 140751448047696) (lf 6375989279) (lf 6375989279))) (node (node (lf 96217938911367) (lf 3539297) (lf 96217938911367) (lf 96217938911367)) (node (lf 3691405331) (lf 123155503644696) (lf 3691405331) (lf 3691405331)) (node (lf 100344827885064449117683724) (lf 7969741112153366380552) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906676901) (lf 118760409858116) (lf 15906676901) (lf 15906676901))) (node (node (lf 84023517438318590189256710) (lf 116559172567124) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 92369580261406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728595) (lf 7674521152677973508110) (lf 1728595) (lf 1728595)) (node (lf 8657952873) (lf 9445705857616602398800) (lf 8657952873) (lf 8657952873)))) (node (node (node (lf 1006706695) (lf 3449251) (lf 1006706695) (lf 1006706695)) (node (lf 1351717) (lf 819740903752515600) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 100067235512366) (lf 106115624304824) (lf 106115624304824)) (node (lf 119311441764553) (lf 108862657576996) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 11476787339) (lf 3178821) (lf 11476787339) (lf 11476787339)) (node (lf 3154485291) (lf 85772108152856) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 13690847308) (lf 57730333745221) (lf 57730333745221)) (node (lf 12987084341976316444752) (lf 101166076067876) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 114908697059465) (lf 3162487) (lf 114908697059465) (lf 114908697059465)) (node (lf 101716973740197) (lf 11275567144) (lf 101716973740197) (lf 101716973740197)) (node (lf 121509793800333) (lf 7674674271766769500168) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577798375) (lf 135253889826896) (lf 16577798375) (lf 16577798375))) (node (node (lf 118209782210711) (lf 10940039198) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719529) (lf 8264961087021922041886) (lf 106115288719529) (lf 106115288719529)) (node (lf 102762974726248130400632852) (lf 7674674275065304383502) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16309182643))) (node (node (node (lf 11208417415) (lf 3277077) (lf 11208417415) (lf 11208417415)) (node (lf 8412526040113757855906) (lf 7527028265980833103888) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115943860034904130) (lf 109963242962996) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 761931) (lf 1769560) (lf 761931) (lf 761931))) (node (node (lf 95118293082253) (lf 3457357) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125925) (lf 6715389545532692463640) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502125705) (lf 78074452492296) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892581) (lf 108862791794726) (lf 1892581) (lf 1892581))) (node (node (lf 10182981044251920580612) (lf 1008885487811190800) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002839869819446395028) (lf 918833290499686452) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 100949364644900102929432590) (lf 8560262102494514708488) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 128108541542568) (lf 8707800052675719594040) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 48929945329673) (lf 878307492667850806) (lf 48929945329673) (lf 48929945329673)) (node (lf 516139) (lf 116558836432926) (lf 516139) (lf 516139)) (node (lf 9003002018649834406084) (lf 7969732111551181389844) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1103514964915290292)))) (node (node (node (node (lf 1597575) (lf 140753864851644) (lf 1597575) (lf 1597575)) (node (lf 7969822186296669536392) (lf 954875276826345539) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548469) (lf 1008898681950814248) (lf 1548469) (lf 1548469)) (node (lf 119311441649815) (lf 101165136543766) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 79791760605869320014209030) (lf 3260711) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8486285992611741450374) (lf 100065222246416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 12214452278) (lf 56630687948871) (lf 56630687948871)) (node (lf 14832804045) (lf 114362497499206) (lf 14832804045) (lf 14832804045))) (node (node (lf 43432789794827) (lf 3342681) (lf 43432789794827) (lf 43432789794827)) (node (lf 131403384971431) (lf 105563317338136) (lf 131403384971431) (lf 131403384971431)) (node (lf 7181295691) (lf 135249057988616) (lf 7181295691) (lf 7181295691)) (node (lf 7047258149) (lf 8560262118987189125158) (lf 7047258149) (lf 7047258149))) (node (node (lf 7822230220957885309074) (lf 107214464581684) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802102669479) (lf 954875281658249292) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510223377) (lf 130851279847436) (lf 6510223377) (lf 6510223377)) (node (lf 130307497500845) (lf 7969930297422576746566) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 9463472261) (lf 2105473) (lf 9463472261) (lf 9463472261)) (node (lf 122606218043535) (lf 702645114417381392) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819292319) (lf 112161729380396) (lf 12819292319) (lf 12819292319)) (node (lf 48934106603545) (lf 7969885235038023893014) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 110512261177481) (lf 3277113) (lf 110512261177481) (lf 110512261177481)) (node (lf 128105521160359) (lf 1008885487811280912) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166964805) (lf 116561118134336) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827031) (lf 140751984918616) (lf 1827031) (lf 1827031))) (node (node (lf 783713206245908618) (lf 3211625) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16308936883) (lf 810734804814692382) (lf 16308936883) (lf 16308936883)) (node (lf 114912724082885) (lf 107761266884616) (lf 114912724082885) (lf 114912724082885)) (node (lf 9003074085041038983332) (lf 135253084520516) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 118207768879251) (lf 1335452) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772813337) (lf 8264916051025648255006) (lf 31339772813337) (lf 31339772813337)) (node (lf 16309199059) (lf 114358739402766) (lf 16309199059) (lf 16309199059)) (node (lf 7315726417) (lf 8707908156658962727000) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 2617368583) (lf 3178761) (lf 2617368583) (lf 2617368583)) (node (lf 88255274414891845003001860) (lf 1008892088102420496) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140750441922744) (lf 8265006131814288850990) (lf 140750441922744) (lf 140750441922744)) (node (lf 119311441666201) (lf 1359910) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 24740152582155) (lf 3293509) (lf 24740152582155) (lf 24740152582155)) (node (lf 11745452171) (lf 6198817661073102192664) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852041) (lf 123158993305676) (lf 48933703852041) (lf 48933703852041)) (node (lf 123709890961617) (lf 129753378816036) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 114358941221000) (lf 3309943) (lf 114358941221000) (lf 114358941221000)) (node (lf 134702322573477) (lf 864785696924631084) (lf 134702322573477) (lf 134702322573477)) (node (lf 8707800064226900869260) (lf 7969876220142187741192) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911047) (lf 129757942218856) (lf 16040911047) (lf 16040911047))) (node (node (lf 7896026205551489900690) (lf 94568939372588) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288703129) (lf 7896071241543333707806) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311307530389) (lf 8781587005880947834894) (lf 119311307530389) (lf 119311307530389)) (lf 64328208916533))) (node (node (node (lf 1122313) (lf 3424537) (lf 1122313) (lf 1122313)) (node (lf 30239724216359) (lf 7084324422609508073488) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943859833552900) (lf 1008905279020580916) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1558297154291384394) (lf 1998964) (lf 1558297154291384394) (lf 1558297154291384394))) (node (node (lf 112710479093893) (lf 3457359) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739076749) (lf 783709903281045528) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455598217) (lf 8707529810309797806088) (lf 114912455598217) (lf 114912455598217)) (node (lf 1876131) (lf 129753513033766) (lf 1876131) (lf 1876131))) (node (node (lf 117108257235091) (lf 89620667891736) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772796967) (lf 864791194482769974) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436465229) (lf 8781713103371979554824) (lf 5436465229) (lf 5436465229)) (node (lf 7449976939) (lf 9445669815625443835960) (lf 7449976939) (lf 7449976939))) (node (node (lf 10330573011789929414664) (lf 918839882200670272) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1548467) (lf 94569274638376) (lf 1548467) (lf 1548467)) (node (lf 9003002017000365523092) (lf 101165002326036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13798700558169410289718))))) (node (node (node (node (node (lf 286727) (lf 16577781943) (lf 286727) (lf 286727)) (node (lf 101715094462613) (lf 12885426211) (lf 101715094462613) (lf 101715094462613)) (node (lf 104466222563498) (lf 8264961092519480180776) (lf 104466222563498) (lf 104466222563498)) (node (lf 65426915254295) (lf 127553281785876) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 40133852209159) (lf 3490079) (lf 40133852209159) (lf 40133852209159)) (node (lf 100617059377319) (lf 7527055287578597376016) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907571875973) (lf 7527136373262611120182) (lf 125907571875973) (lf 125907571875973)) (node (lf 1827019) (lf 114361557975096) (lf 1827019) (lf 1827019))) (node (node (lf 7527046280383705464964) (lf 3375445) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 810731501045317656) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311039013001) (lf 8707538817509052563464) (lf 119311039013001) (lf 119311039013001)) (node (lf 1990891) (lf 8560118003799113007142) (lf 1990891) (lf 1990891))) (node (node (lf 99516339658901) (lf 864780748853870616) (lf 99516339658901) (lf 99516339658901)) (node (lf 93694038668630720082395158) (lf 1008906382558887990) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510223439) (lf 114358605185036) (lf 6510223439) (lf 6510223439)) (node (lf 16040943787) (lf 7674737355146901635140) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 1597587) (lf 17249001695) (lf 1597587) (lf 1597587)) (node (lf 103364630315148) (lf 116559171977294) (lf 103364630315148) (lf 103364630315148)) (node (lf 4362592311) (lf 117659019165736) (lf 4362592311) (lf 4362592311)) (node (lf 135804653068487) (lf 129752439291926) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 92919001325703) (lf 3457325) (lf 92919001325703) (lf 92919001325703)) (node (lf 22542605918217) (lf 105562780467216) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023060679) (lf 918839882334961728) (lf 127008023060679) (lf 127008023060679)) (node (lf 1810589) (lf 135253218738246) (lf 1810589) (lf 1810589))) (node (node (lf 81605370723237347941498886) (lf 3318163) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1071961176664260774) (lf 954846689524039704) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1053954476615417994) (lf 7969732104954111623176) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 6778560549) (lf 114361557975096) (lf 6778560549) (lf 6778560549))) (node (node (lf 17044108140563) (lf 105563585798208) (lf 17044108140563) (lf 17044108140563)) (node (lf 135802505322663) (lf 1278030) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709085524113) (lf 8560172032700990390284) (lf 123709085524113) (lf 123709085524113)) (node (lf 7449731119) (lf 8781623065464292442182) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 11074117765) (lf 17248821441) (lf 11074117765) (lf 11074117765)) (node (lf 999903581552427150) (lf 7379382255796850196496) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1581121) (lf 8265105209906579554348) (lf 1581121) (lf 1581121)) (node (lf 53332287332377) (lf 9445669796933746163734) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 7379454317793297612932) (lf 3375425) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128105521160329) (lf 711654513232298008) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120453641) (lf 954873077803106376) (lf 44535120453641) (lf 44535120453641)) (node (lf 70925010313305) (lf 140753998184566) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 44531361898509) (lf 3285391) (lf 44531361898509) (lf 44531361898509)) (node (lf 1482805) (lf 954849992890810398) (lf 1482805) (lf 1482805)) (node (lf 130305886871693) (lf 129751499767816) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986864231) (lf 129755660517446) (lf 7986864231) (lf 7986864231))) (node (node (lf 118207768879239) (lf 864780749256523806) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953542169) (lf 8264925058224903012382) (lf 35737953542169) (lf 35737953542169)) (node (lf 8929188018558074372242) (lf 101164599672846) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1990771))) (node (node (node (lf 9597689991) (lf 3244303) (lf 9597689991) (lf 9597689991)) (node (lf 99517145063557) (lf 7084261372214724771856) (lf 99517145063557) (lf 99517145063557)) (node (lf 680003) (lf 1008901980485697582) (lf 680003) (lf 680003)) (node (lf 1008925627905638600) (lf 118758396592166) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 112709673787531) (lf 3260743) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926403915789) (lf 7895918115857467949080) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125765) (lf 117661971955796) (lf 119310502125765) (lf 119310502125765)) (node (lf 1013431976714764496) (lf 7969885242734605287460) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 14161191059) (lf 3416479) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 1008900885000749100) (lf 134702591025317) (lf 134702591025317)) (node (lf 44535523106831) (lf 8560181037701221892104) (lf 44535523106831) (lf 44535523106831)) (node (lf 9076870068535266164902) (lf 7305793459875714990136) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13745439023113) (lf 11678277678) (lf 13745439023113) (lf 13745439023113)) (node (lf 833265998702641304) (lf 7896125284738862252062) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 121510599237781) (lf 101165002326036) (lf 121510599237781) (lf 121510599237781)) (lf 16443662549)))) (node (node (node (node (lf 1138821) (lf 17248985325) (lf 1138821) (lf 1138821)) (node (lf 101715094446217) (lf 918844288233209928) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094074925) (lf 105564391079976) (lf 4094074925) (lf 4094074925)) (node (lf 103367511432038939215052822) (lf 8560117993903508357140) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 40133852274697) (lf 3227941) (lf 40133852274697) (lf 40133852274697)) (node (lf 127005875314855) (lf 7084360451406527102992) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172896167502018) (lf 105565330604086) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6510321749) (lf 108864805060676) (lf 6510321749) (lf 6510321749))) (node (node (lf 1171471) (lf 3359063) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 819738700300075032) (lf 61026049777679) (lf 61026049777679)) (node (lf 7969930299079227113608) (lf 101164197019656) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1990819) (lf 8781541983078813581350) (lf 1990819) (lf 1990819))) (node (node (lf 117110136316053) (lf 10201096216) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407757334) (lf 954868684588482624) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5436448841) (lf 91268860657676) (lf 5436448841) (lf 5436448841)) (node (lf 7315497005) (lf 9445624786226239815748) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 1409359877) (lf 16577847519) (lf 1409359877) (lf 1409359877)) (node (lf 990895282651824268) (lf 14227767363) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4228309023) (lf 98967589650476) (lf 4228309023) (lf 4228309023)) (node (lf 8191327264458147414166) (lf 7305658333195195957270) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 92918464454789) (lf 3506479) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727112241161) (lf 8265042144118633463824) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575462789314) (lf 112163071557696) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6510338079) (lf 129756331606096) (lf 6510338079) (lf 6510338079))) (node (node (lf 96216999387271) (lf 3473761) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959233624260750) (lf 7896161310237346398232) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551661581) (lf 6789149491433807593480) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241445) (lf 130854232637496) (lf 15638241445) (lf 15638241445))) (node (node (lf 47832447000599) (lf 112163273539660) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 15033663584) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159329734800) (lf 8707836057283482812428) (lf 123159329734800) (lf 123159329734800)) (node (lf 7449976937) (lf 8560262142076933308496) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 13221798021) (lf 3293443) (lf 13221798021) (lf 13221798021)) (node (lf 1368227) (lf 83572547584016) (lf 1368227) (lf 1368227)) (node (lf 1441222253865320508) (lf 7084369475098456277038) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 12691792317210438467608) (lf 1343524) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 9597722763) (lf 3506497) (lf 9597722763) (lf 9597722763)) (node (lf 1044936279962468488) (lf 819740904289386520) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933703852101) (lf 117661166649416) (lf 48933703852101) (lf 48933703852101)) (node (lf 12987084341976450695256) (lf 7969741127546529169444) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 1225023080250851336) (lf 3195253) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93089501971846011145191444) (lf 900812294920405032) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510062301325) (lf 140746616209416) (lf 121510062301325) (lf 121510062301325)) (node (lf 7986798631) (lf 129756331606096) (lf 7986798631) (lf 7986798631))) (node (node (lf 118209782145171) (lf 107212987547678) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719541) (lf 7084369466302363254814) (lf 106115288719541) (lf 106115288719541)) (node (lf 64327403610133) (lf 129751902421006) (lf 64327403610133) (lf 64327403610133)) (lf 16443662515))) (node (node (node (lf 10134610055) (lf 3490065) (lf 10134610055) (lf 10134610055)) (node (lf 125905692565637) (lf 86871082516496) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728707) (lf 123156980039726) (lf 1728707) (lf 1728707)) (node (lf 1008925627771322520) (lf 1605700) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 86321394720901) (lf 3375437) (lf 86321394720901) (lf 86321394720901)) (node (lf 11068532865973856059404) (lf 8264898033328603856920) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035271) (lf 76974940848136) (lf 128107132035271) (lf 128107132035271)) (node (lf 1153045214430691536) (lf 8707908128071660404772) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 1220629) (lf 900799095143686160) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 1008901984512376878) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 100949364644900102929465414) (lf 8707800026287440527368) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 128108608430249) (lf 8560181064089500958776) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 48929945346057) (lf 12080144436) (lf 48929945346057) (lf 48929945346057)) (node (lf 499763) (lf 963857187447881758) (lf 499763) (lf 499763)) (node (lf 134705007206597) (lf 127553281785876) (lf 134705007206597) (lf 134705007206597)) (lf 16443547829)))) (node (node (node (node (lf 1138823) (lf 17248919741) (lf 1138823) (lf 1138823)) (node (lf 828746454143238280) (lf 13423370312) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581245) (lf 109962437656616) (lf 1581245) (lf 1581245)) (node (lf 122610110881991) (lf 8707836061681529323540) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 79791760533807327459983364) (lf 3162407) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875298439) (lf 7084369458605781860368) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670172895966150788) (lf 112162400469046) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101305037) (lf 129755526299716) (lf 15101305037) (lf 15101305037))) (node (node (lf 25840603766799) (lf 3211609) (lf 25840603766799) (lf 25840603766799)) (node (lf 11142328850567594852366) (lf 7822284261949826400280) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8560262142083443753096) (lf 118756383326216) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315726437) (lf 9002947947960004640806) (lf 7315726437) (lf 7315726437))) (node (node (lf 117110136283269) (lf 94568940011564) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091735) (lf 109961632399432) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510223433) (lf 114358605185036) (lf 6510223433) (lf 6510223433)) (node (lf 130307900154029) (lf 8781587035567761784900) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 2483200005) (lf 140753998954686) (lf 2483200005) (lf 2483200005)) (node (lf 1288081174635470870) (lf 15033720928) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12953575583) (lf 7896071249239915102252) (lf 12953575583) (lf 12953575583)) (node (lf 9076798001593970114710) (lf 118757322850326) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 110512261111941) (lf 3359031) (lf 110512261111941) (lf 110512261111941)) (node (lf 57728185999369) (lf 8265060158517142978576) (lf 57728185999369) (lf 57728185999369)) (node (lf 1035945575395639430) (lf 12885540928) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15101321431) (lf 127557845188696) (lf 15101321431) (lf 15101321431))) (node (node (lf 6420178585566483398790) (lf 3309923) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7717969971) (lf 756691609286148126) (lf 7717969971) (lf 7717969971)) (node (lf 100344827939109294114947084) (lf 8560036922513145774088) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443547845) (lf 127556503011396) (lf 16443547845) (lf 16443547845))) (node (node (lf 84023517546404981246148614) (lf 116561320050772) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 7084324430306089467934) (lf 1515577) (lf 1515577)) (node (lf 5839167571) (lf 1163278) (lf 5839167571) (lf 5839167571)) (node (lf 7449944145) (lf 8781713142954398154832) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 1543577607) (lf 3482023) (lf 1543577607) (lf 1543577607)) (node (lf 29140078370853) (lf 864776900026302480) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151800) (lf 864786791201767470) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 119311441764505) (lf 114360215797796) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 13624270987) (lf 3195205) (lf 13624270987) (lf 13624270987)) (node (lf 11745468587) (lf 963856092365504536) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 7896161338824648720460) (lf 48933166948361) (lf 48933166948361)) (node (lf 123710025179345) (lf 108862657576996) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 114908697043081) (lf 3211639) (lf 114908697043081) (lf 114908697043081)) (node (lf 101716973740181) (lf 783720903631814700) (lf 101716973740181) (lf 101716973740181)) (node (lf 130305886822541) (lf 8560117987306438590472) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638257863) (lf 140751448047696) (lf 15638257863) (lf 15638257863))) (node (node (lf 118209782145159) (lf 10603749406) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288719513) (lf 100066161770526) (lf 106115288719513) (lf 106115288719513)) (node (lf 102762974726246480931749908) (lf 7674728318260832927758) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1108019665060905138))) (node (node (node (lf 13355901063) (lf 3293461) (lf 13355901063) (lf 13355901063)) (node (lf 8412490009117514285188) (lf 756683907470262288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926090784102505085681668) (lf 7822338320538517733428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 778323) (lf 1900648) (lf 778323) (lf 778323))) (node (node (lf 112710479126669) (lf 3539277) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739125901) (lf 7084324427007554584600) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147913) (lf 8707502788712033533960) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925349) (lf 114360350015526) (lf 1925349) (lf 1925349))) (node (node (lf 83418980840614172431630340) (lf 10939924496) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857884217955877012) (lf 98966516121652) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1712209) (lf 8707836055084459556872) (lf 1712209) (lf 1712209)) (node (lf 128108541313192) (lf 8781587028970692018232) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 48932092846101) (lf 963877534855512118) (lf 48932092846101) (lf 48932092846101)) (node (lf 417835) (lf 117658348077086) (lf 417835) (lf 417835)) (node (lf 8117540287063797563540) (lf 8560027921910960783380) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2023543)))) (node (node (node (node (lf 1204363) (lf 140753864720572) (lf 1204363) (lf 1204363)) (node (lf 972878684850667656) (lf 954875284275494988) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12684992669) (lf 11274928168) (lf 12684992669) (lf 12684992669)) (node (lf 135804250415255) (lf 108861718052886) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 79791760605869320014209028) (lf 3309863) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8486322021408760414342) (lf 7527136352371890192400) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 47834057990151) (lf 116560447045686) (lf 47834057990151) (lf 47834057990151)) (node (lf 1810645) (lf 118760544075846) (lf 1810645) (lf 1810645))) (node (node (lf 43432789794823) (lf 3359067) (lf 43432789794823) (lf 43432789794823)) (node (lf 131403384971407) (lf 109961363914776) (lf 131403384971407) (lf 131403384971407)) (node (lf 5302214667) (lf 140746616209416) (lf 5302214667) (lf 5302214667)) (node (lf 7315693637) (lf 8707836071577133973542) (lf 7315693637) (lf 7315693637))) (node (node (lf 7822230218758660702340) (lf 100066027552803) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669463) (lf 13691486284) (lf 135802102669463) (lf 135802102669463)) (node (lf 101553310987325458780586000) (lf 135249326424076) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906480301) (lf 8560226107782356140102) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 10000343173) (lf 8657838145) (lf 10000343173) (lf 10000343173)) (node (lf 104464276177038) (lf 5829855753602429288464) (lf 104464276177038) (lf 104464276177038)) (node (lf 1564855) (lf 954857684640317484) (lf 1564855) (lf 1564855)) (node (lf 53332287348809) (lf 8560181045397803286550) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 110512261243017) (lf 3359035) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402121) (lf 9664315408) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259987013) (lf 8265105220901695832128) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967038111) (lf 129757942218856) (lf 14967038111) (lf 14967038111))) (node (node (lf 783713206245908614) (lf 3260777) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12282388627) (lf 819742004069449758) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323595) (lf 108860778528776) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449944167) (lf 140750642741316) (lf 7449944167) (lf 7449944167))) (node (node (lf 87421443301511) (lf 1278019) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953558569) (lf 94568603549726) (lf 35737953558569) (lf 35737953558569)) (node (lf 14295916691) (lf 118756785979406) (lf 14295916691) (lf 14295916691)) (node (lf 8657903697) (lf 8781713147352444665944) (lf 8657903697) (lf 8657903697)))) (node (node (node (lf 4764852231) (lf 3211529) (lf 4764852231) (lf 4764852231)) (node (lf 88255274414894044026257412) (lf 10470162448) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441906360) (lf 105564793733166) (lf 140750441906360) (lf 140750441906360)) (node (lf 123709622493385) (lf 101166210285606) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 24740152582149) (lf 3342661) (lf 24740152582149) (lf 24740152582149)) (node (lf 15772016811) (lf 6420178589958019465240) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 14227767374) (lf 57729796874249) (lf 57729796874249)) (node (lf 141302345474265) (lf 130852890460196) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1204243) (lf 3342711) (lf 1204243) (lf 1204243)) (node (lf 134702322573461) (lf 918828892453175340) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707854109071898132620) (lf 8560172030501967134728) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911015) (lf 130857453863016) (lf 16040911015) (lf 16040911015))) (node (node (lf 7896026202252887867526) (lf 13087637548) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101716973658265) (lf 8265006123018195828766) (lf 101716973658265) (lf 101716973658265)) (node (lf 134704470319301) (lf 8707836058382994440206) (lf 134704470319301) (lf 134704470319301)) (lf 1675403390463279188))) (node (node (node (lf 13745036271623) (lf 3522841) (lf 13745036271623) (lf 13745036271623)) (node (lf 88858040197222780681601030) (lf 774698305979777040) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747322053) (lf 12080234548) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827037) (lf 2015350) (lf 1827037) (lf 1827037))) (node (node (lf 112711552835717) (lf 3490127) (lf 112711552835717) (lf 112711552835717)) (node (lf 846771849111306380) (lf 8264925054926368129048) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668906181) (lf 82472499068936) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925351) (lf 130853024677926) (lf 1925351) (lf 1925351))) (node (node (lf 99516339626131) (lf 878288798956634136) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772698647) (lf 918834390011314230) (lf 31339772698647) (lf 31339772698647)) (node (lf 44535523155985) (lf 9003074032256896827400) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040960235) (lf 8560262128882793775160) (lf 16040960235) (lf 16040960235))) (node (node (lf 10330573028832560988180) (lf 105558351306816) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548459) (lf 8264925063722461151272) (lf 1548459) (lf 1548459)) (node (lf 9003002018649834291348) (lf 107762072190996) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16577880279))))))
set_option maxRecDepth 524288 in
private def p29669 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x101a150c43d08820a82880c43b075543fe0b181da9ee73dcc7bb87af1ee9334e2c5859d0b2a334a12dc249006a0b9c12d50fd82c6067a87dc19506e543e60678136a1ef033c08350f58f961fd2879cf4f1ea243c63d78f4ca023404434550e9830243a2877c763054143b621a905aa1d704ec16c80cf060d1bbe23486950d2e125a376c6ef0cfe1bb245cc961117143a6350822aa1cf1aec37350e5819e0412871c5bd0fad253e4b2894ea1c3033c09c50df84a20b6401450c980b6432286ec3810505436e21a8454a1b31d4425050d78ebe1eb2250c46309411f8e3f1889112a3251c4a850d58672101a869c24f0ebe1c4a868c05900b63c32867c89710b943360b586150b8d223644690cb92ca217a49dc8971275240e85b8902a193118c25090c781322386470896310b9431609e807aa187006400f8138a1830b5c19250bf8b0e167453b490b92c2242a85ec4690a02010c24a50bb8ea61dd285cc429089511e62308478a16f258c47050b59c9e39dc1548e5ca167092412d50b180d2030a857c7530ee542b6127875f0e26007414f50ab8f9a1a2a854c3490e3a00dc12e50a785ae035409b50a58fe2207a851c163033542862228242a13f146c3488532a13b1afc123410d8d82111441c41098212003c086509b8b2605327f9c43d1fe5426684486cea12f1a7423f855aa12b1af44048836a12720d41ce832ca12310bc0d58236a11f10c40918238a11b1fb43f38712a1171b44844c44f20eb24c449988cea0b310e435c8845106e1d6c20b869910421dfc0d1453b8d72416229ac5350cea14ea82cc845127b10e441c487d8d6606b411a884d8c1a117e42a888288bb1a8c41041a3903e20843e587310e2506760ce801103450b0612680410e720d9c16082788197117c1fd845c8193032c00680c890970134248452f803e006435f8138896f002c426884a89631e14293413f81a61504083408180ee0202041c96110f90206235862b0ec212da004c4431075001e127839b057a0a7a002c05b1ce2015c70d80050286016402a80531b6e397473d8323000d00160a580051ce5001e828876508d604fc0ea84b6800b11ac040807f0106016402d80531cba1d9483a84b1096e41c473b8e750c02139439f8e6f000e00240028e4f0b92172c6f28e7d02c6012c1b6819f0a5e072482c4877887e20d2428c5ed0cd117be42888768bbf177c2f7868a80130024000893ca10f0d04203508586720eb2841c04d033d22ee83c88baa103007c0ed48bd973e21ce0708b689033058c0ef4741928e22f2258c46b096114be3b2824f08d6020403f808300aa014c6db832320ea41c425b8e7b1cee13b430086290c56188c73a8e7f0e8214bc00280071cf237947278163009600a443980d70b961a2c40c8e7ca0ff16ec345507d85ae0bfa326c73b009e124a002c5cd000a0004326507b922e41e64b2888ca0ef1f2c40644b18c3a13b4258507589de411e3ab907092870594203489580960db40cf40078e7e1c6c0038001208e1db4070894304b6214e429889490e70024000871b0e7e21ca49ec71b10e71db449e847a8c9b19340bac91712ca21cc0ba493f927e24664a38918a0e711ac258507188d612ca834c46b20d1216e44486d110b624d2830c6af0d6a3102440d061110141be2b8906d90ae221281bc7350f411d063a09036a0d70a843af8763107541a63b284b2a0cf1d8c14f50658b421b9a831c69b1fa523e647c906192d224a282fc193030200a282ec17d031a00a282dc2d70655416673890511cb93f2e3508fcaa0af1a742fb505588d612da829c46b0eca12da828c24f0eca0a82827c41508b5413634b85a10ab5412e2dd85fca093105c22d50478e7e40da822c96911f121d64a38874928b25644a250438d2e156a820c699083a2082489c96511ad243e3b2829e91fb25a4487485790ae23f2451c9671145215642a8912a07f1a9446ec4150459224e46e8927112540f63518560a077193481cc8d712ca245a7eac6a51fa940d63539034a06f0024000871b08f21db449ec8d712ca24f281ac423045940ce29f868aa0630b5c19347798eaa1dca3bbc7770dea1de2817c08d1a1940b60cb848b0bfd252e42b894aa057104c22a502987ba3f62813c3b5204b1014197502381fa08b2810c25104a6101a80fc2d706094076291868aa03710843cf8822a03301bc09c4ff9884e3fe280bc85710da0532437c8cf029a216642c886ea02b0f94736501384c2106417f501182d6090a807c8c91167259c459500d88da11bc345500b81fe09ac183500986aa4012803c339200b0b5c20c8406a00705bc0ff50018836061c1154fff88320c127fec22d0452106c0cf4ffb84fa39727fcc33307153fde1ec821e9feb063c1104ff38382090a7f8c73709293fbe445889792c6225a7f6c1171b6d04f609e8017027d234642d88d09163216c45848ad929a22b27f5cc91077231d2455c96911553fa60b180289fcf16ec2fc4fe58856113c7f1c2391fc3231c7efc9691101221e49988869fbb19d42b94fdb87b63f6620884549faf10641804fd582023f4e20f822c9fa31ab43578bf29f9f161c7e6c6ad0da13f2e0c4822a88a71c1c37f824303860704406445188a60fb42284fc98d5e10ac11b4fc78f4e1f0a36ac5210ab11b4e36a86710da53f161e0842708a13f0e2c3859119a9) (ReplayFast.packedGroup 6 0x9128e7c18302d947361fd83b4a397010c3968492a393105411548e791ce246432751c7887a08fa8e2c0d3020940b619d816c9dab40b476a51c1a2ae128a8d8c5f722ab1a242ad49058d0e1b9a46cc90511b145462f98ff0a28b01b48394ff980da3fe28a1c52301b1409e21d9026a27f213c44f511f81a61514258509f8e521dca849c733092541ae0718028a0b310f41cc48eb91d62284140502d9db60ab476450238ebe0a7225ac76509693fe63ab84b492d340348d84967887e424a4b1c74922a123a603188e892c3093c835495d88d247024adc21322a925662349144929b118c89f494780ca257249cc447223d24de82c853a926715ec84f49318d3a40b212cc6a520450926124825884bf092412f425d8492097223ac46108e911de230847688fb118423e492787723fe2142c24b050909fe125827e8947118c251428184960a02252c4630949234e26a91429113234c444487f91a621fa438c8d310e12496499893091ff24cc47f484f924e213a48dc927123523d64a688f490db253443648b592c222d2460c967118121264b3884891e3259c47848c392d2230a45bc969116d248e4a3895a920b2564482400b92c6002a379c9390de5248649b86f28cfb248c33e491f924a19f2461c91f0cf92306490867c87f3230c1fc484991820fe2005c8490015213e427800aa3871d74257512d8ca644b28b1c06522c50ece23583b2a2f7132c8bd512f88d644ba150c24f0541441e126910684b71c8412d50cd88de433286cc06521b1443e35c910e896311b4258508f8d6a423a854c2b32151212e234884a85c30944170429d849e0a7214dc24f0535149e236852684f7093413d4279849a09e213ac24d04e909de12682768533093c14c449188d2124224bc469092d12d623584b4868b094c1a245c788de171a139c24d04e5124e2348492891f11a424743a980ea0ea2003c075000d425621f9094a0a301e4828464d88d2193280dc6a3203547062a68492a37f101420183aca36f16ec31651a3837200a2184c12900510a0e3a2824b236e0a0a181c30307fe0c2289ac4eb20e144ce030824b234644cc89a51438072450a8dec06d23771d74838518389ea11ac30d83b2a00f1ccc8c148c58876401a450c8c51141462e156918aa373148c2af51b792761db2833c0c1001e04ea1d4c24f0752419a433c867036d46d61ce83e89ffb1a947fe51258ec244928d9c92b1213259c484514388c21c6c8a151b1a1561a2c0b585c6a0a701e482951af82ce1a2a882c5f1220946b6125830f050111ee230847aa33b092c141518b84961d148c55151849646741879150a1df01d412783a921dd46ae3b291a6a353034c34551a780e641528d2d0cb0135468e0b081eb036d45fe313917ea343177434544b388d601b42595189841a462245fc6b90dd521e64b488bf07f1218643c894710c145ce3ab9172824f15b4093919ca33f1ca404f519d8e9215b4250519b8e0e1eb24aec37f22c5243e108803f01852396235875709ee12ca43dc24f121d17fe3fd895d114117ee2fd86810bfd219e43d88c5123912562348494824f049c43388e4a3331a8411451978dee1eb28cac72b23271d543ba51918d121a1c316518f880a0c928c6c3ff0649462e1bf8282a30711a40249182a313187c1cf81dca1bb0da42f687f486c70d8c1ab840692cb092c86e48d791ae17344b289170ca1461e3e98406a30b05840db51838aae124a8c0c5550a8a1a2a8b9c72d22e545fe310868aa2fb187c0ef517b80b6457a8bcc7cf080d257e1d183a7080d2576462895e91d31d34231913f0c1223a43fe892712b90a7e127829e92ab258c4aa5177803e042a8bac24b00b243763a790dc813f1dfc3d0409d8886101a000c09d0002027a8b9c4e90ee545c6230803308f545be3bf87ac9033081c40c516d8ea61eb28b5c2df080d432e86588d6a2d3088c0d0516784961d3c1c28282a2cb1cac3fa516384961d4414140078eb2001a8b0c30b0281454647491510501457e231874d0c06128a8aec44522b71b041215159801a007439b85e90929455e48988e2a2ab17b41b4819ea2a720343ad853aa2a3249c44f514f8d0e15628a6c6190c2a1a2a8a5c4610e46172c23d4635902e101a319c6330d0a18d2834c07920d1452632b91478b7618c28a2c7cb0e6e1c4a8a1c5cd08f5450639b85e921793fc62348ff0a27f1d3430484a290c7249c431513d841601a406343b38ec201b425a43b1876210041d950a9849242a289dc4392051226e092889b10cf25644335139802200340ec5137801a076a89ac74500c20a0a257c46b095d44ce44e9131928e21e2897c07309650de6133819706eb0de41fe8374a25b1a54895c6b70dcd243e03c890ea253070c35f8630a24f062435085f8a24b186c257512389f61cb43b95121887e20da0f0c1e11bce07d474441e183e607e46f641dd83c200640ee511f878a445a88ed11d223e396c1588e8aa23f0ad415b8e50a23b346468782b31a11446e126804704e5446621586af2131445e58583cb18e544566f68e8903d2388a889c163033136766cc8d970f6e36727fec01f01d63ff2888c6e90a0e1baa887c3fb108220e2886c5a10d2e158a453c94d114d442e35c86e69153234c454510985aa0c5a883c73b04f544162f0868aa207033c08143998d7609121c9c3990726)) (q (ReplayFast.packedGroup 6 0x13488950d38efe434a9bac46908d6144a9b9c73326dd025e04b894ca6e309ac17f536f8a96124a891c75322454db6357932ea30b015c0f39184a6d71d6414e5369885611329b3c1ad0469429634f841d21494d963b2807924894d8e1b38274a6c30a241459054a6bf063c9aec3df04394d6e3228ab0a6b31ccc39885f4a6af22e446553558f0a1a2a9a9c6a101ae1a2a9a8d035008a4c029a7c1cd03a600a29a6c5bb0caa17da9a5c2dd06554d2634892d2a68f1fa43f78712a68b10f435f81d504854d0e38086f50fe94d0621e81c1047d4cfe35f81c304814cf635f81c304854cee21e81d1047d4ce608c858904724cde44086d2a66b1b4c0a6887190e224d2999c73722a21254998c0fd045d4cbe11c82f191021b3a176c2f107e20bb2996c65726254cae7c98d6d09823e7a994c28706514c9e14683b0a64b108c40f53238b6e18f42ea52d58d4e4b52980c6a726014b5e0c383749ddf103496b4ed39a563bbc1578ed2a6431a9c800531f85120b2298ec3d926370a34164432d8d7a20da194c32d08060ca298cc18923314bae20d92eaa62f16dc4615315850e0ec297ac80925e94c4e0c485f6a62346fc193530f838e087a986c43f10194c2e2218838a6131fdc00453078d364002982c0f720694c0e34c86b910821baa980c42304554bfe21190350aa2117297ec6b70cb61b9a972c69925c90a6e3b1829aa5f7170c0b64aab8b0e2aaa97cc417104149ee20b927aa5ef01c414c52f583920eba979c6b90dd12e5e2c38b96a5e310e4977c84308b14a8621c92a0a5db036c17452eb830e089a974c12311630c5c4588572a5cf10d4814524d8e6249343d052e5908e2082971c7d10b8d49d63e99252917f104493a48a5908a22fa443c887062d0eee20783330776095c1a788a505e14b8639a8274910f221c45752698d2a49a296fc25705d64b761fb8350a5b722ac18b52d98e721cd4411503f81ee40fa96bc2d505dd4b562118820916b108c7e548a5916a2292969c51b0a6d027e398809ea5a30a4c88051f7886647da967c5a524c94ab634c84210d72210421f8821106e20e43ca92aca59b169434b86e6a58f03c496352cb84c20dba964c7590ee54b1e0728028a58b098416452c38d0e157a960c73309294afe14683aaa57b1a242af52bb8a3614c295ac69b25694ae635c92b790821ba295ad06304560114074817900514ace39b8492a5631d7c14d52af8d3608aa953c41f254d4ab63ad81a2a55716fc0b652a9854e3bea953c69b24c54a9639a8278a54710e420992a19086116a94fc261253a203c180529d84c20dc294dc41324e94a662dd862ea52f03d481a52958d6e196c37452938a3615ca948c18f06e54a3e0388028a51b029c168528b822e36ca944c0f906094a1e8368572a50b105c93a5271888249c2941c761095d49f6209927ca5031bfc3b9527f86ee1014180527d887249ee422845aa4f319e429b519ba2a61d6c8cd5277832a08aa93ac43508b549ce2ed868aa4d31adc934527182620e62937c6610d2a1ba2936c3e1019549ae21c904ea4d3194c37448b191622402933c76109654996293868aa4c703d41165261809a424a7ecc433079e3f6292fc2870649426e34d822c9c5f01dc8394d3188660f5c22c4d0581c2045c11c909b1a0321b44424a419482341403280631a0134165208d3100c23412520c05700b2016c7174a3f949629040918a3ea4bb1cbc7fcc04104ed13de27b8ff8a4b7489c1a588baa4b301140d082250d15495e3d686f70ee53fa60378fe8a4ab1d44140525382ca0d1244ac5ed112943662c5859521b1494635c8836a49f01cc8dd491f90ae247a8fcc07123f1493638387f4a497105422a51578e02466a86cc47922ae436291ac73b2469492639790baa48f1f3c1a25169808a45a2922c73b009e481a921c29d118a0a7a920c04b0e720db413c523f8092124291ec73b009e125a91dc0d3096148e63c382e0a46f1c1c37b87f4a46b013c24a46178c2e184434552338a7a1a2a43ac87504b948c62f5884a92bb1cb427d895ca2a301348a8495d80922572917c53711ea247a904c2bb241148b61b28278a44f0d2c913522b80ee411a914c72708f113be3ab84eea44f1c9412e52258a421e22911c339075d22ee45d83cc90eb21d40bb52218a0a1dda277c4ef225d23863b2829c812f238404b427386c209ca90fc37f1811487601c834904b9486e2858041058a44f28cec06106fe467290cc90b0cf9485e39c8278a42b19fc31852138dea41c2908c6f504ed483e20c901ea41b063c7f3520b837a05b2475c72f04ed0be634286e684e70be413944a391d6128a904c7590e5e481e14f829d04f2231413b52058e7609e2901c4030609480602184fd018947fe39d8276a3fb01a410480c0a3f7010413948e580da239243ac8751121158e0c3841b0d4a08aa2aec55d0d06158a87fcac3158a18ec560430982c60c2487f51f98646408a8d0c43d075d179e2f391a0a3ef0f5c22a51f585ee1e0c8f151f38866115a8f8c6cf23df230449551ed86720dba8f5c641158547a616f8712a3cf181c3fd51e58be6125a8f1c0d105c1478621c845aa3bf10dc22d51dd8ea6476e3948774a2bf10fc20348e7a2be180c47351d98d32206a8ebc3ff04590e461c881dea31701848c548d791ae234a8eac75d20a9474e22291d18d82) (ReplayFast.packedGroup 6 0x1132a6cc1ab1c350c4618883f7070d535e08c86b51a014746360844523a1535619d816306dd534e2028376a9a3202441d54cf966a0f2c61454cd918e1142a65c3f1089153260c78374860f1064183836ea98f098418154c58f560022a61c5b11b7951563d587a928a952fe2c594bea983113c2068c4aa97f5044a5ec119202d52ee9908bae9ddf229c77753b1887607049d8840706364e92a5cd00d034552de133836ea96b1e2c40782eb04aa0dc2a59c4430f560c9ca58c763280d52be3f8940c92c31b049588961280d52b62c5814ca957045c7f254a9a78e2d9aa53c6810c5d52965ff81171765528e033806f043152861068242a0c310aca084c41838e12a43194bbd977a4184620549f8d021a242b0549d831e0ceca48549b84a6515aa4cc10f06554b0e33f92c2a92f0b6c203485990b2053a8d1c1bf2345525603380c4a8a30404a285493a856050ca4552eda5da08ba80bd017110952460dc92aaa91f161424d8570a91b088410d80690189522e09e8db6a24f195c2dd9126a91310c411c548786764012a31c13528c5521640483aea907064499853f9822e10c49fc5481a8fa4baaa3fc26b21c951f612280cf284d51ee3608ff2a8f333ac31e8ce8a8ef091406a9426a8eb05fc0c88028a8e7328c1e08b34a7db3f8411950fb883643ea620cbbd27da3102a38c42908562f1aa37c77f060151b620c840506b60bfa877c523284d2586877896100e24e928e8c96100e247428cbc6f5232d51ae13e83bf1de151a620283ff23d1519e2c5814ea8cb10141ff8370a8c704cc014546182f600a2a2fc2432022077a3ebc33d0fad51761b8837328b7012c13b545988320654350822f05fa0dd2a2bc33b0051515620c900520420cf43894887a11e10c4443545391e221aaa28c6a5045d513e9c78376a803201ca00544d82fe00a242cc859119d512e193943f06555126290852305c1511e2218807100247a681091e9080d5116215842717a9510e02388eaa883011c8815439885250e29f6c42b27d950fe038829ea87b08b4115804521ed50ee13082cca873109c629543782963612a1ac33d080d50ce37c86f5101950c61838376a85f101c81082db0e25502e20c940aa85750ac6338119178d50b60468b34a857045c08d8bf0a8534e14848542784860914037813aa84b3f8422454238092125aa10c01f03bd3fbe7f7825ca83f1f44389541d8b5e3ad2a0dc5510b5d506603393a4a82f1a9411685511ce550562d78e72a0130b5c20c900905fd504e06a82e0a823046435a8238a81f4ed49c6810ca81b11fc33185faa8170c04a04c355080d501e3608445107550160ca822ea8071eac389540190021c4a9e6c6a127994ffe2bf92d2a7fb1a1441d53fb85b64892989c66326254fe63598238a7ef1e8c3e053f582323f929f9c41f02020c129f8c1ab04654fbe3d49224a7db046411c53eb918e11229f4c8d1089d4f9e21e8406a4ef106c93b53e583661acc11b53e387961142183c405060d4f8618b88ab118d468619c91a0a7bf061c20d822ea7bb106c11553d785ae0c02682c4311a0943662cd90d8a6cf4f549eb53398d4648ca863c6ad2671049e26590c680bf017c09348d789aa235a7fec00f1ff94cce39b9332854301e415052f5887e4bd298ec0a726394cb62dd932ca69315ec9a453638d664d9a94ec41925390e460b48390a45300ec914525580ca4952978c73926c54ae620b92f0a4c7107c93152778d4249da892c699257109ce0238272929b11ac892406380c625329edc4151f954e8e1af93a2a3cb1cdc8f251ff809e47fa972c41725c94c963539324a4bb0b1492e51cb8a06472a25ac0790969441e0279106a7b3108c41187990f261a2c2e08712a7af1b0408693b51fe61d6c40653d5886e4cf29e9c4430f560a2c81852dd8d22164436842e9a5ba0ba29e8c64d200e0bfa9e7c22d26a2041a9e6c22b045a033c82f53cb832608ba9e4c41d031e1fc41b95101850e4402890c6b922414f1e2068448a667123c3529332a56b107c95a53c581ea4baa9e1c0f726314f060d58fc8a77f20fc2c393b6909b213411b53bd877e1142680c2391a02053a9ddc41b1f954ee635981ad046d4ede32086d2a4bf10ec92f53b58d82111441b53b3a0ea1b429d8c1c1087a0eaa947c3270656033c94753af809a441496053ad8d4a08b29d5c79f08b94ea635a8837106610943d1928704714e9e13082d0a74b111411f437d87ee109c224837d062145de2a185530d150e3e39890d2871b0e3c1f9838c85431d9482a86bf0542090a8b4c045044645dc8b453a382ca491a8f2c04d23c94e860d681af17ad4e7e1bf8282a73b01bc0a0496380ca258a9b9c03b0e4e42ca84fc757213d13ee27d9372a1931594864521d8e4e487251eca5302e628f29cdc2e302154e6638d8478a72f202431b53958efe4e4e3ae87aca71f011c9c753918392086a9c7c73505fa09da9c6c75b0f5921d6392834d10e917a639b85e8a7170a9c04c53898cca196c2575387801a05029c2cfe10899238603c88e0914f229c466536f8e66010c27e936ea70714243bb53818df61c243d0516d8efe45b29bfc3df05914df63ac87748bd313e42f4537b8eaa20ea9bbc75926ed4de63ab8772a1931d248645377857a1dd2940c72925021e82863c05b218e45ea15dc2bb0ee917a62f4848ea227))) (q (q (ReplayFast.packedGroup 6 0x209c80694468533524c1ab829908760ce414383ad083a2e4c1b88269170d2e4e19c841d0fde2e1e51d9446853352ec14c8fd906ad2d26023804506dd0d5e20e949306ae11048108baf0d4e4c049a8817f0d8254948e94b2b883a3b6c22c4ad9a29a39d23f2c58b16550d5e0338357206a52ec3f2947316922e4c21594a9118e3f7ca088ba486af1074a49806701b62ebc353930108862e1c41e8c0706d20d5c41184070f160b4c56c94452982231c4648fdf11462c445de4c078fca50625c3c7e5175e52eca398edb1cd92ba60a48d0c95b31f945ef951919191f96a5d87e5206a545c1ed8b49170e30a4a718ad88fcb545c3f288431db51f96033951707b6036ca5d8143180e2ba468647e18fca1bc43f05403881a0baa5d9c7a928052c4620682ee95d32c4459594df15d202345d9552b9a821efc6a25529801a066aa16c41d285a208a851d0a329cd549e3d98f2eaa4b4034a31552386560c9c03890e0aa4310743f8869f1045547e220845aaa3b023c0a74cc98b16166c664551ba9ce01041b74299853239b2914c4b9245144e689c80c2a9c7050c0d5808d1c36538c6865473a8e6330aa8cd4df1969545ea4995158822436a60ec6730c192cae60e8b2aaa270b740759142aa231cbc3958374aa1f0b4c1974d018d6a04642c58d00aa1b1c1c37f880caa0b11fc82b55038ec62032a7ec075065153ce14382caa9e309441278326a5a30a4c968806f0651539e1b7946704ed53862dd86550d3a11fc2fa54df8232162c80b94d283a307440e58028a9bb533ca6cc0750649534e2179410a99f0cac192875f053d524ea499035175d41fe34e907ea927050ca4986c1088a51f2a5bc00d02753b6e76d9324a473035491c4c07aa0600f400b810296232c440468c069ddf3bbc87d54a58d4e4b545ff877f02191176351845d0f262ffaa45c10f29bd520e352841b2905521622281d52909513620d8191296d43ee206844e9ffb1fc487d45639106020c0ff4259a4ee106c352856304b23ff4a2693dca8cf0dbc39c8372a57f10f495f53e786724f9a443c2d5110d51760b79300a85b0dc439a945ca85751242034dcf9b9e0b9c6e1537b80de076294fc6b1208a23f42b9867b0c1942b619c94dc9df71afc0ea8246910f1e9c4434ec9886e40a26e3c2b31df534de67a8dc70562370a697d413080d34866978d21056634da734ce691a1e397c1578e8a80cf2ebc033937b088640141ab930080cf10645d786a71d92208c3ca879b0f164c9441e901b00ce09849bd83b707a242b422888cd1296524c36091d1088a4034810942b06ee101c0c8817f21be2f541668769253d50ae360826108320cf419d83570e2608bc97b80fb01d20b345ea8028a6f72ebc764806704c24b5c94e833926f6019c764929d080253f2a0cd41919853b265d78edb2856019c20c843f204228ec764542ba15a5066a5d937ba8e639b2764c33908323b2421f9496a5ef1d4c9bd52a98afe43e608d814c9db70da49804ec9887e0ce43f793472802539a426c6b310992bfe87c800d21c9019ea5d8aff00ce10647648baf260240d41ab82f7080e10fc1f44ec995fe10645d786a726020da44114d239a463b6c9548d449a47348c15782b51d9147f68fe950300d60ed294fccd30f8934062178d00a15b019c6615067838a4b42817c40506ba0c025ffd3b5021a1b043ad94b895ff019c73694bb0533533c66140cb822e522a033c41900ce0f6c22a83db08321004201929f0195019e61492b900ce10d416b940b0f2a1e6c1e7900515de0cf414c90bb215a42d214cd2b900ce10d416b900907ba050c19390ed00e2540c5ff406798524ae41e783dd08720a6495c92f708720f3c1ee841915fe40bc033880f15de00fca698ffaa05f4ae421c83cf07ba2bfc033826b007a0c0a57fcd0d205e023457f4067a5720f740a191fd20ce019a97bc43929e13b866a78f03054e3b82577c41906aa2bba691cd23055234b2853c41904d653827fdc41904d653ca40ec4190fde1e6c40e4db38232519a629c5af19a639ca5ffd42d1a19258625f8d6285330a6497b807512c2328c59a942b17f206ac6d94bd580d25062577c2f5080d019e5ff83cf07b60f748538c5315de019c6db94a5022e3fec5ea50a780d201bca874bff88320f3c1ed83dd02865444a828bff05fe0c0c853950d18a7314c57f94d9178d5436a838db723ba42d4a524bff828643e4a81950d17fe314c57f8bc7011a06ac67f550587ba0f6c1e79511028609ac060950515df40bc5778c0729b22ecaa88c14322720764060801f026e543ea82950da05e52946db502f9ff640bc588550b848601bc12255098832064407d8226aa0f39746db830f1cf554165ff902f15fd540e01e80c0aa0301a40ec54ffa1764dec3ba54fd8832115466154fb8eea42ec3aa88349c9b171c3454d099a120ac41558e4c9a13342c1528d089cd339a415682ab1a3139a673482b71a1553e675c8ebb0f5e3adaa7bc755101a1be43ba435b86b6101a833c23f00ce419aa6ad4d529eb01a40ef54f3807a0bfaa78c41908b553be41e8458a9db0cac192875f29d701ac14f44a58f4e12923b6c4b90ed953a601f8374a9cf0a3c1d652bf83a24afaa2ac44328a930760468c1ca9cb0cc41bb54e3a27247f2a70c0fb05fd537e0d28246a9bb07541d754058d425012a6dc4270782) (ReplayFast.packedGroup 6 0x4f6635393d8a51f53c494742e9881e0ba296fc40f25bd0c2603783089abb35742688d74abaf53347e4486182f62182aeacd41054e3bdaae9c42b2771522608b94889edf005c00681029edb3b943684f078d4e4c041b695cc949b155c7834a47949a291a6a9c3a90c5935466a884bf1aa5308679b84c11e89304e7b684c11edd30466108c110c76304a610c6450c7e3082a18d431092156cead88d5d2b6635d2ae8cd451a7a12fc69f55cf8d121a0c2fc55cd883a208aae5c40107f60dc2ae4c6d32b8f41d422855c5803e004408355c3867a438aae0c167033556d612695b4a8ff1064180947f060956fe3538822ab7b035420355bb880a0ce4a2555b980220cec0c194e6a80b106ca0251cf8b7e473a7c8cd0d1cee0abc72e47eb867a1faa556c4d91f21291e5568a46ab6f51d411555b1ab623e6c2608fa2ab6b094418055b3897e3592ad8c4cd09b23e22905c6910d1e32a2526c6490c8a2932430c5c3241506d643081b4956b1a443478ab49dd73bac22855af9d0e56b675682b71a2956ae326848f10961cdc1ba543d8d4e50f2ad4c72b0e5e0dc2ad3c72d092932e62068b68962f569c58b86411971569e323863b16312e76348868f173950c60279430ab4b2fd431d8bf6a05f10648174a1f8d221a3c50f55a3883a4d1c4114ed99db23be41538d42ab1b1a8c2ac55858d5e216c11a546184ce0142079c0f3005150be19c843f0755473e19d91cea8471cd47fc520b8676482a178c6af05e208d2a04c42b089d1fae3f590e2a4e756143208649199d04de007800d026d47ae8f58a4e8bcb1794939539f883250ba93fc04528c13e767ce8faf099a35aa8afc43f10753f8e20c927e9e3b1ccc2474f078e66508a775cbe12b1a2ed26c0c43f100254d2676c18b00a1051e6c081471b0e051468a4147828e05246764ee5910208da6c0cdbd1b02052c6794ae99b6e2ba47394ed18d5e0bc411b4ecf88563f8a765d401107534d61b094089a530ce48af4d2580c24e7a690cd291a6a349415482b51a4134d669482b7055a3482692cd25055e3b2a694cd291a6a0a941588d209a6b3c1c1538d569a533b9476882ab1a51349e7758d2705520ad469a4d279a4e0abc7674eeb9dd635d41538f1ca8631064024804d286156866738b330c762cc2acfc40507fe0ddaa1bce73286e3432ac3d587198153367ef94ccab3b1c042e3559b838619743175599922645c2a2bd02128ae101aacbd35b158143fe36190feab2b2bac3238bf4a6ff09849bf53ad81ee4eb2ac9c6af0856564636888810471563e65e8645194956361df8bd6ab172c743238cbcab1310c49b655878c7632f2997c6af08564cbaac2cb330c7e2c7a702ce371a86079c7024ce78c82191c6734aad8c8e2ab242cc85908a1560e3208cc0a843005ca1055818d42498aabfc019001a0682186c43106194b8638686fb0fe91176222845c813f4c9404f92d4a54b0c1402592a4a23747fc970911b0ab90e1e34f908d103d0c367ef88b710f208cc1868386aaf7071414983b0aad70624117526b975e55ec935956aaa633f2c3fa5357aa624d5a935d26b175d55f635394b8aad740d406d8cc317f255ac672532d8d424cb2ab7c6a104590f6e1ea83db06894deeab7937aaaf752945d755798d4217daa52c44508464084a52557781f606141135567874a559a8fec42723f955d66c28d0d028a36daa5bc00f296d55ce10482428273003c0068138aae30104060556f803e006409b541fa01a507c345556da8c64e32ab5c42b297d1176810845caad31af4985556782d255963e98344aaab4c040bc95552681558e24d828284531a940c28228a88b06eca225451883e5142ab0c3c519853c0e1578f02a7971a8420f80fb2795557e117924105fd557635f9146aab7036c81a555984ae393aaabc40b06a508a607e8228aaab4d44a3150ef8d0e43ba487c507121d554e0f99322aaa34c049a8819eaa9f101c17b9034a3bf10548ef53ab88424eaa9abc7cf17650e261998427201e4d5c1c4554d87725092aa5c1b31c3555262108406aa8f05ac34551fd877247f2a9ec69d0ac254f42af55458e6e1fd23dac7b51ced550e80d879f104a20149fd908caa83008400d813697ff11148108bff104154fe00f801902751fe649187f8aa7b11fc2d85519887254625ffc79517fd54ee4049148aa7303fc17f47d58faa170c1a254e39986538c651553782de0d3aa9ac341075954ce143843b20610d0e1a18406aa631c340138344aa5f007c0824b9386660ee45c9457f8a3615fc2b9552d867e0ebaa92c4372a33104c22d55178f161f02a71c3b9190944fe231913ea9a306b40ff486f90de1142a49cfdf2925530608c9362a97710fca68445788660f5422b54a9a97e319a77dc43d1df544fe032913f24a9524e46393c6a88f497c2029100a88b0cfc8805419884e4f1a91cc31f2471114e08693b508a64e3218cc73506310e861d08324a7cb0cfc2035217808e1cbc13c4319808209e218ac31907ea0c52902c72f060547f649393570891403e213844c9db700fc0cc4c8d885e4f92603c1b906892ef60279204972711248078350970f10d422b47e5860a0c041abc047242d0a66278862e80cf050c0339493083a0d5c19c843b175e1a9c9809321206a4d4420382dd279e0a641e88edb06d2208c3cc9417170e47f43f28d0c970f)) (q (ReplayFast.packedGroup 6 0x1a84806882b209d3b1620f84390e121c0c3d682d7080e3b14b0a80010cd2481e35e96349d8b009c38691f720520d12408c1051022585435392631d6b3f542d7482fa64a17b49804811820a585451d965b10be3ad2082ce730e121c0c3d68ec5020a204438487030f5a110c51d80010c721084417878b22f71e8c8a5482f85ae101c38186fb004e007400a870d060a0c040a98325240e0a1c130834490230004b048e72894710a42274105ac16108438487030f5a20440118015020a20bc51d85af2cb6128c80f88151d69452eb2d8e98905f0b5c22186fb004e0054386841305fe101c41783db201209e2251c6c32cb616bc2518eb49d8f210c9d54811a75620ac4084ec590864a6a74cd5e30da5347e38486fb0f4254844ce49518e121bec211929726021e8441192e110a1179e236846908de179c2f2963a90bf20acb1a482f882e4bba093c46b08d2049a2d4d017047103de35280f68003000473a85a910231a8c80645a988d639c435e882f2c5e28d2251c82b20190006b058a3b2c4600044a885772c1628ec38186fb08d611a4287850d0eea02f4b214127ac5a143a000ce752c161c2438187ad0616128c2d781430b52110c51d96230df611ac234846f2cae4dd43ba82a324da587468f882b0c5a35440f281271d1e344c0198001201a217c489914b10223a92093d60b147611bc23587030df64dd43ba82a31a3e20ac3168d5103ca588c2348ec50002049c42e917b1d313b16237846b0c5a34743018a34824f20ac38186fb0eea0a8cb11805b00660264093885f122640348a588111d89347e23584691d8e347c74d8ea90066049ab0ec83d107e20dc35e961d1aa149b6b0587090e061eb418584a30b5e1bec2d4965726ea1dd44129655105e5964936960b14765976740965b907e2832b2cd60b147611ac013801d08de59646a85657ac1616bc51d846b004e0074237965702aa35448e986bd0c5a5966317880903b1128eb118a171d5611ac74e960b1476588c38186fb08d2143c286962d0eea354415182bf0c0239943a88065094558b638186fb08d611a4b16850cacaf16bc05d85a8a09310e44219048acab04c48e956538b5e14424fbd5d31fc24da24fad09113ee10ac4fa49f7a1224ee44fb484d8ce621324c2c1b3130926de34789b6955316445545651899a356ab27c8f5125d4b868008fcb25c1593625c866f2c45592e83a844ca72f1af4235846f272d59262bd86d0a72f07249cb564788d611bc31c8ed72b41273e35686af139d591644086cc88b30f3c22c5643945616244bd4d578d2226ba6a8c9910c8228d2609cd511826355a07bc0f70ab54b4e2be92d2ac831a9407b822eaaf311a42379578ac7f108c11751f3879e47cab1ec6bd0c6d45f6013801d073e45f299ec44526793d9e20e83729aa3354426684d91ecd58ee34f85fcac733a1468784cd1d15566e35f959aac6f1a7c2fb56358d4e4032b09c46b1d52584c25f8ec092a3164450748db91b625443f04e51821e08d2684cd091ca158ce2c9908aac6304ec8e9560b8d32582ab17c6031cfd442e34c910aa2f742dc8bd562d817e1dd27adcf5b1e8558ae35b862eac53588c50b4ed78d7a18ba6cacf471dae0b9c6ca50c1886a4302b11d6232c561324b1484b90e061bec23487731d2958ae234962908d63a3ab14d623097a135423596131d41589e220933cac4b19fc1155623ac46584c75b5623ac4a11a4b11519d8e964672b12c46b1d3d588e25f8e928ff31fe444e55b1ab62132c27084d71f15588635e868aac3f12f42648d5eac3b49b450645518aa240d2b0dc4d51acd4e667498e9f0982345a7b6c6af085e3db28e0d1c1273158664128ec2ac2f110412249b38b0e26cab0ac69b2c15584e25c96118e061bec3b9496189b22582b07c33908324b2ab06c41108b52896512857b1455582e35c900cac131b5c36e900c9eb73d6c3048e36ac0f1bd437f87a0ac0b051404a405f819a051402f409780ae025aae8c6bb0dd1308661095d0a5231fc49484ea780863fc2302c6051c3e181c75346058c0a180c71456038d2a1b9ab00cc290ed63342affc03b08f5211e34c8846a27b0104283913ca45b012c9165175855645d289fc24b227d1bce12587c9070a1bcc4508284a34b32441e08ca49fd73fac6525171a34a45c2afec65b228957ee30e8e2eabf348d42d0923c908f105c42355f78e6e3f9aafac415044d57ce3a9875f0599455634e91550bf90c36215840b0666112418688c6874310141d04fab88561abc84548878246221a765c43b1d953e8608c85892b250d5e1b383569af3106480294970f59189e31392829ad335a46bc8fab098e3ed26bcc4cb09ba3e826b4cd791ae6130c6b4538b8a42157a7ccc0312715397e1a58f989ca3394472f82a71a1d097e01d825eabe349c43d655ef9a7a12f469f556f882a55baaf6c6890d0617d276ec2b11db957ae34e85f49553165c2ce8aa8aa530064a9455e98d1e1aac99191b30d99579e0d5842f1da1211e423881e9fcf1a543298fe6a5230ce41e99290abcb110436091d3048606e4a3155e38f82252c49755e1888620d2aefd11b04ae395aaeec757095d48963c99224abb71e643f68822a50f048c94355d990864252610cc2109b2133479854af831e52ba989c6a1262551161ec9444a92305f4a4853ef85be4fbaa78c0311cad) (q (ReplayFast.packedGroup 6 0x2836000946894030004a0049f780024f324fac001251d27c600090d2871f00041c749df80024ad24ecc00127b1273e000934e9383000482e49b780024d1a4d9c00120bd26be00092c693530004956430980020c224d1c00121bd2676000908c926f000449b41a38002068a389c0010e2500a60008028932b41c437f8526836b015c0f38161036a026a4c8c1552929262e0369134930b57bc26b84cb1d1d25fe2f5908292f7010c248409b8062015c04d49638772403a4a8c759057e53aa473c05b0996239a493c5891f9923a61e389f691c716ec32985f48e2316748454709880a0ffc1b7470384ae0bb2079c00101ce03ca37dc00101de41aa378ce1d1a1e079c6f3463d95e2179e60183c7181d11ae58b846a8b03000439a90d288df004489b446d800236045d9446b997632fc31e8b1a88d30f142284127830e4b2a000c1272c1628ec000846d21ba27643578469119e249436986cf1382590c51293c30de111a680690dd2c1628ec00089d90856049c236904f13be113c20589c10bce4f144f84127a1ba276431c960b14760004093858113820624abc4127ac1628ec3578639000211b4806846b08de1af431781a51f923f7c49486fb240e26cc09385770da211a4a5789b68df7582c51d900d08de11ac35e862f034a3f2444188b90c5a1fdc00093972c6a40344ce8927134511a6b058a3b000211a42378a1f2626355a378d60b1476287c98289b6804704c49a04015921623ca000c0150002582cb2d8a3a8003008c4e08001240e354230cc59d2b91000600a8a0d0002179e4e0897b21b6276421590c7145515862ce86d288db0054b2d409788160f1c22640638d7e0412013c6b9106500060008023ac1628ea000c0010d86008cb11964d0cda588c35e85e68047285c000d60b000228ec01185a30a0e595c73a402388da39ca00ed0a50cd10006b058a3b00021864413963513810006b0580230972025c1bd8a3b000211ac013801d08d2501c21f883b0d7a35440ed92230ac21bec7418e851a1e3874744806311d219a447186f10b92566237dc015132228341e389f08ac3009c00e81db146238a204bc0230002009c00e80971a3a3a34a0381d91c5215840f6898b130a25fa04bc001004e007404b940703b1025eb058a3b012e15dc00a965b0002501c4e789910ac2354436989291fbe27d44ec456188d611bcb1e4097ac16008c25c81430ac211ac2348e9d1d2234547108e87006607b404b4561947611b62b08a24858710fc41c4023804611ac23487030df61dd428885130b46169c161861914750b0e00a83e9000210fc161867f0d3e20ec4048668858700541f4843f05861c0c1f58339068e0004013801d08da20ec35e81db0cd225441da92431a3d11b638887090e061bec2368827283d008e8a580230587000422294070d8226ba011d14b0df611ac013801d08d20b0c30c8a3b0b4e196428881db0045186600a965c8587452c0008027003a0b0c8c481d903b60e5c30c883a8587452c37d846b08d20b0c51d85a70a22008e9bb8a4100450b0e41e914b0c720edc235846905860af428885770da624d44688e71002a258c4ca856d08a228024cac0011cf5258e00a8db708a2054c81a89a885870a8c25c846b08d2290401185110b4611ac7388e5d00020b0c6db89631cf50b0e2bb8015021e054c81a8d571352564c4ca4023854612e40a1800108d611a428282c302b6008c7328e611a16398c73580332191008e7278d0d08d63e6442e88971ce20074011916124a9452e86e914b1cea582c51d846b2c8e354435e9298a29711ac013801d08de07640ed839f0d7a18b286ec9c121b71b04b1a500d802a2832796c10f2a0d0056421951900293bc63048e709dbb190499b4ed58d8224f26e3c0f505fd283e0d58f6c927b210c49e49b38c7258a22a8c843214900564e087090df61a9c50786a71366154400a4a359e5a3b746a34a31932227640d68a34941f1e844d9c84325f125ae1c884068e1b3b5450782a51b8d1606518863b14690f861f092b881ef10e441a4015802a3bc451d8e730b0203dcb2145819ce63bc44d98a3a821720f494240159de228ec00a858102164e04757410b8216584400ac7090df640343d080151e9e042e87880011ea10056806810b08d211ac287925d1cae1c2437d87a10e0600540118775017a041c6cb89df05ce3d3a085c10b0a1600540118107206a00540118107286e25aa085c50b0e121bec3d08ef1003a1c34011810b082a056c98096350d4e208c4a890dd0d7e436c0a0410b802a008c085914a9e3735cc1538f1aa297142c0ae500d9de2289451d4ef1800214ea50dc4c509be3562509d5d51cad283e77882a91e5526be8be82429357030c0a345818b02286c2c68a128b0315ec2c08a0e90bf5094ae94559882247ca082c1312c2d00060828a3b0002590c0828a3b000215dc2ac8561936603de236846901ed15660828a3b144a0002082c0010aee4c0a000d60b10be26bc8248105000218e43d18a3b201a277cb2d84690ac21a8c2ac8e9b2c2626aa827c42b21f5403642f89af25a9217e8248105000218e43d1882b201a1b7c42f86a3147615844ef4ec5876e488a2b0c561229526be82480012c1628ec3c5863922f5204620b91e08ac31e3c4d74559802a11b423480230ab215842d18102820b041440884391d8a) (ReplayFast.packedGroup 6 0x7942119035260239cca0b8e790a9a208c73792410e3e393c01d847d11be214c12e834707d6179c736413f8d7a1a3c4bb898d1022050c4cd85bb16aa0794346842323c23f5493b903526021a2c2a3813f10460fac2f385ed1d0e1b14744499b96a2302c60d90350856036ca5f49998d7a264e20b843912f9263620b868d1022004c4c684390d7a25f24c6cc1f184e162408c8641266e4d8a4bec84324c624f2408c97d10212626920830292fb1a3c6118b5515e24f6c41f8c0e92ef1a4460c48118d2230643478c2315e220449ed8b54902320445aa897383125142408cb550312260c06d8811181e413c5fe4811919a21b4a008c1e8e1f456c92e91d28ce310a433886750ae622c448083f127d11c2eb2586ce8e0b44dc49446fd908244d2127c4210f3e4a220ecc439080d008620f8dc6803711144e386fd03b2093c00d8021088620b40a08db71e5a093c72e8443087e20a442089c513c239fc4f28381070a575a37ece8103b3076441e88111411076641f81d9146d0946215954d1919076641e81d90e0a1c3c34c86b9260644949f98251087e4b3c309880c84a31bf40ec8699107a3fa4010870b0a4e09441298407259e108430987a112fa206a0ecc9770027264c9e184450286076441e8013132640d44b980db27864124221859d131907668248a0913aa264c81a80db08464f0c4c4840d133207644c94999932640d406d93c3084a004c0a189990b124b2c4cb89c29333264c009814313ba16744cbcfd528292626212844f118e23344678fdf10da24942228997139616747d58fc902a21b4c34781ef144e3f2c4c44997884a26d4a0884431389264e824825104a627544cc89930882101c2048421083a4ddc4d289b11336268441f859d0d5a0ee421384512116474c360915b118e19d408781a5208a15cc8fe87a32611264e4ea89c7107e271c4ea89930d5e278c4d6899727023f924d6c0db04a20934a3489ac932f271c2069399132d278e4e38993085652fc4d849c7a09228224ccc9c71332264c0a195411fd927560098a36938f050c00d80212c6126d62c490f8931b20fc4f19017138d009634786d08027004c9e18443002600940ecc42313690096810898d004a408400d8013278610fc0ec81432a8227e44ea89e703564a2a810c01308464f6437e870f260e54c26f3c5c724c9260621d83b492fb009438786e90bca3932009d42528ea1ae442093f3224a1c1400980250e1e40842109377101a49a432d81a112fa26041f28de6a04351d435c884127e6449434c87050dfa1c3c40f87f52042194c98654758d7221049f991252606050c34c870504a21c3c20e88211f32196430990330b5951a621082fea02f515c08b9016a8c708341f4539782461e9c2be8ddca70b1e9c458534787a24d1a6c4c6bb048536169cb8d89270a3612a2cc6b70ca61b929ecc841264927ce323905c936b1114810497d92fa4f644da49eb8d5a1b324c1c6a72c7d26064c089eb13e60f1c4c1542588725092a2bc6af291151562ec9180a84b09441298417080d18163028f5a9b1b363c67782a71b194e663cf84212b6926164c29398a7e71c2c382883727e620caa00c11929594fce22187aca7b305cc4cd52cf8e16008436b92ce935b265c07089ac93db16843724987a92650424c0c981077a0ee44c3498193020f044f653cd8b421bb245dc349215207dc45d53c384a2094c2118406a6ef050c009802126ee36140818423087e40829cfc1ad1b613b3e7678450a72f39e49c2c2e71c9d4e064c9811913614ddeaad89bc87570fec1d54877940221da2c0c80522f50cae21d82d70656107c203833f0682160407480fb00514dd62be9292a69f102c1e28448a41b1fc49064aab8b2e2aaa9a3c28721094d062ce858714954cc62c3859116414c4e19589f1064921c60a788710da13566b0f8d58a5e74e1411b52ef8f3e4fca970c5330cf6174a24dc49b0ae9489616f9224a59750442c494bca58f1fc4a2c9520a56b18fc2ccc5990da54ab634885931f554a6e0d686411da14a3e2208131047d4a1e3d595e0a4ff21c40a7526d8c821b3a931d06b106d49760948000a4870914a8589f6a40f1aac82e51f38b86073431851e9900a1ffc38951e188461a9c0c99330a36718ec2db86cd236617522c0c2d70b01468e16b905b0b030c9480f858105fd45f635c8845087220da889c5f9222617d28bdc6bd1065158e2158563046d4586420914b883a207a89bcfdf211d44d635c8699106e41ac41c50dfa50e423a86ec69b25e5436e17a82fb080d434e3aa87d30e25255691387c9111625543fd4973a4d625ca865c0b5015200a2864c0cf008a000284dc245211b0fec11650838d321aec211822b21364d441cc8243019e0002835c75b10421dfc0d1409b8e4e026c86595fea0bf01cc839402d80aa00b4b02505d8d1e1b3a807c5b70d56182a806c6b7236d3fa634b85a50dd53b963578ee50d993f360a990f69f3334a44064ecb8092293424b8e8d8e6e208a735c78101a6149a000c0011fd138a60008eca9b030004af24d57800256da6a8c001273d347e00095a29a3b0004a4d4d0b800255b265fc00128ad0e1e00083869807000493f4bb3800251d258dc0012a85074600081d0947700048d14a3180025552515c001176509660008258944b0004a314a1f8002515250bc00123d1))))) (q (q (q (ReplayFast.packedGroup 6 0x118c22291d322ba04349da924f28621a5c37586e90c3e0fbc29e8f3088131b1422288fb119a112c20486fc91f7474c08789a70c8621b450a951d131d112e21386c508960f044c746c5934e119c2318465142225e450a8a2923a6457499e810f034a28cc35886c511f621543058639224928464d38a1513ae25e42cd88ed963628a2321c59b0b162842271c46708c6119432184e311da411447e85712916182a90cc4af20e61bd40068492a427124c4714b1b88562c6a837c62f0ec244ba7c7c491091e00349094b1b823241ba271c46108c6023c271490ba432174a479c9bf11e6371c211869b134e118423193d910824f94984933325aa3e3c9ca80270ec21f2c4068b1b22fd23ce4df883d284a1ae496a878b264a1f64a26869b08c2119c23286930a6223cc48585d10c721ba2a26cdc7145d50f629880150ba1117e35993c308be574aa18c9a710824c0c08693b50eb616b4af8877f021a1e14383844522ba4ed435d8699224a4d5440d90110c3e176c2e34e6b9cd61242a12c9a70b1e15f4508534d824641ba984c4430df91c7e0d7871e890b12149a649e183aa2024aae49a7934e275c4df844513c14afe19c83d325e9276e1e583c1078e276c4eb89bf13de4afc4fd4911a6122444305541f88461bf2837c46308ca1ad48378238934f269c892541791a2413a4f6c69713d9419634b9064a7f702ec10c53f3901218ca9f6c37f1e1527f642286e8934f19944c786590c7228cc35993c3122a2224ae98937134e1acc9e189151112108c37e8425277125b64fe896d260a269a9f4c42327cb10fc37e53c388ce118c0d6860aa7331afc94c4203811a0f2410153818ec2262a5c3c72709ae2e1a96dc11b0852162435686712116249c1f892db12514dee1798d34a6ef2894123535785e6041a95fd4050672106c1e8944d27ce034495f81d1239d4c36a9087f1289d4afe19c83d1289a4afc0144939927218f27b3c3391ecd4c26232846711814b3e20f80f5203d4ac67418e8b097e3a12948d291077a0f04639529196160ee458e528b8d32208a8ebc6fb23ae0362944c1790df54a1e022952f033543d634c92631042206c1fd841d0e6e43d492852638a963c7292ec4232879490e3c5883d25a925f621c84170d4625f2812c401204940c62219030a41b4a5c982960725a91f8e1a687e2a3cf1f248f347e38fc6097258dc7310f021c4a00dc01b163525f600d897c9327006c4c949998036266209fc01b027d179e00d85e68e1f006c38750c98036432243bc01b10ed432e00d90caa3d3006c8f4506b803641aa37ec01b0df90cae00d832aa413006c92146fb80361bea079c01b01e511b600d846c8003006c0004e29803638a26c0c01b1b0121f600d887c9a3f006c68f4d0b8036342a8fec01b283d0e1e00d83869807006c6014bb380362eca8f9c01b2af9269600d89a483a3006c0e84a3b803628ea518c01b146128ae00d8a2a84b3006c12c4a2580362892500c01b140145e600d94b893ef006c4fb49d9803627624e7c01b139d270600d89c0936f006c4db49b3803626ca4d7c01b135d26a600d89a893bf006c4ef430980360c224acc01b12b1267600d899c926f006c49b41a38036068a389c01b0e2500a600d8028a2cf01848b349bda2f2207a43ac4491fc242420f5c1eb03ea340a2e7c5cf006e21d200dc9bd00364f0a8dec69b25f9468e2d293029e431a543354ed3a12a0fa26bdced323463c841538d7aa3470ad41548d38a2e310743fa515b88364eb289bc5870f4e048c3389592a26b42447f08fc4a2571e8460d42518816094287ccfc503564fb2869c4191a5142362dd86530c61420e0918abea0431104aa4426584ca4f5a7b6c1f103da345a606d1ff009617ea602cc0d17623db46024d5390f6354a807c6a310450a6e958829b1065403632c912a853b09ac68e424d849a00a416e89a324220a72692c7191a493fb6b1282429ddf1c1c3d0413b80de04ec9bd423b80f2482209dc13b047656f276ec4ff0eed21d60b088749cd7003483944b181a615042584dc7a6024f642f691249aaf1af42dd91812659341634f8c0a9837108cadf4c0b8e561ca440d4bff848208fc33f908c8a93152429e8b938bb21a2a5c3c03322e12d4e008800d03bd2d3637185050cd92c6e21d82d7064a0a4c2108b1b27ca26ba58dc42108760b5c84391a294131af4504438988160e224d0c40b134128de31d900e944f195c90648e9881623a2506c4cb2c3d25862688960874310041d04a09839254ea4fcc6af1a09279e34a945884a7094c86949e58ca640324f1c6bf23e527869e1908293bb104c5c348e38d2a238a4eac41d2521272e35195da84bf1c9c12f49c7880628324e2c5471cd5270e3cb93fa936313c48de43efaa16517a1bec3ef06f926b61299356934b2c6c9d5438987720e224d0c4271725266e20f955e931b10a477749779e3a50c243ec41b1aad204620095ba8e3f102c8fe46c58d62523a339c42117fd179e35e8009244a47a209fc6bd23d220da009c01316aa25dc21193ad14f1004e3468013027e179c4cc8977027e20f434688110bce4be43c993ab0d8e1a3c3398c23082e207c009899d184e2ff460f8119110e21f460087f7250d179e41e86c70d1e20fc6058b4d105e39d209fc97710221a44347868d131a04fc2ce85e7169a2d4c76e95d28bcf) (ReplayFast.packedGroup 6 0x285622284171daa210c9b39239230e4ed2219c43307aa492a502c6b51409282e21086fc940b1e9c091908f20da4dd2501c0110b8d27fe3348ebc93df0b5ca99925f0f46043c9ba416982d227ba4fdc843294927de214908a93df01d40ef49e984da0dc24edd2f70956144a4ebc2d725dd0c460c0950484fb22dc455842704fa0c424e9c69d01e6122c8d849078ec2241a4e8c5210a4627268f48914930f1af44c349bf8d7a16ec34f881b10421fb44c3c3fb027e4d5441c49798e6e123a22dc439082e20f422d49718d3e267440d4907a0aa020447cc07327491f5e1a08a2a8d931a7c40f881b07fa1e643c98a0110ee438c51546c7882e210c40f4643887e200441d44858b821f5a204c83907f645e43458781104108d62048235147112060599445014e00a2233c3c70856261a123c6bf139e091a11ac235137d11963aa8463905e1dd2230c54d23c908d611a848508c625c44e4933d13ae28a435686a7133208d424290352602118441e89c9141628bc34786451f4228544bc84a92511118681a92d5149a1e2c99287d901b64c040b7846108ce119474d86c70d92230c9178e91120e4bfc2408a1c8baf47a409f917b08864e4a240c46108ce1a3c2eb446392e2108c204846108c612044e885f3275a190c2d88f868be7108c47c93330be6260a4e8c46108c6274a240c46308c2274424089d3a3ca3a3a4e8c6bd0c72170c31781bd1391120635e8639139227344d9862f0c661a2424049b3838e26ca240c6bd0d4e1a2c2e0846108c6201431289d9090227442a68e8e93a3260c0c387f50f321cdca4f49cd815226ce4c790348903143c28a8481232a1fd40c3935c931f03ac07e802892232094835482f8e561ca460d4485846a22d441741d38d42074c4e789b3090920be350863924ee263c3248641142a27bc5199301206a16ec35e8999105e24443458a0b13ae034c20583c70d5e10ac4d992f30952069494c49c9931e191c517470f888a1c3a4b8ca330c7628ba11fcfcb26320ff41fd80ef01c608fa488c6bf0b7606040c9891126a6273c01484a92731244635f85bb0d42090484d91a9139d23e602691512582306a47ac5bb0d4224443f89521032a501480385fc8be7293460d4235940a26fc11a86a71332282c47a8a2f1372275c357868f107e17ca47ac9bf11ea26e44eb48f58d4e1af4417899914161abc4b89127131e25d44fd880929761e8c4e481a5228e195450a8a290b2e23d447c49c98d5e3f24442885711f228a24bac6af226925c63538999141610ac357882f0d7a1fc43f387ed13de102c4b894bb13f60ee497981ab116a263a4b8ca2b13d228a42c38b1a905f1a844cc882e92db1af4a5d843f1012108c694833924460ed41b4875f063a406ca2489d89267355c98c49158d7a16ec22289cf280e091caae86370caa493a488c6a70b761fc40ca86550bf108d611a8a32921b111440490ac9217170c0e6817f205923e623184650b0e15ba47ac8f90da521fe35685708a7320fc2b04235937e08d445a85388ba306ec0e286fa847f524442a8a3b047d14e62e885391216274c43f9301206a05bc06d846108ce174c48688f51372272449989cc921710244858a2d0d262882444c85517fd14e62e888890a72242e3478691143914e62e888890d66242c4778907125211842338465206a4c0406d816f0ba6287429c92430d9d242e359846708ca230a444c6b3081211842338465145a2884980869302de242a2e8d3050ba1215609681290051182e2208a25047d174611a84090ba220f44ba86ab0c1620be41f8a0a8c174f6c980816f145e118423384650d1e242a2e8c409147208d445a89790d56119c232859d0da624a4461868f145d08d611a898e871704b499d4235937e08d40d685d1145e275c0d781a513f6471c211930113ee01cc1c545f388ce11948f8438b88c2118c74785eb1d3d08d65028235137e182c41e838b23be275a1c5c60b0ba228142f989be86fb0df41c545f3907a1184980883f264a280c41785f31d25182e50289bf11121aac23184670c16215449686cf0d221b4c505859d0b0e286481f89709113281423184670d56182c2e889bf046a2454468887f13b6114243fc9b913a11a3634f899288bf1b044be423588c6119c355860b10aa24b448a887f1112117c488868d0d2226fc11b8425046a27fc4b691c902de07fc9a6c3b7249527fe08c89ff239210540b781fd03fe05241db94ef0da547be4d99198a3cb108c3538ecb130601348f284970e66306a33ec0432581174633e85d1137d28162048a388ba3274c34786ab08c2119c5029325294a1f642e8890912561b342c389cc940b1a3c2338465107a47bc82e49d38812274c4dcd15d206a4c0486491d28cfb1024233846508be1acc9e188550cfa1a3c34989b9140a2884421903f12eb49ac4ba496f85aa22c2321c64312de160c4b851338b4a439a204c9370811005629980150ba5423693185e910352c6e218934c94470e148994a118d3227f2204c4091415244623384631221269e97b877291f74c0c42092fe91e710749f248ed8d6e4232362c9c10052122c2fb44e38bca206a204c40911e6468c511444b8fe2406a204c979134e190c20488ed13ad10264d386430d8a10244fd84450d76269c9a28a151452263c51986b109c51026362837b081220f435d89a708c2)) (q (ReplayFast.packedGroup 6 0x306c4ac87391d6a1a9c32e819f0a2e4c7c054935d06050bf6ab6865d0d7a310431885c3291d0a4607d933d132e1af420f86c32b2e16c435385f32aaa067c55a931f0522559404e81628523265c07d933d2b2e555435e86a70d8616c42f9819f263e2aacab6841f05221a2c2e08345013a04f417e883b08064e9c86b8184813b0b5c04e42fdaaaa107c3d6934318364c94416954e8523149c16c80d7274d067e080879f0ab9061620f802926ba061411740fb8d8603ec35e85bb0d421a2c4cb8fd524ee3f4c2d7923b29764a441f28ab90b223a1a0b1caa7157e29bc5468123265d03ee07d89970d7a107c36195911faa16bc0b1866f033e1a9c98091e50522244440487ff100a184c20492791a3e20a45238c1a85233a0435e86a7206a03a443e84a90c6e170453094bb107629cc407927905fa572c1f4876f052129ce35e883b0806107c783830094c31a9c81a80e910fa550c9808fd5105a29848b78d7906be306a530d03525ee1d7c28880ab14c242d49c78f0694c3298453b8a73140a29d20cfcfd50d7a5544353937482c7265c07d93af0d7a107c0cf8ebd10121ffc402882902c649e435393011836347c523d3a3292d067e0cf8a46ab2303ec8ae5375aaaa4c7a554c6ad26e9058e1f292911d1103ee0d289970d7a107c36193af01f63f5455a85af0d4e40d4765930102c64d7403480771552187c8a6923b107610947688a6e9553143c52340fb81f640d2523ca470d863f542d98aa91d5555f620f822aa4a71abcac8419f8c62494c0cf55798c66493ea03924f274955de39c82ccaadb071c0de948eaabf1a2c86bd3010d7a3aac748865d0426184c30882111d0e3a7468a84c11fd652ecabd90d70761556e94883e51d0d55563ca9237183555360b7929103fd265e7ea93f7132d550e980817f26a240d416b8443200a0d7c60d95418f3627d650f89f4932f1b0c4cb55138f0a035c2935291aa264a44647553b8c8e31aaa9acbe12852547635786d112523f7ca8e55319fa21b4241cd38d107154be2438050aa3b515c62f5513a5222c4c1e38c70aa070f0464e54ef98aa0f0458054cba3f21e72a5ec6911571523e9ae9034a4a718cc90a84a924a63f4a893d12726594ace20f818710c2523a90ac6812429449e9599126a973564c53054ad8dea1d5424b8512a75f4ebc560479d86720ed23cbc79d0f2e1c4a8a1d14300514ebe3238a4e8ab716c42ad93af0abd4cae93f86d29f0f4cac4b096511f0d526e4d180d881f703a407d537788824ddaa49c4892bd5450e4d19142a923129c38940fb81f6273aa27c68301b10a4625682910ecd4c7e00f85c324c9429e16b9013263e429ca27531f87be0984053931e92c7102c4b153eb838e4faaa47c22f26bb03a49ae548b8f361fd2a3accdf0c8e2cb2a34c33f2a91517e3488caea8b31a3c3488cd8a89f03a4014544d893218da0cfc41f0d02170c7e9822b01f6067aa18caeb012e2f32a14c5890b26329a5f2c68f0d222f92a12c65d18814fde2c4859319a94fc62c38a6aa7d706f401453e18952143a9e1c59115714c3e32e802921964c3a9d3c0e901b21a0c7e9525381d221f2777d2670c61049e20f81269943499c8a3485b8d5e216ca2b4c6da746494c60d86f91ddd076699293a303b13196824831698a3210c18b49dda5460c5a4cdc53f0b5d0f6e35386c7108610d420b82d713ba55244de81650d4e55241ed899a978b0a1c1ec953493030a544c04a1d8b4211fc32f850e862f2eb418b88fb14390c5e18b8bac92b704647674317884633045618a1d0d722104984831686fb3f7c20583c727d50c5ea528bc508464f9434c881f10422fdc650831716664c8445a8c83249a0ee44ad431798da045c6508c5118ca0df44428fdf0fee22b44638317106505a60b4832492b744949a8930127b2277c00c895b1cd94e561698b10a727593c29a536793861c4a9aec0fb00514aa643692a8a6ab221c6594a1d99d62eb46608ac3137240d406d8bf708562872188c5bf06214d4e9d2951303a14cee206859d0d2203843c7935325ba19e429b88f711a222a499d5353881a24ac49a88a311a24cee17783f521f54cce0b981fe85df03843c782eea5df1e9c88447d18fa24b6e0b585c6a4f31e6c3ca8712a4bf56844ff52438d5a046c8efc7a726e91f4e4af87d32a053fb60dc81791fd9471e8718d80a36354349c651a98d2e1b6c3455195808608828c3c66520c945e63309602a1f319942d650e3883e55da514c6af145142b6971868aa0d7213c49048b99a1239a439794fe91071c0438387ad280d08ce1be82330fee22147ef8027115a231c18bc7a3062d0df621583c1035608cc44288831fbe22b445c88c706f9326e21590f8944332840d58bf6940710ac51046f39406125211ac2350de5002e11a800a924308d4490484f846a213a25bc235096d31961e08ca0978b10ac2148bc498a341ac62886b518ca326c21893f098a352248488c50a0db423c659506b822e04646324869822e0534434886b1fbe23c493c9488a07f501c816c78b27ed401e3568ce29aaf2894a894bffa74e50ec1e891d097df20fc3d392da862f532c18b4bd388520b549f093c69653521c46281de96371ab45d14a398d5a2ca2519c47f0cda573a517d4351f3128b61e0942894531ab45f74a21884e2f4a50ed2cb19c52866ad086691ce9) (ReplayFast.packedGroup 6 0x3ffe39492049df3129c3aa86329d6b19fc8a74e658d0219fc3174dc1867a49e2414d16f105126263cf8989203536fe35e94ba9b7b1454287872d217536ee1308db98e12404a687c5bb1a1633e40614d0b808600fc2fb482990521eb267cc06900da4a62401c8030e2533ce254807a988341a493383b08093143c28a80490ee2125a572c84301d929d67948f59055a3be2530cf4b1e9a13547994a2783da33e20f0c1e119f2343c0fb8d1693573a1c68a82ab1cc907c66a181f11a0524061588e56903b045c08d8ae48fab1abcb2294568f130c1439a82fe86870d0c3cb474d8faa101a14ec11b022e2fca09dc4e109aa356a076c0ed027608b641f8aa6827703b441e93ab01da20f4361822d0f1250a434f89bf0ce61e543cd813f088616bc09d422d81da20f436193f70b5e1e2435e822d103a0a743a6813b143e4c2a14ec83d103a1af49fb94a525aa1e5451e91e914e632dc657829d17c108b6076883d0f122e5453084210d7a1a9c96a868b138a08b23c4c83f01d91d360868a1f0e990a7628d93a881f729d476040ed853a2a9c07693ab01f51d3608691d31a1652dc87282db0efe3ffa2b8c12324a503ee07686c3053a50a4a0e40ed81f603b42b88a3d2a4103ee14e80fb154d1c1635f81c326ed03ee35e80ed05ae0a742b8841901f61b0c75a94290b5e1c1404e8a3d0e9a34a432e8901143e00248f487890d0640bcae64901883209b43f7826506060fa494383748e9b1d34b138901196d1d36ac58eaa8e0b1b0c2ce85b10d7a03b42b88977147a3abc3828a1f00123ac43bc90f08e0b106413687ef04ca1ddc39e40ed853a03b455340ff8e0a3f3a076c57101fe03b432ac69f144d03b607f933d0ae2195480d87ef138603b42ce874c81db218432e8c41027a03b23a6d33d053a1b0c09e8a732985195607f933d053a03ec5ce9534827704f45398dbc81ff1b0c35e857101fe16ec3f895210d3e406c3ca905b0caa16cc3458527138a003c00b80d7135503fe361829d0ae21804ac580ff0a521e7c80d87ef027604f453989c31b7e39fc337874d0b3a36f23a6c4b90a0e13b427c850519e636ec6dc8dc100b61d34837c033238103fe14e958b0d8615c407d94290da624a47ef80ff1682515c5b540ff81fe16bc7554bc18b0e2a82539cbc114e62f625e0c11902362f02805c419201528f635e87950f36287c8f480088c2b1b0ca0a45338a664ed207fc6bd088a474c8ae947d2a16509ca9f94b70c2a268c06b868b102a3ffa076c0ed04d603fc24180b519d904ee35e93450276474a14ec29d1479416e2dd87f12a421a7c35e87950f3617d42fc91e924c218b4242949092ef123c39b8976938720944e147f38fe6524a810c5bb0c5a01dc8a3429d853a15c42258fd29a17474c9da810d2a7e52dc6854fd38d864fdca0a435da6be02fc933413b888a10648ae950b06ba04ea783d4750a7121fe3ab863286bb0d74875429d81f60a7443f4eb5a0361fbc3f489e0853b3c1c2b88eb508820b5c20c91d3013a521c09a8133144a0a74a9c4eb59d6a3f4a783cfd301f62e747d08b4b1fa615c420c8eb508820b5ca1a80fb23a652cc93c947e9d6b03ec5f78b70971f1a8c68f4b79973219145d449c3938647a251ec0fb14bd15c607d857114bd24063568589171e2d043478119124e494cac28929085e069435e904512022df22b8c0fb0ae22e524d2c10f20424e6242bc6bd120115c62ce80fb0ae2215c20589a493c328ac2f349a59fa222165a593f5174d21fe75a8b4a90af2ddc59e842b1f42046486394110cea1a443478639110a2dd45bc88570b7621fc24c86bd134a18b2480c80929763c1c3194571947a41bc32a85bb20b63f4c35686bf01f6474c4f0810f08421a7c345851921ae566c8948499134a15c4480885711a224bc4b189270d222dfa86bd1d30d7e16ec34580d713c211148ae9427039a444c923809ca0df3f4c82d80fb17521a3c493893511a2258c5f78451076e0f145aa8b8916e20a1c0ea88090761416e07d8b7aa043126443f4fd381f62e9a783c7a3093215d251ec0fb14be03ec5ca80fb147a1abc5d38ab316f528f607d8a3d16953ad65d38fa11d531a3c5d44ab388164fd254fcfa1174d2a1e3478b8e94eb12fc7544a73822e315a535c6310c5a071c8dd4a6994b6474a531c6892b19298621086810b82207ca45882094b7070c35f906f225128f636185b10b3a4cf451e4a478c36493a51ed3452ab5265e16b902092b31a445cf45338c3e457217ece9d1d5a12fc2668e9100863452148c5c10f2d08ae021804d0431067eb1c8043256103b68a180ed0051061651e8a5a81f7107c35e899701f64cf40cf85bb0d424f2c4b98657265a0624345912708e208bc28c80db01d24fac8a4862f270212a488f821d2566061487083b725f6100482d822b0d222a7c5348ab3226e2a1a115d3c3148e08ac368829112523f7c4ac42918da224ac49a88f111a214cc9b4840b152108ae5338a6314ca29a42c8840b13ed067e07d8291257e072421f88090d7a52ec4cb841f0d861a9caaa82fd2b2e2aac2d885f3033e4c7c11587ad05ae421c389927918361ce4181923b2abe4d72115c1c90eba1d7c31983b1042608aa523c6af0d5a29aa4acca85211e2a82148c0fb26420a42414c2db06090a4607d86bd0d860a44aaa82fd0ffe20148f49279105e))) (q (q (ReplayFast.packedGroup 6 0x2ce249ed0d5012f1e2457286910d5e025c2c986d112523f7c8229091127a295434886af0b261b4449a88d1125e252c49588f101c2413c3c793490f821e8c6df8c8894ab2954619493d8d5e1a4404b85930da224bc4a586bd14e21e3c3e087a3127929c63c48ae5012e1abc34885930da224a47ef9091208a29544cc8b5a94ab36fc3d18c4302322aa204bc78906d61abc34886d112523f7c848893511a21e2457280ed14aa2a744048097209e2a9a04bca7d0856025c9f18a7b268e29c252ac6af0d221b444948fdf21222664aec8a54a1ab1e245374e51850e4c541d681a51ca20e8259ec43b21a91e260768b3d0f1220f435e84432ad220dc3d487ab23e51e26907893511a24e14a5987891af152ee1e08bd6a967483c9c2893511a24f8c3c480ed291e2ed44049346a92354dc4c1548f88a20f1c5e6538582161e245f0485d80162172967cc1b0fce1fb45158dbea13704ac5b6c12f00511e2635792dd0f121abc4948fdf212224d44688b6d209e30cc494893511a203b451e842b012e1abc7ef909118e12db608587890d5e24a47ef9091191d1e269c280ed167a2db44948fdf1f92069421d84230f120ce420388091b7e0c743ce478981da2cf44948b6d0d5e10ac7ef8239021e1e2449a88d1012e43ec6174b6d967a042c3578b6d25b9373635392d52c0e37325b6c92f12964a5c5b68dbf0f46426c61c47898876107c16b80f5259e421c3c49312a9170a4c1944b3d82162cf4a05c83f17292cf60858b3d28162d2aa3fc42721f5502e357940b25b92cf659e8b4aa41f3f4496e4b3d81da10ec59e810b0d5e20246df92dd12523f5c7ef8339083a2e547e481a50f3a0c742034fd7926a23445ca842b012e2cfe8278b58967b042c076947f1fae28f459e92dd0d5a2d1259ec93511a22d0459e8963167d3f5e3578a3d29164b7251ec443290e110c16b8a3d241e3f5c07889f584da27d2a45c6af12523f7c848893511a2323c215809716e551fe076946f88760b5c6df87ab0842006c097809d210e0cfc137540b92523f7c5ca93c11711445e31e83c9222d042e4cc810a88672efc5f9878f269100867ec843305ae0082085d40b021603b2a05cb4b2bb21a445c48591141d4026a43940b0f364024a1a89af025e4c4a9c2c6af25b94ba62c886ad0a364e124b7c7a712dd4a9616a84310a361e9c9744021882a03d401092a52be9266635389989b172be43238c4496732ce46c5544fa1fa089a59cc0e1167150a649487a3208a2aa2a0acf91183d18b68dd862ca7e734349e8cde503ce386a875d0eb160109be4d79279060a0c0c16d89a304de1c4a9e1c6ad240d4ece40e8a3e81db412407653a98c9233121edc3db130509f61df827c8c3320fc30c530d883a4c32903c6912c9146ce35591b2846b018411a4aab8b3a2aaa523c61d148d0dae9fb93c286b70dac1ad4bc588762f12093c3df024d26ce31d9206837b06f44d94939888e24e29d3c7290ef134961568d2493bb2b944ee534788764d1a186c3b9061946ce34791b2a5e710ac97942358e9e08d29c0c6412bd122ee15988baa6eb0acc92d51f3884647ca959c3c1192d453e214842b17913b1632395e694932c842c48a4881db3f0c0764dcd883a26dc40f4c558b0e2e325b6c5870b22329a076c0ed107e317c076883f195e2db45ecca05196d2db66e68be083231a445b640ed81da318c5ec914f01da44dc66a40ed81da2f648a786af0d221b4495989291fbe4f0435e8c552976202463487a308561abc34886d112523f7c11b81a5208a146c2b784990c6e16d446140ed97b24acc8a786af0d221b4449a88d124ca10ac04b89291fbe4f0411b81a501da30cc404843f08a23b1461740eda29e2f643489593024610ac35786d1126a2344959809712523f7c9e080ed08422e9c07a8983193a064463f52b396022f648a786912b26048c596514f9b9a2fac6e68bc90d222f646e6914f08522efc2068fd12115453e5ec86bd1b9a108495994bb101210fc9ba84290d221b4449a88d115d64f8ca18914f17694ace95993758d5a2fca959caeb0d221b4449a88d11af14a4e16c82db0a4d35e67e28bd697b3317c6578dcd0d222f620c8c43f10121af4a5d83391a5206440bf8d7913461d7c0eb879c97b32f6436889291fbe2f848478cb6a29f0f441309085051e453a5ecc6ad0d5e2f622b8c4310ae14a1e9d9844ca4cb10a487d4dcd9b9a26e45d34dcd9b9a26e45cf4dcda4c220fc93089b90d5a1a44b24893511a224a48228dcd15b63f145c44dcd8d7e52ec77d87a31b9949864dc8b94a1371e3c3e0490b807e0562444c6bf1216222407780e310aa273c12048898d7e242c9308889139e215484d4dcd821e3732930c41b0322089a927c69110d621b4478892f0a6e19e4366511fa1161034541509b848a100ca27909a9fa71b0c2d78fd3223d48ee5d98982a40b54443ba51c184f6012c0238982a18f1af4a5d8809218d1d363a69620a10729bc8418a8ca29f435c3d651438c9a4f441805127905e1dca88fd3c31ce526f696a86a71379444e05b84830a2143c608c8c68a1d71924630429d853a31a408c8bc8a1c33be43ba49bd937a49e26e6c6ad252537163238cd89b87370c6e682a91b89435e16d946e95cb2b94a8c80ec865b4e34196432ba1820a4c1954815902a1e5493250c786460ec282dc1c927e5) (ReplayFast.packedGroup 6 0x4ae41db81cd03ba0f9c11382a31696190435586cf125a020c4948fdf0d8606b4af39363141e0804725899f16e6047c08e802f0cda05c425c8098839b2eb435586910c821b3c20b8843039a4ae44948fdf16961b0c9b1810f12ce1ea43d5838724bd089e5a295e7170106168ef8ba68043008411390490d22018c0c28317152e1904af38a67088a1b048ae950b04a750845949426830b0614222806304a60b5c09889a52749094e0319583030a1b0422284190d22474466086ab0d9e24a44969045010614941308a8f22ba0fdc1db820103fe01f40b78bff25ee094c86b89b710ba3f8a129c4450d824bdca0390772a1a50cc1298376951f06940d793a5189e043c8ef8c888a4b1a4435586cf125a020c1f48c8f035e303c1e1820103fe01f40b7852490bb37041bb43f7a9aa0b220c2c4190d22018c0ee83f705ae110ca43818510ba098480993d701e2550242ec641191e06bcaf3885c87ef1a440c2864107ee579c5f0485d97620f0c1f48e1c8ae35434a0345259cd24bdc902441380c61b0c42190a524bd0e2e2bd8570844f0084348806325462e5420f838b0d561904367892d0106089c54b8a8f035e579c3c48a67154611143609208844f1a4435586410d9e24b404180f5044e104c0d795e717960ef48018982882719045e78983035a55321fbcc4f01da2f3a1c5cb9515860614113c0f5083e4574ac08b53289d0616348852507ed008601088c500421a44031818510ba104c35586410d9e24ac4968083154e242419c8419087e1a4407a8227280a0e2c4c1816f26461f6460d90db06e20edc55444138d222b0c62d80f5044e50145ee8b17082521760c28b94851f0ce421f83d1051d0e2e5ed80ed18b109b6130841927ce0b6421f8339292e09b41358a0103a2501ca6593a4851f4a744db8807051e42120c2cfd900431a4403181850716008494b8aa6804300841958ac3021e1aac32086cf12523f7c9b189fb14dd0f563d595228717061403190491722295c34886410d561b3c4948fdf0036043c0989363168106163488063030a0e2c1ea8e191372217270cc43f26990f561ea8cc0871706145ca83b7087e40aa0e9c0631759061603181850716074c4dc8cb38d222172554ca0f17c121765f080ed18bd074e62d81d313722f720e9c6af03a624a47ef906c882756240918cb28717018c1c5869113f6018c1ea8a6f01da2a321c5c6c307150f563618ac3071703d4ab78a18830b018c0e692070716295c32086c10d86210c346819d030a19a470c438b839a190434886ab0d9e24a4822892d01060e2c5ca409990ba02621c5c6c1087e104c8e9915d0716115408781a503960e6c1cf83d5040226bca03807d10521e8c97b8aa92829481e5c8912b908654920e6c6910399435616e8b3ca12319a47114709878e1862113c0f5083e5424113838b02fe268c9f3428d81ea0f4413090130e120b645d980a3051a4b121ffc40507fe0dca816d45d141d322e0d7909094e305cc9c04a0f8c8253421fbcbdd141e322a1e4c40f0792095c38182eb01b60fdca4849a5a9b22ca24bac13129ba4a3a292c57b1965074e9038ce2839b2dc45d68b4b01db10c494d40979b7e40b49674063a1aa29c404b923b26664ab404b80ed00c64d64220897506d6108c35392b315ca2ae464b8c3d19aa109ca0c840d0c321ab446386392752371484590450b7623d433a962118f60ccc43c82d3080e26940e681d3068a491c29286f9225526964d293a4a6b3018c5729333012e4e144bac06315ca4ab407686a7084640d49e795c505ba034c59e95510b765882031c0ed00c64ccc04b935917d625d464b5385987a10349c2541d884e10ac5e8538597d6325c3578a2d885628b29acd333255a025c0769297187a1af46df88090df61e8c2068beb19aa3f0c63d8fd10856413c1e3908b118e4bcc33a9459208a06942b785bb28994cce5388097195d4ab604b8b9ea47720fc657520f8b0e2e6a86ac0971649424604683c3040129c604b8999173d041641f8b1c812f025c0828a71107a2d6ea52940a959b1a7c9ac89be94e303b404b8105107a105ca8f4789877a4cca082c789020a0daa3c4c7891372025a51ed5c71f9d1e2604b810515ca1e249a28a7116d11e2608280970d221e244fd8a3d154e038465b86ad240e24ac478878f27fd28f64fd8a3c8f131b0c04b81050b5e2b940848acd021e361c3c48b398d2229445ae8b61124e50a476a4acda3a6025a538cba70d5a481c49a88d128fe2e2251ecae5187120de3c59349196d041604b86bf020a03b205ec0bd02b9025e04b883715d524f6b0391da906f025c07686c30d7a110c51e8ae50b2229c441e9569106e2be43d487ab0b5e47cc49e4a71812e28f42c88ae50d5e1a44368893511a22b3451e85910d862956421941c947b03b422186bd012e29c451e883d2ad220dc3d487ab14a928f604b8a3d16711bee353842308861af44048dbf1a521ea416e831d263e1e740eb86fb24752ce69988a710d221abc368893511a22b3658e904f15f128f6348809726621abc368893511a229c40768a3d28de4a5c5688acf12c62b32538c99915b5042e20692ac812f025c41e80ed0d7a110cab488370f521eac0858a55a3e6502a49ec1091b0e1e260708a5e812f1e2404b893d14aa2b945df933b17c1295649e80970f122b944cc88430212)) (q (ReplayFast.packedGroup 6 0xcaa0b8c32b02e200840ca806325220dc463d8caf11d22faa1b8cc9517ce31e465581ab0d5e102c979435f85e238aa197c7250fc50bc60d781ad17a10bae3d1950e832b0cac4dc8194851b19041468cae832b0cbc175832b0042018c0ca8beb1b8a336ca2c81ad0d5e1b3c94d82f1125210ac47e8ca90b6e28dc8f8856b194d0cbe19582eb087e0f3c92542eb80c6008466d864105d63f0c36942eb80c6008419782eb19b50cbe195817107ce19041b586d312523f7c0108beb19aa530455c432b80422e7a189c49d093e41aa175c9291fbe32bcae98bea851b2ae43848c7a83fb54843f8878306e2436c81b41d38d3e1fc4a16411f8822116207bc2dd0051017e7628cd68043008441f8021107a017ca528b9500c6008402f883d0133549408f405f83a6017c5f081d300be008441e92d5264a1cc43c584230d22018c35780990f421e0c3bf8591198219040d686cd1dca24a4495842508623f7c47e88f1106a101c9b187f7021e183433d853701b6260c9d183a3065e317a04cc1d300be008441e869100c6164496a8795264a1cc42119583198206b47728425086210bc62f8c8f05ae21dc3d589bc80bf018c010883d03fe3194320836b0d4e264c35486910d9a24ac478805f01322efc21980e114dd026641e81ff18ca190434886a713261aa4366892b11e224a4822883d03fe4b543c58bf314de4d2492180db07b62f2202fc063004220f40ff8c650c821a4435389930d520dac366892d010624ac478892911fa3f7c36185af08724b5499287310f16108c0d68ee508624d8c04c87a10f061dfc20380f70fee1834307867b0a6e14c406d898302de0d7c0fe95670982017c721409983fe319432086a713261aa436689291fbe4d8c08781ad1dca10c496a93250e62108c04c832b013a43b450f89ac83ff10e4595817083a72e545a5802125461a4435781d30c8206b42c886cd1dca24ac49683f507da10bc45188b30106105c41e8b8916d21e3c22b8b55257215641db8b7b05d607fc1a692de813302645464227835e06b45e741698d5649b20b1c40d023b16447d54021823a26e408e80210d22018c0b486ab0c821b3c494892b126a3f7c47888d12ba6058c2118bf3177e15ec206926529b62f245eb878f08664f8ca478e9901b62ed459e83d106721e8c4c182dd25a22eca0b1c063004204740b486910d56190436789291fbe574c34886cf126a2344494904517e64f8c5da8163179227bc6bc4163a7c62ed45f98447061610a45f794311af20a340b1416982d21a446248bf719c610342bd8faa82d3111c94b831682435434af0411d823a00843488063175a1aac32086cf126a23445b4840d29b62e2434886ab0c821b3c495893511a22da4932859116e224bc4a588a30f1e43ec9f187c507ea500c2288b550ed209541db94f2823b018c0108bad023a048422286c102d22dc48ae950b165105a6090859100c600842238bad023a190435584210d862dc416b809d044e05a409885af2ab505a622281692749089e34886cf126a23449f18929208a2e9c4f78b5482431a440318021175a190435586cf12523f7cae98b4a823b1a4432086ab0d9e24a449a88d1125e252c82288ab08524f8c7e18ba70a3627dc3d391df1f8e3a647e283f10ade048438b95630625008601089b9044d00860108143023a089c2c986c30212474c08785af1b0e038459c42538d821114a3b411d8d2200842c9814313ba1aac32086cd125204743618227208a16bc4dc86c1088a164c0a180630d864574a858eab0cd21a7c1d082532ab50e868e9810f22ba0e845c642ef85de509a1d0c14313ba1aac36084450d22146c2bf91f10f4616d4a03868b074a4a4caa442ef85b2434ca10411d8042050c11388430d821a344ee864100c60472113c021044e2f841d080210286089c34883e70c82164c35586cd1256228c4948fdf253653041fa83ed05de30d21d0c021044e2f8434880210b26050c1f382270d86190435586cd12523f7c0d69363191a530408783f7084216bc6448e21074202721fbca7326c50f9e0318c64844f1b0c0a1859314a902669fc90f126c500861139261044e02641f383f70042104c5f0869100c6560c35586cf12523f7c292878f03ba24ac47886c3035a3234848940501b64d246444525976e3234618441380c6026411383e707ee560c0ca86910d5632dc28d91f10b6e32f20cac339032a50147fe83d126190fde031822719810f9e1138b94872748e42b84227882602620e6d0a500c6064e361925e813302644dc81cc830305bc0c9818103fe06949bb41cd804202640e6822717c21a4435586410d9e24b40418cb307264a44816439398e61a4435586410d9e24a47ef9363021e110c3538423125a020c49588f11166228c61c878f079232dc9a480db130605bc50783b70c7a0a1c19489111ca1089e0108099039a018c66041cd93f6105421c80630d8605c456186410d4e210c96a86c70e6247042d7836b2c0e1e847da8e570e0e1e0c3bf840701ee559c4068e4710a20e4c0d68e151efa0d245324171882a10e442192d5260240d494292b9241a45bc8fa80f7080e0e4c93a4099804202645ca8063023f1b04222950b22ba474c20b8ed5257248e44b5409980421a44031809917221aac32086cf1fae2d0204cc0630131047636189fe81332eb434886411086) (q (ReplayFast.packedGroup 6 0x233c4928aa8959f107422286c122ba094c8e9942727ce035c83f9420959b017c57c8b25081a1a44b19435d8b76195c0e1939906ba44a2561c68f21152aa64938ba685df2b9422286c105de4572551c925136527ae3558316921705bca2845998b1227aa1c8c6490b310116022890a851b0e44146840690bf10ac42f46c58d3a1b1254cc1bb2a59285609d8a14952f0ff48e64a8f87fa05b2535c011001a078a09dca6b02760f6a535c4cf09b613746af41f59d72346c0fa8df094cb01bc840939c94ab35b47ce84c91ac528566ae8d6a941f013424949ff9aee3ef41578f1e8163003c9c340a58162029401441eb9c0a07ac6f181ef19f50a5e3538c1b1a3e0da44038297237d27ee949868a93eb1e6c3f68c1a83a3043c0e893a493df28ec340867f04860904200812d10aa300c0b643259b7e4afc5049343246e1eb203dc32500f527a620e94b487270e4c83849e182564d2a1d5c3fd075526b619f817d255526963f795cc933f2094ae18a2a90eb28548e9407ba09201ea2f3c6570b76217435e85e713c21ffc3f3887492cf1a8c9a383d1103a2144ae6407b80f6330a364c9670d921e4c3cc87e7145621da4c9c7f129c125d635195cd171e1fbc3d58e288937160c24d496f8d460f4c19c88512b9a50b440e934690a3107422187ef10a125ae3c5940292cf4fbc36489710fda1eac43b48a98f260b82321d1570c85229e2ae855f0916148c0144875a9c229aa242c8750f261e644f091e90fd2121243ac6a32b9a4fbc5c787ef0f56179a434c7e713c121763f6949290a31fa44118a2b210a489414a89b6906b1ddc745482b93961a8c3d487ab14560e1c4ce85bd1056403c8bb85fc90471a8c4889225140101ee03d8bae87770eec642481d8f261e64500407b88464eb403d46fb880e0c741da407b80f6337233dc799171d113616a9265114e500a1e4c7c505a101ee03d8bf913722eba1bed5172a4101ee223852900f607941be94730856312c6728ca3081a1ad443a437d86fa10fc1e4883d0a52321433d841d06722ebc8b58dcc87930df421584470a5201ec33d83c9189636fc3d185290f1e43ec466894b0f8215f463e86fb17490f26625842b21f6231c7ef93b919d50df61be84470a5201ec1e381e5088e0d1c80a437d888e14a403d83c9107a42542158ceb06fa4ee21e4c67b0816111c294807b078e10ac22688cd12960f246df87a3189633943c7857d0f811f8e8c783b48f8b108c35392d923810f26223852900f610ac20583c7089a23344a588c91166228c4638fdf11d233845d58c470d6a15f43c782390f820f2408787a3265230923dac4010e4b101419e93128e13085c30f82208e0f146c24f407b80f63372011c2d7004501ee03d8cc28ba3108416b8301203e110ca4389f48adf0ce42108807140226dc4f442eb918e42e2011d28f0046110409881b9037e25d44d782ea88b3028401444538afa4aea1ddd56118510e96360844508a501ee192807a84df110c16b8421003604bc1d2908704de0a543d59030864b4a5c5d7407b85e23394625807b08b10bae05c815880f72ebc22196550d4e40d49809001116a05bc9448bf90afa146c03d8c85025e036c3c78ce919461a4c1dd8537185223dc14488a9272a0c9203dc6b5025e028406d878f0afa146c2e8829300f6126417592d30d2633a2175c8ef11ee4114454856f05d62c4222cc57d0a361164360933d1372474c7f9810f28722eac5b38b6f0d6225ba22ccc4b18de11645fc46a982f6062c014468d8d4e400445a92d5249a4c9233dcce5140a31ba339c6570b762b3231ec3d9288d160613083df1b7115fe32b91b68ae30dd440783068ac74bdc1fb87748ab3207457e811915bd14c656381b3159d14961358028893f1ac498b449d883a1bf222cc57d0d6a4a920ffc84303fd115e08c8b14877f0efc589443394024482178c2f116691096500883a85e324dc17844178f6a39ea178c2f115b61a6421186b927ca21049ec92d50e621e843bf8781004e1a2ca86861322490bc61788b24882740bc3f243f788421e6c395882287db39d473b84d51cdd0f6e7c98faf09ae35b2132c4210f3609921e7c3eb167a0fa21d2c2d7087651a21d1cde50b9a39d21d0d5b32b6235621c9c75d20d20ca21c7c5170eae143a1afc93916390bc621086992612210433988210f160bc495390631b8e036c1af8b0085e31084420930913521ae4580838f05e20e4c210869910821bf420186732612404c57f93b31b6d0e3e4d4838f07274a4480a438fa606169c42084210d32207c41091250f2a1bf4201930913521ae485289b70fd219ac1b885810ea60bc4809815728750dc61c78763004d0d7e5758a4f16621654349886885e32c041f4829b163a2c4ca358af0832b107c04e401d80be20f401080630d86007463d41718d9a4a7c494405f8656017c0ca802100c6336c320817105e232bc1e0861915710bc664392b306e105c632086ab13720bc464b8caf02e203d49c241718782260c0b7856317d5017e0b881950042018c3618843214a017c4fd81ff1b8a19a40ee8c6505e2392a02fc063108602640b88843214a2e740ca802100c61b0c0ee8b7f00be190417886691c95017e02f8be6851b0e4c170417180c605c41958c65032a00841af828c86e3321c30c8a9886bf31944fd884303ba0d7a0b8c1711372) (ReplayFast.packedGroup 6 0x167452f44ed8d86548483f899313362aac739443987ce1b0c21c445d881a52aa02ad277206a036c22e805509da16742c38aba80ab0f9c3618e73202e0152276c45d08621abc18b83e70d464f7493b868f08ea16742c393af1da241740d2892912da3f7c5258aa127822a6a23ac3e70d86216c7398055a75e015473a445d8d860f9c93b8439ab2a39d402a8e73085b16749f843f1803a313219bc42b21110c1e3548220851f15bc91140d187a60ce420e8187130634a41b78b4901a24d5a146d2211ced00764f4801c84a710347d5401d989a00740e5c4391086583200ec01d0396094c8ad8b7084d7453c227425380be2c02124c26105460b8c294844b0f3e19a475c8e590e42092444789450f221dec3be8b8f051e3aec3ae81dd104a3d6a077c2f505e6157200ec09901de094c3618601143249dc3f8801d1cf9094e3208b00803b1b0c3008a190b9239d4565866d003a12e4294847f1cde1c8c46d8474839720fc62f40ef862e03bc739859d131903be03186c300aa39d4875813d1b6e264caca93af023251d202ac529027a16c46db84b90a0e13b428284f91a1a39c473b8e6f00aa1d0c837409984d602640778c4d1d92317a077c0ef01322c0422f83f081df02641358c5e813309ac077809918e6210c1d240998396094c03188430131094e22f81cb81de09ac63940ef84d611140e58253205203ba136c90723aa501a077c0ef1729094e0e58ec904d6072c360844529022e520e5c26b04a6072c895826c84fb1b0c50c426d963a072c13e84190ae220f402f879f01f20a341368302851b072c13e84190ae220f402f901b0fe203e43cf94c7137218da13ec6c100c625f418341cb888a09f414681cb163909f60e586c100c625f442a806323a6043c58a8af7161a1ab419b842d0f4e161c977827d115e562c22e428d88223f6c7ec91d302521114360950b22ba2d4c146870f1a3a539a0e5c7f313720cac8e9812922ba1b0422281cb083a20a4a9088a91a51072e3f989b90656474c094915d0d82111420e86a310520ce432181cb28563932414c6a3083a542c5a983ef289232fa3f9c7f308be018a3f9c85500c6222413e833723a6043cac58717971a2d745be87a70b0e1ab421692ef08ba22ba183c30700c518de36186692b161114360832b20361fbca7f91d107d229d460745998b0e1e9c74c45818d82111408693b5122a46c219bc83d066d15d6344857484a7412412945758d3a28cc2fe45738b12046c2b9456b885a15aa129c26b0d8211148e9915d2a16094ca13953f01ae107469481df00c641fc351958b15b115c6222810d276a4e343ad82db145d091e08782468ad70b54356811b0b12442445888af0cea24942cc451f91d63422241c56b146d117649288ff1fba1b2a1fcc63b17510df62c4811b24fe1662177c48b09122722135c26b13722dea13ec6bf04fa548429f907e84d709ac177837d07f203bc5b843f996020fc60108c6286fb0bbc8ad826b16e10cde20e845c866b164490742eb8b0e2e8213ec41d0d8211143f89521139641fc13e94e10fe61e4c2918197148e47a431b427d8d46273a135c42905de111436089b906fa4cf4a3d91d322ba542c8e8810f025206940dc86a9147602b41d2883d066a26bc2c0826b19da15c41db94a1066e2e7c5d38b8916aa4ba413e83f105d50cde351848b0906158c5aa8b791a4d0cd6015810f062732e4485842916d226ec5d68ba717120b543d3858725de22c445788ad1156147428f88ff12920fe42ba8fc70f820cd419b871706250df64dc89d306fa26e420e844701f22bfc80d879f0fe2531c754830715b62eb45aa816920ea4f8a183d01b01f21e7ca6388290fde107422e86c1088a21544e183e9060e501a414c0f913110c1e07c879f083a0c1c135824f10520b643ae863686fb26e41be89d386562b6a1bec41d15fe26e465c842916d22e9c93286ad0f4e161c466908b12960df475449cf8fe254842dd91772095245683f8521065924363558a3892171aac8034855888a3bec6df890d101207543ce83d123f11fce360907f0a4614842dd87f323d2245481089e3032e274a31bc247139e18dc2e1885481df400497580ef01c627ba177c2ef189a20fc177890b151926362c38a8892170bbc4c689dd18d2162448589e9a6422dc2485cb0100be406c3ec87f118d646cc4858b70931b10743618c2b081a31a43568b7126421a9c580805f0d82529493b8c6b2a761a3c4f98619213224ac1db94ef07ea228c19c890d27ce190c4f486692892306c34589690b8e05fc88a42ef85de26324e8c6bf0846478483f89cb13a1263654a8bef18fd0bbe177898d13d52b3e356858713ed27ae20e89eb1cea1114360825322ba474ca1393e701ae50848a686a300c527ae9d791eb159e018a4c6d32114bd0bbe177932117de2e9a177c2ef083a111c361898d264227ac57f810927ee16bc91d88731b2d27ae4c69321165610a42238cb927ee256457e908b0caa27aa595c98d2642111c65c84a3119e249457e8655295e0c5c5558b178da62c4631f8b98959b31143228c3a931b2b344c6883d29492636566898d162249944678925162e1a3c5f78cde962f249c783498daa4250143c580db131a2c465f78c42959b111c5888063062e20fc355842915992c4620e8acf15fa2bfe41e845c95fb32e475484a315bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c6038883d068e03b436190a511c101c6740807102620d1c07688f501ce10ec19c841d2a421fc44e5848512ce1e4c40e899f0fd61c4c14a879d08de09dc1bb83090651039e47a834701da01c4242813103ba473c1a380ed01b21b0c07992730491036616e812b0a46039c06c42498cda39d2079c5a3014a056c0ae812f01e5089e3558a2883a721eca7587630c65016602c82a71fde09fa09cc587174d02de22188250ffe2062055c6f50dee19ea038ce81068e03b447a927700e21214628864115b501c647a95210f2610744e587f1068e03b4221813100e2207469487eb133e0b7438982950f3a406419440719cea0d1c07686c31222107447a89cb0fe2267c4808c5100e204c40ee91cf088649dc33680ab02722d342b78e72815702dc055413983a60edc47a89010d8619b423f834701da244420e89cb0fe254844cf8c5100e21e4c098822702724d043698929126a3f7c46884510491089e23f869d05164d8438985110fd614fc41391fc82730edc35588f524ee1a74098834701da0ca4166810f0272440c1b285fd22aa16d4342857700121b4c3fb89291fbe23f430682890c32089a0e9c9010d8619b41a380ed1222107447a89cb0fe254844cf8c5100e204c40ee91cf0f26110c93b837901560f9c0e98713169a50d416e8103286e297a144d36314dd02ae055850700520b742919523212d074e16783e705121c4c01482dd286901c63f89521068e03b4221927702620fa40e987250822043c038937d0aea04e413b911d159242fc36989291fbe4d8c5da49118aa223d2480c347090a03b247fc9011d0d23d61a380ed0d8623862428a1891b73c9469f82b71e89065e0cb82712b3d22c63488ad2874356cc1d095b1141a586a457c05f115b018c56b48a98a4e551a44dc4c71f45223e34092bc90a3440ca1b4819938e512a3c1c441026604d418f8cbe8edf353c7818f608aeb0304ab894e888ab07a451340f781ee533a175c441080a1f4c208428f8ede1dc4389413182620a3c300834701da110408693b50f56474c18f841d145d09660cb8c0d06ed077e2c88a488263077c1a380ed23a604c436185af107a017c9988e72847b26cc17586d283bf45741a380ed0d86077c4b386c1051e18042208b532842474c51280010ae9077e11e86c1083a0a3c300834701da474c0ef83e9079e0b7c18f89750f3238a20efd15d026a04cc20e8441165209643c18b5303be56e422a47838d460ce4428942c88ab34748514411880a0cf45158326847b45741a380ed23a604d411e8411051e180422086c308aa3f6440c81df0aeb1e0c34e87f10aea40423c1c783051d2226220916b136e0dca1f3c28b0ede0b3a147c34701da595414783e685df16ec34e96210a420bba42dc323296250fa0dace151c8e3c6c0da8d72851f117c147455991360a12235c2d708324dc21d7c07704d90a3e14783472caa03b2147c28f062d0b862c3859d157d0a3e1a380ed090a018a076d04901d905a62ac8a3e81db03b4082816884932b8c6468b0c82d302641f8805505c203b40b48249158e44dc56a424995a205a6082927715d605a459886012b4244dc21884190d1e26cc7688935034a06cc4688451076e2c3c19c843f292e0a3a0b4c6010d8611ac2768b1481db0b8402a860107e202643618641075e0cac22593ab049220f40b4843101da4ee43478a871fbe2d4446393e282d315c40b4893511a22d049f18b36875f0ebc414c83d275620a21d7cfd500bd0b8604c805507e20ebc170860103ba1dec0d68e1a8f07180413e43af813201541f8885b05c310fc19c841d0c021b0c50c869f2a4234a43c1941305c236dc00b801f03b60ebc488881d1e5a0e740fe43af9c360ce473f83af0f3a18241e888e11ce1216e04c80550c02077457593a11c3520a6010923a8fe7017c96e8b228f231aac3678ed1126a06cc4688b0d209e2bd23bdd54b1625116641f8be0839702b422c405583960152387ccd90c8a3312321c59310b515c63478b4688eb017c573405587e2026402a883d107e2f8423a8bd9247511d69d58c39110e32da117c05f1631015623a809907e20154117857107e244dc5d3457187e2026402a822f172913b68478587266d11d604c83f100aa2d2c117c475045e456c9e2805f166511d623a84ed0ae244dc67146378d1e42642068c488ae34d5461b44ed88364c84031964109da018c47a84310d5e44dca3a8571118e233c7ef8925046e41740d28b2712da4f0464c4571a1f6310a276c8f52b1623d435784ed125241743698587196113b603184310d5e3f7c8478237162a06940d5896d191111d623a8bf6845f4f141174475a64208be8ad806280ab02641f88055062e08bc32a84750ade2b9452f86af2912216c7ef868f150e231c8278b6288eb2b945378afd17c108be04c83f100aa0c5c23a822f030e19544c180db06d610c43578ae5202e2ad49298123223e2a82117c31715ca1954276859d178208bc5408887157508be2bb84310d1e08bc99781230ae108bea41841b030e1a9411780eb27d621844c7863926b62734a1284a9043a14541ef84648ae31abc5729099081a29fa276c6550836061c352822f01b610c43578ae5202e13b488f868f158113b65728a7d110e2a8223ac09907e229bc5f0843997de2fca02ac31707ce1af402a84ed087215bc75484748adf) (ReplayFast.packedGroup 6 0x2c5a124c131068e01c432a90a518a227544948fdf191a15445be422f868e01c40fe94af155507f61b589590da101be4948fdf00dd077e1ef826925ad04c61a3807126422da409881df1752103434780f3036a121408e8b9e83bf0d1c03881c7a5ce2e52079c6af0d9e00bea0b893480230d1c0388011083a00bc079818f214a54843f8942306ea567c1bb8215080217eca7680430e665254a57899f2c0e2042079c34700e24c8452f834700e24c841a380710022107401781311d5203cc5d341b587f22eb207bc0f7189100be19c83d3005d06564938bb881e703cc2178b8881ef18ec622406f80de32da017c0752a3500461a3807100220f740ca8aa702ee0d1c038801107ba0f4c0178655032a323c2179321150e03da0cac34700e24c8452f834700e200bc32a93211d520d1c0389321153e05de1a38071264204c605b8b4a81ef03cc65b402f868e01c400883d307ba02dc18b841d264200bc31c83f9031e54843f8869f043217ec2fc91ff0e6616fc1bb81e30802528c392402f868e01c499083dd062e0f4c1db80f70fe2063c2e483dd07a607941a38e7d1cea37946869463005e386c0b081770bde254c3f040f78d5604c407b8a8703171b3c4948fdf02f7323464740f781ee11444678aa3170504c62b886cf126a23442288b4081ef533464640f38b120464929406fa9a6323a008c0f3016e0d1c0388443043e08847fa817b0316061c20e92b900ea01bc00886bd038e22e407b83a906460022037c1a5088602dc1a380710d8642fc0378485038e04245ce85af01ee3014a1b810f297101be0f18f6f00de55d453c40758672419c86a86a88023078c00880750a3d03d603794fc81e70d1c03880b701e610743618131032a06d43bb80f4836b0d1c038818b0d8606d428288eb1a124df4055836b11fe34520dad11d1cd2516c8ff887b0156594a0cac443042e06540da86bd038e002445c87ab053d06d62218a6b0022539ca88937d0821065622182170e120ea453594330822539a098c34700e24c845aa40f5955616c4ad740f3868e01c419c9067083a43543548f670fd20ce41a3807120ce4354354946708762cf450b8295100e46fa008d11d1cd201d40f1829f0022484205bd655068e01c405b819317aa1b04220957301e61b0c8e981330d5210740ef8195017e02cc55585b1026203d418b8f4b0c7e08ba0cac41d02662f54220885b2a36347420880410fde0dd20c9c20b22b902de1a380712642474c1a38071032607f422086c3026604d435482590386121409881090b5e0dac05b94072af244a43d587a9063e17043898d352a5d02de0988655090a070c09a81330d5206541ef885b04621ffc402824900a2395c05b8a5b091e3c7434089a4816f201430084b9090e02dc0da4259826a0d1c03881330d52064c0ca81fd07be216c20e84410d8609b412c9407063e1e0c69a8407082202ac08485af06d601446de8a130e5a12346088f9d169d09661a3807101e6064c0fe813504da06541ef885b083a50cca7b82eb04ce52743f882591449099e18b86c304ce2aac2d882710c7e3e72138c22f1e95099e28991ff216a2d52124c44106c20d541388a16845f18ec66641fda3a604cc09a8306832b0ce40e083d320ce4e9411081330d51064e1a3807126420d1c03891d3026a04cc35486c10882528420e8193032a0dbc1ba833d0fde28ac1759406832b0d1c03886c10882528420e81df032a099c6c041df86724ec20cac34700e210748e9813502661aa436084412942216c0ca87ef29fe065e7348b54832b11041ff8373197e09c42084193883a474c09a81330d521b0422094a110aa121432a865d0262042452395ab00a2064c138885b0eee104444488050f561d9a0c9c3df06ba197409895ab28c104c6430870481eb527451d8029014e4d7a079c441068e40a4038c0ed00e2047c0bf80f303260412079c071068e03b44628071068e03b40bf82d7049e018c08f9331121a03cc07a819528da260a079c197023e04c445886d112523f7c0798aea832f018c08f8b328327545421a841905ae40220c1ce7f1c42182474e417f82fe047c0ef861482ff01c41a380ed118a01c43618131023e277457281dd1faa060c22595a10a62388a08fc11f02fe20a4038411f823e05fa0c1c44b0cd105fe038834701da017c095c2d702431e7c80585d0823f20f41a388bf01d9039e7f0904e80e301c41a380ed083a039c41e81210672047c221916b020a3734195411f886a047a090c07101ce018c41e90a52b4204c41a380ed0256373404f812082570cac4588aeb0d5e4cc436689291fbe22b4079cc8d1625039e20e807100c604c41a380ed0d86017c07380f308760ce40c1927726a24c0459e916b2b4219a40c9812b02fe0b740148293052e399c40787a1105e1cd475b94651cb20edc1e882a9045e2b720c1c07101e60ce41a380ed0876017c20e82492a421fc459e916b05ba07f43d083d1127a1cd40cb8377030600a414990b515910926038806304f908be355805f15f2018cad081cd08a210344679119124a1a3c3f941cd80be2c72095c0632b42017c23a822f165e1abc215863681e704c4038806303ba039c02f80f3115e1dec57540f380e204c493b80632b42017c0798aeb28b21e44215842f161903ce02f806308ea08bc59786af140618da073c843039a)) (q (ReplayFast.packedGroup 6 0x233c49288c71fbe41840158cdf0b3a07f2017c013031a24cc0c680b70376004c008802f062e06240df8639031e413c54a8311281a2734464825113061f6445188b3153a036c4c781c5043a0edc1ec82e904ae29e20dfc6d30aee062421189cb1556198c188847f281a27340ef85170fce0e3c3c9828f0ee9063605b81bb005e2b043478fcf157d02de0158013037629bc05b818d062e24cc5f68bef1786179c5fa418d884600ac0c68bf517e606245f78983179220ac2219225037e186431c863f17c60c4423f940d2a0a27344c7899d0d0a276a0dfc1891306108c4e583b707722f5c0bb88232af6263a05bc02b002606ec216840d037e06f40c681fd126a234422880b704d507f63479530816f0ee41e28bd7016e2ed20dfc013002200ac0dd842d0d4a2f34211868f081a089c18b86d1211624ac49a83f51146234422881bf236605bc1a492ec837f1f641a5896b183506ee9828012836b1a44321401380262e520bbc1bb1359004e0bb86af0026043c21582391fbe231c8278b6880272e54009801102ee1abc0da8a5116b22acc5b041b5974e413c4638fdf20c2297a09cc6910715004e5ca801302ee04e45ab913716c104e65b88887174d004e0bb80130d5e004409c8b5f16b207f496e41398d5e413c467892525ba2e7a009cb69002206fc09c817716f6004c2f38bac8027413c4638fdf1f9206944678925002218fc0d98ba717122e647e785870c7a168caef8012827305dc0da813903fa1b4c2c38b6083fb102c19b4139805e04e436941b580222cfc4678925036a1b4a0e1c02b177d07060158be0837f2e545b48177005e06fc5d08ea91f9d06fe017868f1f9e2e9a0dac58716ed064e21f83b4831b00ac0088bcc82ef00ac5a54055a35e0682015c05500563f4a06ac8bd14bd015643a805500561b042228177038603520bbd31902ee51f206ac2290b3a063402a8229005606d400886c3037e064c0fe847f01aa4e94a9f94b72206070440e949f207a21742908a00838311142c0823f1026091206ac1c12ace5434a1980d483fb1b0c2d88b111e95064e0c991d30cc652dc2d88850837f06fc8ae41df94c6415a0dfc1fd031a241c02a869d088a1b040e081bf03725434a1981df0d1247f497b824908fe144c8e98133219509260c686c100aa1a740e094332a1a06fc0fe81b903be1a248fe844525ee241c01586c30b62360417e8b9883fb063402a802b002245748e98133120e070451d9433091607f2122d5eb102e527a121d49f20ad08fea8695651a5d08be0e08c06845300ac52f40d58d3a111436090ef284e47f43ad80d5021907f622286c10d86064c33194a10b623a1c3bc8f871fd5063602a802b00221b0c0c641df8d3a1a2c29186c4831b4ed4a0384450d824574a3d81b9031a509c8ab834501a906369da94070d3a36043d587a9031a122c4ce882b281a17f440b85b114c5070e32b85bb0d7e070c31791490ec241fc290899d29c257ac52d9177213a0fec807418f8c7e2ac206ac523048a51f406a86352a7900ae02a823f03be51ecb2a91d3021e45740948a3b0056063a0efd33f025a04a44e081c30cae4fec2dd8a6880ab26e402a41c782ee110498086a71462108c9e782dd18da101a0bbc22902ee06e46ab8a3a82ef1104305824302f23fb43428a8e80ab01545d440d9802230ba02ac0d927aa01545ca40b7901204c202ac0b70132015452f868f1552102c49a88d102ed02de02a868f01b2474c0e18a5f016e071c56f8450838f0edc863812e816f00445ac8b77016e10343568927211624d421388d116e611441db90c6836b21d418b40d981b2063e43a8b9481b301542238317136624d446880d90132102c0bbc4a316e1036602a8447062e26cc49a88d1125616dc34780d912c6015422383170d5611a446085190d822e9c5c48b550a360704a228b9f02621a8c856413187b24c5202acba910ea4cf400e868f2caa0264a3d805516ca2e145d18b91081e109c2c3908a80ab474c094915d14764cf4087947b2caa18ec02a412f87722e2206cc01116f502de529858916ed0156015871716d500ae015831316e100763558b1a802301541a38071277600741a3801101322d2a00ec34700e201549dd80b72a421e2c3f8841d00220074218818f172a2da416a9265081a1134463887904aa539205bc55100ab0d1c008809900aa01c49908b4a80ab0d1c008801d00e202dc99080550d1e2a1c5b19265118e3f7c8478ba080ab0d1c00880550c0201c499081b5016e007421886ab26da1b3c091893511a203649328b8c81b30d1c00880550c0201c499081b5003a10c49b6812316c102de1a3913b00e100460bb834700e204c44ea81c7085602dc0ef834700e204c400893bb031e1a7c20e87f12a42036431c866316d243ec46789250da6165c5cb40d9888617ec2fc91ff0e661a142de959f06ee28ac41d950d0fa61e8481280d9126204bc68e41c7868e01c409893bb038d077e1a38071026200441ef818f0fe254849e4837929920ffc200833d067609a4515931313c22db205bc34700e219540984011868e01c4098801107be4f243f8818f07fe07f40ef94050802429405b899f2a4507f609890a50fe21abc1a38071031e00441ef93c929920ffc200826903fa24a41248fdf085608e44cf949883fb0d1c0388655214a31440fe822f295e) (ReplayFast.packedGroup 6 0xac00e802300de001416b824f12b1008e002802300df06145b8402388561abc20582d704de093c0978335250d007600e8691004601bc5a18191066a2e6c8e987a7021e19c2037c02b00de2d2a00ec02b0376008c205812923a64cf4a3d810f003906ee0158023081604a4015806f173d04a659d8acf168901be1a3806e804700140118b4a805700ac0dd812907e228145d3412996f604a400241bb800a2e7c21080f90f3e407c1f8818582622e9a015c00500562d2a094c4430252521c2e8909b0f361ed4802401d803a04bc2058b712172231c822818480eb0f4c03a4059806201620d8c6ad0ae5065e21d9310832b1014209418f8e020dc20c6c6b521bd062620f89bc81c7005c071417799ce51e209dc639027504c641f9136825b4cc4178412981e211aa08fc1e5023d03b61a380ec80e30d1c038405f83ca017a010c5290041047641f89f6822713e484640f78ec252b2079c4091065038e00f91d681b3210487a40b7907e1c4204dc037065d01be002879f01f21a8c210901f203601bca3d91d322ba4744094812d037228ec4e088a7091602b4028824304c64884106819680df48dc2229343267a51ec36087ad20ee20ea015c0230131009683490b480270f8481a93010d4e210c95c86c725aa084c1079343149a506c23185168017250c0d04005a092002c61c809b01b20044002800b002600ac03785c903ca1a443578aa718e60dac07086d10f1e24ac4978025114621b438182ed029a05440898b868137002c0e0402b8026002c002802b17c232bc357920b154e164c368892b11e232bc070920b016d01be06c800b000a004c0158be1154e0dac070878f249e0056a008cb68027004c45a80150026002c00295870136563a00ac013116a0364005800500264c0481a816f01b601bc04d8cbd002a3292037c013000a0364005920b005601bc367892b11e2242481a80db260205bc6608cbd0b6e17543ec8837183503660058005195d02de3c792d3196d01be35586af17b900962c8939325b9002e079806f004a1abc0058691016e038c06c840b0d2210ac3578929126a3f7c4688fc904724da40d2810f150630cc1db83c50c862ff4a238c2a816f1a440378025001602da079c00b000a30f2071c6910d5e258c467892501b34f0c368859314fd02de0088a7b1f4230b2037c013004a10ac357800b000a00443e288b5260240d494480a1187a1a44037840b016e026c566870b076e0f141dc8bfd263630ca05bc40b014210ac35786c301ee4cbc768870b021e06941db83c502b6087c5fe86670a0a4a32037c00b01b100960e1800b801602dc037400b801601bc015802481bb07247fb400b802601bc348800b081a001400887c5116a4c0481a816f01b64a2406e809b01c603cc129858d0af6331a079c01501e64da446789252786332a079c3c51fd64c7460b40e39902005463a40dd80264c0481a800b01b605bc45a806f000a00ac04d8bf5002a2f8a04dd301206a4a24050935101c64fac0bc88b523ca1974a12930f0952143c2898fcd08ca0af467940158d2216342398645013624ac36586790cee005204dc8f112124b82037c00500260374037809b0312260c06d842b1572037e9658cd4813701bc06e800528b22ae47d08cd480df037400880130f8a002c00288b526024d4481a80e325124fac05091e508561abc20681e518f601bc10f83b725e64da446388cf1fbe249411c810f01be1a3c04d870f284a12a46798513100a0af4231409b9cb2345c74986d304ae134c04d40df8e161b44387857727c101be31c806e81bb00140158bea816f1a440b1402f8d564b72005c013116a002c206802f0d220472017c00b000a336c002802f00df5164079402f8c763362005c02b17ee00ac009800517d656945f286ab0d9e24d4468802b00221f140058025a67629ba005d301206a4a245e6846912c62ed498e8bd6800b009461c802b037600940028013001624cc553859d03fa32f2005c00503760c5c01280130056108c5f08aa7001606244c180db13964ad42ce86d3202e32dc6528c5f0c72537ca82882b191e1a149128e288017561c2b04005805e00140128013005600445f0859d037a108c497894b00de10fc6df88090f461f0c3e0878b201e1f6419286fb02620cc4497886d125622cc6398cb7181e103c6d98257056e0d42002c1bb062e24a47ef80b7191a00bc3559489002624bc43680250b3a00140c4898301b6108ca00814d18ae3224087882b02ee522c4c74005804a06ec01795870b3a0c5c05b8013002214a4355892f10da24ac4848929208a31cc5038cb7197a0464a008db30d1e16dcac280db01ba037c00281b11186260c005884f0a3a05bc46a85d50ba61f743ed847912421e9424d40b7805600945f0402f804a06ec5534025802600bc01280b7031a065421586af03760044617840b2956113c4638fdf031d06560df8928831b00bc0e14025805e063401580b7004a06520dfcfdf20c2310a012c011037e502401288c6837f102c61740258d5e3f7c830859d004a30fa0cacbbb0d1e06520c6c0b7005e00ac4948bbf1fbe41840178c42816f00bc0dd8a82805f06ec009840d016e1abc017904f2956231c4678fdf124a06340c7d0610a7218e40c484231266272c18b8c8d0c7e32746348ccb087e20ac41193fd2a09063605b802f209e))) (q (q (ReplayFast.packedGroup 6 0x317c0dd8c8f25220ccc3c48353035e1f646608c1b02e240fa0ddc6c12092018c0b9802100be1674369892d0106080c607892f1296108c0828c1b0fb229c41148cc0820b1e2c3cc87930f821e8c714407fa092018c0f28021154e042c61c859d2b161b4c4978cbd02e624b40418203129624a4455868f00fe32dc08d87a70b32041418a856b0f861e341414015954e2f8481a80db0029042e01080631faa017a031c02100c6007456d802100c602de98280fe80c700840dd823f021602dc03186c1037607043cf84211396406c3f38a5f0b3a1f641a3802115b62e9c5f78b71132e4fbc515822f133a501c71493a527a61fdc0978b89021e2d541c489a1054e21620e0c1bb0239018e0dd8021047e41245ca840b00c60c5c4ac8021037e24d446889630946070205bd049004206ec5ca823f13ba297c355840b1d52008405b859d0852109c368893511a2070622883b7078a2dc45c4820116a906ee4dc810b8042042c0dd823f13ba1aac2058021110a297a0ddc10b023b41245ca410b83820084121810b1faa00145758a4f206a10ac06d92cb1659042e0e0824302160dac4fa8423048a04743488b2517d6062421580db01bd04761b5904900c60c5c355840b004206fc7d5811d016e24d45e4842711a22f5c22883b7078a06ec5da4245a092018c18b86ab081600845378ab908561a448454243884641240108b1d154e2f8400281890d5e25cc06d8caf25ba07fe497886d0029070601081ff03822b9411fc00515b5070682481ff172a102c75483170d5607020ffc23f004207fc205824313ba00145758a4f16621abc215859d1585090e1708021048600145758b310d1e3eaa121c6ab0042406c4eb94510fb205bc8d98ac117ea0a747f241ffa09200845538be1197a07fc2ce868f13ae54720e0cb4b0382297a11fd04900c60c5ca2c836b037e24a40e8840b28b200847d595a528b2008488c8beb17ea1c1c5f9410b8042001457c8aeb149e042c59241d1a8b241240318317037e24a46578cbd0e0e32da0d8c6c10b7641fc42e85210a4647a41779407232257b43ae899c822b1a7c36189b50f4e045406d81b108fe260c28c855a829b036c07581d1029908766df8287043a1ea41668341051d08b60ea8efb021e215a07ec0db01fa03ac123814c8453103c010859d0da624bc4a5892b116611140ea8efb101236fc37d9315021e1e8c19883b7266a1f041738350844f1a3c205802113e61c2c49583f31166555a10ec44310121bec6df419390460a4c81387d70325080613281ba838b0f6454c935d038a4c9a0ffd04903fe00840028ae32b1640d42ce80db08ae4cd20ffc021148a299c002897313ae2b94ac38a8509da2a82031c02100c62b9400241fd9f4232720efcb691696119c5d341cd8c82070e30c8a5e838310ac05b408980421904369892911fa1aac1de81af183a02220dfc6ab00420dac36841bbaa660a1c236417f804200440028af3160a2b844fc8a428273048c08b8a58822b00843d389b503621f0406d85190f16527c345407f804201fc08a932a81c3063453740ab853a420a010c1c10042116c41e94a508b1008622d81bf0b3a20fc22d80ab24761a4441e80e10376429401081bf02fe08c40e0932525aa061c3f789830272070c57282f72b0e1f541f88443143e548a09cc45b01c206ec41e93250fd24b5491d841d037e0b8c4fc8dcd013e581c1f882df2ad23e64af040ab907e116c07081bb083a20f4351881f0fd202ac9d590a5004206fc0bf940b030e260c06d901707e212144b78a2b062e561caf087f70272323a0e1c45b187106ee41f8c7283671a443478c7683231d641d841118b5e145a082c08f0c920df2044c1af0c821aac3668105125224b4088808883131a84ab54139885e06cc4268ee481c320f48248b5b107a04e4221904903820d1c010903501b6038416b83d50311038641e883f196e06fc2ce92d50f16116461c80e1297e48ec0c8802a81c31a4407081ba83231f140df8459107a32dc08c8443264a4b5439884230d92064440e87f52bc22f148438c0f29f648e418e8dc28273412422c883f0272317a0e0d049281506fe010822c832320f484a80210d861b24ad0819083774ffca29940083234c9496a8731212a1b243c9881d0fea19a443b8341210e1bec91c846f21fa3764a0d8982831b2a345418887157d022645b88fd01060e34306860f191608042dc8089227d058e9828162830b544c34541718f321e4c8f44163a52e1a3209fc88716d100868248021281504e665b883d140a221c91d93ab187104163558170804307fc9828021252e4c1441e868c804348ec0108104825b03e43cf8421203d04a65a588e9172903fe824801d039a04a407f842b003a01c4357806300be04b45828b090d22164496e816324a624a4579810f1fbe006c6468b02825b007402f8b25003a017c096869101fe00740388129081610ac357805f24a61b440878929126a3f7c4688fc926d206941db83c5252209bca23904f15d904a607f801d00e2017c09483f1160a04e4583412981fe017c00e812915f604c45904129881603fc357805f003a1a4409f8b0081ff007409489b9003a03fa09fc591023904a602f8aea81ff017c56d406faad21ea409f402b885e10ac647401da092001494b801c80472e3462a80ff0f4e19d40c6401d972a) (ReplayFast.packedGroup 6 0x102c359802f000a49ac41e94aa805f00145624023800a330a008c011002b105495040118022001447d8cc28023004441e801525aa40d48fa8415260234c40ec4015802220f400a8347004340d445a932525aa1cc435386b926064d0c91b87f523e642ac2588026802b00149358aa48023004400a801da546007200ac8b5002a449487c9302802b00143588bdf195a2a9462e8cbb0232146c2db8693123e477a008c011002a0076421868c802b004400a88410d1900560028cb48023004409e92a3000a32d453988411ba500469518aa6800b0054011800500420044221948700e2018c00e89dd05ae106401791c7286a017c0958075126a23440108b89277a2d52017c021000a004403880150046110ca438063209200744ee8ae5005e01fc4d98075089608f487f95a51d523e8466f407f8042004482480710112110ca43806305ae048403f408985ae1064221943500bd00be010801100e200744ee86ab1faa061c853898301b601fc0df92dd005e52f4a0e80de80ff00840088071003a277449489351fbe234403f8c8d1dd501fe49a88d112523f7c0108071003a3bac03f8691297a4184649407f804207f454e407592b206fa00ac00500460084008801500e2471c08e405f883209849e9927927ad005602f8023000a00840088443290e01c40319049003a2774572801508962f843558021150e561c0c540158042001400880712092007402f80230886521c03189dd002a1aac01092dd1715018e20c83d321aa01d419c91ed20ce149202fc0050042004401188c500e2412400e8fd513ba517c0df801592523f7c0bd8be0800b017c00a89b9179a0014011802101fe04b400e8063002a1abc2158c2f161631fc206904f226a161c7d588c7119a31c43478fdf129632049dc809719050016002805f802a2dea002d0490046017c4eb87c5004200142118063002a1b0c05b859d00fe2f3463f86ad01320c5c4e88b0b19021a3c4f98a3d125224bc9488939208a21b40444099802a0084002859d18fe1ab4360842320922c2c9db8641125224ac497861911fa2424436894b25220414085900f19021f64347849f2646554c0f4848310e101fe00a842b206a036c9658c7e80bf00545bd802100be0054585801513722f3421180990312036c031842b00fe4b2c05bc015152902664dc8063002a06cc5e68015004231fc7d08a9481133bec0ea822d021e19bc0a7807d0439018e824801518e5008e00a802100c60074076809900462f3203fc01518fd008e010802300c600740768015016e0fc2031c015013201fc08f8bcd0d5e01fc08f802100be008c00a83f100c60224a55840d185d022603f8023002a047c1f88131152501fe00a807f00460fc404c8439011100be010802f17d5022600a807f013229ba03fc01507e2008c03f8063011101fe357802100220014579845d1485018e011801507e202dc4ee802100fe112c52f83f900c6158205bc13118fd02260118015011202641f8817f08421abc2148021016e52f408b8ecf076e25649639458816f1a443578b05152206cc5ba81170b3a16a406d81888113005404c83f102fe277401181bf002a0fc421486af12523f7c11c809902fe277484793f9011203b409c89291fbe277464693f901a22a72044c0151525008e00a90490042008c00e80ed18e5008e00a90490046047c63940639102515a011c063002a0fc404c9049004202240118b40811300548248c7300ff00847ea801080c700541f880992092018c0108b4114ae06d45c54063802a026412181d0802b018c05b8089078e005403f8ba70b0e008402f8451119e24949db86d3175a18e40d8407f8042018c05b8089078e102c00a904900fe3f4422888cf124a2d2c5d68ba7145a4bcc35e85871712069436988090c72451a05bc0151d52018c04483c7004228f45d34089823a005600a8021016d01fe0108128802b018c824801500fe2e541e3802100be022418b89dd14be186431c81b103bd02261e381cc80ff018c00a807f078e2ea432381c280ff047400ad04900fe0084031805f002a0f1c04489d1062e190430c8abf2b8e4efa044c4230042018c02f807f1396478400a83c7209240d487480eb0052022430c86390c820c5c35e907f204214848f440898042018c02f807f23c240d4075842321d200a47ea89cb002a0f1c2058a6f0d5e28b476792f3153a043c0d28193031901fe0318015078e102c010805f08461a8c0f28347209201fc08a8445011218642ce86390c8e339c6c58451118e23244669475208a22cc43686ad045a03f464f83e513060ccc213816f2aae0d3c42487d905a60b9460d874d0a7e368208ac063002a01fc1e381e501121864aca8d8b08ce51d2044c02115822afc3478a3c80ff0f1c010805f0d862b9480d945102ee242c3ec816f0c32089c56040158042018c02f842303ca0d1c8248aa70b3a005403f86c113a232dcac1831712161b4c494892f125a411447e886d1296020c08a8c5f0216323c94881af0302260c41580db280e4cd43fb80890ada183a085d1e126a60534099813523dd01fe211802100be272c8248aa70b3a2f8481a80db202e317c03f83910da63294ac1886929c101fe82481fe802b4124553802100c6017c0858c39081e16740f283472b1632f43698173125624bc49688b310da252c041801500fe)) (q (ReplayFast.packedGroup 6 0x2e6208bc11718c2036c221941e822f324406d8117193620f40934233878e217a009d2a7260e004a117c4932bee1242065c15b0195067e958819f1fe108a61148233045e08f46b2426985a24b2416442679c3e079c6f54265886a49ea131cf5d0f663d7a130c69900090966038955900e9095e21d87e284a7094c90942558e9646b20b9c1731751094e471804d1fcd093e2478f1d1d19092636e914c848f1cfc3a187451e1d05ee2e6817a817b168c05e424587a2583a121cf7304863e143de8f8284873dcc12187b71f01090e3d98f72847f1e142af423d846613146ba423985860a6a119c229045e136c2618d66845f137c26e889a845b28041d6422994aa3e7427084cb1f3d061e2638186844f3ab43d98ebe843b13d48a242138d020be20f9c1f3181d081e896900d0929080e1f490d307d5080621f842483b307647c38961143507fe7138d1b03ce37c20fed221184107de1e583c3191d07ce1e583c11811077e39b928a83a31dac0e841d99f0e076426984bb1acd07666af84c71f1507564a691c3004d074660c8bb5183e281460041cda58212447f8900e838f1a0c48241c5a42a4bf20e1c0a1015a055c0aa949b0395070635c840305ae0b6c41c9250837f1ae44fe41bd8d6e196c50841bb8d3245820dcc699229506d6b2a83a4836345744209125276a187c0d841b3a60616940bb41b1a3a6111493886bb0d321bf49818841224a443c2d2940f0cd6544c3bf84e2835f14ec8cd917c8347449498185a70cd5064e0d5830c831b1bc467f81f31bc105360c6812c82570634096814d0256012602480e882574afc0338317002204aa0a6c07f0299063601183c700ea062e0338189800a00ba0c3c567027101464d780290606498c02841818a06010c24a417f83ee04ea0bdc4d52076234a0bcc51b0d2611cc2bc943c80f716ec34c86b7137e19cc3458781130e47a41c380270eba15fa002c00500f505de00282f082e30014473414d800a538a09dc00511ad04e6002859e826b00143254133800a193a098c0050ca104b60028b348257001452e4129800a3392093c3c1035610ac08b82328243197c2fd411f8d721bb479086ea823b1a6c8008020822b2014a62411188864942085c72f057503f61fd920280cf001403340f7800a3322074c005175d03460a180d100220f7c093818718ca0cec97590e301d24d749f580a7042d03b634b913281d701cc8ea40df800a108403d930908421a644208821103e1e549a181a322de009a04cc6b512b50086010804981be01240088c6526020844102882f01fa042a024c049260205e406f882f206a03440088c65215e026460d91270ef24cf435e87570eb2581c00481bd218a263a04cc0df009222d49a1912680930044632865d260205e445a80df105e40d435380d1267a1af40758c1b0092081c77c90e1057a03b492e919f065216bc04c40ed9836151c4ec40498022319432e930102f24d4445a90350d4e087c98781bd01a624f4b1085af0c460122075c6bd246e1fd48f490ab284a034c4c7852681bf4c0406f8213116a03ac2f983ed01b5037e98080df042222d407585f302f240d408a80a7131e00bc07b80da81bf001445a80eb0be603443e2801118ca037c10f81c9037a538c16881110b5603b206fc01118ca0344980817901d622d42f993510f8a40d435383c901be0444609861701a600a403c8d21012d0446002911d182903ae0088c650cba4c040bc88b5206a1af4075820f023a12a44c791e50221047628a84610a2503ae0088c650cba4c040bc9351116a40d498780d301d649648f28115017e087c3118512822b037c736410f8a9a48fa085d1270ef221fa082ca15027604141ed84d31f35041626f8aac80c7001403140ff9a763c9c0a58d9081fb02fc87040f78b66166c53040ed942a04ec7bf84d91ed5037e00283ba81b7001466840d1802600444cc8c6481972ba4017409995d2026204ece6d1cba386c73b83ed1a4a39f204cc00515162adc53693971579004e0088c650026277c20f869b21c63f547e5906325fa1adc32d8ecb2aaa005c0088c650b5a149ca1284a9015203dc289882f23f9004e01780b70026275c0088c650d7a22d4aaa809d18361e6c04c409d883e027405b880f0f9e1fd41328194813347a40048a2b206a17040748814802700140098005004600bc81a80db0022319499e9471013252a45e34099800a00bc011801118ca1af499e903501b63f5406594e308a202644668be925522fc2065c005260205e481a935d0d4e00446328809087e50940e285632c0239da05bc00524d5026608b8cd310dd00760028ca280230044983807e802300840028c85000a0044009c83d00c50046002801127b6180400e86a523924ae442186c70026084c107926b25fe4d0c2578d69155d025e0028c2880e300146254011802201c48e381c6811300145fc4071805e008c0028bf9000a102c935883d0d664fd46724011802202249838c4d01121804038809701124c1c00880cb1799025e044930700222a52044c01100ea01fe0028067158901d60028c8480e345740dc844523a61a6c35d947d284e4c6406b868b25c6220c2e3401193720042031d26b1589017e0028c6e8023004402f8063000a102c5e38a8b0d6649ac41e8fe50232319a02fc05f00c70d1c010c8410041017e002801117f2) (q (ReplayFast.packedGroup 6 0x5da06bc0790052426c06b802f00a21a2a072c16521b607c412140df8eca01e402780b1008a178482a9069003e13949b282b913164144068802902820cfca4240d1819e035c345805102ba00ba022d36505721d944c5906909ce11fc02240b1a0d211fc273936505721d944c585f10089007e83484e50eca262c00f9436809735046a287b71a91007e00f814326ca013c3b280790e76012c067802901620344a2080df230214bc82a40df8b861714075936681a3013c9b2801f009602c42aa8079019e040443e91068163050c0bb90f701a24392051d0f30f6e1ef47b140518eca01e435b905480971d944c5906909ca2ba200fd365057239b483484e50eca262c574906909ce007c0fc8e74803f007c83484e50eca262ca1b401fa0d2139c9b282b90eca262c0f08f6d219233fa00dc00504c20a1c2d3801f0036451435b92b7000a0a1c2d3801f003612cc37a8701228a01b40ab85a504c2108437186170cb6194c40f92930fea3fec80980c68037108400282870b4a169c00f80db04c2012c31c86e31042207c3c587d9003602e432d866100a2028c3b58c270b6e308a051c76b184630640bc8c1e80a3012c143801f003602e4146401b88420984143800500961b8c40f86d7003e055c2d385a5254e006c2f6952901c9006e210828704c2001402586e3103e007c2d286d70036176c4fd82c102ae20843ca80a30b4e02c406d92b1000a0a1c025801b0dc6429416689a92521006e2108261000a0a1c2d2801f02ae012c36b86e3103e20843ca80a300a2169c06d80df0cd6006c0b380f102a60edc6dd81d081e305dc0788def03d238920b3c005050e1694130842100961b8c41087950dae4c7c00f805113525402078c0f10582100c19684171d81054e2d286d70b4e055c05186e301e20704160401b800a0a1c2d282610842012c37188210f2a1b5c2d380df003e055c40f80a302aa0b3406d82d700360b0480981f3033d03c60cf80da80a309842108287000a012c37188210f2a207c36b85a50b4e007c0ab8155059a036c1cc8241080610f410582ff0582486c89e901300a2194c948819e80a30144a1088a881cb00fc0ce80c68163010c0ef405180d253d482c81da803f001400f9124808b08840f08176803f011400f8005050e169413084210dc61b5c410881f0f2a07f434585e5215643342e38167042e06340bb4045803e001414385a5254e098421086b700961b8c32d86531042207c0bb8795263e07f4124818d112a066c078804505fe100c6c4404ba24a001200fc00504c2108414d80050d72007a022c04b0162011200fc05102a603943f8818f000a0a1c2d385a5254e098421089fb228617dc0ca8795101e49bc3458527001e007c0cc419584c2001421088411041054e00282870b4a0984210879b0e72208418086db13f503961308005050e169c21085a5049e063c07286b702a64d0c1b482450551054e06d8773095e0e82072c261000a0a1c2d28051031e27ec34586e9000a0a1c2d28421101e0c1418080e506ce48dc2934051800a0a1c2d385a50d0a1a2402885df12f101460288287000a063c2d382a880a30144143800504c2108416787cd031e0b342d385a520d209ac3fa9237032a054a135c5bb0bc60916717821904d5065613083f72aed054e83487cd0d0a0f8c1f581950fca100c0a9826f1c5e178c10c41538d1245fc31183b480a30a1c002826108420b3c3e68685031e169c06d85a50fe225dc1ac836906ce1fbc180830308060b6416d81531aa20e641228777074209bc256931f00a109161ef824502ee07ac0ee862313090b3e342818f000a098440786e8831f001414385a504c2108437186d710421e540fe818f0d1507f64e2852701ae05620c7c005050e1b8c0e08261084220842d285e9059a169c06d85db0f9a037c93c8367031e0b3c32d937f03aa07f2167c66b0406184caf9917a859b49f400242c182ae0b0417f4287a6060012057d34320e1028e2858777050e02bc05182ff13464a4c98f85e50cd506760ce95c113f6404a162c3a31cdd07c60f881f903da38da15dc50f0553261406d429f8eca1d640ec429d803e00640a040b181e241f4058429b9082207a082c1050a2e036a14bc58f01b50a2e1458f26851f3b7c6a482a71dfd0a2e3db8f2e83bf424c0ef84928513193491a853d20fd0a1e162877681f7036c07d8e9a850720f405b818884fb1ccc85e41f796a642c20f9c1f303ee0efc58e41f383e62bc2049c09301b508a628a822901b509c661080da83b314440ec80da844f0e8406d41d788e6036a0d1c8dd004103ce3dd8e76813f210496a93d90e62507c21f86990d721e84b03809f01e620cc309950c82c71e2c3d78226822f075c31640db81b6210408b94a51731045e5f1827d034609c46528163022d068e42080da82c72f8c13e8cc501b6058c61d8a0b088631845028cca82c70b8c06d869904fa2f8c35c82831732483404f86e9004e03cc309816303450a0e20680db24de429458f8c75078e217c9348cce84fb036c8d1827d163e2f8c5588ccb04e232948308fdf118e10ac06d8841275630ec23393c718ea23cc8d2427d84e2036c08e8b9884e324dc06d4117822e2ac2137d073002e00646f3426b83d605da0c6c6f108aa063211ec6870dd1045e5cc823d01b6111c0a1811d022e05da11ec0db27d2) (ReplayFast.packedGroup 6 0x88691f897b02b9045e08b865b03920f4c110821e836308e437082410361045e08b80e8829b098c0a68e9502fa3a820a6c1bb032a3a3a08bc6a10d364c84337867f0d0220246df81170c6101fe9a2933d08be053403f901481ef00bc2d880f71d0d09b61d788f904d909ae79f8f49031a353a131ce9d1d22061c75642598dc614ca12bc937025909562d28a6502b509263e5954480b30d3402c416181920582112c613286507be1fd918c83d739d43018e708343243c14c417583b634420b0c77704e105163bb81fc8247048c6d68dab0302369a091c1231b4a061c6d44123833a076c6d1405f81a6017a04acead03be3a42047d4330ef101c61ad81a0806307f40269194803b0954aee860104aa023c12c87571c9e41c4915800d003a569c0188d3d1a0600ec0388cfb03d617340b08175026901c63ab877300621d5c838800d2b4e34f439390691a5a48ac68180170dee1cac6a585cb012a017c0918d4d00e245fc0f282252a51048e2e583850e9e1f248f38957129e1f7a04acd471ffe33bc1738c4480631d5c838800d2b4e41a4915860109de07a479c8e331b923bcc01881ef054e1de437b872b1e76173c6ff80711b26096c446802c80e31884313875720e2006400b805f22fe49642a7817707be1dda02fc5410a4d00c60188f391c663bcc79e8721054e0e143a791671132227483c892304ba479c3fd83471e761f1c8b2401d84aa1d5c838805320d248ac04784ef04b234340f4805f2aba23b4038895d1c663724779801d1e7901c647685c90c020c0c09180711c9e00c41738dcf1dfa3b0c71c8145054e07bc04a90cf22cd048e6c68d8f1b3e360c8b381ef0492227202fc25504b234343ab9071001a005c834922b1c9e45cc0f480310b92180479c8e331de61c840f7805f054e05dc09a932d122e41e412d90b32736364a02fc5bb2bd61cac3bc401d870a04a4044801d0246095c02f408f811e1cb49bc825484c3228448e4259a13e0952047c2590372023c69e42599a8207a47994255831e39c40cf81811a7a095493184fb0a964a049d393cb1a9a180c00d85b313ca2eb212ace71033e063c7278d47033e060469e895d19de1cb48918d490e921de43b987771a9a1d6415186031a5a096c032888b112e42dc2528280831f063c6a0819f1e81063e0c781b91a7d093e43381328493246409a41f1826240e40f842458d6e41fa11ec4b5076108ce8b383850bfd04e64818138836b003424a41b19d2a08f475b41a5a892478c2af40118d36004494a8c64830b21049d5412fa2ba04349da91d301be061204fd3030b4e027c0d88b4b013e2e9c04f8245013e006c5b4801b10821ae47f4809f04922e7c34c88410d721ba404f8fe9003632e435a93030b4e1e3c5b88443261202c41fe8b7b025e06945d481d70d26114a0d2c66124d205dc1198bac825f10ac47788f71fbe234411b934f089206945aa83b7220204ba0d8c841036a06c2124c887140a30f204fc01b1082437447d809e848b24dc5ca42438f321ce440d422da16a2fea0fec22d03f9090612081bb03b63aaa120ce9302ca3a4211ec08f1d5908ee0f08a7884733af474d81db1d8108b6116819d03b63a3a116ce9f030e3a4a110c681242a499cb154097812e085489242178d6e1bb488884f1294d081e341823c83fb3cdc7a281811eb1025e0fe83d307ae00140178209012e008c03a915d011210ac9a788c71fbe418409441fd831207f41ee92a323f6096404b41fd80ce0f8a09cc4b9027104ce25c813283f312e423d41f1897211da098c4b90261036e25c84a08117022c06d41e989ae036a0f0c76b01b5077e26c80da83b7135406d40918122036a0e8c58501b5073e2c180da838b166c06d41c189a6036a0ddc4d101b5021e04380da8373137406d41a3899a036a0cfc4cb01b5067626480da8333131c06d4195898a036a0c7c4c301b5063626080da830f12fc06d4181897a036a0bec4bb01b505e627080da82cf137c06d416589b6036a0a9c28b1e55052632d81c4828310fc1164115a7be068a03dc84100f5042e0a4818682034c2c11c40f183ca445a075c4470041017602e825481cb1d6408540df8c4a1f4206bc72d030103460dc818a819f06ec0c540bd8d7a0452058c49d0315023e26780da80f320848b8881a808b314497c8316803f023c06d40018002007c83484e50eca262c03c815b005d0006027906909ca08ec02283230002028a03cc73b009e01e483484e50eca002482a40a3a1e6028c13140098dde081a000c765234e000491e85530a86011418d83210646007c027873b0eca03448bf80090d0a035c058827b05f60d0a058c33b06b64bea022c001247a007c9b282b9009e41a43b2873b20a202c402280cf0a8646ac8bf80bd0d7e4684345829104f502f600080cf027a29349b29069017a48f2067c73b26ca41a400f8001247a02c402284e509ce1d948d390510eca033c44792c30abe18c42908802819f01e406782a10281011634b8555008902c682887650162073c8d340b1809e000491e801f20d213949b2876500f200a406780b12372469c068c6230c5245da058c697008b02f40174001803e013c83484e50eca262c05880450bc2037c068800081bf01142f080b1009e41a423f801f09ca139c9b282b90e761d944c5823b01be0c8c190831b06b609ec06b817d01ca))))) (q (q (q (ReplayFast.packedGroup 6 0x8c4c88157136241a425983930036014ca838d85060608b20a8c1511e6a077c6a1415182f205d200dc01b2c0d052635c80228287008c3af869713e208fc38941398366008a06dc5650e92036a096cd3f1a5a01943a882848257008c34b875322da1b543d641298dea125208fc93f0ed903c6078835e822f4abc01140f7823e008a075c1c5052e2ae2074c513044d038e49d876c81bb2874011406f888601ba05bc5a302ba03e4a21408980d6408a03fc18f1a8606647a140759a823d2c0bc818f2bba3d32033cef3054e34f2011c023031100be0bc8f448047008c42180b68047008c017812d0286062c07580e880c7007c0e28150805f07cc82480670286018c0178c510506022401188e900e900be01780890286314c0a1807e805f050c03182311086050c0174099840a0682017c12b050600bc0118089013204a206dc13901b501ce2e1962a809305e40b28d40802735147a681b91eb10016009800501ee47dc1fe92f48027425402481c90d6e196c370801300e6045c6209391253258ac01f92bf0d12015408a810f019607f2039c013212a0124370865b0392087c06e821907a60f5c3bb8021141255fc0a4865b04321adcb1582270d1208ac02a40139412196c35b92cd039201cc10c884b002501ce84a80490dc2196c35b81c9022e4afc0aa80ad18824e44b1586890b86015407181ca80270724065865b0d6e4b3410f8219044e0f4c1eb81492afe01cc009815922d24f920a4d1bb1b7d032e3bb83d9003a0522024d0950196196c0c8800587a60f5c00280488323032c32d884301ef001407b4149844a06443b940cba0b607240658c41022f0f6404b40cb839241a408b8a97029208640e681050eae032a0e6c04d1412073208bc80b20e2045c065d12f0195045e0e491bd25fa44b410c81172afd08963bb801d0ef103de09580f681cf10ac073823683db081c3bb801d08861de40f68832840f269c00e87768163111405841f3937203a20f6c75324ad070e0f98e6c818f067c0ce81811a1a39dc8e58e6e80bb1d4c02cc777003a1dca029c4b30dea451403680411ff209e4063884110c2196c10381c2803b0904112872d0ee209ac02c872f0482089472b801d0e5a1ca439587710dea0a8c0298f751f2a3ee4789803b244e222c44b81ed096644bc6b78ddb22ea586402e41ed803a0904112872900a63dd43958fb90e5e395c151872d1f2a00ec913888b112e1dc415c405380b2089400e82410e5608d441280531e4e3bdc7a982a31e823d54032823280a708d48cb830b00b220943978241044a395c00e872d0e561dc437a8715054612ccaee9071245609bc300805303da096444c889d20f2248c12e82bd1ef238ec7bd874f0f920e143fe41ed9e0a3c5c6998e311e3207b41c1925a84b309fc140874f1ef60dfc72242358e5e09041128e57003a1cb439587710dea1c541518259096644bcaee922b04de180411a825b059201746ea8ddd233a36d2164cf051e2e34cc78a8e3103d23c444a68f190e8e0e0c4aa405d80ba35c47bb917503d23eec4a68fb284b73c247cb805d1bad08d644c907904ba096c44c907904ba0af47bc8f051aaa3ddc6ea8e3b03d21df418782351ee225347bd42bd86963aca12cc72f0482395c00e872d0e560a8c15e889920f2096215ec01d04821cb43b882a305733c9c7998ef71e820604032894722c63d2c4b28e3506f63d5430f943284b7397c7b44059848208947ab86f50ee2007439782b9059212cc12082251cae1cb4394872b0546096c44588971e9e1ec477b8f4100b23d4215cc241044a1cb43b8826b857e41a4133c2b91e65096e15182599e6600ec79392271ea50896112825b005e1ca412c425b8e521cac150800484b31cac150423392ca0e043a787c90ff1089639587290ee2050c15085b083df0e0473f418d8e9e08ca02fc74f0f9208ca02cd2550616465a00ec2411ce60164163872f0ee2007473a40598ee2016437182d080b31dc4395872900b2017c8cb894d22f6577202fc4ef057a0b340f782ce80b301641518771058e0af416986e30dba017c36b91970d16009c161822480b30c2c1518771058e0af416986e300be1cbc727872d0e560444221818d0a5201641ec865b2865016636b86dd0dea1be438a8259231229043458613101a19ac1bd85c90bba096c69e8f3b1de601646ff425b8076096a12cc6d70dba0964850839f07dd096e23e88d511be225c429827f04ba3c041a68df8831b1dc416986e302220a8c16382bd0dba017c36b872d0dea1be42d69655231234343458613101a0f6433581770bba099c0c68e6e80bf1cbc39687290dee017c1358e6f04b6222c44b82d705aa351a16bc18d1ce10b566968d3f24aa0c2c3d891971a91096e72793731b2a06346a3825b19dd0b4e3b882d1800a16c2167c005201e16ca166c6e3129a0442160d17f25050ae668a818d1d390a8642091d8853734440cc8e8e853307140e78abe84831dc40e781c5157e1dc40e7829719aa4c145d340cf8fe2033a0ddca0f220a005e37a8241002e41c204ac239012a34440dd8d18812b059c04a429183823a5204ace9503820252146c40b10bd090e3cc848904861fb4682873c85174a0c8e18e2f204d08f61d9823c850f433c016427b843a0532137ce5729e200ec6ad426383463452120c6f70912149a11cc0951a29) (ReplayFast.packedGroup 6 0x384c0af897e822b03dc02a8107096a3c4c82f95fb129a470c6ed8e411d863edc187838516020a2c58940fba0e603ec25741078372072c137907301f71bd40da40f782ee072c0dc8e6a80ab02b40f9853d00aa1a2c3089073095e0064ace40f38a0225ea071c1b12afa46648c08106816b0174112802680ff540c65b407580fe01d2017c02f034e06a42ac402f8496213c25b889f10ca0a140d58124801300bc004405583620152059c41701f502a60a48156805f02a40cf802e815334fc0ce8d44813b177c40d406b83e601aa04cd5dd055101c674080f31cf101ae05d81ec80c3176c4b4405583e62e4a01ec1cb046d00ee0e581c9059a03da018cebf1d5e065475140099eb200246a1402388de42c200dc1511e6e3d640f48d448013068c74f4005843e06c46874003843e06e400d80030166001405f8009092a1bd42598e70801308d411f85bb0b5a14f416d40058012000c011821f0372006c01d8031017e001499e807d058a2fd464f8ac11a02337a01dc21f037200ec3408157031602cc10f803b0d1200c434081b90036047402a8205041e02fc83482cb06da027201dc205017e087c0dc8eee806302fc0dc821f0b7658dc1028ca08047002400180bf037207f2004c003003a02fc3b987571d1e000c05f801d0ee61d5c11282b903720bf410282bf058e00147a18e7f1bd6398c74283810b9a327a001c1b9043e002400180a102a9002600481b900da02a40a240038012025c0dc81e5000602d401f80230062382c7048e0d11ca076c70740318c0220d4741817b1d11008e0dc8097000600fc10d80b5000a0104004860103ca008c43d862b11ca00c401d803d00c21c3490e889112323adc2e6813480c30d240bd82b3215222443a08e6705f239fa01ec03b1d2a3a4c45d81ef1cc100ee6f78ded03b637a2018c0311be637dc0ed8df48063394c72d817b1cb1008e0208e55007e37ac0dc800900d602d401e803f000a008c4a88e8f1306398c74f82a50b9a2d42011c097016a06e40184003843e06e400d80c509e214240018ea100123a3c0f286010372081474f817b1c01000e004821f0372006c062850909e201ac04b81e5043600ec92080610046000c7424023843e06e400d80c509e23b5c34080230c66025c10d81d3074e09344af807104460452030c0611f161c8c7d640618e361c647c640038c02398c04c8f8b1f4638fc7d6806106fe172c099824f122e000c48981f881331d14156811f1c7a038c8c5403b843e06e400d80c50a1213c404b860103ca026401d8ecd1dce3ba477182611c5900ee10f81b900360314278809702de3a140dc8217001213c40f28099007505be0dc821f0036031427885091d4100ee3198601104a0acc38e8247023e3e247d3816f00764dd43d78fa9101e3e920b7d3ed1c7902660dc84f10c6620240e9406b843e06e400d81b1046a16ec67c8d0b2c6e02640624009843e06e400d8009046a33e49004009808601ac39d827f001101ae10f81b90036040c72a806b043e06e400d8103012e3a12035c0d7043e06e400d81031d4205bc06b821f0372006c0818043012e18040f2871d056601aca469391043613f409982131236354c4a083070e8a1db2035c2b3043e06e400d8103040a3b5c10984fd240200140358e1f243e398a0b7c0d7043e06e400d8103008607947d1816f1c22081476b8e3d042613f4900810f1fe201ac6d48fa905f63c2a0b7c21f0372006c021809702de523427e826a860f3c346fd8ecd215241ec0994037806e4dd208fc11f026509868c582610265040e021806d09d60312069c1030212034cac643059dfa0a9c6a3430391b248a2180c75700b105c60558dcb1ba205c467a42ff80a6407217ec059044a21fa135c0a104d50bee01a837f26e90be61c083cc85ef06e411b4073843e177a011c07300450a86150802285e3410401142efa3b2008a10bc21700450bb6afe8022802300440114245848a008a12ac255004506fe0df8022830b0614011409f813e008a028c0510045047608e802285d7410c01142e98866008a173c9ed004508be117802284a7094c011426584ca008a0eac1d5004501ee03d8022837b06f401140098012008a172d41f0045084e1098022838f071c01142e1a52a008a0d7c1af0045049e09380228243048401140ed81da008a088c11100450b7e505802285b746a401142d9a30e008a013c02700450b5e9f2802285ab4c2401140d981b2008a169c8fb00450b468328022859f494401142cd93ce008a164d5d100450af68be8022857327940114297a79a008a141d10b00450a06423802284ff57e4011426fa712008a135d2fd0045096e972802284b3229401142419352008a11fd269004508de8928022846b44b40114233a2a6008a118d10d004508b687380228457444401142278a76008a110d04d0045087e35b802284331b6401141f38dae008a0e6c6530045072e33080228393197c01141b98cb6008a0d9c659004506c634a80228343199401141919082008a0c7c6bb0045062e42280228313168401141758dda008a0acc6eb0045055e374802282ab1b9c01140c78dca008a05dc6e3004502e636f8022815b1b7401140a18d32008a029c6970045006e73a802300364b3473880bb018d006e4728023259a02ec05680b90142006c37691790dce20f411081b08037)) (q (ReplayFast.packedGroup 6 0x9c106800b0396024401a4095804e072c0d080bb006a1ddc00e820d0016024691a8268806b068401a408f832202d201ac00b0069022605d8073abf60132038c2ef05e20922013c07103420c04112809f004d01c60d081b900e202ec0ea8071001606840e580d904e101c60d080b90017082c005403f82920b6201bc58b29ad00c6005823680230894302400b8342027c0dc9145001602ec008814d044a009e09a81b9007d00460dc81a1228a027c00580bb042a08440e580d7228209f4039914501ae04d418b8031246a079472780111cfe20940b182991d6100463048deb1d0a3a8401b8ea48017002c0d082368017004404f800b00e2009c0298089011e072c0f980a7217a50cc04a80912401029e0388225228a024a04ac481288a4b8c17f408f804e014c05440898222002a01fc08b062d009e08d8011826a01c404f831702ea072c0d0814501e603ac0138011044a060a013c21d02e900460ba81a10299002e04f808f036204d4013809700e20c5c008809502ea086c01f80a7011226c4302875b271a455c4188787101a0eaca17800a814f009c8ae808f0cfe04f400881012a0e2dc204ac0530362068405680f30129023e01380710292055c11581592706072c05388330586460ca19808e814f072c4d88150811f42f40d080b2804f009c038c1b900060b8424c8e64804f02fc01383d9047a009c05f80cb028e05d40fe936f00e1009e0a38135062e029c05f814902ae06c4029897b004e023c1d981fc804f009c8dd8604828f02fc17680bf039602d40a38151004d051e05f80b50396051ca1990bd0125051e05f8147016a07cc0e582c302a3024c8cb90bc828f02fc10e8147016a05320a3c1cb01e60516029802c826b04d495c4095806a1ddc13d4035806a0c0404a40b98172013209ac26507ae06f40d741338b5a07cc819412980a60962092c2330579047e73a8de51cee05fc737411d9ce2067473b411b813e16b208ad5fb04e100160e68004821f47e40ad40af81420644057882081ef03dc6d84107a2ee125a07bd3a11441038e0718a5f16e2046c5d340e396d22e545e98b70819b0f1c5bd40939cde39dc0c38e708117022c73f4037870600da026c04d012500d601a8266817306840dc81072bba0252057c3fb059d026e04d857d0b2a2afa04dcab90b163352026c04d0332059c75040939d3a098c75640918032003424a84910df214f4726408b9de2386a043c5c7230101ce70f8e25032a3882035c43703b9017e0e681050312073400d40578076086405c81b31c990156914889304bd0116335803b80be015c0e6809f0076072c0e480c904e208ec68c80550089017e0e4877680af00ec0e581c9013e03240e6877702c2071411c805581760752022c291047100ee0e4803b0176072c04f80c9008a05dc0758d150eee007c11d8eac808b027c0e581c9008a015411d801f01222bc202ac03b03921ddc05d8055038a3ab202ac0450076027c0e487770176072c75681cf14ee024c5254045813e07243bb81cb0192346401d8219013e072405d81cb019208ec2ec85eb05fe122c07181cd039234540228195028e417c68940458bb206c43459455238900ee022803a809b34640ca8d12808b07cc2a4809f039216b201ac29b038205f4689402f81e239b2016c14902b1005e1538e4e801f003c00b8d1b03323aba007c00f1d45005e0078d1b002e3a8c0d18ebe802f346c007806b1d46067c75c400f801e0c0468d81df1d7d003e00b8f5d1d2e003caee9047001a569c122853d0469003e74b9219043e0134117800f001a41c44ca86f5091e177c12940178ed2005c6b0802d013e35dc0b28d6f005e35fc8a88cfd00aa014c29e804520d23b0c69c80350c02087c144868b1af6188c5118d0680ab1cdc4bc8493001e003490c899500e500be0168d7702ca35bc0178ec30c4e01143b09283009a41c4006822e808b014c29e82c0805f00b46bb81651ade027c3b487c9005e014c29e90691a7200d4300821f05121a2c6bd862300be341a01ac0451c5e181c683402f8ed219346958f8f0b9241a46bd809b19fa486410f804c805b00b430e802f246207fc07b402f805a073491a8d2b0e3a1874683861b1d86184410f86010ed246046789069006a34e46bd9167113241e412e834700be35fc8ac80ae805b12d469c921900aa35bc82f8cf72bf625348e18d071d8635f41c2830f0ad232741458c68802f059c74b8017005a00bc90c805501f617ac70981e72bf63902017c01702ce187401780551d5d00be91881fe805b3a5c0bc8017003e021c04581671f6200b410f90691e3e00bc0fa804d8376212a017c21f0c0205e40b38fb10126014c29e868b22fe188c7618e49031a079c3e48e1722a23f02016c4b51e3e1d14717921920be470c724854d1bbe3efc6d7830f019a00ba00bc16702f21da402b8fb1002e12d44ff84b51e3e38bc941921920be3924761854d1bbe459c1438dae802f05e40b380571f62087c1448eed056a00b40d885bb0d1614f400b8493001e00344ca402d9f1e41a478f810f1b5e087c30080530a7a1a2c8bf86231d8639241c29167113a227c8988863230a00b470b8ddf009a04a4897405782ce03dc02a8107022a18040e6861b0c3a48d47618e411cae53c483480570e3a0ad4789838522ce226444e9079226209748c281b7068e) (ReplayFast.packedGroup 6 0x1c045401785461ddc0c48128801f0394007878b0e5e0a8c76e87770eea08c43aa944305e60af400182a304060032007c0170052000429482a30096006401e8f471dfa003c7ae805b03123b7439790bb1e9e157479c8f6306ae00cc06d8f650e46436200cc0290006000429482a3008a39a43bb8189001a26ac12b808d010a00641558ef501b63bfa01ec2a3271e1cd40148003000248b4027827523fe4bc413b836106aa01243bb82210502034402083e928924f9c01e80b7026e4f4401f404f854600ec00182f5009e47741138202809f1e5c17a82a3271e00a400180010a5201248688f451b3209fc91a8f4d0296036c7af875b057a080a025c01700520004151876903c20abc734804903123bdc77e91ff177a1edc3df8aef009e3bfa00bc2a3007600a46a3938f002e09fc91a91ff177a13fc17a8e691a6a012ca95804f905a1dba00bc001005234fc00b804983b2062413840179a5a019429482a30eee005c0c48d491a8250dc06d40178546477485d8d471dfa1cbc00b40478312014c36a8eb5000200a40ec80410256000c151800d07d60d1c1f48529008e393c033805505c6069421f883b06c60e7c9f940478e5e0802020c18900520a8c001800d07d60fa421d8339200a00040ec80410aba510c185837b0a52393c033922911aa225c09682a71cb9010600182a3001a0fa421d8029031200040ec8729006100be3dc8e7a801b011c0208189005200040068051005e0a5414980490546013a028c1890052000429482a3008a1d7c149804f054601148fc8dbd01ca13fc7278d3705623c9c7928f230606042a027c1d9248a4472024c2a301ca476c51a8e4f0562549c793402f887639a46848197064e1cbc3aa89c6801b011c02081890052000c0008529054601240068e691a121cbc3ba86ff005e0ce40a0402f9a1239a415180f1242e03fc00ccf2500b60182006c0410052000406e80030546013c9be936b00320034028802e80c33c9479380db1e5d014619c95112b52106c0cd404f8092011c0148001031214a40ec804f11b6016c0a98d9d056e56b40a580db1ebd013e2ab80a2809300a400080dd03120a8c6de8045232e05240d990232176050c00c808703b1011e0148d0c808b0a8c73492491a1101061518003038500fe0b48db68053064415180030052051201ec3970c6900a604f81890191000e000800b007a0624001801d0575000e005803d03120004001801d0451000e00081350016027c014873b009e0a8c8ff803d08fe00fc0c4800304d60c5c3aa814925ee03f430292db020d00fe01e847f00520a8c39d80530016062404f81350002151400e8229029209ac34583172326171c0b5860480630524a7f4029803a000401e8029001600c415d872d0546464c00582bb0e5a0a8c9be87751b7a014c116809f03ca3b6401f813d02e100fe04f800b026a0ca4861803f04d60c5c30280f503c500fe194843b064e101416e9019130100f601e8028806300c4014403d85461dda018c2a303121dda014c001003a002c11481890011009610083e8800300a40008025006213d41688051216900c600080310366414c69140318052000401282d100a2348a014c0250eae0a8c3ba84f309d206243948eb505a1000e02987130f2e4e2a000c2a300060094022803d00023e42001c2a3004a01140018189007e1bd425384ab245a00a49c782210d12148c0238105006201040608ff9014a0c64076833b02da2bbc1cb81dc808f1d9427a8f90805348b40c4805304623ad4ac68a63008e0554291827904ee002c014835526f605b41cb806b07d100fe1518025031200fc022800300a61c4c39a82311d6a09cc0aa800b09ea06cc82a91a70092414c03080ef21820f3a030c73504620624151827322360d94030818902b5012601282a30312011401f80490e25018608b8f6e80930a8c0c48735007e1eb4051403f80a600fa022c18900a61d5c274872f0e2600fe29086d5271e0baa001c09f004a0624151803f00da13ac0019570807f00fc0128189020a0004734403f804a13d40d990531cd100968348301054600947c8806d008200fa012c301004900d60058044802700d4009403f813e031201ec09f020500e61e3828c806b01246a181671e95007601c803f013e026c01a8027001600f408f8031001600d4013803d03ca0074794403d807213f47394039801639d401a82f7228a0472018c209006100d604f8135006a0bdc18b4035806a00f406b4035801639d401a860109ee00e47988603044a3cf201cc0350c0213dc0c08e70806b142473985030a1202fc30084f7013e026c00581c72b1a1ca48c981eb1cfd000e00582a3020a143404b8499004e000c01c80351bfa381c15690531bf100e624c80030546025c005905314e900d600582a3020a025c01381e5003a002c1518105012e009c01a850d03ca018479b80390b9a07c4098852b0a5a245c7ae8d9912264e3c0fc87271c9d018624c800302fe0ab48298ef2806b3d2c7998f4d1e4e05fc7014027840a00c200ecf231e5604ec6fe400b813e009c00581a1003a022400e802700160684039801d004e068400581cb037200d408a81f30142498c99c853d00c20bba01ac01d004e02840d0800b0396044c08a401d806a068402c870101421ddc00e81cb012a01e401390cd026500d60d08777003a))) (q (q (ReplayFast.packedGroup 5 0x340048003003b19f475382a0800705248a28093040e111400e800280130034018800901f6006a004c00d001200c6aee8046802700340098e2f00620104023c04705520524029872d0de648cc03a40478e020162020c00d002638bc0048031802638bc006803101be0104112809280830524029868b0a7a0552018c0131c5e00c4049867d015d00c604f805d006200740fb4013813e0034009804105ee01a40618043011e00340fe4045801a08940fe404182920034009805300820894312804504510106006804100ba0022020c149032220ca009c14900a6020403b922b0c4646ec6df94070082004c345853d0035010604f82f72271009e168800d813e003400bc9b914bd003604f800d107a4eac020844305ca297a006c09f157e29bc35a80270016293c2238185150600340738317002e064484a4027a092009a022d23301d1010604f80e0807f01fc596403d8312444a01dc1910d9100d60d8824280670284605402f80160b22010c09f264204d4010402983a2535a013c09f154d009604f8abe80472e7c012802316d100960d981c9173e2eb4012809f17521a4c2db859501aa1e2c29b88ef174e1ac446140258a362e9a011c09f10e614a408485950f1e366cb03928100c621ac478853508e2075c5d481cd095e024a00cc5f5024216fc0138eda802f027c54e81ab14dd004604f80aa801f027c09e400d835a039a003c21f03660b9a001c0030126089415e4003813e024c0118011062d000601480070002005c0c4822905761cb40078003054605246de8775001a1bfc012401785461ddc003800100520022007c00700a606fa003c0010052001c0248007054600ec0148003001e062405d827f006a005c1518ed32239005e007854b04b5003e0148007002e0064017911d001e0e7415e400f801e06cc0928016805f005c1518ec723fd006601480071f21005e00380291f22003c00182a3001a0fa40d98017062e00041cd91b50115005e1518007005205740ad855701f247fc1518d2323f2028a007c007005200040264007801e0a8c01d802900063b743bb81890366005c00683eb07d2001c09c80190082011c0958729232600cc3ce843d005e0624029815d02b605642a3829d00ad00be5098219005e3b82019d0cd0066063c12a403380a61a2c4e2815c806305248af401980060a8c3bb8017001a001c1f481891dba00a41ce829f072a476c75a810f1075001e00382a30eee062476e8017000600341f4800f005210fc01887290032284c020812b1c9e0c143d9828e80330e7473f400785461ddc0d98017062e000c00683e903123b7400087f7029210fc41d812b0082) (ReplayFast.packedGroup 4 0x5064466886d004e004416a842316950016009883d000e007c0f29095275600ac0028c43196e00fc64e94190356011c4658c6901060b54037848503f6108c01a817318fd005e00d801705ee2cb200dc2f715d5005e009883d212a00ac003804b2756013c018807d1fbe231c001800b163a2be49e38887252212145804003802620f405a80a1002e000c06c801a800b00a400240238046001201bc0370009013ea6b8004809b027c071404b838a0012024c09f01a5007e00f8004808f049c0024045813e0352021c09f062d0106a5f8004806350440024027829e0012012c1190009007604f81088033162c00240178292031a009c1911d010016824809f000a2a9a006c01901d1001604f8013158200140678a95002e29bc0068021084605dc16a82d7151a064c54e4017813e005a009c013004a003421182d5013e001455c8a6f140a2a32009c1490b9202840028191025d003604f8a5e8013111416f40058292009c00680090007052402982830322000c2a5853d0139000e04f8013000601ec00240138026026400d4013811e017a004c00d001203641414009803a0024006801305fa006a00ec009003a12cc37a86ff0322175a00ec0130012007400682fd03fa19f40218495232e0474a7c401d8012003400980bd096618cc00e80448013)) (q (ReplayFast.packedGroup 3 0x8c006812280030024009883d276a1fdc08687a301620014300826d000e02840178b9517522b6c5bd80cd0e3e01345c487a910020ba4019800f103a00040388b55012608c401e81890091003e00285b7000e2e9c00c86b116d201145cf851b0d261e3c9174007937200440108aeb000a1804003842305aa0b5c00781dd01ed00460088005004a0084300842305aa0b5c00781dd05a64e7c0bb401180422cb4009883d002a32dc21182d505ae31a40238c9c800f004422182e4800b41240218237002620f429980a1000a004c41e802d015206cc08d4005802620f49d58007212a012c00b801f000a2f845df94bb17ae) (q (ReplayFast.packedGroup 2 0xa5c0014009800e0004009883d00124eac5d38b4b16f604fc20e82d516e10026004841d000e000416a8b9f000e2e9c5a58a0516e100260038b7a800300040048013107a4ed43fb810d0eb61e8c05880050c0209b400380a1005e2e5456d8b7b019a1c7c0268b890f5200ec1748971133a011400e919f0e66) (ReplayFast.packedGroup 1 0x209200240038001000a004c41e8b95174e2d2c2158251006e010401c8b8900fa2b6c120800b008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29669 : (runProg 6 (evenMask 217) (s29669,get4 s29669 0) p29669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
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
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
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
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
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
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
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
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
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
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h14 h16 h24 h56 h60 h80 h88 h103 h120 h124 h126 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u61 := (R (R (R (R Z6303 u16 16) u24 24) u80 80) u88 88)
  have good : Claims4 f s29669 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3038 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z590 u16 16),(R Z4524 u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z5337 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2189,(R (R Z7229 u24 24) u88 88),Z2189,Z2189⟩⟩,⟨⟨Z147,Z3460,Z147,Z147⟩,⟨Z959,Z4806,Z959,Z959⟩,⟨Z1750,(R (R Z5635 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u109 Z2314 109),(R (R (R (R Z7433 u16 16) u24 24) u80 80) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z293,Z3688,Z293,Z293⟩,⟨(R Z1143 u88 88),(R (R Z4976 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1859,Z6766,Z1859,Z1859⟩,⟨(R u113 Z2512 113),(R (R Z7575 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z492,Z4070,Z492,Z492⟩,⟨Z1369,(R (R Z5130 u14 14) u103 103),Z1369,Z1369⟩,⟨Z2035,(R (R Z6886 u16 16) u80 80),Z2035,Z2035⟩,⟨(R u113 Z2713 113),Z7718,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 (R Z3208 u125 125) 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z617 u80 80),Z4603,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5397,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2229,(R (R Z7299 u16 16) u80 80),Z2229,Z2229⟩⟩,⟨⟨Z172,Z3506,Z172,Z172⟩,⟨Z988,(R Z4851 u103 103),Z988,Z988⟩,⟨Z1788,(R (R Z5695 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u109 Z2362 109),(R (R Z7455 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z319,Z3735,Z319,Z319⟩,⟨Z1191,(R Z5021 u103 103),Z1191,Z1191⟩,⟨(R u109 Z1905 109),Z6793,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2529 49),Z7618,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z510,(R Z4142 u14 14),Z510,Z510⟩,⟨Z1400,(R (R Z5165 u14 14) u103 103),Z1400,Z1400⟩,⟨Z2067,Z6984,Z2067,Z2067⟩,⟨(R Z2783 u120 120),Z7775,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 (R u126 Z3293 126) 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z772 u77 77) u80 80),Z4737,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1593 93),(R Z5483 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2249,Z7372,Z2249,Z2249⟩⟩,⟨⟨Z188,Z3591,Z188,Z188⟩,⟨Z1029,(R (R Z4886 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1822,(R (R Z5740 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z7478 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R Z352 u103 103),Z3799,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1293 93),(R Z5062 u14 14),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1954,(R (R Z6821 u24 24) u88 88),Z1954,Z1954⟩,⟨(R u49 Z2577 49),(R (R Z7652 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z544,(R (R (R Z4180 u14 14) u60 60) u124 124),Z544,Z544⟩,⟨Z1419,Z5224,Z1419,Z1419⟩,⟨(R u109 Z2121 109),(R (R Z7076 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 (R Z2864 u24 24) 56),Z7824,(R u56 (R Z2864 u24 24) 56),(R u56 (R Z2864 u24 24) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3355,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z920,Z4768,Z920,Z920⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5548 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2281,(R (R Z7413 u16 16) u80 80),Z2281,Z2281⟩⟩,⟨⟨Z263,Z3642,Z263,Z263⟩,⟨Z1091,Z4924,Z1091,Z1091⟩,⟨Z1838,(R Z5823 u103 103),Z1838,Z1838⟩,⟨Z2475,(R (R Z7511 u24 24) u88 88),Z2475,Z2475⟩⟩,⟨⟨(R u1 Z408 1),Z3861,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1344,(R (R Z5094 u14 14) u103 103),Z1344,Z1344⟩,⟨Z1975,Z6843,Z1975,Z1975⟩,⟨(R u113 Z2615 113),(R (R Z7677 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z563,Z4374,Z563,Z563⟩,⟨Z1456,(R (R Z5265 u60 60) u124 124),Z1456,Z1456⟩,⟨Z2171,(R (R Z7173 u16 16) u80 80),Z2171,Z2171⟩,(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u127 Z3044 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z599,(R (R Z4542 u60 60) u124 124),Z599,Z599⟩,⟨Z1500,(R (R Z5360 u60 60) u124 124),Z1500,Z1500⟩,⟨Z2209,Z7238,Z2209,Z2209⟩⟩,⟨⟨Z152,Z3467,Z152,Z152⟩,⟨Z968,(R Z4818 u103 103),Z968,Z968⟩,⟨Z1755,(R Z5655 u103 103),Z1755,Z1755⟩,⟨(R u109 Z2322 109),(R (R Z7437 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z297,Z3708,Z297,Z297⟩,⟨(R Z1147 u88 88),Z4985,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1863,(R (R Z6779 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u113 Z2516 113),Z7589,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z498,(R Z4090 u103 103),Z498,Z498⟩,⟨Z1382,(R (R (R Z5135 u14 14) u60 60) u124 124),Z1382,Z1382⟩,⟨Z2039,(R (R Z6941 u16 16) u80 80),Z2039,Z2039⟩,⟨(R Z2731 u125 125),Z7734,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3244 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z719 u77 77) u80 80),(R (R (R Z4639 u60 60) u103 103) u124 124),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5409 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2233,(R (R Z7305 u16 16) u80 80),Z2233,Z2233⟩⟩,⟨⟨Z176,Z3534,Z176,Z176⟩,⟨Z993,Z4859,Z993,Z993⟩,⟨Z1800,Z5718,Z1800,Z1800⟩,⟨Z2382,(R (R Z7460 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z328,Z3758,Z328,Z328⟩,⟨(R Z1197 u88 88),(R Z5030 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1924,Z6800,Z1924,Z1924⟩,⟨(R u113 Z2549 113),(R (R Z7636 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z515,(R Z4148 u14 14),Z515,Z515⟩,⟨Z1406,(R (R (R Z5175 u14 14) u60 60) u124 124),Z1406,Z1406⟩,⟨(R (R Z2077 u103 103) u120 120),Z7002,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u127 Z2828 127),Z7779,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3317,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4742,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5496 u60 60) u124 124),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2260,Z7378,Z2260,Z2260⟩⟩,⟨⟨Z192,Z3615,Z192,Z192⟩,⟨(R Z1036 u88 88),(R Z4905 u14 14),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1826,(R Z5763 u103 103),Z1826,Z1826⟩,⟨Z2452,(R (R Z7489 u24 24) u88 88),Z2452,Z2452⟩⟩,⟨⟨Z360,Z3826,Z360,Z360⟩,⟨Z1321,(R Z5068 u14 14),Z1321,Z1321⟩,⟨Z1961,(R (R Z6825 u24 24) u88 88),Z1961,Z1961⟩,⟨(R u49 Z2587 49),(R (R Z7659 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z548,Z4219,Z548,Z548⟩,⟨Z1427,(R (R Z5232 u60 60) u124 124),Z1427,Z1427⟩,⟨Z2136,(R (R Z7108 u24 24) u88 88),Z2136,Z2136⟩,(R u49 Z2895 49)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3392,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z924,Z4775,Z924,Z924⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2291 u124 124),(R (R Z7417 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z281,Z3649,Z281,Z281⟩,⟨(R Z1116 u24 24),Z4932,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1847,(R (R Z5844 u60 60) u124 124),Z1847,Z1847⟩,⟨(R Z2484 u80 80),Z7533,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z446 65),Z3881,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1349,(R (R (R Z5099 u14 14) u60 60) u124 124),Z1349,Z1349⟩,⟨Z1987,Z6855,Z1987,Z1987⟩,⟨Z2628,Z7689,Z2628,Z2628⟩⟩,⟨⟨Z568,(R (R Z4411 u60 60) u124 124),Z568,Z568⟩,⟨(R Z1464 u124 124),Z5280,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2176,(R (R Z7192 u16 16) u80 80),Z2176,Z2176⟩,(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 Z3196 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z606,(R Z4559 u103 103),Z606,Z606⟩,⟨(R u93 Z1527 93),Z5375,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2217,Z7258,Z2217,Z2217⟩⟩,⟨⟨Z160,Z3493,Z160,Z160⟩,⟨Z972,Z4829,Z972,Z972⟩,⟨Z1760,(R (R Z5669 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u45 Z2331 45),(R (R Z7445 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z304,Z3718,Z304,Z304⟩,⟨(R Z1169 u24 24),Z4997,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1867,(R (R Z6783 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u113 Z2520 113),Z7605,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z502,(R (R Z4112 u60 60) u124 124),Z502,Z502⟩,⟨Z1389,(R Z5142 u14 14),Z1389,Z1389⟩,⟨(R u56 Z2044 56),(R (R Z6971 u24 24) u88 88),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z2759 u62 62),Z7741,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3255 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z724,(R (R Z4664 u60 60) u124 124),Z724,Z724⟩,⟨(R u29 Z1567 29),Z5443,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2238,Z7324,Z2238,Z2238⟩⟩,⟨⟨Z180,Z3543,Z180,Z180⟩,⟨Z1003,(R (R Z4865 u60 60) u124 124),Z1003,Z1003⟩,⟨(R Z1813 u103 103),(R Z5725 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u45 Z2393 45),(R (R Z7464 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z334,Z3762,Z334,Z334⟩,⟨Z1254,(R (R Z5039 u60 60) u124 124),Z1254,Z1254⟩,⟨Z1945,Z6809,Z1945,Z1945⟩,⟨(R u113 Z2553 113),(R (R Z7643 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z525,(R (R Z4158 u14 14) u103 103),Z525,Z525⟩,⟨Z1410,Z5197,Z1410,Z1410⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z7053 u16 16) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u56 Z2842 56),Z7798,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩⟩,⟨⟨⟨Z87,Z3326,Z87,Z87⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4753 u14 14),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1631 u16 16) u24 24),Z5526,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R Z2268 u60 60),(R (R Z7400 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3619,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1041 u88 88),(R Z4910 u14 14),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1830,(R (R Z5780 u60 60) u124 124),Z1830,Z1830⟩,⟨(R Z2459 u16 16),Z7495,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3847,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1329,(R Z5081 u14 14),Z1329,Z1329⟩,⟨Z1966,Z6829,Z1966,Z1966⟩,⟨(R u49 Z2591 49),(R (R Z7663 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z555,Z4227,Z555,Z555⟩,⟨Z1441,Z5249,Z1441,Z1441⟩,⟨Z2157,(R (R Z7116 u24 24) u88 88),Z2157,Z2157⟩,(R u113 Z2933 113)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3399,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z929,Z4784,Z929,Z929⟩,⟨Z1712,(R (R Z5595 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u45 Z2297 45),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z285,Z3672,Z285,Z285⟩,⟨(R Z1121 u24 24),(R (R Z4949 u60 60) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1851,Z6726,Z1851,Z1851⟩,⟨(R u49 Z2492 49),(R (R Z7567 u24 24) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z462,(R Z4019 u103 103),Z462,Z462⟩,⟨Z1355,(R (R (R Z5112 u14 14) u60 60) u124 124),Z1355,Z1355⟩,⟨Z1999,Z6859,Z1999,Z1999⟩,⟨Z2670,Z7705,Z2670,Z2670⟩⟩,⟨⟨Z575,(R (R Z4460 u60 60) u124 124),Z575,Z575⟩,⟨(R u29 Z1470 29),(R Z5287 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2180,(R (R Z7197 u16 16) u80 80),Z2180,Z2180⟩,(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 Z3201 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z613 u80 80),(R Z4591 u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5387 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2222,Z7277,Z2222,Z2222⟩⟩,⟨⟨Z164,Z3500,Z164,Z164⟩,⟨Z983,Z4840,Z983,Z983⟩,⟨Z1765,(R Z5680 u103 103),Z1765,Z1765⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7451 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z309,Z3729,Z309,Z309⟩,⟨(R Z1173 u24 24),Z5006,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1871,(R (R Z6787 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u49 Z2524 49),Z7610,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z506,(R Z4134 u14 14),Z506,Z506⟩,⟨Z1393,(R (R (R Z5154 u14 14) u60 60) u124 124),Z1393,Z1393⟩,⟨Z2048,(R (R Z6976 u24 24) u88 88),Z2048,Z2048⟩,⟨(R u126 Z2777 126),Z7745,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 (R Z3261 u125 125) 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z748 u13 13) u16 16),(R (R Z4699 u60 60) u124 124),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5461 u60 60) u124 124),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2242,(R (R Z7338 u24 24) u88 88),Z2242,Z2242⟩⟩,⟨⟨Z184,Z3575,Z184,Z184⟩,⟨Z1017,(R (R Z4873 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1818,Z5732,Z1818,Z1818⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7469 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R Z348 u103 103),Z3774,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1281 93),(R Z5058 u14 14),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1949,Z6813,Z1949,Z1949⟩,⟨(R u113 Z2557 113),(R (R Z7647 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z539,(R Z4171 u14 14),Z539,Z539⟩,⟨Z1414,(R Z5214 u103 103),Z1414,Z1414⟩,⟨(R u45 Z2096 45),(R (R Z7072 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u56 Z2848 56),Z7809,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3337,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z905,(R (R Z4760 u14 14) u103 103),Z905,Z905⟩,⟨(R Z1655 u80 80),Z5535,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2273,(R (R Z7404 u16 16) u80 80),Z2273,Z2273⟩⟩,⟨⟨(R Z244 u77 77),Z3635,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1076 93),(R Z4916 u14 14),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,(R (R Z5799 u60 60) u124 124),Z1834,Z1834⟩,⟨Z2467,(R (R Z7505 u24 24) u88 88),Z2467,Z2467⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3854,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1337,(R Z5089 u14 14),Z1337,Z1337⟩,⟨Z1971,Z6839,Z1971,Z1971⟩,⟨(R u113 Z2605 113),(R (R Z7667 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z559,(R (R Z4244 u60 60) u124 124),Z559,Z559⟩,⟨Z1447,(R Z5260 u103 103),Z1447,Z1447⟩,⟨Z2164,Z7145,Z2164,Z2164⟩,Z2946⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3427,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z933,(R (R Z4796 u60 60) u124 124),Z933,Z933⟩,⟨Z1735,Z5619,Z1735,Z1735⟩,⟨(R u45 Z2303 45),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z289,Z3680,Z289,Z289⟩,⟨Z1138,(R (R Z4963 u60 60) u124 124),Z1138,Z1138⟩,⟨Z1855,(R (R Z6749 u16 16) u80 80),Z1855,Z1855⟩,⟨(R u113 Z2508 113),(R (R Z7571 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z486,(R (R Z4039 u60 60) u124 124),Z486,Z486⟩,⟨Z1359,(R Z5120 u14 14),Z1359,Z1359⟩,⟨Z2031,Z6868,Z2031,Z2031⟩,⟨(R (R Z2680 u120 120) u124 124),Z7709,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z585,(R (R Z4502 u60 60) u124 124),Z585,Z585⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5304 u60 60) u124 124),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2185,(R (R Z7215 u24 24) u88 88),Z2185,Z2185⟩,(R (R Z3021 u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3041,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z591 u16 16),Z4527,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z5349 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2197,(R (R Z7230 u24 24) u88 88),Z2197,Z2197⟩⟩,⟨⟨Z148,Z3463,Z148,Z148⟩,⟨Z960,(R (R Z4810 u60 60) u124 124),Z960,Z960⟩,⟨Z1751,(R (R Z5640 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u109 Z2315 109),(R (R Z7434 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z294,Z3689,Z294,Z294⟩,⟨(R Z1144 u88 88),Z4979,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1860,(R (R Z6767 u24 24) u88 88),Z1860,Z1860⟩,⟨(R u113 Z2513 113),(R (R Z7577 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z495,Z4074,Z495,Z495⟩,⟨Z1370,(R Z5131 u14 14),Z1370,Z1370⟩,⟨(R u56 Z2036 56),(R (R Z6920 u24 24) u88 88),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u113 Z2714 113),Z7719,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 (R Z3209 u125 125) 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z714,(R (R Z4611 u60 60) u124 124),Z714,Z714⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5400 u60 60) u124 124),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2230,(R (R Z7300 u16 16) u80 80),Z2230,Z2230⟩⟩,⟨⟨Z173,Z3528,Z173,Z173⟩,⟨Z989,Z4852,Z989,Z989⟩,⟨Z1789,(R (R Z5699 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7456 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z320,Z3737,Z320,Z320⟩,⟨Z1193,Z5022,Z1193,Z1193⟩,⟨(R u109 Z1906 109),(R (R Z6794 u24 24) u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2530 49),(R (R Z7633 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z511,(R Z4144 u14 14),Z511,Z511⟩,⟨Z1401,(R (R Z5166 u14 14) u103 103),Z1401,Z1401⟩,⟨Z2069,Z6992,Z2069,Z2069⟩,⟨Z2787,Z7776,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 (R u126 Z3294 126) 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z773 u77 77) u80 80),Z4738,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2251,Z7373,Z2251,Z2251⟩⟩,⟨⟨Z189,Z3594,Z189,Z189⟩,⟨Z1030,(R (R Z4891 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1823,(R (R Z5744 u60 60) u124 124),Z1823,Z1823⟩,⟨Z2435,(R (R Z7481 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z353,Z3800,Z353,Z353⟩,⟨(R u93 Z1299 93),(R Z5064 u14 14),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1956,(R (R Z6822 u24 24) u88 88),Z1956,Z1956⟩,⟨(R u49 Z2578 49),(R (R Z7653 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z545,Z4194,Z545,Z545⟩,⟨Z1421,Z5228,Z1421,Z1421⟩,⟨(R u109 Z2122 109),(R (R Z7083 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u56 (R Z2865 u24 24) 56)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3357,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z921,Z4770,Z921,Z921⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5556 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2283,(R (R Z7414 u16 16) u80 80),Z2283,Z2283⟩⟩,⟨⟨Z275,Z3644,Z275,Z275⟩,⟨Z1095,Z4926,Z1095,Z1095⟩,⟨Z1840,(R (R (R Z5825 u60 60) u103 103) u124 124),Z1840,Z1840⟩,⟨Z2478,Z7513,Z2478,Z2478⟩⟩,⟨⟨(R u65 Z434 65),Z3866,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1345,(R Z5095 u14 14),Z1345,Z1345⟩,⟨Z1976,Z6848,Z1976,Z1976⟩,⟨(R u113 Z2616 113),(R (R Z7678 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z564,Z4378,Z564,Z564⟩,⟨(R Z1461 u124 124),(R (R Z5274 u60 60) u124 124),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2172,(R (R Z7176 u24 24) u88 88),Z2172,Z2172⟩,(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3045,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z600,(R (R Z4543 u60 60) u124 124),Z600,Z600⟩,⟨(R u29 Z1501 29),Z5366,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2211,Z7239,Z2211,Z2211⟩⟩,⟨⟨Z156,Z3488,Z156,Z156⟩,⟨Z969,Z4821,Z969,Z969⟩,⟨Z1756,Z5657,Z1756,Z1756⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7438 u16 16) u80 80),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩⟩,⟨⟨Z298,Z3710,Z298,Z298⟩,⟨Z1148,(R (R Z4988 u60 60) u124 124),Z1148,Z1148⟩,⟨Z1864,(R (R Z6780 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u113 Z2517 113),Z7598,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z499,Z4100,Z499,Z499⟩,⟨Z1383,(R Z5139 u14 14),Z1383,Z1383⟩,⟨(R u56 Z2040 56),(R (R Z6945 u16 16) u80 80),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z2734,Z7735,Z2734,Z2734⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3245 127),Z35,Z35⟩,⟨(R (R Z720 u77 77) u80 80),(R (R (R Z4640 u60 60) u103 103) u124 124),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2235,(R (R Z7306 u16 16) u80 80),Z2235,Z2235⟩⟩,⟨⟨Z177,Z3536,Z177,Z177⟩,⟨Z997,(R Z4860 u103 103),Z997,Z997⟩,⟨Z1801,Z5719,Z1801,Z1801⟩,⟨(R u45 Z2383 45),(R (R Z7461 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z329,Z3759,Z329,Z329⟩,⟨(R Z1198 u88 88),(R Z5031 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1936,Z6801,Z1936,Z1936⟩,⟨(R u113 Z2550 113),(R (R Z7637 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z518,(R Z4152 u14 14),Z518,Z518⟩,⟨Z1407,(R Z5178 u14 14),Z1407,Z1407⟩,⟨(R Z2078 u103 103),Z7003,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u127 Z2831 127),Z7781,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3319,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4743 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1628 u24 24),(R (R Z5500 u60 60) u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2265 u60 60),Z7382,(R Z2265 u60 60),(R Z2265 u60 60)⟩⟩,⟨⟨Z193,Z3616,Z193,Z193⟩,⟨(R Z1037 u88 88),(R Z4907 u14 14),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1827,(R (R (R Z5765 u60 60) u103 103) u124 124),Z1827,Z1827⟩,⟨Z2456,Z7490,Z2456,Z2456⟩⟩,⟨⟨Z366,Z3829,Z366,Z366⟩,⟨Z1322,(R (R (R Z5070 u14 14) u60 60) u124 124),Z1322,Z1322⟩,⟨Z1962,(R (R Z6826 u24 24) u88 88),Z1962,Z1962⟩,⟨(R u49 Z2588 49),(R (R Z7660 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z550,(R Z4222 u103 103),Z550,Z550⟩,⟨Z1430,Z5236,Z1430,Z1430⟩,⟨Z2150,(R (R Z7109 u24 24) u88 88),Z2150,Z2150⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3393,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z926,(R Z4776 u103 103),Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5569 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2292 u124 124),(R (R Z7419 u16 16) u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z282,Z3651,Z282,Z282⟩,⟨(R Z1117 u24 24),(R (R Z4934 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1848,(R (R Z5854 u60 60) u124 124),Z1848,Z1848⟩,⟨(R Z2485 u80 80),Z7546,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3980 u14 14),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1350,(R Z5104 u14 14),Z1350,Z1350⟩,⟨Z1990,Z6856,Z1990,Z1990⟩,⟨(R u56 Z2647 56),Z7690,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z569,Z4422,Z569,Z569⟩,⟨(R Z1465 u124 124),(R (R Z5282 u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2177,(R (R Z7193 u16 16) u80 80),Z2177,Z2177⟩,Z2982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 Z3197 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z607,(R Z4560 u103 103),Z607,Z607⟩,⟨(R u93 Z1528 93),Z5376,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2218,Z7267,Z2218,Z2218⟩⟩,⟨⟨Z161,Z3495,Z161,Z161⟩,⟨Z979,(R Z4830 u103 103),Z979,Z979⟩,⟨Z1761,(R Z5672 u103 103),Z1761,Z1761⟩,⟨(R u45 Z2334 45),(R (R Z7446 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z305,Z3719,Z305,Z305⟩,⟨(R Z1170 u24 24),(R (R Z4999 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1868,(R (R Z6784 u16 16) u80 80),Z1868,Z1868⟩,⟨(R u113 Z2521 113),Z7607,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z503,(R Z4122 u14 14),Z503,Z503⟩,⟨Z1390,(R Z5143 u14 14),Z1390,Z1390⟩,⟨Z2045,(R (R Z6972 u24 24) u88 88),Z2045,Z2045⟩,⟨(R u126 Z2768 126),Z7742,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 (R Z3258 u125 125) 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z745 u13 13) u16 16),(R (R Z4683 u60 60) u124 124),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2239,(R (R Z7333 u24 24) u88 88),Z2239,Z2239⟩⟩,⟨⟨Z181,Z3564,Z181,Z181⟩,⟨Z1004,(R Z4868 u103 103),Z1004,Z1004⟩,⟨(R Z1814 u103 103),(R Z5726 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u45 Z2395 45),(R (R Z7465 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z340,Z3763,Z340,Z340⟩,⟨(R u29 Z1255 29),(R (R Z5044 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1946,Z6810,Z1946,Z1946⟩,⟨(R u113 Z2554 113),(R (R Z7644 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z531,(R (R Z4160 u14 14) u103 103),Z531,Z531⟩,⟨Z1411,Z5203,Z1411,Z1411⟩,⟨(R Z2082 u120 120),(R (R Z7056 u24 24) u88 88),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u56 Z2843 56),Z7799,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨Z88,Z3328,Z88,Z88⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4755 u14 14),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1632 u16 16) u24 24),Z5527,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨Z2269,(R (R Z7401 u16 16) u80 80),Z2269,Z2269⟩⟩,⟨⟨(R u65 Z227 65),Z3620,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1042,(R Z4912 u14 14),Z1042,Z1042⟩,⟨Z1831,(R Z5791 u103 103),Z1831,Z1831⟩,⟨(R Z2460 u16 16),Z7496,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨Z383,Z3848,Z383,Z383⟩,⟨Z1330,(R Z5082 u14 14),Z1330,Z1330⟩,⟨Z1967,Z6830,Z1967,Z1967⟩,⟨(R u113 Z2602 113),(R (R Z7664 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z556,Z4235,Z556,Z556⟩,⟨Z1442,Z5252,Z1442,Z1442⟩,⟨Z2158,(R (R Z7117 u24 24) u88 88),Z2158,Z2158⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3413,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z930,Z4785,Z930,Z930⟩,⟨Z1723,(R (R Z5605 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u45 Z2298 45),(R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z286,Z3674,Z286,Z286⟩,⟨Z1127,Z4953,Z1127,Z1127⟩,⟨Z1852,(R (R Z6733 u16 16) u80 80),Z1852,Z1852⟩,⟨(R u49 Z2505 49),(R (R Z7568 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z475,Z4030,Z475,Z475⟩,⟨Z1356,(R Z5115 u14 14),Z1356,Z1356⟩,⟨Z2001,Z6862,Z2001,Z2001⟩,⟨(R (R Z2675 u120 120) u124 124),Z7706,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z579,Z4470,Z579,Z579⟩,⟨(R u29 Z1473 29),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2182,Z7205,Z2182,Z2182⟩,Z2992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u126 (R Z3205 u125 125) 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z614 u80 80),(R Z4592 u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1532 93),(R Z5390 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2223,(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),Z2223,Z2223⟩⟩,⟨⟨Z165,Z3501,Z165,Z165⟩,⟨Z984,(R Z4841 u103 103),Z984,Z984⟩,⟨Z1770,(R Z5681 u103 103),Z1770,Z1770⟩,⟨(R u109 Z2359 109),(R (R Z7452 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z310,Z3730,Z310,Z310⟩,⟨Z1186,Z5007,Z1186,Z1186⟩,⟨(R u45 Z1873 45),(R (R Z6788 u16 16) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2525 49),Z7611,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z507,(R Z4138 u14 14),Z507,Z507⟩,⟨Z1394,(R (R Z5157 u14 14) u103 103),Z1394,Z1394⟩,⟨(R u56 Z2049 56),(R (R Z6977 u24 24) u88 88),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z2778 126),Z7748,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 (R Z3263 u125 125) 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z767,(R (R Z4700 u60 60) u124 124),Z767,Z767⟩,⟨(R u93 Z1590 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2243,Z7345,Z2243,Z2243⟩⟩,⟨⟨Z185,Z3582,Z185,Z185⟩,⟨Z1019,(R Z4876 u103 103),Z1019,Z1019⟩,⟨Z1819,Z5733,Z1819,Z1819⟩,⟨(R u109 Z2412 109),(R (R Z7470 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z349 u103 103),Z3793,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1286 93),(R Z5059 u14 14),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1950,(R (R Z6818 u24 24) u88 88),Z1950,Z1950⟩,⟨(R u113 Z2558 113),(R (R Z7649 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z541,(R (R (R Z4177 u14 14) u60 60) u124 124),Z541,Z541⟩,⟨Z1415,Z5215,Z1415,Z1415⟩,⟨(R u109 Z2110 109),(R (R Z7073 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u56 Z2851 56),Z7813,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3339,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z906,(R Z4761 u14 14),Z906,Z906⟩,⟨(R (R Z1656 u80 80) u88 88),Z5536,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2275,(R (R Z7405 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨Z247,Z3637,Z247,Z247⟩,⟨(R u93 Z1077 93),(R (R (R Z4918 u14 14) u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1835,(R (R Z5804 u60 60) u124 124),Z1835,Z1835⟩,⟨Z2469,(R (R Z7506 u24 24) u88 88),Z2469,Z2469⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3855,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1341,(R Z5090 u14 14),Z1341,Z1341⟩,⟨Z1972,Z6840,Z1972,Z1972⟩,⟨(R u113 Z2612 113),(R (R Z7671 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z560,(R (R Z4303 u60 60) u124 124),Z560,Z560⟩,⟨Z1450,Z5261,Z1450,Z1450⟩,⟨Z2165,Z7147,Z2165,Z2165⟩,Z2956⟩⟩,⟨⟨⟨Z139,Z3430,Z139,Z139⟩,⟨Z934,Z4800,Z934,Z934⟩,⟨Z1736,(R (R Z5622 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u45 Z2306 45),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z290,Z3683,Z290,Z290⟩,⟨Z1139,Z4970,Z1139,Z1139⟩,⟨Z1856,(R (R Z6752 u24 24) u88 88),Z1856,Z1856⟩,⟨(R u113 Z2509 113),(R (R Z7572 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z488,(R (R Z4040 u60 60) u124 124),Z488,Z488⟩,⟨Z1360,(R (R (R Z5124 u14 14) u60 60) u124 124),Z1360,Z1360⟩,⟨Z2032,Z6869,Z2032,Z2032⟩,⟨Z2681,Z7710,Z2681,Z2681⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4503 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1484 93),Z5313,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2186,Z7218,Z2186,Z2186⟩,(R Z3023 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3042 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z593,Z4535,Z593,Z593⟩,⟨(R u93 Z1493 93),Z5352,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2198,(R (R Z7231 u24 24) u88 88),Z2198,Z2198⟩⟩,⟨⟨Z149,Z3464,Z149,Z149⟩,⟨Z962,Z4815,Z962,Z962⟩,⟨Z1753,(R (R Z5644 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u109 Z2318 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z295,Z3691,Z295,Z295⟩,⟨(R Z1145 u88 88),Z4982,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1861,Z6770,Z1861,Z1861⟩,⟨(R u113 Z2514 113),Z7580,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z496,Z4076,Z496,Z496⟩,⟨Z1380,(R Z5132 u14 14),Z1380,Z1380⟩,⟨Z2037,(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),Z2037,Z2037⟩,⟨(R u113 Z2719 113),Z7723,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3242 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z715,(R (R Z4612 u60 60) u124 124),Z715,Z715⟩,⟨Z1553,Z5403,Z1553,Z1553⟩,⟨Z2231,(R (R Z7301 u16 16) u80 80),Z2231,Z2231⟩⟩,⟨⟨Z174,Z3530,Z174,Z174⟩,⟨Z991,Z4854,Z991,Z991⟩,⟨Z1791,(R (R Z5714 u60 60) u124 124),Z1791,Z1791⟩,⟨(R u109 Z2364 109),(R (R Z7458 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z321,Z3738,Z321,Z321⟩,⟨(R Z1195 u88 88),(R (R Z5026 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z1917 109),Z6795,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2531 49),(R (R Z7634 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z512,(R Z4146 u14 14),Z512,Z512⟩,⟨Z1402,(R (R Z5167 u14 14) u103 103),Z1402,Z1402⟩,⟨Z2071,Z6994,Z2071,Z2071⟩,⟨(R u56 Z2793 56),Z7777,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3300 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z774 u77 77) u80 80),Z4740,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5491 u60 60) u124 124),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2253,Z7375,Z2253,Z2253⟩⟩,⟨⟨Z190,Z3613,Z190,Z190⟩,⟨Z1031,(R (R Z4895 u60 60) u124 124),Z1031,Z1031⟩,⟨Z1824,(R (R Z5758 u60 60) u124 124),Z1824,Z1824⟩,⟨Z2446,(R (R Z7486 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨Z354,Z3813,Z354,Z354⟩,⟨Z1304,(R (R Z5065 u14 14) u103 103),Z1304,Z1304⟩,⟨Z1957,(R (R Z6823 u24 24) u88 88),Z1957,Z1957⟩,⟨(R u49 Z2579 49),(R (R Z7654 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z546,Z4198,Z546,Z546⟩,⟨Z1424,Z5229,Z1424,Z1424⟩,⟨(R u109 Z2128 109),(R (R Z7095 u24 24) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u56 (R Z2866 u24 24) 56)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3384,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z922,Z4771,Z922,Z922⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5560 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2286,(R (R Z7415 u16 16) u80 80),Z2286,Z2286⟩⟩,⟨⟨Z276,Z3645,Z276,Z276⟩,⟨Z1101,(R Z4929 u103 103),Z1101,Z1101⟩,⟨Z1845,(R (R (R Z5829 u60 60) u103 103) u124 124),Z1845,Z1845⟩,⟨Z2482,Z7516,Z2482,Z2482⟩⟩,⟨⟨(R u65 Z440 65),Z3868,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1347,(R Z5096 u14 14),Z1347,Z1347⟩,⟨Z1983,Z6849,Z1983,Z1983⟩,⟨(R u113 Z2617 113),(R (R Z7679 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z565,Z4402,Z565,Z565⟩,⟨(R Z1462 u124 124),Z5278,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2174,(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),Z2174,Z2174⟩,(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3049 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z601,(R (R Z4544 u60 60) u124 124),Z601,Z601⟩,⟨(R u29 Z1502 29),Z5368,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2212,Z7241,Z2212,Z2212⟩⟩,⟨⟨Z158,Z3489,Z158,Z158⟩,⟨Z970,(R (R Z4823 u60 60) u124 124),Z970,Z970⟩,⟨Z1758,Z5658,Z1758,Z1758⟩,⟨Z2329,(R (R Z7442 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z299,Z3712,Z299,Z299⟩,⟨Z1160,Z4991,Z1160,Z1160⟩,⟨Z1865,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z1865,Z1865⟩,⟨(R u113 Z2518 113),Z7599,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z500,(R (R Z4110 u60 60) u124 124),Z500,Z500⟩,⟨Z1384,(R (R Z5140 u14 14) u103 103),Z1384,Z1384⟩,⟨Z2041,(R (R Z6947 u24 24) u88 88),Z2041,Z2041⟩,⟨(R u56 Z2747 56),Z7738,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3246 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z721 u77 77) u80 80),Z4655,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1564 29),(R Z5435 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2236,Z7311,Z2236,Z2236⟩⟩,⟨⟨Z178,Z3540,Z178,Z178⟩,⟨Z998,Z4861,Z998,Z998⟩,⟨Z1811,Z5720,Z1811,Z1811⟩,⟨(R u45 Z2384 45),(R (R Z7462 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z331,Z3760,Z331,Z331⟩,⟨(R Z1199 u88 88),(R (R (R Z5033 u60 60) u103 103) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1937,(R (R Z6806 u24 24) u88 88),Z1937,Z1937⟩,⟨(R u113 Z2551 113),(R (R Z7638 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z519,(R Z4154 u14 14),Z519,Z519⟩,⟨Z1408,(R (R (R Z5180 u14 14) u60 60) u124 124),Z1408,Z1408⟩,⟨(R (R Z2079 u103 103) u120 120),Z7016,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7784,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3320,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4744,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1629 u16 16),(R (R Z5518 u60 60) u124 124),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2266 u60 60),(R (R Z7398 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3617,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1038 u88 88),(R Z4908 u14 14),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1828,(R (R Z5771 u60 60) u124 124),Z1828,Z1828⟩,⟨(R Z2457 u16 16),Z7492,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3830,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1327,(R Z5077 u14 14),Z1327,Z1327⟩,⟨Z1963,(R (R Z6827 u24 24) u88 88),Z1963,Z1963⟩,⟨(R u49 Z2589 49),(R (R Z7661 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z551,(R Z4223 u103 103),Z551,Z551⟩,⟨(R Z1437 u60 60),(R (R Z5244 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2151,(R (R Z7112 u24 24) u88 88),Z2151,Z2151⟩,(R u113 Z2927 113)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3395,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z927,Z4779,Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5574 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2293 u124 124),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z283,Z3652,Z283,Z283⟩,⟨(R Z1118 u24 24),Z4937,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1849,(R (R Z6716 u16 16) u80 80),Z1849,Z1849⟩,⟨(R Z2486 u80 80),Z7547,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R Z455 u77 77),Z4007,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1353,(R Z5106 u14 14),Z1353,Z1353⟩,⟨Z1996,Z6857,Z1996,Z1996⟩,⟨(R Z2652 u60 60),Z7691,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z573,Z4426,Z573,Z573⟩,⟨(R u29 Z1468 29),(R Z5285 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2178,(R (R Z7195 u16 16) u80 80),Z2178,Z2178⟩,(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 Z3198 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z611,(R (R Z4579 u60 60) u124 124),Z611,Z611⟩,⟨(R u93 Z1529 93),Z5377,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2219,Z7271,Z2219,Z2219⟩⟩,⟨⟨Z162,Z3496,Z162,Z162⟩,⟨Z980,(R (R Z4835 u60 60) u124 124),Z980,Z980⟩,⟨Z1762,Z5674,Z1762,Z1762⟩,⟨(R u109 Z2356 109),(R (R Z7447 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z306,Z3724,Z306,Z306⟩,⟨(R Z1171 u24 24),(R Z5004 u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1869,(R (R Z6785 u16 16) u80 80),Z1869,Z1869⟩,⟨Z2522,Z7608,Z2522,Z2522⟩⟩,⟨⟨Z504,(R Z4124 u14 14),Z504,Z504⟩,⟨Z1391,(R (R (R Z5145 u14 14) u60 60) u124 124),Z1391,Z1391⟩,⟨(R u56 Z2046 56),(R (R Z6973 u24 24) u88 88),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u126 Z2769 126),Z7743,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 (R Z3259 u125 125) 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z746 u13 13) u16 16),(R (R Z4684 u60 60) u124 124),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1581 93),(R Z5456 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2240,(R (R Z7335 u24 24) u88 88),Z2240,Z2240⟩⟩,⟨⟨Z182,Z3566,Z182,Z182⟩,⟨Z1005,Z4869,Z1005,Z1005⟩,⟨Z1815,(R Z5727 u103 103),Z1815,Z1815⟩,⟨(R u45 Z2397 45),(R (R Z7467 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z343,Z3764,Z343,Z343⟩,⟨(R u29 Z1266 29),(R (R Z5048 u60 60) u124 124),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1947,Z6811,Z1947,Z1947⟩,⟨(R u113 Z2555 113),(R (R Z7645 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z534,(R Z4162 u14 14),Z534,Z534⟩,⟨Z1412,(R (R Z5205 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2083,Z7060,Z2083,Z2083⟩,⟨(R u56 Z2845 56),Z7802,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3333,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z883,(R Z4756 u14 14),Z883,Z883⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5529 u60 60) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2270,(R (R Z7402 u16 16) u80 80),Z2270,Z2270⟩⟩,⟨⟨(R u65 Z232 65),Z3632,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1044 29),(R (R Z4913 u14 14) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,(R (R (R Z5793 u60 60) u103 103) u124 124),Z1832,Z1832⟩,⟨(R Z2461 u16 16),(R (R Z7501 u24 24) u88 88),(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨Z386,Z3850,Z386,Z386⟩,⟨Z1335,(R (R (R Z5085 u14 14) u60 60) u124 124),Z1335,Z1335⟩,⟨Z1968,Z6831,Z1968,Z1968⟩,⟨(R u113 Z2603 113),(R (R Z7665 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z557,(R (R Z4242 u60 60) u124 124),Z557,Z557⟩,⟨Z1444,Z5253,Z1444,Z1444⟩,⟨Z2159,Z7120,Z2159,Z2159⟩,(R u113 Z2939 113)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3417,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z931,Z4790,Z931,Z931⟩,⟨Z1733,(R (R Z5614 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u45 Z2299 45),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z287,Z3675,Z287,Z287⟩,⟨Z1128,Z4954,Z1128,Z1128⟩,⟨Z1853,(R (R Z6736 u24 24) u88 88),Z1853,Z1853⟩,⟨(R u113 Z2506 113),(R (R Z7569 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z481 u14 14),Z4031,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1357,(R Z5118 u14 14),Z1357,Z1357⟩,⟨Z2002,Z6863,Z2002,Z2002⟩,⟨(R (R Z2676 u120 120) u124 124),Z7707,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z580,Z4472,Z580,Z580⟩,⟨(R u29 Z1474 29),(R (R Z5295 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2183,Z7208,Z2183,Z2183⟩,(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u126 (R Z3206 u125 125) 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z615,Z4595,Z615,Z615⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5392 u103 103),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2224,(R (R Z7296 u16 16) u80 80),Z2224,Z2224⟩⟩,⟨⟨Z166,Z3503,Z166,Z166⟩,⟨Z985,(R (R Z4846 u60 60) u124 124),Z985,Z985⟩,⟨Z1782,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1782,Z1782⟩,⟨(R u109 Z2360 109),(R (R Z7453 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z315,Z3732,Z315,Z315⟩,⟨Z1187,(R (R Z5009 u60 60) u124 124),Z1187,Z1187⟩,⟨(R u45 Z1885 45),(R (R Z6791 u16 16) u80 80),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2526 49),Z7612,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z508,(R Z4140 u14 14),Z508,Z508⟩,⟨Z1395,(R Z5158 u14 14),Z1395,Z1395⟩,⟨(R u56 Z2050 56),(R (R Z6978 u24 24) u88 88),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2779,Z7769,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3264,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z768,(R Z4733 u14 14),Z768,Z768⟩,⟨(R u93 Z1591 93),(R (R Z5478 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2246,Z7363,Z2246,Z2246⟩⟩,⟨⟨Z186,Z3585,Z186,Z186⟩,⟨Z1024,(R Z4878 u103 103),Z1024,Z1024⟩,⟨Z1820,(R (R Z5735 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7473 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R Z350 u103 103),Z3794,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1287 93),(R Z5060 u14 14),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1951,(R (R Z6819 u24 24) u88 88),Z1951,Z1951⟩,⟨Z2574,(R (R Z7650 u24 24) u88 88),Z2574,Z2574⟩⟩,⟨⟨Z542,(R (R (R Z4178 u14 14) u60 60) u124 124),Z542,Z542⟩,⟨Z1416,Z5217,Z1416,Z1416⟩,⟨(R u109 Z2115 109),(R (R Z7074 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u56 Z2852 56),Z7818,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3351,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z907,(R Z4763 u14 14),Z907,Z907⟩,⟨(R (R Z1657 u80 80) u88 88),Z5537,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2277,(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),Z2277,Z2277⟩⟩,⟨⟨Z250,Z3639,Z250,Z250⟩,⟨(R u93 Z1082 93),Z4921,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1836,(R (R Z5808 u60 60) u124 124),Z1836,Z1836⟩,⟨Z2472,(R (R Z7507 u24 24) u88 88),Z2472,Z2472⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3856,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1342,(R Z5091 u14 14),Z1342,Z1342⟩,⟨Z1973,Z6841,Z1973,Z1973⟩,⟨(R u113 Z2613 113),(R (R Z7673 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z561,(R Z4338 u103 103),Z561,Z561⟩,⟨Z1451,Z5262,Z1451,Z1451⟩,⟨Z2166,Z7148,Z2166,Z2166⟩,Z2966⟩⟩,⟨⟨⟨Z141,Z3434,Z141,Z141⟩,⟨Z941,Z4802,Z941,Z941⟩,⟨Z1737,(R Z5627 u103 103),Z1737,Z1737⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩⟩,⟨⟨Z291,Z3684,Z291,Z291⟩,⟨Z1140,(R Z4971 u103 103),Z1140,Z1140⟩,⟨Z1857,Z6759,Z1857,Z1857⟩,⟨(R u113 Z2510 113),(R (R Z7573 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z489,(R Z4050 u14 14),Z489,Z489⟩,⟨Z1362,(R Z5127 u14 14),Z1362,Z1362⟩,⟨(R u56 Z2033 56),Z6874,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u49 Z2682 49),Z7711,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z587 u16 16),Z4519,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z5324 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2187,(R (R Z7227 u24 24) u88 88),Z2187,Z2187⟩,(R Z3025 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u127 Z3043 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z594,(R (R Z4541 u60 60) u124 124),Z594,Z594⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5358,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨Z2199,(R (R Z7232 u24 24) u88 88),Z2199,Z2199⟩⟩,⟨⟨Z150,Z3465,Z150,Z150⟩,⟨Z967,Z4817,Z967,Z967⟩,⟨Z1754,Z5654,Z1754,Z1754⟩,⟨(R u109 Z2319 109),(R (R Z7436 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z296,Z3707,Z296,Z296⟩,⟨Z1146,(R Z4983 u103 103),Z1146,Z1146⟩,⟨Z1862,Z6774,Z1862,Z1862⟩,⟨(R u113 Z2515 113),Z7582,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z497,Z4078,Z497,Z497⟩,⟨Z1381,(R Z5133 u14 14),Z1381,Z1381⟩,⟨(R u56 Z2038 56),(R (R Z6938 u16 16) u80 80),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u113 Z2720 113),Z7733,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3243 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z718 u77 77) u80 80),(R Z4622 u103 103),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5405 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2232,(R (R Z7302 u16 16) u80 80),Z2232,Z2232⟩⟩,⟨⟨Z175,Z3531,Z175,Z175⟩,⟨Z992,(R (R Z4856 u60 60) u124 124),Z992,Z992⟩,⟨Z1799,(R Z5717 u103 103),Z1799,Z1799⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z7459 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z323,Z3756,Z323,Z323⟩,⟨(R Z1196 u88 88),(R Z5029 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1920 u103 103),Z6799,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2532 49),(R (R Z7635 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z513,(R Z4147 u14 14),Z513,Z513⟩,⟨Z1404,(R (R (R (R Z5169 u14 14) u60 60) u103 103) u124 124),Z1404,Z1404⟩,⟨Z2074,Z6995,Z2074,Z2074⟩,⟨(R u56 Z2797 56),Z7778,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u126 Z3306 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z776 u77 77),Z4741,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1606,Z5494,Z1606,Z1606⟩,⟨Z2255,Z7376,Z2255,Z2255⟩⟩,⟨⟨Z191,Z3614,Z191,Z191⟩,⟨Z1035,(R Z4904 u14 14),Z1035,Z1035⟩,⟨Z1825,(R Z5761 u103 103),Z1825,Z1825⟩,⟨Z2447,(R (R Z7488 u16 16) u80 80),Z2447,Z2447⟩⟩,⟨⟨Z357,Z3823,Z357,Z357⟩,⟨Z1307,(R Z5066 u14 14),Z1307,Z1307⟩,⟨Z1960,(R (R Z6824 u24 24) u88 88),Z1960,Z1960⟩,⟨(R u49 Z2586 49),(R (R Z7655 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z547,Z4210,Z547,Z547⟩,⟨Z1425,Z5230,Z1425,Z1425⟩,⟨Z2133,(R (R Z7107 u24 24) u88 88),Z2133,Z2133⟩,Z2893⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3385,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z923,Z4773,Z923,Z923⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5561 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2289 u124 124),(R (R Z7416 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z277,Z3647,Z277,Z277⟩,⟨Z1114,Z4931,Z1114,Z1114⟩,⟨Z1846,(R (R Z5840 u60 60) u124 124),Z1846,Z1846⟩,⟨(R Z2483 u80 80),Z7532,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z441 65),Z3875,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1348,(R Z5097 u14 14),Z1348,Z1348⟩,⟨Z1984,Z6850,Z1984,Z1984⟩,⟨Z2626,Z7688,Z2626,Z2626⟩⟩,⟨⟨Z567,(R (R Z4410 u60 60) u124 124),Z567,Z567⟩,⟨(R Z1463 u124 124),Z5279,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2175,(R (R Z7191 u16 16) u80 80),Z2175,Z2175⟩,(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u126 Z3195 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z605,Z4556,Z605,Z605⟩,⟨(R u29 Z1505 29),(R (R Z5370 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2214,Z7242,Z2214,Z2214⟩⟩,⟨⟨Z159,Z3491,Z159,Z159⟩,⟨Z971,Z4827,Z971,Z971⟩,⟨Z1759,(R (R Z5660 u60 60) u124 124),Z1759,Z1759⟩,⟨(R u45 Z2330 45),(R (R Z7444 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z300,Z3716,Z300,Z300⟩,⟨Z1167,(R Z4994 u103 103),Z1167,Z1167⟩,⟨Z1866,(R (R Z6782 u16 16) u80 80),Z1866,Z1866⟩,⟨(R u113 Z2519 113),Z7601,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z501,(R (R Z4111 u60 60) u124 124),Z501,Z501⟩,⟨Z1385,(R Z5141 u14 14),Z1385,Z1385⟩,⟨(R u56 Z2042 56),(R (R Z6959 u24 24) u88 88),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2750 56),Z7740,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3254 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z722 u77 77),(R (R Z4663 u60 60) u124 124),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1565 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2237,Z7323,Z2237,Z2237⟩⟩,⟨⟨Z179,Z3542,Z179,Z179⟩,⟨Z999,Z4863,Z999,Z999⟩,⟨(R Z1812 u103 103),(R (R Z5722 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u45 Z2386 45),(R (R Z7463 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z332,Z3761,Z332,Z332⟩,⟨Z1200,Z5036,Z1200,Z1200⟩,⟨Z1943,Z6807,Z1943,Z1943⟩,⟨(R u113 Z2552 113),(R (R Z7639 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z522,(R Z4156 u14 14),Z522,Z522⟩,⟨Z1409,(R (R (R Z5184 u14 14) u60 60) u124 124),Z1409,Z1409⟩,⟨(R (R Z2080 u103 103) u120 120),Z7017,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u56 Z2841 56),Z7797,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3325,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4748 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1630 u16 16) u24 24),Z5521,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R Z2267 u60 60),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3618,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1040 u88 88),(R Z4909 u14 14),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1829,(R (R Z5776 u60 60) u124 124),Z1829,Z1829⟩,⟨(R Z2458 u16 16),Z7494,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3843,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1328,(R Z5078 u14 14),Z1328,Z1328⟩,⟨Z1965,(R (R Z6828 u24 24) u88 88),Z1965,Z1965⟩,⟨(R u49 Z2590 49),(R (R Z7662 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z554,(R Z4224 u103 103),Z554,Z554⟩,⟨Z1440,Z5247,Z1440,Z1440⟩,⟨Z2152,(R (R Z7113 u24 24) u88 88),Z2152,Z2152⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3397,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z928,(R (R Z4781 u60 60) u124 124),Z928,Z928⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5578 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2294 u124 124),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z284,Z3671,Z284,Z284⟩,⟨(R Z1119 u24 24),Z4947,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1850,(R (R Z6719 u24 24) u88 88),Z1850,Z1850⟩,⟨(R Z2487 u80 80),Z7552,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z459,Z4011,Z459,Z459⟩,⟨Z1354,(R Z5110 u14 14),Z1354,Z1354⟩,⟨Z1998,Z6858,Z1998,Z1998⟩,⟨Z2664,Z7699,Z2664,Z2664⟩⟩,⟨⟨Z574,(R (R Z4459 u60 60) u124 124),Z574,Z574⟩,⟨(R u29 Z1469 29),(R Z5286 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2179,(R (R Z7196 u16 16) u80 80),Z2179,Z2179⟩,(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u126 Z3199 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z612 u80 80),(R (R Z4580 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5379 u60 60) u124 124),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2220,Z7273,Z2220,Z2220⟩⟩,⟨⟨Z163,Z3498,Z163,Z163⟩,⟨Z982,Z4838,Z982,Z982⟩,⟨Z1763,(R (R Z5677 u60 60) u124 124),Z1763,Z1763⟩,⟨(R u109 Z2357 109),(R (R Z7448 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z308,Z3726,Z308,Z308⟩,⟨(R Z1172 u24 24),Z5005,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1870,(R (R Z6786 u16 16) u80 80),Z1870,Z1870⟩,⟨(R u49 Z2523 49),Z7609,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z505,(R Z4130 u14 14),Z505,Z505⟩,⟨Z1392,(R (R Z5149 u14 14) u103 103),Z1392,Z1392⟩,⟨(R u56 Z2047 56),(R (R Z6974 u24 24) u88 88),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2770,Z7744,Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 (R Z3260 u125 125) 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z747 u13 13) u16 16),(R (R Z4698 u60 60) u124 124),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1582 93),Z5458,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2241,(R (R Z7336 u24 24) u88 88),Z2241,Z2241⟩⟩,⟨⟨Z183,Z3572,Z183,Z183⟩,⟨Z1009,Z4871,Z1009,Z1009⟩,⟨(R Z1817 u103 103),(R (R (R Z5729 u60 60) u103 103) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u109 Z2409 109),(R (R Z7468 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z347,Z3773,Z347,Z347⟩,⟨(R u29 Z1267 29),(R Z5057 u14 14),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1948,Z6812,Z1948,Z1948⟩,⟨(R u113 Z2556 113),(R (R Z7646 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z536,(R Z4164 u14 14),Z536,Z536⟩,⟨Z1413,Z5211,Z1413,Z1413⟩,⟨(R u45 Z2084 45),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 Z2846 56),Z7808,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3335,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z894,(R Z4757 u14 14),Z894,Z894⟩,⟨(R Z1654 u88 88),(R Z5534 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2272,(R (R Z7403 u16 16) u80 80),Z2272,Z2272⟩⟩,⟨⟨(R u65 Z233 65),Z3633,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1070 93),(R Z4915 u14 14),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1833,Z5796,Z1833,Z1833⟩,⟨Z2466,(R (R Z7503 u24 24) u88 88),Z2466,Z2466⟩⟩,⟨⟨Z392,Z3852,Z392,Z392⟩,⟨Z1336,(R Z5088 u14 14),Z1336,Z1336⟩,⟨Z1969,Z6833,Z1969,Z1969⟩,⟨(R u113 Z2604 113),(R (R Z7666 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z558,(R (R Z4243 u60 60) u124 124),Z558,Z558⟩,⟨Z1445,(R (R Z5255 u60 60) u124 124),Z1445,Z1445⟩,⟨Z2161,Z7129,Z2161,Z2161⟩,(R Z2942 u125 125)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3418,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z932,(R Z4791 u103 103),Z932,Z932⟩,⟨Z1734,Z5618,Z1734,Z1734⟩,⟨(R u45 Z2302 45),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z288,Z3679,Z288,Z288⟩,⟨Z1131,Z4955,Z1131,Z1131⟩,⟨Z1854,Z6743,Z1854,Z1854⟩,⟨(R u113 Z2507 113),(R (R Z7570 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z483,(R (R Z4038 u60 60) u124 124),Z483,Z483⟩,⟨Z1358,(R (R Z5119 u14 14) u103 103),Z1358,Z1358⟩,⟨Z2030,Z6864,Z2030,Z2030⟩,⟨(R (R Z2679 u120 120) u124 124),Z7708,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z581,Z4492,Z581,Z581⟩,⟨(R u29 Z1477 29),(R (R Z5300 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2184,Z7209,Z2184,Z2184⟩,Z2999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u126 (R Z3207 u125 125) 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z616 u80 80),Z4596,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1534 93),(R (R (R Z5394 u60 60) u103 103) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2225,(R (R Z7298 u16 16) u80 80),Z2225,Z2225⟩⟩,⟨⟨Z167,Z3505,Z167,Z167⟩,⟨Z986,Z4850,Z986,Z986⟩,⟨Z1783,(R (R Z5690 u60 60) u124 124),Z1783,Z1783⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z7454 u16 16) u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z318,Z3733,Z318,Z318⟩,⟨Z1190,(R (R Z5018 u60 60) u124 124),Z1190,Z1190⟩,⟨(R u45 Z1886 45),(R (R Z6792 u16 16) u80 80),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2528 49),Z7613,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z509,(R Z4141 u14 14),Z509,Z509⟩,⟨Z1396,(R (R (R Z5162 u14 14) u60 60) u124 124),Z1396,Z1396⟩,⟨Z2052,(R (R Z6980 u24 24) u88 88),Z2052,Z2052⟩,⟨(R u126 Z2780 126),Z7770,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u56 Z3284 56),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z771 u77 77) u80 80),Z4734,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5481 u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2247,Z7364,Z2247,Z2247⟩⟩,⟨⟨Z187,Z3589,Z187,Z187⟩,⟨Z1025,(R (R (R Z4880 u60 60) u103 103) u124 124),Z1025,Z1025⟩,⟨Z1821,Z5738,Z1821,Z1821⟩,⟨(R u109 Z2421 109),(R (R Z7474 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z351 u103 103),Z3797,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1292 93),(R Z5061 u14 14),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1953,(R (R Z6820 u24 24) u88 88),Z1953,Z1953⟩,⟨(R u49 Z2576 49),(R (R Z7651 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z543,(R (R (R Z4179 u14 14) u60 60) u124 124),Z543,Z543⟩,⟨Z1418,(R (R Z5219 u60 60) u124 124),Z1418,Z1418⟩,⟨(R u109 Z2116 109),(R (R Z7075 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u56 Z2857 56),Z7823,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3352,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z908,(R (R (R Z4765 u14 14) u60 60) u124 124),Z908,Z908⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5539 u60 60) u124 124),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2279,(R (R Z7412 u16 16) u80 80),Z2279,Z2279⟩⟩,⟨⟨Z259,Z3641,Z259,Z259⟩,⟨(R u93 Z1083 93),Z4923,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1837,Z1837⟩,⟨Z2473,(R (R Z7508 u24 24) u88 88),Z2473,Z2473⟩⟩,⟨⟨Z406,Z3857,Z406,Z406⟩,⟨Z1343,(R Z5093 u14 14),Z1343,Z1343⟩,⟨Z1974,Z6842,Z1974,Z1974⟩,⟨(R u113 Z2614 113),(R (R Z7674 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z562,(R (R Z4360 u60 60) u124 124),Z562,Z562⟩,⟨Z1453,Z5263,Z1453,Z1453⟩,⟨Z2170,Z7153,Z2170,Z2170⟩,(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨⟨Z146,Z3439,Z146,Z146⟩,⟨Z957,(R Z4805 u103 103),Z957,Z957⟩,⟨Z1749,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1749,Z1749⟩,⟨(R u109 Z2313 109),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z292,Z3686,Z292,Z292⟩,⟨(R Z1142 u88 88),Z4974,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1858,(R (R Z6764 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u113 Z2511 113),(R (R Z7574 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z491,Z4056,Z491,Z491⟩,⟨Z1368,(R Z5129 u14 14),Z1368,Z1368⟩,⟨Z2034,Z6875,Z2034,Z2034⟩,⟨(R u113 Z2708 113),Z7712,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4523 u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1486 93),Z5335,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2188,(R (R Z7228 u24 24) u88 88),Z2188,Z2188⟩,(R u127 Z3037 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29669 ok29669)
