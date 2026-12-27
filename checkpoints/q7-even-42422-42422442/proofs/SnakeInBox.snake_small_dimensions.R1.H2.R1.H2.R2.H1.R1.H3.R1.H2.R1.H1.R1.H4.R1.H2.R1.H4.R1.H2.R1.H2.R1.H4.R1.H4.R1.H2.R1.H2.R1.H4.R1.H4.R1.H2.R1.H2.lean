import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s22594 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117015860944044099) (lf 57349) (lf 57349)) (node (lf 59926403915789) (lf 810742495222071340) (lf 59926403915789) (lf 59926403915789)) (node (lf 53332287332425) (lf 9002947933666353479692) (lf 53332287332425) (lf 53332287332425)) (lf 3440927)) (node (node (lf 9740205138888510980100) (lf 1008885487811084304) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16711622837) (lf 1117015860944044078) (lf 16711622837) (lf 16711622837)) (node (lf 1925351) (lf 828743701202665492) (lf 1925351) (lf 1925351)) (lf 3490133)) (node (node (lf 79724190736521) (lf 1134992876326273052) (lf 79724190736521) (lf 79724190736521)) (node (lf 57729259970569) (lf 1117004865827602496) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980484331) (lf 7305739406784581795878) (lf 16980484331) (lf 16980484331)) (lf 1008885487811190800)) (node (node (lf 1288046537603203086) (lf 1117002666804314142) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 44535388905489) (lf 6789032397843495747592) (lf 44535388905489) (lf 44535388905489)) (node (lf 1892567) (lf 8707908152260916215888) (lf 1892567) (lf 1892567)) (lf 138546787147822))) (node (node (node (lf 1597579) (lf 774698303697960976) (lf 1597579) (lf 1597579)) (node (lf 61026184060967) (lf 1135001672419377196) (lf 61026184060967) (lf 61026184060967)) (node (lf 1007699) (lf 6493992582353198022670) (lf 1007699) (lf 1007699)) (lf 3391789)) (node (node (lf 13624254603) (lf 8265060158517142978576) (lf 13624254603) (lf 13624254603)) (node (lf 8389107741) (lf 8265042163909842763828) (lf 8389107741) (lf 8389107741)) (node (lf 7852564517) (lf 6789194535126662774806) (lf 7852564517) (lf 7852564517)) (lf 3318163)) (node (node (lf 115458788458643) (lf 9298077833243826683932) (lf 115458788458643) (lf 115458788458643)) (node (lf 1044945627757707400) (lf 9298113886230101524552) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1648378493627318318) (lf 8707691961886615994416) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 1008892084880957468)) (node (node (lf 1351717) (lf 94569274654764) (lf 1351717) (lf 1351717)) (node (lf 114912724066449) (lf 9002803816279254106120) (lf 114912724066449) (lf 114912724066449)) (lf 136905641238713) (lf 123151745310774))) (node (node (node (lf 11074084997) (lf 1008898685172187152) (lf 11074084997) (lf 11074084997)) (node (lf 97318323159184) (lf 9298167914032467279916) (lf 97318323159184) (lf 97318323159184)) (node (lf 8389369933) (lf 6789194530728616263694) (lf 8389369933) (lf 8389369933)) (lf 3178809)) (node (node (lf 95118293049477) (lf 963856087935860764) (lf 95118293049477) (lf 95118293049477)) (node (lf 117111747322053) (lf 109955995140150) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 7305703376888051138596) (lf 7449927719) (lf 7449927719)) (lf 3482023)) (node (node (lf 117110136348821) (lf 136350717116446) (lf 117110136348821) (lf 117110136348821)) (node (lf 100344237589254090412032012) (lf 8265105231896812109908) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727597867093) (lf 1098975073887174704) (lf 68727597867093) (lf 68727597867093)) (lf 136347495456798)) (node (node (lf 126455112851618) (lf 11274813494) (lf 126455112851618) (lf 126455112851618)) (node (lf 64327135043605) (lf 1098953083654438920) (lf 64327135043605) (lf 64327135043605)) (lf 3162371) (lf 123158389325888))) (node (node (node (lf 2617434119) (lf 1008885487811018768) (lf 2617434119) (lf 2617434119)) (node (lf 134152768102548) (lf 136347495432238) (lf 134152768102548) (lf 134152768102548)) (node (lf 1843297) (lf 9003056021156922195982) (lf 1843297) (lf 1843297)) (lf 3342661)) (node (node (lf 79174434898054) (lf 8264916049926136627228) (lf 79174434898054) (lf 79174434898054)) (node (lf 15503909063) (lf 1008922871206674486) (lf 15503909063) (lf 15503909063)) (node (lf 15638257833) (lf 882795692824231972) (lf 15638257833) (lf 15638257833)) (lf 79169333739536)) (node (node (lf 1220745) (lf 1008905279020367902) (lf 1220745) (lf 1220745)) (node (lf 8117504253868195217548) (lf 936845487771353136) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905641074869) (lf 9002947964452679057476) (lf 136905641074869) (lf 136905641074869)) (lf 94562496806956)) (node (node (lf 128104984289417) (lf 1008918477992099916) (lf 128104984289417) (lf 128104984289417)) (node (lf 48934106488855) (lf 7674638245168773726220) (lf 48934106488855) (lf 48934106488855)) (lf 3375377) (lf 1008918473160097859)))) (node (node (node (node (lf 286727) (lf 1135043456478969976) (lf 286727) (lf 286727)) (node (lf 90673421238057828838834188) (lf 9297969755648862617644) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12691792317210438565960) (lf 9003056020057410568204) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3178789)) (node (node (lf 9731907719) (lf 918813493921579024) (lf 9731907719) (lf 9731907719)) (node (lf 1007677) (lf 900818886352879668) (lf 1007677) (lf 1007677)) (node (lf 1925283) (lf 936830092259754004) (lf 1925283) (lf 1925283)) (lf 3424599)) (node (node (lf 97316511015049) (lf 963856087936139292) (lf 97316511015049) (lf 97316511015049)) (node (lf 57730333745161) (lf 1117009263874179136) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127639725) (lf 7674737338654227218470) (lf 139104127639725) (lf 139104127639725)) (lf 1134986279256612880)) (node (node (lf 1286289) (lf 1117004865827602462) (lf 1286289) (lf 1286289)) (node (lf 14027432137) (lf 9002641686692668473352) (lf 14027432137) (lf 14027432137)) (node (lf 8121131097) (lf 1099008059235991640) (lf 8121131097) (lf 8121131097)) (lf 963869282075697204))) (node (node (node (lf 872488965) (lf 918813493921300496) (lf 872488965) (lf 872488965)) (node (lf 11142049619144025096206) (lf 7822338316140471222316) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 1810643) (lf 7674584203072756809742) (lf 1810643) (lf 1810643)) (lf 3457327)) (node (node (lf 24740957921293) (lf 8265096187314162008080) (lf 24740957921293) (lf 24740957921293)) (node (lf 581699) (lf 9150503893848021368884) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 7674737329858134196246) (lf 15638241477) (lf 15638241477)) (lf 3514795)) (node (node (lf 10182981046450943836164) (lf 9298113862040845713436) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1679563) (lf 9298167929425630068808) (lf 1679563) (lf 1679563)) (node (lf 15906709681) (lf 8560172052492199690288) (lf 15906709681) (lf 15906709681)) (lf 1134992876326379548)) (node (node (lf 99517145063557) (lf 1135001675372658732) (lf 99517145063557) (lf 99517145063557)) (node (lf 1728595) (lf 9002839845076273135624) (lf 1728595) (lf 1728595)) (lf 8389566573) (lf 138546787147830))) (node (node (node (lf 13221601413) (lf 774698305040252944) (lf 13221601413) (lf 13221601413)) (node (lf 29140480991253) (lf 1116991671687872558) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101305037) (lf 9002803819577788989454) (lf 15101305037) (lf 15101305037)) (lf 3391803)) (node (node (lf 7526974222789667537028) (lf 774711505353801756) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7822338331541218279556) (lf 123151745286198) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 8707655926492527198244) (lf 15638257831) (lf 15638257831)) (lf 3187075)) (node (node (lf 47832447049751) (lf 954857684640038942) (lf 47832447049751) (lf 47832447049751)) (node (lf 100344827939109294114897932) (lf 9298167936022699835476) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 112434676557187077582389332) (lf 8707746009480191049784) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 98967322124340)) (node (node (lf 97318121824421) (lf 109962437656640) (lf 97318121824421) (lf 97318121824421)) (node (lf 102762974726246480931749908) (lf 6493920523659648335884) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3293443) (lf 138546787147840))) (node (node (node (lf 10134560903) (lf 810727102059282448) (lf 10134560903) (lf 10134560903)) (node (lf 31339772698647) (lf 1008916274136809518) (lf 31339772698647) (lf 31339772698647)) (node (lf 12986944728738600517712) (lf 6493992585651732906004) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260743)) (node (node (lf 44531361898509) (lf 963856087935991836) (lf 44531361898509) (lf 44531361898509)) (node (lf 48933166964805) (lf 1117015860944044086) (lf 48933166964805) (lf 48933166964805)) (node (lf 136904835899561) (lf 8560181053094384680996) (lf 136904835899561) (lf 136904835899561)) (lf 810737552788455440)) (node (node (lf 101165137297544) (lf 109955995058206) (lf 101165137297544) (lf 101165137297544)) (node (lf 14027415751) (lf 101163324866616) (lf 14027415751) (lf 14027415751)) (node (lf 9298276040563618513108) (lf 1098986069003272260) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 1008900880973979692)) (node (node (lf 8560081976655523119240) (lf 1135023665605214292) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12617969311018801217558) (lf 7231952416195958210572) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3277077) (lf 963886874261880899)))) (node (node (node (node (lf 1138821) (lf 702640710331105296) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 1116987273641377836) (lf 130303739076749) (lf 130303739076749)) (node (lf 12691900407449987481672) (lf 6493920524759159963662) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3309861)) (node (node (lf 11342520453) (lf 1116971880478670864) (lf 11342520453) (lf 11342520453)) (node (lf 4362575917) (lf 1135006070465806388) (lf 4362575917) (lf 4362575917)) (node (lf 7315726437) (lf 6493992586751244533782) (lf 7315726437) (lf 7315726437)) (lf 3211609)) (node (node (lf 11879456909) (lf 7896107269240841109532) (lf 11879456909) (lf 11879456909)) (node (lf 110514274869385) (lf 1135024762163740736) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676909) (lf 936839987864404006) (lf 15906676909) (lf 15906676909)) (lf 85766403702812)) (node (node (lf 15033663632) (lf 1117009263874179102) (lf 15033663632) (lf 15033663632)) (node (lf 15101206729) (lf 639585919782993928) (lf 15101206729) (lf 15101206729)) (lf 66528305946681) (lf 1008913530995081268))) (node (node (node (lf 1409392645) (lf 774711504548495376) (lf 1409392645) (lf 1409392645)) (node (lf 35737416622097) (lf 7896161321232462676012) (lf 35737416622097) (lf 35737416622097)) (node (lf 1810525) (lf 6789149494732342476814) (lf 1810525) (lf 1810525)) (lf 3375413)) (node (node (lf 42334217805837) (lf 9150548910053085855760) (lf 42334217805837) (lf 42334217805837)) (node (lf 1630403) (lf 9150539922645040398388) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 6789149506826970382372) (lf 15906676901) (lf 15906676901)) (lf 3260777)) (node (node (lf 117108525670547) (lf 9150593952646429409308) (lf 117108525670547) (lf 117108525670547)) (node (lf 1663115) (lf 9150539935839179931724) (lf 1663115) (lf 1663115)) (node (lf 15839592624) (lf 891809490625151024) (lf 15839592624) (lf 15839592624)) (lf 4496818206)) (node (node (lf 8412490009117514285188) (lf 117659019165742) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14295916691) (lf 9002893888271801679880) (lf 14295916691) (lf 14295916691)) (lf 16980541660) (lf 112155286855744))) (node (node (node (lf 1105927) (lf 7895981161854204739600) (lf 1105927) (lf 1105927)) (node (lf 64325255864341) (lf 116553870131246) (lf 64325255864341) (lf 64325255864341)) (node (lf 16980353237) (lf 9002839848374808018958) (lf 16980353237) (lf 16980353237)) (lf 3408193)) (node (node (lf 1171471) (lf 1116985077034582044) (lf 1171471) (lf 1171471)) (node (lf 1630279) (lf 963880277192015926) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 7305739405685070168100) (lf 1908841) (lf 1908841)) (lf 3416479)) (node (node (lf 14429642899) (lf 4295344158) (lf 14429642899) (lf 14429642899)) (node (lf 130305886871693) (lf 9298276023513268551766) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905641320629) (lf 8560226100085774745656) (lf 136905641320629) (lf 136905641320629)) (lf 117659019796566)) (node (node (lf 101716168335497) (lf 123156577386560) (lf 101716168335497) (lf 101716168335497)) (node (lf 121510330671253) (lf 7674521151578461880332) (lf 121510330671253) (lf 121510330671253)) (lf 3482023) (lf 963880277192015939))) (node (node (node (lf 11208351879) (lf 8264952072126085890064) (lf 11208351879) (lf 11208351879)) (node (lf 1515577) (lf 1117004865827602478) (lf 1515577) (lf 1515577)) (node (lf 827427) (lf 7674584206371291693076) (lf 827427) (lf 827427)) (lf 3375437)) (node (node (lf 26939175837705) (lf 8264952078723155656732) (lf 26939175837705) (lf 26939175837705)) (node (lf 57730333745223) (lf 954873077803057216) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835670185) (lf 936838889829171236) (lf 136904835670185) (lf 136904835670185)) (lf 918823943845543952)) (node (node (lf 10478020865789331144716) (lf 109955995140126) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13960298694) (lf 891820486613844036) (lf 13960298694) (lf 13960298694)) (node (lf 9298262528114529304756) (lf 936857580050448454) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 10939269166)) (node (node (lf 3154485291) (lf 1117015864165466208) (lf 3154485291) (lf 3154485291)) (node (lf 14430134423) (lf 9002839847275296391180) (lf 14430134423) (lf 14430134423)) (lf 3375389) (lf 1117009263874179139)))) (node (node (node (node (lf 1335431) (lf 8264843985735028801552) (lf 1335431) (lf 1335431)) (node (lf 129754184654988) (lf 954857684640202796) (lf 129754184654988) (lf 129754184654988)) (node (lf 1007709) (lf 6051207674188580175886) (lf 1007709) (lf 1007709)) (lf 3260711)) (node (node (lf 7379454313395251101828) (lf 9150485859658302554128) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4094074909) (lf 963869282075672628) (lf 4094074909) (lf 4094074909)) (node (lf 7852630117) (lf 738672808166719510) (lf 7852630117) (lf 7852630117)) (lf 3391835)) (node (node (lf 7674638247921714299016) (lf 7822338307344378200092) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 128106595131529) (lf 8265060189303468556360) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127590605) (lf 7231952435987167510576) (lf 139104127590605) (lf 139104127590605)) (lf 918820090991370268)) (node (node (lf 352291) (lf 1135024762163740702) (lf 352291) (lf 352291)) (node (lf 15101206673) (lf 6789194527430081380360) (lf 15101206673) (lf 15101206673)) (lf 66527500640313) (lf 4496818230))) (node (node (node (lf 4630683653) (lf 900812294115098640) (lf 4630683653) (lf 4630683653)) (node (lf 97318390276241) (lf 8265105209906579554348) (lf 97318390276241) (lf 97318390276241)) (node (lf 6510321693) (lf 747675609374965774) (lf 6510321693) (lf 6510321693)) (lf 3359031)) (node (node (lf 95117487743109) (lf 9298275985030361579536) (lf 95117487743109) (lf 95117487743109)) (node (lf 46734412161093) (lf 9298122882434240004148) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 747687704002871332) (lf 7449944167) (lf 7449944167)) (lf 3211631)) (node (node (lf 12147925125) (lf 11274666014) (lf 12147925125) (lf 12147925125)) (node (lf 59928820162629) (lf 9298122895628379537484) (lf 59928820162629) (lf 59928820162629)) (node (lf 129757943038128) (lf 8707800048277673082928) (lf 129757943038128) (lf 129757943038128)) (lf 123156241842206)) (node (node (lf 10847144907794593103878) (lf 954862088324022324) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1744981) (lf 936823495189987336) (lf 1744981) (lf 1744981)) (lf 8389599297) (lf 117658683621440))) (node (node (node (lf 4764803079) (lf 79169132544016) (lf 4764803079) (lf 4764803079)) (node (lf 134702591025317) (lf 109955995140142) (lf 134702591025317) (lf 134702591025317)) (node (lf 16980353181) (lf 891790798927478798) (lf 16980353181) (lf 16980353181)) (lf 3547567)) (node (node (lf 25840603750411) (lf 774704901438930972) (lf 25840603750411) (lf 25840603750411)) (node (lf 98531217821732469624815622) (lf 954875276826345526) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621361843598311496) (lf 8707691955289546227748) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3383707)) (node (node (lf 10134659209) (lf 136347495284766) (lf 10134659209) (lf 10134659209)) (node (lf 130306960629957) (lf 792710508485935116) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104933028053) (lf 9003056044246666379320) (lf 139104933028053) (lf 139104933028053)) (lf 136350717468792)) (node (node (lf 101716168319113) (lf 963880282695057480) (lf 101716168319113) (lf 101716168319113)) (node (lf 1098999269653364884) (lf 7674593209172499939340) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3211529) (lf 1117002666804314179))) (node (node (node (lf 13356032135) (lf 900799095143579664) (lf 13356032135) (lf 13356032135)) (node (lf 66524816023605) (lf 1135023662652096558) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892581) (lf 6789194534027151147028) (lf 1892581) (lf 1892581)) (lf 3244369)) (node (node (lf 10035244958226898321416) (lf 900805692213346332) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 57729796874309) (lf 1135017065582231616) (lf 57729796874309) (lf 57729796874309)) (node (lf 15839617226) (lf 6789194543922755797030) (lf 15839617226) (lf 15839617226)) (lf 963859940119330832)) (node (node (lf 10537312397) (lf 123151745286174) (lf 10537312397) (lf 10537312397)) (node (lf 13960265870) (lf 114357464399952) (lf 13960265870) (lf 13960265870)) (node (lf 2040039) (lf 1044949469739286608) (lf 2040039) (lf 2040039)) (lf 123151745310766)) (node (node (lf 59926403964965) (lf 963864884029014060) (lf 59926403964965) (lf 59926403964965)) (node (lf 48934106603593) (lf 7674737324360576057356) (lf 48934106603593) (lf 48934106603593)) (lf 3490077) (lf 1008923977362178134))))) (node (node (node (node (node (lf 155653) (lf 1117015865977405536) (lf 155653) (lf 155653)) (node (lf 90671650296583557193433100) (lf 7527082324569524437036) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 66526963769429) (lf 1044912086343942156) (lf 66526963769429) (lf 66526963769429)) (lf 3473695)) (node (node (lf 1188989884648439812) (lf 1116971880478588944) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16711622825) (lf 1135030259721961518) (lf 16711622825) (lf 16711622825)) (node (lf 1990887) (lf 9002839851673342902292) (lf 1990887) (lf 1990887)) (lf 3539285)) (node (node (lf 9731956877) (lf 900805692213428252) (lf 9731956877) (lf 9731956877)) (node (lf 57730333810761) (lf 1135019264605519936) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726093) (lf 9002839861568947552294) (lf 15906726093) (lf 15906726093)) (lf 1116982327450206224)) (node (node (lf 1288081172555055126) (lf 1135017065582231582) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 53331750395921) (lf 7231754255613330292744) (lf 53331750395921) (lf 53331750395921)) (node (lf 136355684073686) (lf 9003056057440805912656) (lf 136355684073686) (lf 136355684073686)) (lf 98960543236148))) (node (node (node (lf 1335443) (lf 79167924453392) (lf 1335443) (lf 1335443)) (node (lf 61026184060943) (lf 8265042159511796252716) (lf 61026184060943) (lf 61026184060943)) (node (lf 679963) (lf 6789140487533087719438) (lf 679963) (lf 679963)) (lf 3457325)) (node (node (lf 111060205011083) (lf 9150503874056812068880) (lf 111060205011083) (lf 111060205011083)) (node (lf 4362543153) (lf 9150485879449511854132) (lf 4362543153) (lf 4362543153)) (node (lf 6778560549) (lf 9002803823975835500566) (lf 6778560549) (lf 6778560549)) (lf 3375457)) (node (node (lf 1220629) (lf 7896161312436369653788) (lf 1220629) (lf 1220629)) (node (lf 1044949476249747592) (lf 8265105225299742343240) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1648378493627318318) (lf 9002839867066505691184) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 1116982328255512604)) (node (node (lf 10773348923200854310916) (lf 94569274802220) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027432081) (lf 7231952413996934955016) (lf 14027432081) (lf 14027432081)) (lf 136905574121656) (lf 123158389325878))) (node (node (node (lf 13221568645) (lf 1116985076229275664) (lf 13221568645) (lf 13221568645)) (node (lf 3691421747) (lf 9298276000423524368428) (lf 3691421747) (lf 3691421747)) (node (lf 6241755165) (lf 7674638246268285353998) (lf 6241755165) (lf 6241755165)) (lf 3211577)) (node (node (lf 112710479093893) (lf 1008892084880654364) (lf 112710479093893) (lf 112710479093893)) (node (lf 117111478853765) (lf 112155286831158) (lf 117111478853765) (lf 117111478853765)) (node (lf 6912794663) (lf 7674638258362913259556) (lf 6912794663) (lf 6912794663)) (lf 3195253)) (node (node (lf 7822230220957683957892) (lf 138549740404766) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 100344827885064449117683724) (lf 9150548947436481200212) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727597867061) (lf 7305793459875714990136) (lf 68727597867061) (lf 68727597867061)) (lf 138546787147806)) (node (node (lf 1035920284480454790) (lf 109962437656630) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 102762974726248130400632900) (lf 9003056017858387312648) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3195139) (lf 136350381572160))) (node (node (node (lf 4764917767) (lf 1116971880478523408) (lf 4764917767) (lf 4764917767)) (node (lf 134152566636692) (lf 138546787123246) (lf 134152566636692) (lf 134152566636692)) (node (lf 6510321753) (lf 1098956382189502478) (lf 6510321753) (lf 6510321753)) (lf 3162439)) (node (node (lf 1187857) (lf 9150359765465805717532) (lf 1187857) (lf 1187857)) (node (lf 14430036103) (lf 1008923970718318646) (lf 14430036103) (lf 14430036103)) (node (lf 16712016101) (lf 8560172045895129923620) (lf 16712016101) (lf 16712016101)) (lf 92369916657680)) (node (node (lf 1515669) (lf 1116991671687872542) (lf 1515669) (lf 1515669)) (node (lf 8707800064226900869260) (lf 1098975073886666779) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104664461525) (lf 1044942872669519940) (lf 139104664461525) (lf 139104664461525)) (lf 954857684640227372)) (node (node (lf 128105521160329) (lf 1117004869049188428) (lf 128105521160329) (lf 128105521160329)) (node (lf 12617996333166656897094) (lf 792710506137124876) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3408145) (lf 1117004868713644108)))) (node (node (node (node (lf 548871) (lf 1135043453861691459) (lf 548871) (lf 548871)) (node (lf 97318390243469) (lf 94562295398444) (lf 97318390243469) (lf 97318390243469)) (node (lf 12691900407449987498068) (lf 1098955282677874700) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3195173)) (node (node (lf 11342520455) (lf 954842291477413904) (lf 11342520455) (lf 11342520455)) (node (lf 417835) (lf 918833285130797108) (lf 417835) (lf 417835)) (node (lf 1990819) (lf 9002947938064399990804) (lf 1990819) (lf 1990819)) (lf 3490135)) (node (node (lf 11879456911) (lf 1008892084880932892) (lf 11879456911) (lf 11879456911)) (node (lf 99135164195684672269221896) (lf 1135023662652096576) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 130307900154029) (lf 891803991590617126) (lf 130307900154029) (lf 130307900154029)) (lf 85766403506204)) (node (node (lf 1843357) (lf 1135019264605519902) (lf 1843357) (lf 1843357)) (node (lf 15101206733) (lf 6493893499862860808200) (lf 15101206733) (lf 15101206733)) (lf 8121131065) (lf 1008905279020367907))) (node (node (node (lf 1409359877) (lf 1008885487810887696) (lf 1409359877) (lf 1409359877)) (node (lf 1450033) (lf 8265060173910305767468) (lf 1450033) (lf 1450033)) (node (lf 1810635) (lf 738668410120208398) (lf 1810635) (lf 1810635)) (lf 3506479)) (node (node (lf 42333143965709) (lf 9150539902853831098384) (lf 42333143965709) (lf 42333143965709)) (node (lf 614467) (lf 9298077846437966217268) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 936831191771381782) (lf 15638241445) (lf 15638241445)) (lf 3178857)) (node (node (lf 10182981059645083369476) (lf 8265105201110486532124) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 15772262603) (lf 9298276015816687157320) (lf 15772262603) (lf 15772262603)) (node (lf 15906513073) (lf 7674737344151785357360) (lf 15906513073) (lf 15906513073)) (lf 11275624478)) (node (node (lf 125906229469349) (lf 11274813486) (lf 125906229469349) (lf 125906229469349)) (node (lf 5839167571) (lf 7674728314962298044424) (lf 5839167571) (lf 5839167571)) (lf 114852565098911132447113276) (lf 109962102112320))) (node (node (node (lf 11074183301) (lf 7379472327789397770256) (lf 11074183301) (lf 11074183301)) (node (lf 64324987412517) (lf 1135006070465789998) (lf 64324987412517) (lf 64324987412517)) (node (lf 16980386013) (lf 7231952417295469838350) (lf 16980386013) (lf 16980386013)) (lf 3506491)) (node (node (lf 7527046280383705464964) (lf 92369446240284) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8412634141899923931268) (lf 136347495432246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892551) (lf 792723701753053220) (lf 1892551) (lf 1892551)) (lf 3219847)) (node (node (lf 10256632915856606773254) (lf 1008900880973791262) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 114912724082829) (lf 9298276022413756923988) (lf 114912724082829) (lf 114912724082829)) (node (lf 112434528969722038816768052) (lf 9002893914660080746552) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 11275624502)) (node (node (lf 92919941079177) (lf 112161460944960) (lf 92919941079177) (lf 92919941079177)) (node (lf 134704470319301) (lf 6789068428839538032652) (lf 134704470319301) (lf 134704470319301)) (lf 3326211) (lf 918844280247222339))) (node (node (node (lf 11208302727) (lf 7527082309176361648144) (lf 11208302727) (lf 11208302727)) (node (lf 30239992635415) (lf 1117002666804314158) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101296848) (lf 6789140490831622602772) (lf 15101296848) (lf 15101296848)) (lf 3293511)) (node (node (lf 26939175854089) (lf 1008892084880785436) (lf 26939175854089) (lf 26939175854089)) (node (lf 48933703852103) (lf 1135030259721961526) (lf 48933703852103) (lf 48933703852103)) (node (lf 16712016073) (lf 936838888352776228) (lf 16712016073) (lf 16712016073)) (lf 89619861782544)) (node (node (lf 237595) (lf 123151745204254) (lf 237595) (lf 237595)) (node (lf 14027415695) (lf 1098979471933243419) (lf 14027415695) (lf 14027415695)) (node (lf 9298276040563618513076) (lf 8707908145663846449220) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 1116987276527599660)) (node (node (lf 8560118005452542083208) (lf 1008923975550238806) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12617996333166656798742) (lf 7674674273965792755724) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3162391) (lf 1008922875703066708)))) (node (node (node (node (lf 1204357) (lf 702640711002193936) (lf 1204357) (lf 1204357)) (node (lf 96768634421388) (lf 1135001672419295276) (lf 96768634421388) (lf 96768634421388)) (node (lf 778333) (lf 6789068429939049660430) (lf 778333) (lf 778333)) (lf 3326245)) (node (node (lf 11342585993) (lf 1134986279256588304) (lf 11342585993) (lf 11342585993)) (node (lf 4362575901) (lf 900818886352961588) (lf 4362575901) (lf 4362575901)) (node (lf 7852597349) (lf 7231862349700968775702) (lf 7852597349) (lf 7852597349)) (lf 3277145)) (node (node (lf 14026940557) (lf 8265042150715703230492) (lf 14026940557) (lf 14026940557)) (node (lf 114912455614601) (lf 1117015860944044096) (lf 114912455614601) (lf 114912455614601)) (node (lf 16980484301) (lf 9002947947960004640806) (lf 16980484301) (lf 16980484301)) (lf 89620667170844)) (node (node (lf 1335331) (lf 1135023662652096542) (lf 1335331) (lf 1335331)) (node (lf 1712329) (lf 8559928836122088685576) (lf 1712329) (lf 1712329)) (lf 8121032793) (lf 1116991674574110772))) (node (node (node (lf 2483134469) (lf 92368640786448) (lf 2483134469) (lf 2483134469)) (node (lf 35737416605713) (lf 8265096202707324796972) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510321749) (lf 7231871352502177021966) (lf 6510321749) (lf 6510321749)) (lf 3391797)) (node (node (lf 95117487743115) (lf 9298122862643030704144) (lf 95117487743115) (lf 95117487743115)) (node (lf 1663171) (lf 9298113875234985246772) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 7231871364596804927524) (lf 16443547845) (lf 16443547845)) (lf 3309929)) (node (node (lf 10537312389) (lf 9298167905236374257692) (lf 10537312389) (lf 10537312389)) (node (lf 1679437) (lf 9298113888429124780108) (lf 1679437) (lf 1679437)) (node (lf 129757943038128) (lf 9002902917461288992816) (lf 129757943038128) (lf 129757943038128)) (lf 112155286855710)) (node (node (lf 8412526040113556504708) (lf 123156577386542) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16309215443) (lf 7674737322161552801800) (lf 16309215443) (lf 16309215443)) (lf 16980476124) (lf 116553870213155))) (node (node (node (lf 1006706695) (lf 8264916043329066860560) (lf 1006706695) (lf 1006706695)) (node (lf 64324987297813) (lf 123151745204270) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832803997) (lf 7674728318260832927758) (lf 14832803997) (lf 14832803997)) (lf 3473729)) (node (node (lf 17043571204107) (lf 1134999475544096796) (lf 17043571204107) (lf 17043571204107)) (node (lf 12027736550504451858498) (lf 1008916274136809526) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1621361843598311524) (lf 7674674287159932289060) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3473789)) (node (node (lf 14429642887) (lf 116553870065694) (lf 14429642887) (lf 14429642887)) (node (lf 121510062301381) (lf 9298276029010826690656) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104664576213) (lf 8707800052675719594040) (lf 139104664576213) (lf 139104664576213)) (lf 117659019165763)) (node (node (lf 128105521160359) (lf 136350717116480) (lf 128105521160359) (lf 128105521160359)) (node (lf 134704470204565) (lf 6493992581253686394892) (lf 134704470204565) (lf 134704470204565)) (lf 3514795) (lf 1008916274136809507))) (node (node (node (lf 13355835527) (lf 9150395787665754980368) (lf 13355835527) (lf 13355835527)) (node (lf 35737953558581) (lf 1135019264605519918) (lf 35737953558581) (lf 35737953558581)) (node (lf 876647) (lf 738671708655091732) (lf 876647) (lf 876647)) (lf 3391821)) (node (node (lf 44531361882121) (lf 9150395794262824747036) (lf 44531361882121) (lf 44531361882121)) (node (lf 48933166964745) (lf 963880277192015936) (lf 48933166964745) (lf 48933166964745)) (node (lf 9150634525732254580904) (lf 9002947946860493013028) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 918813493921603600)) (node (node (lf 10478164998020038606868) (lf 112155286831134) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 114362766901390) (lf 107758045659163) (lf 114362766901390) (lf 114362766901390)) (node (lf 9298276040562678857908) (lf 8560226107782356140102) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 4496818222)) (node (node (lf 3020251147) (lf 1135030262674980960) (lf 3020251147) (lf 3020251147)) (node (lf 14430036119) (lf 7674728317161321299980) (lf 14430036119) (lf 14430036119)) (lf 3391773) (lf 1135023662652096579)))) (node (node (node (node (lf 1597575) (lf 9150287701274697891856) (lf 1597575) (lf 1597575)) (node (lf 129753983254668) (lf 963864884029161516) (lf 129753983254668) (lf 129753983254668)) (node (lf 778323) (lf 6124994650483552600078) (lf 778323) (lf 778323)) (lf 3309863)) (node (node (lf 1138699) (lf 9298059812248247402512) (lf 1138699) (lf 1138699)) (node (lf 8389107765) (lf 1008905279020466228) (lf 8389107765) (lf 8389107765)) (node (lf 7315693637) (lf 8560027923010472411158) (lf 7315693637) (lf 7315693637)) (lf 3440987)) (node (node (lf 1204243) (lf 7896125283639350624284) (lf 1204243) (lf 1204243)) (node (lf 128107132035209) (lf 9150503904843137646664) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127590573) (lf 7305739412282139934768) (lf 139104127590573) (lf 139104127590573)) (lf 954848888547205148)) (node (node (lf 417827) (lf 1117015860944044062) (lf 417827) (lf 417827)) (node (lf 1712273) (lf 7231916385199915925512) (lf 1712273) (lf 1712273)) (lf 16712114409) (lf 112155286855734))) (node (node (node (lf 4630814725) (lf 918826692624613392) (lf 4630814725) (lf 4630814725)) (node (lf 11879686313) (lf 9150548925446248644652) (lf 11879686313) (lf 11879686313)) (node (lf 6241820749) (lf 8560036925811680657422) (lf 6241820749) (lf 6241820749)) (lf 3408183)) (node (node (lf 112709673787525) (lf 774704900767727644) (lf 112709673787525) (lf 112709673787525)) (node (lf 97926090784102505085681668) (lf 9150593965840568942644) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274567) (lf 8560036937906308562980) (lf 7047274567) (lf 7047274567)) (lf 3285391)) (node (node (lf 14295408773) (lf 11274731550) (lf 14295408773) (lf 14295408773)) (node (lf 44535388872717) (lf 9150593979034708475980) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007283) (lf 9002947953457562779696) (lf 2007283) (lf 2007283)) (lf 123151745310750)) (node (node (lf 10847144912192639614982) (lf 1008905283852566580) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 64327403610181) (lf 8560226073697495678984) (lf 64327403610181) (lf 64327403610181)) (lf 8389402689) (lf 117653516083264))) (node (node (node (lf 1543626759) (lf 900799095143514128) (lf 1543626759) (lf 1543626759)) (node (lf 134702591025301) (lf 116553870213166) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510338135) (lf 936826793724870670) (lf 6510338135) (lf 6510338135)) (lf 3178821)) (node (node (lf 25840603750407) (lf 774704902110019612) (lf 25840603750407) (lf 25840603750407)) (node (lf 14430052551) (lf 1008918473160097846) (lf 14430052551) (lf 14430052551)) (node (lf 1621361843598295112) (lf 9002839860469435924516) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3211649)) (node (node (lf 12416376981) (lf 138546786975774) (lf 12416376981) (lf 12416376981)) (node (lf 121509793800333) (lf 828739305504964620) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104933028021) (lf 9002902928456405270596) (lf 139104933028021) (lf 139104933028021)) (lf 138549740724348)) (node (node (lf 128105521160357) (lf 1008916278968844360) (lf 128105521160357) (lf 128105521160357)) (node (lf 1098995421161226388) (lf 9002758782482003574796) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260681) (lf 1135017065582231619))) (node (node (node (lf 1122313) (lf 918813493921497104) (lf 1122313) (lf 1122313)) (node (lf 1405189058262908980) (lf 1008923970718318638) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1925349) (lf 7305703368091958116372) (lf 1925349) (lf 1925349)) (lf 3375445)) (node (node (lf 10035389073414974177288) (lf 963856087936057372) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 44535120437257) (lf 954875276826345536) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 7305703377987562766374) (lf 1941613) (lf 1941613)) (lf 963849490866397200)) (node (node (lf 14832345229) (lf 136347495432222) (lf 14832345229) (lf 14832345229)) (node (lf 13557612686) (lf 5239505895649074839560) (lf 13557612686) (lf 13557612686)) (node (lf 2040023) (lf 1062963868517204048) (lf 2040023) (lf 2040023)) (lf 123158389325870)) (node (node (lf 26941055082509) (lf 1008900880973807660) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426882133) (lf 936825694213242892) (lf 66526426882133) (lf 66526426882133)) (lf 3522845) (lf 1117010363385823299))))) (node (node (node (node (node (lf 548869) (lf 1135030262339436640) (lf 548869) (lf 548869)) (node (lf 90673421238059478307651620) (lf 8264952087519248678956) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 66526426865737) (lf 1062926485121859596) (lf 66526426865737) (lf 66526426865737)) (lf 3490079)) (node (node (lf 1188989885118226438) (lf 1134986279256506384) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 136351858458792) (lf 1135043453861691438) (lf 136351858458792) (lf 136351858458792)) (node (lf 1892515) (lf 9002893894868871446548) (lf 1892515) (lf 1892515)) (lf 3359063)) (node (node (lf 97316511015053) (lf 918820090991345692) (lf 97316511015053) (lf 97316511015053)) (node (lf 48933703852041) (lf 963886874261880896) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726061) (lf 7305793449980110340134) (lf 15906726061) (lf 15906726061)) (lf 1116971880478695440)) (node (node (lf 1288081172555055118) (lf 954875276826345502) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 53331750363153) (lf 7674476113383164837896) (lf 53331750363153) (lf 53331750363153)) (node (lf 2039929) (lf 1062977062656868440) (lf 2039929) (lf 2039929)) (lf 98966985769012))) (node (node (node (lf 7158066364012550996100) (lf 810727101253795856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049810471) (lf 9150485875051465343020) (lf 61026049810471) (lf 61026049810471)) (node (lf 614427) (lf 7231862345302922264590) (lf 614427) (lf 614427)) (lf 3506477)) (node (node (lf 1155085) (lf 9298077826646756917264) (lf 1155085) (lf 1155085)) (node (lf 1441187618913452080) (lf 9298059832039456702516) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15906709733) (lf 9002839852772854530070) (lf 15906709733) (lf 15906709733)) (lf 3408225)) (node (node (lf 46732801187861) (lf 8265096193911231774748) (lf 46732801187861) (lf 46732801187861)) (node (lf 1044949476249731208) (lf 9298122893429356281928) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 201218077835310) (lf 7674728336952530599984) (lf 201218077835310) (lf 201218077835310)) (lf 1116978477548462108)) (node (node (lf 10773348927598900822020) (lf 918828893258481708) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15101206729) (lf 7674674271766769500168) (lf 15101206729) (lf 15101206729)) (lf 1024123) (lf 136350381572150))) (node (node (node (lf 10000375941) (lf 1134999474738790416) (lf 10000375941) (lf 10000375941)) (node (lf 3691405331) (lf 98960341893166) (lf 3691405331) (lf 3691405331)) (node (lf 8389369885) (lf 792711605648752654) (lf 8389369885) (lf 8389369885)) (lf 3309881)) (node (node (lf 112711552966797) (lf 1116978477548159004) (lf 112711552966797) (lf 112711552966797)) (node (lf 117111747289221) (lf 116553870213174) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908967) (lf 792723700276658212) (lf 1908967) (lf 1908967)) (lf 3252619)) (node (node (lf 1237015) (lf 94561087356958) (lf 1237015) (lf 1237015)) (node (lf 100344827939109294114947084) (lf 9298122900026426048596) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528305913909) (lf 7674728341350577111096) (lf 66528305913909) (lf 66528305913909)) (lf 94569275613228)) (node (node (lf 1035920284480454790) (lf 123156577386550) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 102762089264516544363790356) (lf 6493893502061884063756) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3219847) (lf 136347495456832))) (node (node (node (lf 4765048839) (lf 1134986279256440848) (lf 4765048839) (lf 4765048839)) (node (lf 1098979476296204436) (lf 918844280247222318) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510321745) (lf 6051207677487115059220) (lf 6510321745) (lf 6510321745)) (lf 3211591)) (node (node (lf 9346855575561) (lf 9297933718055750565916) (lf 9346855575561) (lf 9346855575561)) (node (lf 8486466154191170060422) (lf 1117010363385823286) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241481) (lf 7674737337554715590692) (lf 15638241481) (lf 15638241481)) (lf 774708755769425936)) (node (node (lf 12416360585) (lf 1135006070465789982) (lf 12416360585) (lf 12416360585)) (node (lf 8707854109071898132620) (lf 1098975074356985904) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104664461493) (lf 1062957271447437380) (lf 139104664461493) (lf 139104664461493)) (lf 963864884029186092)) (node (node (lf 6789194545579406164104) (lf 1135019267558703180) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 103366625961301253300994070) (lf 8707655913298387664908) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3457297) (lf 1117004865827602499)))) (node (node (node (node (lf 77978150488493595035746308) (lf 702640708720492560) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577765) (lf 954857684640120876) (lf 130304007577765) (lf 130304007577765)) (node (lf 12691900403601495457864) (lf 6051198666989325418510) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3227941)) (node (node (lf 13490004103) (lf 963849490866372624) (lf 13490004103) (lf 13490004103)) (node (lf 11585104750432842235930) (lf 1008905279020384308) (lf 11585104750432842235930) (lf 11585104750432842235930)) (node (lf 8929278100447367282850) (lf 1098959680724205588) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539287)) (node (node (lf 14026940559) (lf 1116978477548437532) (lf 14026940559) (lf 14026940559)) (node (lf 114912455614661) (lf 1008923970718318656) (lf 114912455614661) (lf 114912455614661)) (node (lf 16980484325) (lf 8560181054193896308774) (lf 16980484325) (lf 16980484325)) (lf 92369916755996)) (node (node (lf 15100780689) (lf 963886874261880862) (lf 15100780689) (lf 15100780689)) (node (lf 1712333) (lf 7231763262812585050120) (lf 1712333) (lf 1712333)) (lf 66528306077785) (lf 1008905283517022260))) (node (node (node (lf 2483101701) (lf 1116971880478392336) (lf 2483101701) (lf 2483101701)) (node (lf 35737416622125) (lf 9150503889449974857772) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728715) (lf 8560027918612425900046) (lf 1728715) (lf 1728715)) (lf 3178801)) (node (node (lf 42334217707533) (lf 9298113855443775946768) (lf 42334217707533) (lf 42334217707533)) (node (lf 680003) (lf 7896161325630509187124) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 1098960780235833366) (lf 16443613413) (lf 16443613413)) (lf 3211625)) (node (node (lf 12147925139) (lf 9150548916650155622428) (lf 12147925139) (lf 12147925139)) (node (lf 13758980235) (lf 7896161338824648720460) (lf 13758980235) (lf 13758980235)) (node (lf 15638077617) (lf 891809489148756016) (lf 15638077617) (lf 15638077617)) (lf 98960543219742)) (node (node (lf 125906229502117) (lf 112161460944942) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430150867) (lf 882780299661443080) (lf 14430150867) (lf 14430150867)) (lf 139104597410012) (lf 109955995164736))) (node (node (node (lf 13221666949) (lf 7527046280379342618640) (lf 13221666949) (lf 13221666949)) (node (lf 31339638464533) (lf 4295409710) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101304989) (lf 7305739393590442262542) (lf 15101304989) (lf 15101304989)) (lf 3350935)) (node (node (lf 7527046286980976582794) (lf 918826693429919772) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8412670170696942895236) (lf 138546787123254) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892519) (lf 9002803831672416895012) (lf 1892519) (lf 1892519)) (lf 3375485)) (node (node (lf 10256777031044682629126) (lf 1116987273641295902) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 130305886871749) (lf 9150593984532266614870) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104933028083) (lf 7674737348549831868472) (lf 139104933028083) (lf 139104933028083)) (lf 11275624512)) (node (node (lf 101716705222823) (lf 116559507521600) (lf 101716705222823) (lf 101716705222823)) (node (lf 117112149942421) (lf 7674512144379207122956) (lf 117112149942421) (lf 117112149942421)) (lf 3350935) (lf 954873083104755784))) (node (node (node (lf 13355786375) (lf 7822230214356251344912) (lf 13355786375) (lf 13355786375)) (node (lf 11437233557518980268054) (lf 1135017065582231598) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 843877) (lf 7231862348601457147924) (lf 843877) (lf 843877)) (lf 3342663)) (node (node (lf 44531361898505) (lf 1116978477548290076) (lf 44531361898505) (lf 44531361898505)) (node (lf 57729796874311) (lf 1135043453861691446) (lf 57729796874311) (lf 57729796874311)) (node (lf 16712016041) (lf 8560226089090658467876) (lf 16712016041) (lf 16712016041)) (lf 89619861864464)) (node (node (lf 253979) (lf 136347495350302) (lf 253979) (lf 253979)) (node (lf 14027382927) (lf 1098979472403497016) (lf 14027382927) (lf 14027382927)) (node (lf 9298276040563618382004) (lf 9003056050843736145988) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 1116987273641484332)) (node (node (lf 8560118009301034123400) (lf 1117010366607327318) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12617996332616565440534) (lf 828739303156154380) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3277079) (lf 1008922871206674499)))) (node (node (node (node (lf 1335429) (lf 7822122127965194256400) (lf 1335429) (lf 1335429)) (node (lf 129754184655012) (lf 900814488306450476) (lf 129754184655012) (lf 129754184655012)) (node (lf 761939) (lf 7305577264003856629774) (lf 761939) (lf 761939)) (lf 3162407)) (node (node (lf 13490069641) (lf 7527172381168909221904) (lf 13490069641) (lf 13490069641)) (node (lf 8389140541) (lf 918833285130879028) (lf 8389140541) (lf 8389140541)) (node (lf 7047258181) (lf 7305649325995941199894) (lf 7047258181) (lf 7047258181)) (lf 3342681)) (node (node (lf 14026940553) (lf 9150485866255372320796) (lf 14026940553) (lf 14026940553)) (node (lf 128106595147913) (lf 1135030259721961536) (lf 128106595147913) (lf 128106595147913)) (node (lf 16980484269) (lf 91266847801382) (lf 16980484269) (lf 16980484269)) (lf 85766403784732)) (node (node (lf 303139) (lf 1008923970718318622) (lf 303139) (lf 303139)) (node (lf 14027399313) (lf 7674512142180183867400) (lf 14027399313) (lf 14027399313)) (lf 8121032761) (lf 1135006070465912884))) (node (node (node (lf 4630618117) (lf 92368640851984) (lf 4630618117) (lf 4630618117)) (node (lf 1369121227842879504) (lf 9150539918246993887276) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6510321741) (lf 7305658328797149446158) (lf 6510321741) (lf 6510321741)) (lf 3424565)) (node (node (lf 112709673787531) (lf 9150593946049359642640) (lf 112709673787531) (lf 112709673787531)) (node (lf 1728707) (lf 8265105214304626065460) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 7305658340891777351716) (lf 16443547813) (lf 16443547813)) (lf 3342697)) (node (node (lf 12147990677) (lf 9298275991627431346204) (lf 12147990677) (lf 12147990677)) (node (lf 59928551710789) (lf 8265105227498765598796) (lf 59928551710789) (lf 59928551710789)) (node (lf 15839396016) (lf 936845485422542896) (lf 15839396016) (lf 15839396016)) (lf 116553870237726)) (node (node (lf 1368103) (lf 136350717116462) (lf 1368103) (lf 1368103)) (node (lf 14430134419) (lf 891787498916200456) (lf 14430134419) (lf 14430134419)) (lf 139104597410012) (lf 116559171977280))) (node (node (node (lf 1543577607) (lf 9150359758868735950864) (lf 1543577607) (lf 1543577607)) (node (lf 93089501971846011145191444) (lf 136347495350318) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16980353229) (lf 891790797451083790) (lf 16980353229) (lf 16980353229)) (lf 3506497)) (node (node (lf 25839664226315) (lf 774704900902060060) (lf 25839664226315) (lf 25839664226315)) (node (lf 12027664485213765386246) (lf 1117002666804314166) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1621353597059760200) (lf 828752497295687716) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3506557)) (node (node (lf 117657878806662) (lf 117653515911198) (lf 117657878806662) (lf 117657878806662)) (node (lf 130306155323589) (lf 74775045799944) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104664576181) (lf 9002947957855609290808) (lf 139104664576181) (lf 139104664576181)) (lf 123156577935456)) (node (node (lf 128104447402121) (lf 138549740404800) (lf 128104447402121) (lf 128104447402121)) (node (lf 1098999269653364932) (lf 7674584201973245181964) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3547567) (lf 1008916274136809539))) (node (node (node (lf 11208417415) (lf 9297969740255699828752) (lf 11208417415) (lf 11208417415)) (node (lf 66524279136309) (lf 1008922871206674478) (lf 66524279136309) (lf 66524279136309)) (node (lf 942183) (lf 8560027921910960783380) (lf 942183) (lf 942183)) (lf 3457357)) (node (node (lf 44533509398541) (lf 9297969746852769595420) (lf 44533509398541) (lf 44533509398541)) (node (lf 57729259986953) (lf 1008916274136809536) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 1044925280483475492) (lf 7449976939) (lf 7449976939)) (lf 954852740864573456)) (node (node (lf 10478164998020038606860) (lf 116553870213150) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 114362766901390) (lf 107760394633284) (lf 114362766901390) (lf 114362766901390)) (node (lf 2040051) (lf 936857581526843462) (lf 2040051) (lf 2040051)) (lf 117653516083246)) (node (node (lf 26941055131685) (lf 1135043456814514296) (lf 26941055131685) (lf 26941055131685)) (node (lf 118211594469526) (lf 882782498684698636) (lf 118211594469526) (lf 118211594469526)) (lf 3440925) (lf 1008923975214694486)))) (node (node (node (node (lf 1204363) (lf 9297861653864642740240) (lf 1204363) (lf 1204363)) (node (lf 26941189349415) (lf 1008900880973955116) (lf 26941189349415) (lf 26941189349415)) (node (lf 1007711) (lf 6493929531958414721038) (lf 1007711) (lf 1007711)) (lf 3326247)) (node (node (lf 1006739467) (lf 7822338300747308433424) (lf 1006739467) (lf 1006739467)) (node (lf 4094009373) (lf 1116991671687970868) (lf 4094009373) (lf 4094009373)) (node (lf 7315693605) (lf 7305658333195195957270) (lf 7315693605) (lf 7315693605)) (lf 3473755)) (node (node (lf 1543675923) (lf 8265060165114212745244) (lf 1543675923) (lf 1543675923)) (node (lf 1044949476249747652) (lf 9298077857433082495048) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127393965) (lf 7674674293757002055728) (lf 139104127393965) (lf 139104127393965)) (lf 963856087936163868)) (node (node (lf 1351843) (lf 1135030259721961502) (lf 1351843) (lf 1351843)) (node (lf 123709085556937) (lf 7674638242969750470664) (lf 123709085556937) (lf 123709085556937)) (lf 16712114361) (lf 116553870237750))) (node (node (node (lf 9463472261) (lf 954855489643642896) (lf 9463472261) (lf 9463472261)) (node (lf 11879686289) (lf 9298122878036193493036) (lf 11879686289) (lf 11879686289)) (node (lf 8389369941) (lf 747675610851360782) (lf 8389369941) (lf 8389369941)) (lf 3424567)) (node (node (lf 95118293082253) (lf 85766202179612) (lf 95118293082253) (lf 95118293082253)) (node (lf 97926681079912863791333380) (lf 9298167918430513791028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 6789194542823244169252) (lf 7047274535) (lf 7047274535)) (lf 3309935)) (node (node (lf 14295670933) (lf 11274813470) (lf 14295670933) (lf 14295670933)) (node (lf 59928820162573) (lf 9298167931624653324364) (lf 59928820162573) (lf 59928820162573)) (node (lf 1990867) (lf 96764405940272) (lf 1990867) (lf 1990867)) (lf 123158389325854)) (node (node (lf 88859811120685952352403462) (lf 1116991674909655092) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933972254741) (lf 9002947931467330224136) (lf 48933972254741) (lf 48933972254741)) (lf 8120967233) (lf 123156241842240))) (node (node (node (lf 2617368583) (lf 918813493921431568) (lf 2617368583) (lf 2617368583)) (node (lf 101167217803412) (lf 117653516058670) (lf 101167217803412) (lf 101167217803412)) (node (lf 6510338079) (lf 8560226076996030562318) (lf 6510338079) (lf 6510338079)) (lf 3195205)) (node (node (lf 9731956875) (lf 7822194192156302082076) (lf 9731956875) (lf 9731956875)) (node (lf 15503794375) (lf 1117004865827602486) (lf 15503794375) (lf 15503794375)) (node (lf 16712016103) (lf 7305793448880598712356) (lf 16712016103) (lf 16712016103)) (lf 734172510832263184)) (node (node (lf 1237129) (lf 98960341893150) (lf 1237129) (lf 1237129)) (node (lf 130305886822541) (lf 828759092217905179) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905641205973) (lf 936856480538820676) (lf 136905641205973) (lf 136905641205973)) (lf 94568939110444)) (node (node (lf 128104447385737) (lf 1117002670025932872) (lf 128104447385737) (lf 128104447385737)) (node (lf 1098999269653250196) (lf 6789194529629104635916) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3293449) (lf 954875276826345539))) (node (node (node (lf 40133315338247) (lf 954842291477331984) (lf 40133315338247) (lf 40133315338247)) (node (lf 12416622761) (lf 1117010363385823278) (lf 12416622761) (lf 12416622761)) (node (lf 1990885) (lf 9002803822876323872788) (lf 1990885) (lf 1990885)) (lf 3391829)) (node (node (lf 10035389090457605750796) (lf 1008892084880850972) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 57730333745221) (lf 963882476215304256) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792233005) (lf 792724799788285990) (lf 68726792233005) (lf 68726792233005)) (lf 1008885487810928656)) (node (node (lf 121506572181645) (lf 138546787123230) (lf 121506572181645) (lf 121506572181645)) (node (lf 1712209) (lf 5460866824533992112136) (lf 1712209) (lf 1712209)) (node (lf 16711999703) (lf 114356591984720) (lf 16711999703) (lf 16711999703)) (lf 136350381572142)) (node (node (lf 59926672416805) (lf 1116987273641312300) (lf 59926672416805) (lf 59926672416805)) (node (lf 53332287348809) (lf 8560226075896518934540) (lf 53332287348809) (lf 53332287348809)) (lf 3359007) (lf 1135024762163740739))))) (node (node (node (node (node (lf 155655) (lf 1135030259721961539) (lf 155655) (lf 155655)) (node (lf 90673421238059478307651596) (lf 9150395803058917769260) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 66526963769417) (lf 1098955282677694476) (lf 66526963769417) (lf 66526963769417)) (lf 3522847)) (node (node (lf 1188989885118226436) (lf 900799095143661584) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 499763) (lf 98960341909556) (lf 499763) (lf 499763)) (node (lf 1990891) (lf 7674737328758622568468) (lf 1990891) (lf 1990891)) (lf 3408215)) (node (node (lf 9731956873) (lf 954848888547180572) (lf 9731956873) (lf 9731956873)) (node (lf 57729796874249) (lf 1008922871206674496) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127639757) (lf 7674728331454972461094) (lf 139104127639757) (lf 139104127639757)) (lf 1134996725959720976)) (node (node (lf 10551960965571011592206) (lf 1008918473160097822) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1513262256791060552) (lf 630578720528236552) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 8121131113) (lf 1099005860212703320) (lf 8121131113) (lf 8121131113)) (lf 954862082686738484))) (node (node (node (lf 1089541) (lf 79169132412944) (lf 1089541) (lf 1089541)) (node (lf 61026049777679) (lf 9298059827641410191404) (lf 61026049777679) (lf 61026049777679)) (node (lf 104576584825608356753915930) (lf 7305649321597894688782) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3359023)) (node (node (lf 24740152582155) (lf 7896161305839299887120) (lf 24740152582155) (lf 24740152582155)) (node (lf 565315) (lf 8265060178308352278580) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 7674728322658879438870) (lf 16443580645) (lf 16443580645)) (lf 3473761)) (node (node (lf 10182836931262867980292) (lf 9150539909450900865052) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1663051) (lf 9150593976835685220424) (lf 1663051) (lf 1663051)) (node (lf 15906709713) (lf 882802289893998640) (lf 15906709713) (lf 15906709713)) (lf 1134996726765027356)) (node (node (lf 99517413531813) (lf 1008900885806055468) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399313) (lf 828737104132898824) (lf 14027399313) (lf 14027399313)) (lf 2072701) (lf 136347495456822))) (node (node (node (lf 11074117765) (lf 6641602564839673528336) (lf 11074117765) (lf 11074117765)) (node (lf 1482805) (lf 1008905279020367918) (lf 1482805) (lf 1482805)) (node (lf 15101305045) (lf 8560081961807954444302) (lf 15101305045) (lf 15101305045)) (lf 3359035)) (node (node (lf 6346382602072256233604) (lf 1134992876326076444) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8412670172896167502018) (lf 117653516058678) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257863) (lf 8560081973902582349860) (lf 15638257863) (lf 15638257863)) (lf 3449251)) (node (node (lf 30238650327047) (lf 94562295316510) (lf 30238650327047) (lf 30238650327047)) (node (lf 100344827939107644646129676) (lf 9150593983432754987092) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727329169461) (lf 882806687940509752) (lf 68727329169461) (lf 68727329169461)) (lf 11275624494)) (node (node (lf 126455045701766) (lf 138549740404790) (lf 126455045701766) (lf 126455045701766)) (node (lf 102762974726248130400632852) (lf 7674485122781442850828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3260675) (lf 138549404860480))) (node (node (node (lf 9597689991) (lf 810727101388193808) (lf 9597689991) (lf 9597689991)) (node (lf 31339772796967) (lf 963880277192015918) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288977) (lf 6125057704176870785044) (lf 6510288977) (lf 6510288977)) (lf 3227975)) (node (node (lf 26939175854093) (lf 85766202310684) (lf 26939175854093) (lf 26939175854093)) (node (lf 1646665) (lf 1135024762163740726) (lf 1646665) (lf 1646665)) (node (lf 15638241449) (lf 891802892078989348) (lf 15638241449) (lf 15638241449)) (lf 89619861717008)) (node (node (lf 1515657) (lf 4295409694) (lf 1515657) (lf 1515657)) (node (lf 8707854109071898083468) (lf 101160975794203) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104664330421) (lf 107759522218052) (lf 139104664330421) (lf 139104664330421)) (lf 1008900885470511148)) (node (node (lf 8560118009301034123428) (lf 1117009267095699540) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12617996333166656897046) (lf 9002803818478277361676) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3195157) (lf 1135019264605519939)))) (node (node (node (node (lf 1106053) (lf 6346382602065745772560) (lf 1106053) (lf 1106053)) (node (lf 130304007577741) (lf 1008900880973873196) (lf 130304007577741) (lf 130304007577741)) (node (lf 12691900407449987498056) (lf 6124985643284297842702) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3260709)) (node (node (lf 9731907717) (lf 1008885487811166224) (lf 9731907717) (lf 9731907717)) (node (lf 4362575925) (lf 1116991671687888948) (lf 4362575925) (lf 4362575925)) (node (lf 1876069) (lf 6125057705276382412822) (lf 1876069) (lf 1876069)) (lf 3178841)) (node (node (lf 9731940489) (lf 1134992876326354972) (lf 9731940489) (lf 9731940489)) (node (lf 128106595147973) (lf 1117010363385823296) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676941) (lf 9002902911963730853926) (lf 15906676941) (lf 15906676941)) (lf 89620667088924)) (node (node (lf 1843345) (lf 1008922871206674462) (lf 1843345) (lf 1843345)) (node (lf 14027432081) (lf 7674485120582419595272) (lf 14027432081) (lf 14027432081)) (lf 66528306077753) (lf 1008905279020490804))) (node (node (node (lf 4630585349) (lf 1134986279256309776) (lf 4630585349) (lf 4630585349)) (node (lf 26941189365777) (lf 9298077842039919706156) (lf 26941189365777) (lf 26941189365777)) (node (lf 14765670602) (lf 6494001589552452780046) (lf 14765670602) (lf 14765670602)) (lf 3309873)) (node (node (lf 42334217674757) (lf 8265105194513416765456) (lf 42334217674757) (lf 42334217674757)) (node (lf 1614019) (lf 8265096207105371308084) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 6494001601647080685604) (lf 15906676933) (lf 15906676933)) (lf 3228009)) (node (node (lf 14295408787) (lf 9298122869240100470812) (lf 14295408787) (lf 14295408787)) (node (lf 1925323) (lf 8265096220299510841420) (lf 1925323) (lf 1925323)) (node (lf 15839592656) (lf 8560181059691454447664) (lf 15839592656) (lf 15839592656)) (lf 10939269150)) (node (node (lf 125906229436549) (lf 116559507521582) (lf 125906229436549) (lf 125906229436549)) (node (lf 16309199059) (lf 8560172030501967134728) (lf 16309199059) (lf 16309199059)) (lf 16980541676) (lf 109964249595968))) (node (node (node (lf 13221798021) (lf 7822194185559232315408) (lf 13221798021) (lf 13221798021)) (node (lf 64325255864357) (lf 109955995058222) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832804045) (lf 828740402667782158) (lf 14832804045) (lf 14832804045)) (lf 3375425)) (node (node (lf 7527046286980976582788) (lf 1008898685977493532) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8412670172895966150788) (lf 918844280247222326) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 7231952429390097743908) (lf 15503777959) (lf 15503777959)) (lf 3391869)) (node (node (lf 10256777044238822162438) (lf 1135001672419213342) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 112713566560397) (lf 9298167937122211463254) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905641320661) (lf 936849883469054008) (lf 136905641320661) (lf 136905641320661)) (lf 112161461657676)) (node (node (lf 128104984289447) (lf 117659019165760) (lf 128104984289447) (lf 128104984289447)) (node (lf 134705007206597) (lf 6493929530858903093260) (lf 134705007206597) (lf 134705007206597)) (lf 3449251) (lf 954873077803057219))) (node (node (node (lf 10134610055) (lf 7896017190651223769104) (lf 10134610055) (lf 10134610055)) (node (lf 1396146674501828630) (lf 1008918473160097838) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 827459) (lf 7305649324896429572116) (lf 827459) (lf 827459)) (lf 3457353)) (node (node (lf 44533509398543) (lf 810733699129049116) (lf 44533509398543) (lf 44533509398543)) (node (lf 44535120453641) (lf 918844280247222336) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638012073) (lf 8707800041680603316260) (lf 15638012073) (lf 15638012073)) (lf 79169334018064)) (node (node (lf 1286173) (lf 138546787041310) (lf 1286173) (lf 1286173)) (node (lf 13624729743) (lf 891820483057057819) (lf 13624729743) (lf 13624729743)) (node (lf 9150688575524852891828) (lf 9003074065242245660740) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 1135001675037114412)) (node (node (lf 8560118009301034107016) (lf 1135024765116842070) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14430134471) (lf 8707691942095406694412) (lf 14430134471) (lf 14430134471)) (lf 3326231) (lf 1117009266760155220)))) (node (node (node (node (lf 1138823) (lf 7895909104260166680592) (lf 1138823) (lf 1138823)) (node (lf 1062946280693858444) (lf 918828887084367916) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 761931) (lf 9002677718788222386190) (lf 761931) (lf 761931)) (lf 3211559)) (node (node (lf 13490266249) (lf 8265042144118633463824) (lf 13490266249) (lf 13490266249)) (node (lf 4094074925) (lf 954862082686713908) (lf 4094074925) (lf 4094074925)) (node (lf 7047258149) (lf 7674584207470803320854) (lf 7047258149) (lf 7047258149)) (lf 3359067)) (node (node (lf 14027202705) (lf 9298059818845317169180) (lf 14027202705) (lf 14027202705)) (node (lf 114912455598217) (lf 1135043453861691456) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906480301) (lf 1098969576328855590) (lf 15906480301) (lf 15906480301)) (lf 900805692213452828)) (node (node (lf 319523) (lf 1117010363385823262) (lf 319523) (lf 319523)) (node (lf 1843409) (lf 7674584199774221926408) (lf 1843409) (lf 1843409)) (lf 8120901689) (lf 10939269174))) (node (node (node (lf 2483200005) (lf 92368640933904) (lf 2483200005) (lf 2483200005)) (node (lf 1369129474381430800) (lf 9298113870836938735660) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 8389402717) (lf 7674593210272011567118) (lf 8389402717) (lf 8389402717)) (lf 3506485)) (node (node (lf 112710479093899) (lf 9298167898639304491024) (lf 112710479093899) (lf 112710479093899)) (node (lf 1613893) (lf 9150548929844295155764) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 7674593222366639472676) (lf 15369543845) (lf 15369543845)) (lf 3244397)) (node (node (lf 14295474325) (lf 94569274638366) (lf 14295474325) (lf 14295474325)) (node (lf 59928551710733) (lf 9150548943038434689100) (lf 59928551710733) (lf 59928551710733)) (node (lf 15570960560) (lf 8560226095687728234544) (lf 15570960560) (lf 15570960560)) (lf 117653516083230)) (node (node (lf 10846928735012479320070) (lf 98967321313332) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8929188018558074372242) (lf 8560181037701221892104) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 8389599329) (lf 116553870237760))) (node (node (node (lf 2617319431) (lf 9297933711458680799248) (lf 2617319431) (lf 2617319431)) (node (lf 93091568025198314593337364) (lf 138546787041326) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832738461) (lf 8560181040999756775438) (lf 14832738461) (lf 14832738461)) (lf 3522881)) (node (node (lf 25840603766799) (lf 6641602571436743295004) (lf 25840603766799) (lf 25840603766799)) (node (lf 12027736542807803314182) (lf 1135017065582231606) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282196222757368004680) (lf 8560118002699601379364) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3539325)) (node (node (lf 1237141) (lf 123151745138718) (lf 1237141) (lf 1237141)) (node (lf 114912724033677) (lf 792710503452598284) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104933028069) (lf 1098979471933505592) (lf 139104933028069) (lf 139104933028069)) (lf 123158389915744)) (node (node (lf 97318121808009) (lf 918844286421270600) (lf 97318121808009) (lf 97318121808009)) (node (lf 990909030104334484) (lf 6494001588452941152268) (lf 990909030104334484) (lf 990909030104334484)) (lf 3178761) (lf 1117002669690388552))) (node (node (node (lf 13355901063) (lf 79169132609552) (lf 13355901063) (lf 13355901063)) (node (lf 66524816023607) (lf 1117009263874179118) (lf 66524816023607) (lf 66524816023607)) (node (lf 876579) (lf 7305658332095684329492) (lf 876579) (lf 876579)) (lf 3490125)) (node (node (lf 44533509398537) (lf 85766202376220) (lf 44533509398537) (lf 44533509398537)) (node (lf 48933703852101) (lf 1117002666804314176) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726091) (lf 1098968476817227812) (lf 15906726091) (lf 15906726091)) (lf 954842291477438480)) (node (node (lf 85837127663780156267462668) (lf 117653516058654) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13960298638) (lf 108859906261062) (lf 13960298638) (lf 13960298638)) (node (lf 16712098007) (lf 1044943972181147718) (lf 16712098007) (lf 16712098007)) (lf 123156241842222)) (node (node (lf 24741897609229) (lf 900814488306303020) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287348821) (lf 8560172032700990390284) (lf 53332287348821) (lf 53332287348821)) (lf 3473693) (lf 1008923970718318659)))) (node (node (node (node (lf 1335435) (lf 92368640655376) (lf 1335435) (lf 1335435)) (node (lf 26941189316623) (lf 1116987273641459756) (lf 26941189316623) (lf 26941189316623)) (node (lf 680011) (lf 6125057700878335901710) (lf 680011) (lf 680011)) (lf 3375405)) (node (node (lf 9597722763) (lf 7896125277042280857616) (lf 9597722763) (lf 9597722763)) (node (lf 8389107757) (lf 1135006070465888308) (lf 8389107757) (lf 8389107757)) (node (lf 7852564549) (lf 7674593214670058078230) (lf 7852564549) (lf 7852564549)) (lf 3539291)) (node (node (lf 14161191059) (lf 9150503880653881835548) (lf 14161191059) (lf 14161191059)) (node (lf 936859236700815496) (lf 9150539933640156676168) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9298226494919463764140) (lf 828759094365454384) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 1008895937198424092)) (node (node (lf 1368227) (lf 1135043453861691422) (lf 1368227) (lf 1368227)) (node (lf 14027432137) (lf 792708307113869320) (lf 14027432137) (lf 14027432137)) (lf 16712016057) (lf 123156241842230))) (node (node (node (lf 10000343173) (lf 963862688898400272) (lf 10000343173) (lf 10000343173)) (node (lf 11879653521) (lf 9150593961442522431532) (lf 11879653521) (lf 11879653521)) (node (lf 6241820701) (lf 9002758783581515202574) (lf 6241820701) (lf 6241820701)) (lf 3506487)) (node (node (lf 112711552868493) (lf 954848888546902044) (lf 112711552868493) (lf 112711552868493)) (node (lf 97926681115941660810297348) (lf 9298276004821570879540) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 7231916400593078714404) (lf 7449927751) (lf 7449927751)) (lf 3342703)) (node (node (lf 117108525670533) (lf 123156577386526) (lf 117108525670533) (lf 117108525670533)) (node (lf 59928551661581) (lf 9298276018015710412876) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 1098975073886994480) (lf 2007157) (lf 2007157)) (lf 136350381572126)) (node (node (lf 92370185240710) (lf 1135006073419169844) (lf 92370185240710) (lf 92370185240710)) (node (lf 64327403610133) (lf 1044909887320686600) (lf 64327403610133) (lf 64327403610133)) (lf 211114555015264) (lf 123151745310784))) (node (node (node (lf 4764852231) (lf 963849490866225168) (lf 4764852231) (lf 4764852231)) (node (lf 134152768102564) (lf 123151745286190) (lf 134152768102564) (lf 134152768102564)) (node (lf 6376054815) (lf 78072708268046) (lf 6376054815) (lf 6376054815)) (lf 3293509)) (node (node (lf 9731956871) (lf 7895981168451274506268) (lf 9731956871) (lf 9731956871)) (node (lf 118210990497927) (lf 1135019264605519926) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257865) (lf 7674728330355460833316) (lf 15638257865) (lf 15638257865)) (lf 89619861585936)) (node (node (lf 1515671) (lf 954862082686615582) (lf 1515671) (lf 1515671)) (node (lf 8707854109071898132676) (lf 828759096714264624) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905641205941) (lf 8560226106682844512324) (lf 136905641205941) (lf 136905641205941)) (lf 94568939257900)) (node (node (lf 128105521225897) (lf 1135017068535447624) (lf 128105521225897) (lf 128105521225897)) (node (lf 1761367) (lf 7305703363693911605260) (lf 1761367) (lf 1761367)) (lf 3326217) (lf 963882476215304259))) (node (node (node (lf 1188959098322862084) (lf 963849490866290704) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 136901614280873) (lf 1135024762163740718) (lf 136901614280873) (lf 136901614280873)) (node (lf 1876131) (lf 7674674278363839266836) (lf 1876131) (lf 1876131)) (lf 3424597)) (node (node (lf 10035389090457605750792) (lf 1116978477548355612) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 48933166948361) (lf 1008918473160097856) (lf 48933166948361) (lf 48933166948361)) (node (lf 13429720636300764741676) (lf 9002803832771928522790) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 1008895936393117712)) (node (node (lf 120956816359564) (lf 1008916274136809502) (lf 120956816359564) (lf 120956816359564)) (node (lf 53331750395977) (lf 6493884492663606050824) (lf 53331750395977) (lf 53331750395977)) (node (lf 1990871) (lf 1098992666073038928) (lf 1990871) (lf 1990871)) (lf 136347495456814)) (node (node (lf 59926672416781) (lf 1135001672419229740) (lf 59926672416781) (lf 59926672416781)) (node (lf 66526963769431) (lf 8707800028486463782924) (lf 66526963769431) (lf 66526963769431)) (lf 3408159) (lf 1117015863829921888))))))
set_option maxRecDepth 524288 in
private def p22594 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38441788cea9c2333ac15483e105b219ac35086b30b26135a6f2cde51c1f0c246754de599de0144708807900ee32dc64b84bd1bca31c40158e0f010537966758de502c6334a6f2c4bd04d216646f28d0b1bf538467088ce50976014470acdfd0105384e33186c90bae020a708cce5005631c4675816309760aa40288cd30b32374435586c90cc60b641f08157192d383e2ef864d0d6a1352706c64d0cd9382e350861a9c13083c065833306ba337c01782bc9c0f003c00b849119de12541078cdf1c0b0d740654dfb8922135a23bc02b1bf511ce23b8473044206e2701c4870ad13806153849f1bff0eec15f4dfd8bbe19343368d2c9bf7055c6384df985520b526fbc2a90cd20b52680c2b1062234026fac53b096612326f9c16118e137c61de82be9b330abc6cc4def82f236b26f6c02d00522f526f5c2a905b205346ed86689bd31acc04186a10bb9379e265806d05c937960cb8de09bc7342c26c4de1897a01840dd459d8a7616742c14ddf832e047413481bb029e377630c8ddb8d7617b26ddc0791b75376609b845307b1375e14a828f052228222b9c32906e515b62b9847d0ad9375636986238d82188a6e9c5430a8a2c2a1f8c3f106f1374625d84d69b9f12dc0d943cd879a10ba684c09f018d163e2c78dcf1a1235e26e7c58f1aa134262c88d82834712ec25e8d088067065401982010345163e6e78d7f0b1e353a6e7c5990b1a35526e6c09f01c1372604f80ca9b6714ec2b74db1855e111c22482ce8c7b1b1c31e4dad813e03226bac6cb0d8535366968d05010934c600c848c9a5f130c696c2a905ad34ae0dd86570bad343e68788750a8221b2687c5430a8a22b2686c6cb0bb1342e32b86aa8c5b1b243164d058cc61b242eb467f8d8e19fa680c043059933ee246853d085d198602682cc85a70aa416945cd8b9a1982643c195034531ee153849505f20af263bc49505fa135a067c5670b6103360668011019d158e1c180fc882f113c16083608693158c2a9848c86870d0c20b834898af0f9c62ac5cf0c0130de22a85b2986b0cbc27c4c1b8b6216cc29d84ad0919305602682c88b8b17642e1c00d0b8a170a1a5c0a10696032a309c4a9058d14b60e981c4892f067c6e443f181c20cc41b843cf87960f3c217436b88c206421a9c4c9038907260cf84c9039e070a0dfc4b909b101f600880e080a7115c0c840099b1e247c05688e2800f03cc02a805700b201440038c5500aa015c0288c15186d001e07880f300fa015c02c80511836001c6958d09033e071c0df84c9039207340ab8d751ae633946a68c87001235c2003cc1b0c2603c4071805700b2014c02884971a0a33ec61a80e102ae057c008801d18ee055429683df00ae01646858053186a0dac00383f1085d001e02b80591a0234342cc82af06a6001c1c982c8800f01f402b805907720f3c00382511a1d30ce1d6842e892f067c62b4009849a002400084b90b32125c63d4c1b8c2603cc071805700a601442678c1b099e0db4619830d05620fcc26582e4995312bc1ac82c6993f12bc1ac82ce989b113c2174007800e00046264c9d8d96179a63dc4d7034a182c3564c0f896e013c165461381e6015402b805900a2303c3098ca9186f133c64f461381e203cc03e805700b201440ab815f186e34ac6848d4d1ae2067c0e381bf099207246ba86131ae530de07980e300ae014c02884cf183730dc070801d07e60552607c05500ae01640288c0f1836315664e8c3b833e315260dcc0f182b015402b805300a2133c1b68c1a981f03c403e80e300ae0164028815702be30ec6078c1501c2007400f815507be315c6858d0118ee165c62cc3bd000e00046d94c5780a2315626681c6989b04ac6d8840c8c171b2c30546138b32373430983bd18dd305603e805700b2014c0288c3518aa3054626819f038e0ef42648c591b9a315a607c07d00ae014c02884cf06da303a61ec3df081930ee02b805900a6014461d8cfb18f6346c696819f038e0ef469884c91b9a34ba61dc4cf06da30ba618c53b0b05184e25c8495001200046d684d7015a1ad40d185cd0c25303e6188c0f187230f41de8dcd0a5a30ea6e6c00b0002125425c859909ae36a415f4db3881a36cc34886cb0156179c09446b18d621a2e35d86928bfb1a2c2fe4dcb88920ca41c583609b8b37142fe4dc9899a07126e3c19f038d371636c86a2827704fc0988024825f04bc09d80249b87113c1eb44cf833e133c0e34db98a2e36e26e0c4fb040936b625c8dac8bd31aec2f446b78d8a1ada6dfc53b0ad136c66d885e69b7b1b2c32e4dbb899e0712342c6d90d0936e61cf83629b6f17cc35246218da21882345c6d90d991a2627783248b9f173c344463f8d161aa431f4db589e20c926d9c00b00020aec206865d1b631b2c3484daf8c6a1b1c2fa4dad8016000424a82bd1b57135c6d4c65d0d961ab26d3c5d30da917462e885e501f9369632885f38da217ca6d1c1a7042518ce36886329b430acc15a842e9b3f0eac1f34d9d82d611140b94d9b84fa15aa6ccc4b30599195e36486148bab175432b46298d8218a2313c6d90c4d365e1d683d88d9f1b443674d958c9e181636c85fc8bf31aa430245d38ba617e26c9c16b015205d46c8c0fd0bc717cc36885e29b1f363c51680ab10a9363e05480b1114536360b58439052605ca6c5c32f06e1) (ReplayFast.packedGroup 6 0x15404185df0c9a1a540cf8585098e166c6758cf3187a11be2788dba808b070c70881c9008a2f540038e0b010632dc2ee86a10c360aec23740458392070c022846f992e131c15883f305ca0c3c66f849f186233ca022c1c9038633ac7088055010617642ee86cb0d4219742f3861b057632dc2378045198511be0e786be857711c4236812984d206ea022c0eb1852070c70884c705620724247846f01c6067c7068cdf0936127c6778cf30a7612340228c71077a047415d812902560ccc0b78247019a14242b5404581d630a4071804502f237bc2858d088387070c2cf8ce50cbe37b4296465f99a6070c67281c9091e166c6798499093e33bc66f82d509e237da16ac2af009238f20e1cce503860b546698e350a5b01640e4846d1c290b5616a8df689d3177c326866d1bf90b560e781df196e197c66941c399ca070c6698e370a59070e0e48ce5198603ac61480f117aa33ac2628e1b196e067c0e184c900b2123c27782d519be00bc24f86c301050af6194837683930af471c81c909d2148e2cf8cd28393015c0e48cb689d313a46728e11057a020c2ef864d0d2a1764365865d1c2216142cd8ceb19e637fc700852289d313a46fbcdf71c87131471844e99c720af42c284e9039e32dc02b8e4319ca384404185d90bbe1b2c326865d0d2a166c6758dff19e538467088dec9c8f09a47154e439c72073c6fb4e39857a167c71c8e430579391632e83bd0d961a442084e4399a6330c15184eb139138e627682bc89ff13d427f45218c3a193433682d907c233aa260ccf10982089c27a85209c2f04740a74e118562009c017802b19be31c4254830f05960b341ad834f0799382e07881c919851736705866a857b173429482bc9bef32dc32fc0571c2e197c00184771bee33aa32fc05701050af62e68cc301e22f547168e3919ca33ac7088cb7057a065c02b8db31c7e337c0a1865f1c831a8430d8549037138fe15884a500920c3c71ec35d059538b60788bd5005e00ac66f8c7106ba37ba2e6ccef1c2232dc71c8ce50b9a0ac42628027005e37b466f84a9061e0b9471e82ca8c8b0d6c1a7842e8b9b33ac02b86450b9a334a322cceb00ae020c2ec85dd0d961a8432e861b1c5a015c0cb86449c7b0d6c1a7866187de10ba2e6c66101050af66618cb700ae01ec0f28e190106337c2ef85cd057938e67088cb700ae33ac70b80571c72334c71dc163010600ac6384e3980ae38ea70dce391c3537de6fb8c969c77020c71cc0031bee11dc64b4df780ae09a41f0814f0bda1aec6fb4e379c3638d60158e289c37015c709ce131a5d0af601782a701e22f5415e82bf06660ef46f78c709c1b12a418782d49bfb33c4696c4bf1a5937be02280e301d637bc6144d4d82f2011406442d5813e067c157804905960b34012835b069e0ec4217411b9c1a0b52042cced010a046a35fce1919be14a424d8cee810b02142c2848f098a166c6758cf3093e000466f85df0c9a1a5435f8ce5061e30f235fc00108da30ec65b80571bf9021e2ba848c810b11b404284710d7e32dc02b80868d7f1afc0cf84c7038d1afe35f8ce48d87386c67946bf80b211b46a6408588da33bc24d8cdf010a38d22edc6bb0bb60002292c1df0d85021626382af061e0b9470c8cef07e6325c02a80850bbe193435f8e37196e34ac2928cd29c6f073c29a4e3599ca131402c8cef093233cc0008e1b8a7611bc23685df0c9a19b470d46bd80aa1af2719c529198538c60cf81c49c33131c1878d0d895213ca35ec02f1c023434040425b87a6096c2b745238952337a239c6bd0a45046e676811b08e63862717c59b19e537fe2638c3d061e337c153802f1bfd30f615882e5187a389e1dc8e26810f02142ee86a10c3636cc0dc4001810a00040434473899e32dc02b80850bbe177432686a10d7e186c2948cf11986130423982210a4536ce29486c38d8633c208dcced19de386467584cf196e015c08d8cd3010a167c330c6610bbe193435f85d90d9619746d9852513b9388e1108cf08cc3177c32686bf0bb21b2c32e85850cc236ce187814319bd056e0ad8c968cc3131c33046c38442330a330c5850286337c25484f30a4b077c6618cf109ea08842924143854e050a322c1bb0a9313046784143805e0afc70083bd1b6633cc12d8c708237015c67584c7056202142ec85dd0d961a8432e86c30c3619142cb811b028609a464b83f31c45050e0cb82b1037609ec23a859b19e616a4128854918e20ee41dd8cdf061e12a4330411b99d6015c04285d90d9619740a18ceb00ae02142ec86cb0cba177435085970bae1b242f586450bbe193434a826904f6091c08d4e2d84d2050e0a18e2b87e6325a714c16318e1389e1dd83bf19be19846384e258be617fa0a1c4c705620b942c1830f0a76337c0a18cf29a1b343432e4e238b360b94679830f19be050e0178e0082370154675827100f6046c66f82a71b65046e0a284c705620c3c172889907be05a4206814f031201341dc811b028536ce01782bf1c020ee467984a71b65386670c8cec9c43065c26181ba9c3f1a942344d2b832e09a469580848a5b32dc0cf84c90a59387610f81b89c370b641ef85829c3333947088cb700b2021470bc5df0c9a19b46974e118992371a6f2cceb010a177c326866d05520f8416a41a380a237945cb806d00d201ac6728c970346)) (q (ReplayFast.packedGroup 6 0x330c5cb8045002e381c70481a28287164c0224077892616346e84069972e33ac03b825b02860114184865f196e12f416b861d0c2a193436486b500d10b5e02284bd032e388c0dc425b80ee011411584d103d208d603c8c3a841f11dc04141ff888e11aa0e4c3e105b106fe0df8cf08287015c0a1819f196d050e02b8dbb196d046e25e820e80ef01dc672407f8a7612cc12d4077972e016402282f509760aa416b804505ea12ec33586630d421b2435980698bae020c0008e2d19de124426a4045828633b42cf81430b4201dc02b814319da01a426382b1008a0b9c67582ff19be12a470c81df198607240078073059a0b2c614844f01d6087c03f86610562160c2ce853d02360f6203fc34f069a2f546f68cef00fe07fc2ee82350d4218ba0e4c14319da01a4022807719d60bfc66f8e1903be330c02b8197098e0ac417382e51c220fbc1ad81c900fe39042ee41c999da12a403482b1008a0b9c0e4435b9c4601da0e4c0eb01e230a45ea836f009210bc1ad82ca80ef01dc65b414380ee32dc2a48ced19a601dc65b8069098e011417382b1028601b417283df07e6072464b4353889e0f620e4c0610101070e1e982cc828701a41588143001e33b45cb804519d60bfc66f84a905ce0b2c03982bc82872e5c6768069098e0ac402282e705ca0fcc1f78ceb05fe337c25481690237013416682cb07a205e203bcced00d2131c03c8dc680d333b403b852303862e5c675814300d632dc0348c97023633920e1cce5008a0bcc675414399ca01140a18ceb05e616820a1cce519da011467582f3172e334c0e184c90285070e6698ced008a33ac1798b970bce050e0a18cb682f30ca4217407799ca0114676807719d60bcc1748b9719be078c26281c280ef33940228ceb19a601dc65b82f3172e050e24f811b898601941f080819bbe37ca03bcceb008a33b417982e9172e072466f40518db2191c146404599da011404080770b3e01dc0398c2900da2e5c03c8cb700a233ac08d8cc303be386466f852919de126c0a1865d0d961ae4260411b81d600042ee86a10c361524107407780ee01b403c8cb7172e334c007805100e630a464b801b0a9209a40cb8d2b0376038c072861517aa1b242eb8083005e00ac66f8c7109520c3c165835b02f211ac0c84081808a33b408d81670101094608e83bd007204aa040cced01020112107c1971c39020608d815f010232dc08d8051192e2e5c67284c3055233ac1f082d90cc61b242eb8e3a839f00ac04140818236014403a80711852325c5cb8ce519d60f8404080eb198614a40b18cf119de31c425f8d2d09ea04743358deb0d42035c2394081992e2e5c67583e11c5200ac040411b99ca046c0358cb70986334c0348c9704d20aa402885ec810302042ef864d0cda37e208dcb9719ca014408d8075196e055c638802b1c25046e6698ce500a2325c08d81cf19d605a418f83e104a2083c65b425185520942107c0e3172e003c00b8071185203945ea817901920d3c1ba41cf992e01446728de5172d046e64b8b9719a6339415480510236073c675816907c20d4c67580e3001e005c2648071185203ac0728cc317aa05e406480c7041e0f74677859b186e33cc2d489de87bb33bc2798597094e30dc67985a91655073e64b80510036073c65b84c919d60f7427985851c5e0f84713840d0bb61a4a1eec4a9094e337c35e8cf2839f130c695411b992e2e5c66982a900a233ac1f0811b039e0d4e65b8251898611c40a741cf80e2073c61480eb1985046e1f082a900a2000408d85de829f09a4710404599da01145cb83dd06a6059c0ae84c705620c5417283df192e33ac2908cd301c602642378043007e00f466f8c7117aa053c62c858509e6129c1284521992e131c158831505ca05840ea8cb700c2334c1ef8c710a92377a1a9c045172e33b41ee816702ba334c6728353012e325c2378ceb07c2018c18c8cdf029e37ca237c2690bdd0d4e1a9849e84a331c46698cf304ca1644128435399a6038c2378099007e31c40218cdf002a018c67583e106a632dc134814f8b2e053a237c0630a410f760228b9719da0f740b3846e8cbf067c6dd446f88de131c18a82b105ca334c7188cb70c5b391c4e1446f99a6131c158831505ca075465b8e47012621e21eec045172e33b4237859f07b917be7218cb687bb057431643db87b610a41ee414f823a0ef40a7840d0bde193434a462d992e33943168cb719a609a42618063055217b667583e105b219a435d85ed029e04746f9462d8992179e0ea8e308b43059c5cb446f99da01145cb816708dd14b615782cc88e3173416c446f99a63394296847119d6165c237447188e2334a296c49f00c6334c290c2a903aa32dc0cb84c304d214840dd45259b9a30a2128c2511545127e0ae8c96893318b430a447193ba33ac2c884c519e6129c279446f812a210a0e4c4c903aa070e18c8d0c810b1b242f5404599da02140e181c9008a11bc2d08cf30932127c6778cdf1c7e2f540788e3288df01140e181c91c2211c4236846f196e015c04185dd0d42186c0dc8db319de126c66f85251c3111be0cf81d31b75011666980450386384426382b1039211c4236846f196e015c04185dd0d42186c0dd8e470b360b94679830f093e337a237c04503860724247852d192e067c26382b107e611bc172452d9c22) (q (ReplayFast.packedGroup 6 0x417380d302c2319a069c467036d00be165831101a630b46158c25005e04a60b38c22805f12f463b802f0d56303432b8159183201840944085823a00e41de8411054e01740cb86910d1e36f42e180850cae0afc0a5846d01b206f20dbce4500b1034e0b3805d05960c4417380d319ea33542ef826902ba326206acc9304d2333a069c2cb012a01740cb83110bce0b9c0ae85eb0bd2335c6718c9b054e09a40b08c75023a00e41de80d3036e0aec06a84d5057d034e30b86190b86376c069814a8bd701742f48cd7193609a441a45e989b21aac32b8161097a15240948c93005e31922f3c097059517962cb8cbc89b7111c1eb411b89b6046a2efc02719c1152666b84bd19aa333c635802f099616142c68c3119b5009e24a8595004d136e32b84da806b00d42a4452180be14841668cbc8bbb010c25481ba846f330410f82a3046d176e262859f09e5175e1348e168b97017c2e58c8e8b9b323c02e8c950b97148464842cd84d20b322e4c3770652028406445c783aa01ac04c45c186520d82165c2cb06f1136e35584d989b611b426c45ab9932104623384108b4301b427a459185aa186a26ac2d70cb5046e02e811a8933125426a42cd858e17341664237846e12640db4549867631ea292c069185633142908cb88a4710b41b94521858e130c10f866d00fe06e2006c5e9001913d626381c289d310ac1b942af853a364a022c2af00890aee03082ba89a30abc6fa414f80ca053a0b9c16b02e506060b68180830b05b40c244cf8b4a16aa0d2c195034905d60b5817482ef05ac0bb417182d605c20c3c16d030d060e0b68182837b065c0de41b7832e06da16cc2a905b106e60cb81b880b30bf402c44c18cb2181a24fc6590bf5126e354868089271aa433b42cf8c9a0b3a247c64d0bbd0b5635082d488ef1b0433a44738d8219ba238c6c10bc911be363863485cb1b4417242df8da20b7a213c6d10ce50d5e36c835687e71b6431c43d18d8a19e216bc6c905ad0f3634f8426876f1a6c213435b8d3a109a1abc697084d0b9634c8426851b192c14642df8c920a32006c5c700190b5e2e0800c85ab172400642cf8b960032166c0651c410b2e1588de6859306746e74033893a00ca163c0651a5d0ad61578c1483a30abc65441cd855e327a0e4c2af0c2507060cf81c0836706740d941b1833a06c20e3c2af0591071615782ce83870ac417241bf856a0eda0ddc2af0595068e15782c6829b0abc607406980be019460f404586ae0b2a017c2fd005d0006000815d0089009e25e8197004e06ea022cc9700d2018c0228ce480f310ac1bb406980d201160a680790089056e06c814a810301840cb8e171bba3782022c001192e32dc0308069008a12f4669815b05ce020415881a30001056e6758c9700d20ac4000804519a616640ad8cb7032e12f41348de10c3a193434a86b518ee135c66f848f062234041dc840d03470f7c6f3414d829a00020adc00100d2053603684ce80b300e402c414380d6074424b407f8c9a1872034c00102c201a403cc167000101de194836480d331c40228ce50976334c6758079196e01dc034407999ca01146698ceb0b320bc463884bb055200040cf806b00ee325c1f082d90cc61334364868f081a0ee41df83bd19e6337c0e284b3055e010c04b82cc80ef05740004069992e0f846ef402f807231dc6d48058804f342c26b4001972e0114707800080071b4433e4001972e00bc65b805700f201a4638815b19d600bc65b8143008a12f426c806918e201145cb8ceb004e00bc65b8143097a0f3466f804d032e0f7c35686ab0d661b2c36486a10cba17ac30a85dd0372020c0008005000637b407181a3029901a65cb8ceb005e32dc0a18045097a0b5a017c02f00f201a466181cd0cbd016615384951be100be03c802707be33ac5cb804509a2339419182a90976016416c866b0cc61a8436486b30bae01dc0e78cf318e200bc6e88c77091e337c157804d038500be0e78c710b0a01fc66f802f010501e60138b9719a6072403c80551c5501e616a815719a60724022802709a206fc16f8079196e07ac31641bf804e01146758cd30b3207241ad81bf0392011464b84cb0d561b2430a8129038e32da1adccd3008a13440cf8cb703d6391c3a542d599a6072401383f302d107266758b97008a166401383df09a2339419182a90976016416c83cd0cd6198c66f86a10d921acc2eb84d71bf6020c2478cef05aa37b2013c02702be325c01383d1196e0d6c5cb8ceb00aa072471d43dd9b4a0a920e4c045097a177c32686b509ae124c0e48cf287a333ac01380691986011426881cd0cbe339419183e113b10d6e0a18cea839301141ad8cb7097a177c326866d0b3a132c67282a903910d6e266859c804f009c0ab835a879b00bc6f48c7686b72e5c1ad8cb700ae011425e8ceb19a6166463882d785ae073a1bac3cb085d0b5e16b85de86b701d4013cceb172e334c0228599192e01540138cb7097a378c09442d78c9a1ad426c4027846a009a107c3d1079906fe0df8044804f2e5c6728059004e325c274820e804f339402284d1064633ac1f0802714cd0afe15382be84b7065c0dd4129832e12f40944027808a12ec1548b9700b20b6433186c90bae1994365865d0002020c0718027000637b46f581a38346035c292407580ea30ea0d1c0e300d2) (ReplayFast.packedGroup 6 0x221c230836b06ea1a3c1be838315de0ca422b85c106ca05fc257820f026614b21bac46106e9147628e8c3686eb2bd434c8435086610dc21c8aef15e22be41ba89028d33221c57a897108ba296406b81850bfe17cc30286a30d3611a434c8af10d3e240c34786a1826e05fa34fc63b142a1a7c0ba829905422a4c0678af88d3f02940558aef0a2e1a761c680768d3710c4234869915e21144229844f15f2240c57782a10d2702ac0ba468f92e2296444380d715ea11740c286050d46180c23886930d1e10c4229846915e21a6620183f70d2f2bdc2bd8af28d27221c1be838315de18d419486919b9a01cc1b8468f814a221c52c87af0f5603f4115822f1392285434785110a0a145404386818d022be2347c5b30a622be427686818b6e2bda043c579010d099e1458267054919f611681f1054a0a34133c267045117ae02081d70bd519e61a68359085d00be026802e8cef0b3c18a84a91a02177433ac44f065230ca251c9b50462274a01dc03b0946321a339c01b1a61053e251814e8cbf0c3432f466f808e12c410881b08bd708342f5466d908e02c4435466b8c46194a095cd8f10350036006812a80af0f8402b465d895e010c18b865c8ccf0ac41b8466584fa0792331c54d0b61197e257865d86aa06ea067c451019d196e05881748cb3140c287848c87ab12bc25683d48c9b11642d885b30a9a1922325c3ad07ad192628685010919191e2aa8565091918fe24184790add18ee21c862e86eb1164289838d065216d41ba835e8c7303441bd4635871a0af2317c29d015205d2316c4530c3b15642d8461b81be0b8c1bc461988b216ca2ebc093047e175a30ac291045a185230bc073038518560f882068c27184c55182771511184e13c827315a9181e09b83d68bf7151c12b4121876a04822f7c03f013117b605282028bd712c40d843d3853a0f4c2a3849f0dae177a0fac1f504a917a6028861f0409179e25a84b10b69177e27e8441099d175e14184ed03dd17361d583fb07cd172e2ad85b081470cc406e80a28b871444282848c8b57069c12e40b9817202cc01245a1888e112c578854115f1158e31e86008a93112c24c4525896606ea290c49f0d0513a609a826089b3069c12f44d5875a0fd225ec08b03dd126628a85b2817f145c05f8218892f19fc1e1447b84860142206c24b04110dbe1b7834087a70a5c21d80b102ef04940bb436f88ee17da1b3c0ad01ae08bc0c2856306c711c4301405780ae0bcc26180831a0a0b62195c4ab008206c2167c3150b4106e626181b8859b014430f8206859718fc1f342c78d0e0f8a12dc4b7009e0712128c48708f615ba022c30d009201120cbc4a9032d08de1b7842e837b0cac27c4197861e06ea0adc1110481053e01c824d03490186030826904b5052e09e8d9682530544090411b896e06c206ac04306320262069c63b04dd02161b1842b06cd01fe45888b507ee22aa013c0270596025c035849680d31534246405f83aa01ac721405d85ca1a9202cc42d06ed00be1e981c4804f009c615802702ba306460f82cb005e309c261806905ce0f8416c866d00fe053c094402f85ce0c541888c2b185a309425e84990d5a36f402c81611819009e01785e705960b9c000809502ce05740b08027062a0c6402e85cb00be32bc6338cb9196603bc1de83e10599017e16582e702ba01740b3802f0a42172a02ec2cb0002179c017816702ba05840138315196a334464a8cc100ba09a40778236804f0254173802705a21734292852107c232bc077883e804f0b9c0138c671972021465d8cb509b20c443568cb31b7a0162013c2e700ba017c013840d0622165c2a4405f80ba025417380d300be0c442f485eb01de331a069ccc5023633d202fccc1023633a2017c02f00be059c61185971855017e01782cb05ce034c18a831901aa32d465c8cb300be057464783e11bf219943348c9d1bb6059c0b08cb118ce094413a8e1681ab0b2c0698319062a00bc17380d519ce338415484c3058e1994334866d1bb601fc02e819702ce05740b08cd5193231cc134811d007206f40ad85c281ab017416582e702960b1c333866907a2376c165831905ce00040b380d50a52119c1c383390b2e3362166c8a709d2148c1eb414b85960c542cb816719a1034e01782cb05ce059c0ae8161010a034c16386691bb6052c66a82cd1931052e02e85931936052c66b40859976021465c40d382ba059c173805d059e009e66a8cf51932009c069440d99d2166466842cf82ce164c2cb8cd6804f09a401340d399ce0c4467040858b3232c2017c2cb05ce00bc18a8319010a307c6158c27184a01a4261815d18320f8416c86690d16058420683bd18190216165802f06320c541738085196a32e4659805f02ba323c1f08df90cd21a2c0b0840d077a319a042c2cb005e0b9c000808509aa0b1c336807f0cd2376c26182a900ba065c0b3815d02c2034c66a8c9918e609a401c811d037a056c16740d3858e19a434585ab07c2034a2d5cc65077a16aa26ac2cb05ce0b1c3348ddb00ba0c6467080d582ce05740b080d5192631b41f08e16810b0b2c01783150632337467382e7010a0002236c44908d502160ae8c9502ce05846688c6f04d20212208c68b0cd100be0178378857f13a4235414b98ea0f842eb40d388ce103a017c02f19760b2c1888cb31972)))) (q (q (ReplayFast.packedGroup 6 0x10f43118c350da613ec26741ab84160a542dc82a5026a169c2d28a67133628fc540816d03e213a412e853b034206ac2b4845302fe0294101861f0c4e099c02842dd8c9e181416e857b1386255c4da8a7a93870b742bd86510d9e18843278605026a082c14a84e904ba14fc2af819d0342200c3fcc18502ca104c3fc84cf010e13ec61a48038e7a252c04381f11b8230d216ec13504160a542dc86510c42038c16e838d0652115c5ea475789da0902365c1f1147117a62f482310d9612f42dc8a808bd3200c25e85750af20e2409a87570eaa17a225ec4ed0476069c4e184bd1875270e276823b034e079a401c0e30b4e091c04682950b722c9c4238389026a200c301860508e2193c1528a670476069c10980a5018a03f41c08b3a9007200c3ff89c30b0215fc2f4c5c3186a305412e450f875a37621c4c0e30321014e046805307262b2450e8a5f15122bfc194863506e2034416882db161a25e41ba845f0292105c0c28b070c020eac107420d834209720b2c0d70da1014e04680530a1e1aec4e8408d80a6169428782950726059410589d9041a299c27783890b722e5c5408ae9133628fc27d81f102da30944988135011a09740d082050bd2187c3138266984b02a43618c238c2a303e31185f68713211c13b8a5301ae25aa046c64f0c0a299c04b808d02d20b6c0a289c303020e224ecc3930cce13ac272852f0af2168c04682410aea158411a809703d60c940ce865904b508360c88135181e05fc1ba832913b1059628780530726199c35d816514ce13ac29785050a221d5404341658a1e014c35d86cb07260a5415286510d9e308c27584e50a5e307c2d184fb041a14fc267825d026a0592611c50f00a61aec359408d87e202341914c1f873e145c2974a6794ce27c260ccdcd001e372260ac1ad0919303e22b89d9852a082c15286510c422762606c511035a086a5eac37502fd1aee27786ba94cf09dc4e2438984ee25aa0d8c25f04c2012c0d841658882111448e40538a1e05941c48a1d14be2a2457f839f172e299c1cf87bd0f8214dc26f86590c6a0ca41b8853d00a608da5cbc52f0a6a13bc1204a89845e07c414f85a509fa02b441a861f0c0a189c4bc816d01ae0b345648229845209ac0c047af8c0a06121c4c50f02ca0e243d78a6784fa09023d7c3930f5e0ca41ba819102c6277e22b817e8f5f0e4c2728537094a137c28f84871b160b6c2c14389852a143c0b282710726082c4ef8535048209fc15286510be60e2422b87ae87130ca41ba838893bf0e4c4ef853494b310b41b847af8f5e1b0c2dc8a3e93bf0a54138822b04820a94328862104fe27662dc82dc9393132c2c147af8b7224c216eca81147e2cec0f88834841708c411989fa82cb05943de820b0a0a1ebc106852b0a52059c0b18323064a098c16e84d08f5f0e4c29b84ef13a1082e0b287af047627420b2c271052a082c27d85050a22145c4e4822b041a14ac2948667054a27641bc82db05ba16740b2826293b31944367829513b20594131853f099e16e42208b3a82cb059409e8139038a0c924ecc5790aea021c33989d893930e4c4e4837706f210ac16d82dd0b3a06440b1817f0422098a4e4c39309ca199c2888505052a09c4068853709de137c36582a50c9e18144e48673091a276600f80e08d6716e44f844e589d614da105c2810f5e0e4c33386b309ca137c61a819102c627641bb837908560b6c0bf859d0416098a4ecc0d113b2086c1318dcd0a7619ca4ecc29504e208ac152864f0c0a067424689c98afe16e44e1c99b15d22d344dac149030121ae4928693165d211e54080d71335210e23e84790b05199e15986668f5f0e4c29a47919b2a0a9236cc04903891b2e11889b286bf0b041af4141828205fa287cabd15361eac55e8a9b052a1e343c886cb148e08c43d78a0503e21b6430f8835154e140c28780868f5f1e343c885050a22021a365ca9b052a13ac3658a470f5e28140f886d90c3e20d4553839f0a5d20d627e86c08db318142bd86d912c11ebe27589bb047614c23d5c5b915751b6606b8ab50da3117c0c24389871201da365c22b0a611b260a4845f03051b1e09e83da8d8b029403b46c3888a18ba360c0ad040d1afe09a817e8d7708ec35d46bd872614da35dc0970d73069c0f746b3872614ba34bc4550d6506de17e81b68cb7116c34b4607875a181a05fc23d017d177e14e865a8b430a842d0436588920d920dcc0650371046e14f85de805f12cc017404f809e046a35ac4590b610cae0ee832a8bbb0c642ee42c9809e0b22359c3550b65196e221865a87bb110c1ee865a827f04fc0bf46ad852208cc15246ab887e18ba349c4430d251aa626583ef03851a7e62b818281ff06141b180fe813b0e5c018c377085611aa006c09d0062003234bc3f71b3d1a462ad85ae8b4311140ba436586520e2c1b241338d3e1a440998af514b225c444380d70f5e1eac2158431089a1124225890315de2be405582a102ea17c424f86050dae061422f8af30af615fc2c08c3515ee12342d085df142a0e5c29783750956086a348c13315ea29644b8888701ae13ec3488aef0d3e10c4226844b12062be405582a102ea17c424f86050dae0614267845f0b421a5a34fc13315ea1a6e1cb846a8d3301c461d469182662bd4347c449071611aa1bac69106ed083e2e783ec8267) (q (ReplayFast.packedGroup 6 0x211c5cb4c759c4a0592639c01f003203822fdc5451691146614c8b971b5e17ea283c50715361464546450798e614642834c73962609d45644c71803a004c0644c6f89f631b629f84ce98d70b6c1914c6788a20eb411b83f498cb09cc57541e7833a067c0f3461d88a21872423c125108d316601e80c8986f144c2d6451984e609dc55d406585520192283c27915d10966310825880d3115461b85b10a0e1464034459188aa144c34e42498ab2168a101c5590b5906e6124820280cb01942c881b898af193c35647ab8f562a6a0fac5f10bea014423781f4988f12ac10b4c41869610b420b45fb824a17ea5cbc299087e04940b94a898bea11bc12a45638292117c13785630305270e052808490d702ac3e048479b5e095a2aec55d09191f0622282a1138616823d1c01f002a032235fce250bbd19be1488204840f0a4410346298ab62f1225acbd704d22f3a243c1a90c51120615b8346883f12ac25382648837121c240858286970b046e140ed8f46211c07280ed17c1015627786bc80a7106c02a841f10d6186428086270d6a15942aa845900a6038c3e087bd091a04d40bf8c190cde132c12e837906f606a41a5441f80aa107a213c25d096a098220fcb1500a6287452f886b15122bfc22b86bf01c60ca41c683748007109c0018341083e0f0a105c20b172e297a61ec5f9051906c612f84b1036130c60f381ef00d6371a617c4eb0a5d19be337825c90d721ac6174b97846208bc50e486b987a30c45cb80cf0b5e16c427d845518820a74054822f03e221ac607cc0f040d30c661780551861310e0f8820298632e5c0298b1514be287414f86c3015208bc0f885f70c46080c0d0825e972f2e5c617c05512152e5e61885670c4e30f4620829d015208bc0f8886b0bee188c10384fb00aa16cc218822f0c4e014c0718aff185e0abc1be8381172e2bd2620c05300aa287261ec05514bd30c60298055162a297c50e85a5053e1b0c11781f10be230bc4bc8229159130be06b89788eaf14d43ab852e985b0a7c08d8dd5106921ae14e86ab10d530ae1d583fb02920f9a2e2c5c5010530a660782029387127c4e1408d87260232613c4ad094e14ba31cc4fb0c310d162138471068a03f4193863898370eac34fc45f0d3d014e02986cb183530766e6800f1b59305616d83f48daf159428d85ae8d8b0a84349405380a6106e13e8c1a80a7306c0d384d904ba14fc091805514be25e406b86c5048e038c029813d026a305457a8b07121617c42fa849f087a0a84302867f0dae0614267841b09f60f241e3821504360bfc11580a50db5306e02a89d0866b0cd41e14c15824604d44858c11854236725e2c4eb0b452e2e2e18c35091929661c683290eed276609a84e893871b5c267484797162f140798c428f472e2c5bf80e917391dee6208c1d04d230ba3bbc2db06e101f6033807d01311b6e2d085e301f11b1602a8b1489af0b9c26b46c180d630ea0a0c453028119ae062845700ed148e29183f48c1707c436045e189da168a2ecc38d0d8916fe28181bc893b158409e826487e7069c145c23b042d0236275832280ab01541c4808d02b7156c35a408d871201540468aeb051604d452083f3150607c414882310b0a091c0ad85e10c3e267406b85bf0db6182c07c8207040600b424e81a487e70294056817f08ae2cf2145c08d050212f44f9425989f6081a0e7c5150d21056e5418a4103e2211c4ce412794b20fd202ac389026a05bc04689c308b205fc60a86b50c4e18642aa85650a0213ec10580a500aa049c13b8a81147e266c14881f10c2a211c30f41278f461e7c529896b141e123430a861f0c0a05942c08ae280ab13ec10580a50cd6049c02a8ae913b228fa02ac0e31832091c60d827d02be059c0ad825900a9049e1058a530eee1dec4fd848d05221ab4327865107e61884103828b0b0209bc0a48a7a80ab035c6228b8b183a30446108593005a047402a8c47024e176c64e82e70bb2073a60dc0e304ba06740238dc901960084050848d09960dea335c95712961ab43358614982b270c5eac5150c31277e16d831e93872bac5a98a8304ee08c44ce89c31482276614881f10d5a211c32749c393e609f409a825d034e27ca423c60501ae200e114841d03091fe66d08c1a8e7b0a4c11983dc8d9708ec0d38515042918a609c825c8c4f144c61b460385261a4a046c08d04fa0a0435945fd89e2168a2f6c2db06f117a619f8d448ba3145c6d642dd85ba0972114c16d0c0a189c11480508abf0b6c1c9832289d303144ef41ad8abe138c2d141ab835a157c132408d852a17a4105808d01a218d41c481ab13f6294c4ab8a6f088213f42dc88470af629ec274814908be14fc0c185fd099d06ae14a80d71296261c0f888350c461b4c08d853f09d1023607185a7048e02342f4820b052a0e2409a81ab14a6283c4b581f10b722ba42e885ff02ca15ec57145d18c4220d456d825d08ae0b760d085ed02fd099e2e8860283570b740d585790af615d413387770ef627ec4ab8a7b029206042ff86cf09d214fc2af811b010e29bc32c8c3484cf15ec1058295026a1694274825d0a7e15842af819d03421cf40b682670d9a1b2c30186010bf218a42e7867d144628e4519814908be0fe46cf46cb8af61fe2133c16d052a1694302862704ce059436580508e7b1cf44c78803010e) (ReplayFast.packedGroup 6 0x67400f827718f232843568b5d16be32f467c8583023a00dc135864f00a207c40f981f703f201945ee8d211a3605ec06583510cc11d7e0f2815d1b2a1d7c3cb86ed0ee208bc3b886ed033e006400f872f01c2035c3bd4da988b205fa3cfc5bd0f3d0d7e1cf835e821f005400f810f018d365604981e498e7111c34d465f831e0e96639809c86cb0e94272404588fe005432f830d008a0d940dd4559848614621cec62701950d561ce846a8407080c2ac835507b51e8e00a801f018e14743d141e789da079a654c44b0d35327639180a90ed51f1e40487c70b6e1f0a404c5bb0b7a20225e3c27319512dee28085b3085613e22b3c2731939052e2b3814a81db03b46ca8b7b171e03c45e34da580a6225a064c0531169005e00b800f0191365e1fd8c1a829b1b1c0a6849c9af7169421e82e49a730e3c03b4cdf894e36fa66dc5810afe1232608c205191d198e22e8d9c8bc7112c28dc39108d50f1e21f8125078d1426331851b0b66142424640f981f2178c0ba400d982200342d04cb789da14da5c5c45d19be11a236cc32f06ed16d602486d9038a12cc2da401b80362e2a64cc01b196d01a600d80688a9f006c2a74c7b80363262043c01b010d170e00d85c2825f006c097464d80361932324c01b0c91196600d86588c8f006c323413b803604ea05cc01b01710d2600d8348891b006c2464025803600920edc1db19b5301602181c6869f324c32840bb82fe0f5c1ec804909660d3c0dd40b5803602d405d47af8db231ec2da46678cce1ebc5fd833917e91ebe19e833f1ab9199e6bd8c0506763592109c0d10f5d00d624a8034817b02f4109437b874e13920fdc20103f634e2159c14918350ac6234802188ee1a9a00dc01b0736199a00dc2b100360acc01080e106f535d66e284689aab144c30c45218a2a16ba125c0cb04950f1e5cb8521078d33f60c18e25172d044e22c811302fd172e22a85ca992b090c13a85628d8f15843634c4d87220c7232bc44b08d5190e362864181560dba01ac03505f236aa269c5610b45072e1588c9480d71244269404180d601040e580988a9712cc61c42bb8896172a13dc32918990186134827b0c82018432b82ba80c3190c3208d750cae018223ac74b0e9a09cc3a440618a9611d40304c5f800235541298c7e95a315ec5684acf8d1e2b3a622cdb708d130e62238d969857144c1014bad853205ca41dc45f185517f614185fc8cfb0a4c41d462b8c5619f21eec29d07b9120e48d83f7123108865d682f9177d087e10f8c3918be0884622421f843e120c67e4b45853a05d241dc29d10752c965a28b2507ee2c825a2c3fd08022d1224ec281093936862ef8a0a825304b40944d9f896607126cec0d70309365607680eb01ce03bc5c24b7b81ee03d45bd4d9394f20fdc53f4d8f96160fdc5884d7193320fdc4c94d3d809206ea36cc35d0db134c6216842b07b134be14e81729a5b067410a4bff88b216d24ebc437086a279241dc2a114410c061808d5c855f10e41574839852605d21dac43508662bea094c3b5025107f60fe81fb17fd0ad641d89d71071068e0a681a3056a12cc1324d2b89c2371a68ac4ad1c06147a686c4a90a59342e21b84331615342611a81ea9a0b10e421a84331231263668283ff08062632682c99107ee265a5c0cb81173203d45d24d018e8a08cc3a64cfb8a1a144c0e2475d833a067c0f541e5833a0792373c75d0dce08b4372475d846608c43ae4cf395e6101c5874cf1928e177c45e40bb81760092677c437087210d449040118022003c0704ced87062bba2f4c5e91aa533ae5808a1f0bbe24323e6cceb080e100c3e64ceb8fae10043f741e5833e079217acd711af20bd45dc4ce9895e068a36cc4af0db124ee49e894104ee24ea49bc9371279339e1348d1699cb0a4c148829511c9338e03680410131337e6e281829343210c6df483b870a0dfc41d4945928a2682667cccf161e100c5824cdd87de08da25ac4b517b9336e25585da99a71b2443b4831845e29722b4c569106126ae21b84351605268e1c28b1c9343251c4a8822f104d20c64d58cd31345087e111821f1a2915a64d088308907089c69e4479890611e42b4466b8a2e0e343354cd988560dc2332c1a70cc924e640f893d046224e24a2ccd9128a08c44104cd9845a08cc4114cd7839a0c9266accd51612100457b4cd5880e100c57849d78706275a669c22f106d334621b843508662cca667c3ff07ee2c2249bc939045a24da419c42d06f520c64188832934308cc11889a09987116c1f14831845a20c265dcb970abb3894364454f8a9e157265cc4510b65080e228820280d315e403441f582d604940fa8b96996f11441a485b0951304945448b96955f151463b45fb955e17ec55e4aaf8a862aba303c4530c0d19ce6398673091932d64e289bb04e62742632cc65157919ce339802101c1146e28d85578aae16ba659c24f049a31f2658ccc50b26331a0d4c27d035202440f24ca98486158a0bbc299087e05da09fc16b02da230a060c453018204fa64fc53f18ed2abe2a08aae993b090c63b4c9b851e095a1d9c3b3085d32662bb857d0b85325e2298c32843b08741364c95899633ea649c1f1052e0b7a647c29b099d12c623c84b11861092e0b0817e840b188416f824b0409321e139879098f712cc2b741ed850613b40f64c778532))) (q (ReplayFast.packedGroup 6 0x54324410f802a196205ec0150c8d02e600a813a80ef005405c4045802a134201bc015069100b600a87f8804b00542464023802a009200fc13d06be10b41a54015802a008c00f4015802a007c01b83670cbe043a011c0150089007e3a68023005a1b8c0c780770e1a1d542de8759004600541b387450e8e08b4149872b0e9602f42ff86050be6193c6c682a5024609c400f40bd8d92044203bc72b004600b43718015033a02f43a280770eaa16f43ac87470e96056c1168749003204462bd875080ef00b40c686e2804707ac3a6401f82ae11d200cc28f07ad005603b83a5003e11fc00a839b0a5200642898cfb037618740cb82db06f20424191401980ee007c1cd823d074a122423f851f06b20d7419480190046122c31a8371046e198412586a880ef00541d2847f0732007c0888d39089e14b422a811700ee067a1ccc015074a11fc0dd801f022e01dc11f85c1033f30bc0874077874a007c23f8015073236c40888077033e06ea1d2c65f0ae2007c1cd83a5090a0064087857b0a5e13ac0e1865582160de22e0c48508fe14bc2d785b30b3633640cb82db09e515c61d2801f02160e6c03c85b2874b007c08b801f047a007c088801f021613ec1d2801f047e1d1c3a2874f0e9a14ac0c4870c8a5702c461185de874b01e42e0424b882e06fa0cfc50b0389007e125801f0476067c0f5c75b0b76197c3aa419f803e08ec3a6401f8482092c00a801f074a14ac0c880cb021e11fc245819d09da0a0c0cf85a304ba05fc2298570833f067c0ce816102c607aa295c489090a11fc245838d0ce60af2125c24b0caa112c32b852b0b65092e34b869d08b2067c00a819d003e0a0c2d985290a2a144c12581ea8d3b197c0c84697805a1b8a32ac02d0dda1bfc2de8702821f1f1c08787bc8c8b0cac255819d059e131c18a84f30aee006a1d7c3af04f518ae1d686450c0d13fe2b08bc5029907ee0fd8be086bf113c1af4491892213fa035c4b900d5142e223851a837b142c0de41f5853a07d2102c297040915ae32a862a8963129425844b5853e20d2243c27d090d11961d68c1488c704dc27440c5886e03144fa85bd13a9031621b80c513a90fbe11781f8818b10dc4eb843911a610c41f789a90a2e031434e43ef886e10e4469829108c60a041f7857b13dd118e21b846308ca10cc4f489d70872234c09b84e9138e12d44df84d5893a013c36344b584e60e346a743ef93aa26fc0c489c7108a08cc4a183d7990e1b221cec53f0acd0e26139824319350d9e28a8d2c86a709cc1ee421b815607e2016c02d01c6067428a821b0c321e8a1a8c23103f100b60718015003e0e742c8836706a200b465480e3032236a40b183530eb90d9e01680e304810d4e294861886a305846d48ca9071109ae22e836682af067412e402d9952038c0168459032100b665480e3005a05fc0c8402d805a34040cf816302ae1d2c3a2874f015a12d2133c0ad0c2907e633180d704cd079e149844302e5065e242848b0b05031e63a86c280cb05ac327865100a217cc0fb8b44808b0a0c0f3403780ca00dc0cb8045090a031c2ce41f3845a0a920cbc065006e0a0c23f848b1b35064e0a48d96818f11fc0cf848b033a09f40af816302ce15bc0f48451075a0f5c26a80150cea065a032c065008a00b401b827108fe067c00a819d04fa058c0b381e9018e1dac381873f031e06243ff872308ba10e440484ef0fae05ec3f181bb0bbe0dfc1ed85f30f9a387a0bdc455186d031e0bd81930d6a031c2de878c818f1e7c06385bd0e71031e1218c95018e16f438f40c7955e031c22883d9075a16f43fa41938316063c37486eb0dbe1b741218c95155e1be461c86f482f7064c0c7817a83cb08b41ee4193901207920bdc5b90e0d031e2de87ea80cb011401680370f861bb43978271033e00540ce809304fa057c0b181890f2e07a43c287130486325455787b90f6a0eb41ed8353032e1352022c283006d00b601b8283006e09f4071803704e2057c0b1817b005a1f0c3c287970e26090c55787b503221e5c3c287c308fe122c223872f192a1ee41d68c3909aa0f5c2b580450cad00b60718015003e05ec063803702c609c4242848b033a00b43b587a50f263274391829104661ab41218b5717a62f245ac83dd0ca2049416f87e30fde07e42278583075a2f9433c83d6805b038c00a801f02f6031c01b816702c6057c2de85b9032601940cf819d03d2121423f8015091608cc0548be316fe2f4c5eb8bcf0b1200b402b8be717be15ac2b7858307de114463383d701da1a5c0cb41938e3e32a4393417b806e062c0b1817b03261ad4087c10f0b7a07962dc88048327038c23f80150916007c2b58459073a05fa0bdc0370316058c071847f002a122c00f87c30f0a1e5c3de872f192a1ee40bd856b0ade116430c86071c0a05fa0bdc6b50f8d043e3e387fe806f07940f38d95012e1d7c01b8703021e16f437f410f8e061bac13b818b0dba043c34786f0821f1b9437383dc806f00dc3b585bd00cb1d9c2dc8ca90edd00de0ae807b046600dc3eb87a500ca062c3ff873f070a117407f80d70ef901960cf810f193a12d201bc233052205740b0819f033a00dc087806504ee32843568b5d16be32f467c8bdd04d6193c0fb805080cb08cc38780a917ba165c5f1403783161e7c1198291090a067c00a81930916) (q (ReplayFast.packedGroup 6 0x1ea415682a90e86083e3648149041e18021ccc45d0e8502861a0805d026e02841cc81891b52029422387c50e821c146aa87e507060d443bf444787fe111a1ccc7fd07fe202a050c3990c0e0b0c232815302a2008c1d6813708a610bc0508da9101616f43e443998c0e143c2598137089a101c1cc880a889b181c28784b3026e1f6c1cccda908c634f21a0c4370b4a06241a0816d08ba0e642ff85bb0dde198c3b9441388061d021e2c3c50ff6100c3f443c587fe0fdc3f8436f8e6e0fdc39a42c7854e0ab421983c48563014c0c4870080bb0ac402e800508260b1c22688070fee00141b7880088ef001413b87a086df00143df82a7055a189c5ea847306de1da435a87ed0ef20a4429f87a1045a0f0c13b86830baa0a92226c2b108260b1c2268477061a202a23bc5bd08260b1c3e4844d061a0ac2239c6190d6a14042c0803688c718ac09b8da8889b017420987fb088f16f43dd42c7858e16ec2db87c488270ac402e8117082615ec3dd4413882610ee2bd87fc882700142bd85bb0fed0d1e2bd87f6856301740e2c71d0e2a001439085bd0af61c92072c0050e4216ec38a405d800a0174390845b01ca0f9438840e58e16017600280e50312071402e870105620dbc3df80530f1e0d1c327862d100209e43568bd50ed10d1e20982ad05521a141f142b1800a1f841588605000a1cec0b287788563116415382ab0ce219ec15884470c720d1a158c005054e0ab40918137078a1fb202ec0e508b6017439983e50f35017607281890876116c0e28383086a0ac409b804d054e0ab4155846916ea2dcc02e42b1886a0a9c15582b0887710ec0e242b1856236a221dc6ef0b7a1c1408bc579022d071621d844d038a116c1db85a50b761ec41c182ad055611a439886a302da0d5a226c0050e76117c1f287a0888f02940bf443b8e121f9c0028807086a116c1c182ad055211a435183cd8d0a330a1dbc005086e11043f0436f800a0d6c3f6843b0fc10d6e21984350fb903960c48d5501c907162dd86ee81cb07140728743068316ec39840e5838a116c07283e50f5103960b6845b0b4a10dc07241c5800a1c040028807000a071422f873a838b00143df873b02da014c3c781c50fda118c3b487a1061708cc00c41c58b4a0a9c15682ab087a151c1db404d88b216d46d4804d005e07142578bfe856302941588340858f00143df80e98b722002072c2ad05520b1a002c18f01ca1a3c3d880050dde122422180e919521f22002c0e506fa001423687b0800b039400287ad0702063c37740e9854e0aac32140e586de1a3c1cb80e50b72195c3f340e5831e0f34347836f000a1f2c37987df0d3610c4225844d088e1f9c38c87dd07f21ccc0b582950b4a0a9c15682a90556117c074835b06ae0b9423985f10bfe0c2c2d080e503090f361b7857b0d1e1f921b7c333000a13442bd83970062195c23581ff089a063c0088497038e0dbc1e685b90fb10f361e68477091a101437b43cd891e1c6a1b7c2a706de0f346ae83810e2d1346002849f872e00c42358cd90996185a24bc7db0e1211dc394448f880a1c921e6c36f091a11dc1e6448d8fb211dc38242c787320b1a23bc38101050f362dc87da86df1c142dc870886ab309c6df430d8d6a1864256850100290a26058836f0bbd00160c78391051200142f1874285130f341aa830d08da11141448005054e0aac39980ab0c0613ac2fb8477068e122e27d852e879b0014235844d0e150d5614480050b721d02186c0050dc10a26002873081070a9c155860308861902002c5e30009002e0b682ad05560f342608182800b0a24186818b000a16940b682ad0556002c17285ff030a03441c88030801710c4246400588be063c1aa82e708c2122c2c2840f0d2a123c2c282e70016001434785090af61bec3ef87750156035c11880830db5122e2dc848b0ff5112600a83d90966192a1aac497087a16940b682ad0556063c24486ef093e0d5c2f886c50f6211241aa449f88be134224bc50b0f6d0c360c7818b0e121ca43e482930a361a3c21487e70f021a4c06b85f10c0a05940c087fd028a3052144c30d0512122c3fe40e982da0ab415583cd0982127c0c280e902e90c36144830d092e14260c587250af61c7224bc50b061a0a2424b44d18f76122e1c8848b08d5125e1c882a708d6063c347842b09161f7c3fd86fb015613ac1ba809d0a5e2fd400881cc891710ac3bb430d8b72142c1c882a7055a11ac0c78489086211243d886ef0f6e0a843498541092e17d2144c45f02da063c0c5848b0be60a24218830d091b111422083550e310c3621887090e521f2430183550fcd0a262f982a7055a0aa415582e50b4a0a245bb8b750e121ca40ba830d06222de40798b548917117c15682a9058d0f9615682a902920f9434684c10d9112260c58714876f125c1db40c98b720322242c053111d11fe02988b688eb22442db889288ab223c45b83d78b7222d21d2c9a316790e6615582ad05c90d9e1c5857283fb13ac1cf832480e701cc27a41fb83fa07ea1afc5fb15762d1c2a38b5286b30e6c11e83498a2a14d2125cda5154107ae25684f70049005600a8cda8397005428440b5802a02d200dc0150035067e00a8c9880d30054034419d802a153a0cbc0150395055e00a8c7a810f0054043413b802a170a097c015025d045e00a864c8223) (ReplayFast.packedGroup 6 0x1a3c19089090542013410c8a5d043a2c3c2d28afd0d8a02ac2f8839712ee2b1c06b8229041e0e04579850b013a2c141aa8c1d0d321504605822517b508760c5868f12122bf436281eb0bee286c311821c8643062c10c42dd8642150c16e4321955a150455b421984320c8453d82950b4a01340298ab5132a16e45a6832f14722b8c0f880d704e608a462b432f8af215d409d801b09c614c411d89ea864316ec10c42dd8a8e2d0a10ccb0d0576013452e8b0d12ee198c2ff86210be605b410c85a50642286c14f81f10c760b7c4848457158e090c54c813505020b72190c21905af0e3407242d59c4a18ea163ca7d1476265c1358b36843301345868a5d15fa0e0c4bb826b03f2286c05285b7161e15e42ba813b043208ec4e742bb8b6e2c3a156c28903e208a430f400d855a1822002c00500190ac600285c4855b001416b42ab800a0b52154c5b914f90a9e21e8547191d0a26117821d83e212d2107cd910b4103ee1b180fa8407034431a41fd846620c20a6c66b167101360a6804d0316205a026c88d009a21440fe885e809b0134458814d0b72152445941fd829a013445885b91166112c31385b3113e13ec29541eb872e03920d5c5ff0c020b7c31e821c809b06ac02681eb10dd072e2bc8575003501360a6888d10fe09cc12181cb102e15244598519009907ae0e58281097a20fa0e5c851102e072c437885f111a053443f827304860a4c0b5822d03e20f74152889f0c9e194402885f30b4a10645cb8bad1166229c09182030cad072e40b888d029a0aec459885f0d1e227c0dec4fd0a5506ae0c5814d915e053445981ab102e06f444685bd116218740e28521114e21bc1ce887e837b06ac40b814d116622bc428829d111a16f4458861d038a229c437887f172e09cc2f98651054a08b442f41ab829a22cc457888d0b7a045c458414d915e16ec4464131850206aa089c5210a2a1b5c2aa801b09be14ba074c4eb09e903962ba85790276006c271852e810704c41a5404d98e6229a00ec1a70bad0016026800501ca16f42dd880b0c4e1f943a087a708ba00741be846706fe0f943ec80e90ff5007602680050b7a16ec405801d08720a9c15580830e0a0d64144876c81cb013400287c50b6e1f2439887990ee6039408983ff08a21eec2d885b31866154c2c081ea81cb001422e86270f620f943dd80e506fa0dfc3d680e985b616045bd8cd90059039600e800508ba10e423486a30d4a18142f986630bbe1bbc1ac8760809b0394026857b0f761cc4002845b055a0aa410740e58f3201362bd80050b76039402687f30ffa0fdc22d87a907ca1d0a026c0e5000a007421c814d01d2119c0de81cb0fd21d945cb85210bea14fc33f804c839703a4002801d07ee1d8c28e87dd01060d6437b40e9838a00140fe845b056203a40e542b1800a116c39a83e50f3907f63f480e90f1105360e2814d037a1e240e2800508b6072e3c183e50e590716348850d0a02021a0dec005037a1fa43c383fd0502156c5e287ce837b00141fb84010f121f441408628829b00740028439029a1fa45cb80e90bea100433f87d1009a14fc2fe8752829b00140a683f70f3a06f42f886050d920dba0dec1bd0039053600e80e9029a17c40dec5df0c4e1f720a6c005055a0aa41e640e9800a00745cb81250bea19fc16340e58c3a00142dd87fd0f52013c3ca8bc70e85013e14086c7093a158425b8bc50b46021c0a684ed037a013a005c57d0aee0092002c00500161fdc39d845f055a0aa410787a0819708b41a940c3805a10bc034c4f70b6501761218275155d002e002805d0fda001400588070f7e1e842bf8581003a04445bd85af002a14fc2b285670f1d01762bf8581000a002c4038451022216b45bd8036801700143df80e9000a1cec0e28005003a11142d2800b0f4215ec0a487f6809b007415382ad024a0f2200ec00500d21efc0348005009a201c00e80e8809b01a4002805d003a200406587ed080a1f541fd87f70e420a9c15484590f7e072c23b82db0afe29640268d4302c6059c061817e819700140348721003a200406587f703121cec38080530f1e32543d040cb800a01a400e87bf019603a440340cb800a01a423987208187001403487ed003a20043c7854500ba10143ea872108b20a9c15487af0642356c065856e803b0aac156800500d21cec0b680c30fda0074403857b0fee117c6bd85ff01c9072e002806905621c82072c6c90f4100760618069000a007439040c380d2001439d8069039601a4002872103121c040b680c3100e169415682ab01ca0edc17285ff065d039600280690e42062438087bf01ca13a43b481fd0c9e1814197cd9d0ef107f600280530f1e1ab413987a0839700140e2c45f068d06fe1d08c4081cb001403481370e41030e00280690c5a1c82034c06901861c942de87148187017403480e50e52187438d83f70389028616081fc80d301741a080a10732355403440b7816e030c0114069803a0f140df845908ba0d6c0268069085a198415382ad05520aac5b78b7105ca17fc0c280d1106506fe209873482271f1420187b68197129c2528bfe80d300741e28459085e0cbc2c0802c803b116403486b50c3215e40e5854d03d615ec21781bf003a004c08f8da90196044c081837687331fcc20183f70876202a050c341014218b41cc857b0ffa))))) (q (q (q (ReplayFast.packedGroup 6 0x4b409c8022881b181440143898a8a0e22155c3ad0a9908e611c8da2840f2874058890a83372aec0928b46833306640cd805083932d045cb8ab4834b38946ce40db83e2103206ccce9039214e2057c5a502da0d3c27e822d03e20a542ff85f90c421b3c16f84e9040e19bc08d824501b6036405784a1055618440d245e3816230a42ef45d5873603922e2c5f909d10d3e1398243069e07ca2e1c22d0031170622188388b6b0e444ef45ad9abe35e417f8bba8b470fe460d4005823a00122cacafb03262c022becaa90b7a2a522b9cac30b7a2b722b8c9730b7a2622264caab0b762a5223bc4c908ed15be4518b31145a1aac48f41f3852207ca2b5cb090b6e2c2a2b2ca150bbe240a15dc2bb1621158615084fd03e214222acc38308e9155e48785b7121912c6258851e8aab3894675411188b216c41cd85b30a76044426284cb0caa14da2a9c6c91415154640a85df109d153e42485df1025153622883d5197114b614a8293118d14962ef837f188914661cd85348a13177c0588c0e881b0a7c27e85a50bbe02c42f885f70f820144311840c885b284c2db8a10843f0dfc1c1889a8427084c2f8410d821a087a111cd7d1a6a088c62d406f875a0b6c3bb85ed0732362c03741138726044a05dc42d01750ab611d82ac8a03030410744f78b36337a27ac1dd0c89019614e806489d30a442b540bb885602ea26fc43908d101be198806e89a32dec05e85af0a1a0052264c5bd0b762cfa25ec29505262482224c10b0d7901be232806f025e112225bcacd0b6e2b2a1a2cda111ed06ce35283450d4d012e1168864808f06cc02580471b5112d633e817480eb08d403a83f483830704264853082a3054460a40fb8cc6035c07d449d8b6616bc228863e892f15144c9448f894a311a246cbb917f603c469a448b863a0c8c244c0431b3d11e62cf853888eb11746ba8662885f10dc21a8a72818303042bd84470a2a14845ea8cb90a7e10bc23a8891102621dc445805d10d111d62de88ab1106206c2b38872888f11d42de85bb11710306060866b06d5030622380c088ef2c0c2db8b00818303041b5434192f616dc4be40c18af60d04060447396f600521a0c57b068210bc2dd85bd167e0e0c542899f0afe16041a8801b014a30321a0c341088f145430c836a86830dac2bd84470183118c1a0845d0cc61814351847301820d0c196447399a20d0c66a815308d1118e53185b714c10d061a0897a889b2a742db8a9e888f16f42dd8aed157e2a14139828f0876267a21ec30905fa2eaa13fc27f097910ee11887910cc5052e228814a885f14845bd85810179104e26584c506450ade16d8126810b0adc042406980d200b21f8c4370872243a1f2c329071a0dc21e6cb01015624321aacd0f06aa22aa1e2c2730ab10ede6a68168874309f435d439d9a2209a46a74399872633621a1c39305b60d0a1a3c34713210dbe11d85810afe04ec00d84e70a610d8e0d3823b04290d6e1ad8a9d162e151c584435b9ba62a7c2a08a96865b0cb430343559172151c439432d8a4a143a05cc32d0171054e1c28cec82a3054c0a8435392ea100c4bd434b886610d44c243478a8e15044b1415182a2008a1a1c3f102a6049a1a0c5b717aa25f2197cd4f0b2a35e2107c14d1952083a190c6210c290b1e6008bf307822f32158c2790d59083e0a6820f1aaa0642107c191041e2cd4586804d029a2f5451c80ad14f62f5451c8053156a086c5a682790d5a194431086390c29083e10786270299083e1078190843715e45bd8575010e04442ab420f829a013410785bd0435008621a8401057211a401083428437116424c8117058d083e0a684590932013457e8a1b12ee09ac52e41fd880628c20dcc621051e07c40dc8c92800f001c15840838762020a0a6c1fd029a0134588823114fd07f60a6804d041e07f410d42a980e63362107c04d029a0d041a38321041e0cbc11882a8865f0cbc285849e865f2c3c563804d029a0cbc1158b0500ba2a6413e81a7069611e466f8c30869709f426c43478316083a1a0c04d029a08ac156832f939e08c44d84321921208c4474420f829a01340fe821b029a0134107814d04562c344e785b7161e0ab627685790aea04ec298421b93f208c450d420f846216ec53d414d841e086c1078b4f1622083c0a68a3d009a29fc156892f0c7617c4302866313310ab6107814d147a29fc026899904d6198c2de8b390bfe18145a884570c42193c3568ae704e62ae44f7813509da05fc05283510c2a0df4245414d841e053410dc18b125e086c3478b388437083c5888293009a180c2f9865115ce0ab4152827716a108661c1821a829b083c5a7804d162229fc4cc86630bfe18142f9864f04322ce428b814d125e10e41498839054a0294190821d15710c861f989ee829b083c0268b4f162229fc4cc814d0433198c30286a30c9e17fc2f9845d086a0e0c301835108d224bc2de80a516a2086455c828f054a08761398ae6843304d40a08281026205fc5928bc5085615442bc8087027613e2107c219041e08741568843072e0134347849f08d6027406880110b7236c459b80ab0db601ec34489ec855b0e5c0f58c730d36127c03c84e509d60044120852f012e335a10ec20f043208740c585b91259087614a804d031623a4347891b11f616940f588c111be035c156420f8432) (q (ReplayFast.packedGroup 6 0xbbc6bb4173853a10e40b943f1886611d20fbc44f0652037c06e80b503ee008a1b9c0af0d91023e27783228113023c044420d8a6a14dc26e810e835f016c1b981af041e0fc410684a1031217540e28ce50c6216ec51e463183e216ec116892f0bc606842eb89ee89430dcc0d783f1041a07142dd8b38841b25dc2508afc84131b4c311820d04111286140845d041e18c4588804f160a128448486370c73175450d4637816213f43e080210a7e2f1457946318502156c0e7815b019e16bc5e28a1b12122c1427d863115e50fc60d7820f00b60fc431b86390b7a16ec5a88189125a2b9432083591475190614981f1045a177c2f880c301a2103231cc5bd132d18de1f881af041e2c3c4bb845d0b6e2c440c489090c6617fc2f985df06b2286a319c20f0337066c0c244a18312083a1f8c1af06e62bf42de8b36835f15ec1b9805b07e206bc2de85bb0c72128426882c50a12290c31985008a130a4c2dd85bd03e209ac1168509088e13ec1cd89f5047e14d2250c6390b7616f431b84d1148609ac0c48446847308e44fa41af87e20dcc02d86390c82190c31986390c82117409484d10aae18a42ef85f10c0a0614068839b0db2186c1bb80150662309c2508023035e098a320c0c10c81190e31c863703121906268862904d6111a31cc4d108ed18de0c485008c6708f4203c39b0b0214d42bf813a87e3134418f437386e60fc410780e987460ca431a857901be0dc42ba80e90c110fc61b983f10b7a16ec3138b5087e30dcc58785b70c4e2c421d7c3e5075e27221b9c373080e15ec313834107e216f42dd838d0b0215fc08785bf0a5e27d4273801487e3189c22e83f10aae18a41c686350b0203442bf810f030a16fc29785ff002a17cc25489c316891826087852e8acb0e1423a440788ae18d466e83e4872b2c5c2038af886e7189c1b989770b7626621b9c6270af60c7a1a0c0bf0a010c7e1a085bd0b76267a161c4370866264a0a8c3ad05b60e5404a831f0586054419880dd06e510f62b28aee80b7016c522843d00b616ec10d8a4a887b016c52485bd148910062008608829705245c5405b80b6052c2dd8951009e15ec52d8a5d087a25441fb8c1a887b0524526414b80b6013c02d814b038a29e421e857b14fe0acc52b425789d6095a318c0b100430dfc010443d8af6364a0a5c1c512b5016e0a585a708c5001602d800502e5052e318814b08c6134431b80cf087a29f20a5c95912b60ffc20189550296254a318c6330c62118c067863714fa29dc1598a548c6f033c2de8a5d14b6064c526463389a2118a318c9510b7a2562231c4630b7a16ec542462d9b6e18ea2a6c3ff0a9918ae05580a9140518a650f85b71441187e67983ff07fa2bda1cec39d1955185e1fb83ff124d18461fb83fd15e118261c284688bf70b441f245e784ee2a2a2a6c3f71561126e1ff8403124511ce148822d188510f61fb8a76879316f42dd8abe858b16f42dd893481a7090c64980d284af0e9c1914255853616943678c1082e3037c0e14085847e26ec11f89d100a227cc49f816d1366169411e8085134d004e0f78170801f004c007815484431b6404341ef83de10f42d641ef85ee0c0c1828bae83932eec17a82f1176505c61108bb880a30d64313821b02e22b24589897900a213440678b0d160e12040cdc0d1018505c60f78987058a07bc59d8051019e13445978193166902161a789c480a3086c0288627143a07bc515405180a2189c54d81ef154d0146028808512f205c4564417789f614620b8cb13192a0aac586408580a2189c16281ef1676261c64a82ab166901a614e850880a3062402888f1148e2a6c2398627154d0146028818904aa294a028c189027e0a5c28381f100d22c4c583890b1592151421f81250486095c0bb86310c6e0294103805109362bfc21083c90a260e8c0424069827e0a5c283822d00d224c4574819b048605c432881f280d3141c03481c912d601744c741c9845a0a5c15286510be613840e44361880a2bd2162cac903de2b6a12aca8111d6017453a4205869e29ba0fbc2c506c107265cb81c900322b820b8c6330be605cc0b8825504ae106410081f7040914362a689ba850f0a1c2b1449395020d3c574404788b2179c0234481907631544da446f892612020f7c1ef14a627ec2378a47038a033c2688a8114ea29ec0c9895688df06244758a5312ae09cc12180b10522177c2f885f51366181423786c914f60aac53a8389024a2a0412a81a10bad07be0f78a0f031223844a5850d140a071406784d1147e28cc0c98a388a1b090c1398bc714720aac5198aaf043628fa0f7c18903dd030e1cd805900f20de426580c288e707c411685fb07ba14ac0e28a6709f608fc28c42ab855611ca0f6c23f012607b2270c39b08e6309c28685ae83df07c4116829116f6182430881c5019e134430b83dd0a56178c1388a6709f6068411f80930b5e07bc27080bc8c2f230c47e8931124a064c49546118bf623c2304c1f1045a091c2fd806980d2230a2fdc29107ba178c0d085fa80d307c4116829111fa0064139892b03e6193c20680d1073616041bb807900d117ee65a85d70a0d13462c084d08bdb037c0114239814a08e2266c02d099a13140f44177853205dc2a2884681130224011454d84f227c21c4c3891b5e05da29cc395056d0e2609283888943) (ReplayFast.packedGroup 6 0xa0427f40bf873610e423486a30c0a06140688222812b1b240a4816d051e00641398243035501a61e4844c806f043c29a40218312008404a80bf006e16f403480c30c4e114424c80cf0b7a032c084805b178e2952084c4510932033c65c84fb0a5628445e38a06819716f45388573145a170c55440c38042025405f8037031216f4034843908b60f7c06183f70c62032c0fe8109107217c4302819a821302c43138b30818704140c485bd00d210e422d8359018603440c285ff0be620e408480b116620acc56e4109946a0acc50840cb847a0702034c069019e23fc5e388f280d30f7c24d8927056623fa01bc0bf012a00840c480cb020a04341ff843908b6048c22880cf093201a423480371586325454a403786fa114424c8b7b08b60dfc06185b101a200dc0c284c5099617fc29b85f302120c8c21e4123821a048c2ca8ac28247116c09183590186084c1a241238d92064c2ff85f30bbe0d6450c410d8c4e04342288acb09320662086c3df199e2c241598aca819702fc04a80210312243447383ff06b2236c47b829d04de033c47740bf8042189c0c48021012a02fc2de88c51312032c1fe8981074e250411f84ef0a6d032e4ac810d13221144067896d0932258c065894c821b256422d83ab02462534290853f021a0f1c4b141238872177c29585f50be613ec33f86a508d20ce41e1853f0b5d02fe01086270312008404a88bd087205ac22d80bf08a2033c24c895d128e25ec2b8895112ce0a640f885df07fe090c2f885f30ba60a3434286a508420f8c234893d05a20df41bf8093011e25c205fc1890042025445e843907be333c2b8845b06b233c42f986a508d224f41bf823f00aa25c204ac21b004302542318123012a16f42dd8aed024602540c48021063e0b1414985bd0b7610e40b583a30d9217fc2f98175014a27d411f82cb01a204bc05f8a42825f1b242fc8149045a13a42108b6108ce1a7a091c021017e025425b80950c520624010831f058a10e422d81490d9217fc30085f30b9e12d469780a5024604bc0df8171162e173458541718b6e196c584412f87be18d41f284cb02e1042e1fb89e881bf0f7c1fe8b25009e0c9a04ac0e90043062401082c5012a0a4c2de85bb08ee33bc231831f0a12290c5768bc70d922afc2ff85f3047205d204ac10b004211dc1ef831f012a08f41cd80a3096e14dc29a81490d92131409d86010a7614f42e780df07fe187c02a89d281bf116c1f582d119b20de41ec80df025d042e010818919de0c7c1ef8ccf073612dc0a482e518362c2a04ac189058a18a418f85df0be2181436484b6804300841ef839b0af2016406f80dd025e02540e1810b06f502566c58371033a34c2034c6a30d4a18142f986c904a500862ea8069031200842dd8173074e13ac04a83250d7a14bc257810b044105ce1ef8b2519de05cc12b8adf05662cca12bc3df164a116c12b81491426149456b425787be2c945c58c1b06fe2c820b9c92905662402010c069031200841d384eb012a095c11a81ed02e60a040d68449044105ce46589d5136e05cc4e540218c2233bc14e802115860acc57d402188b60f7c2a9814914162b1456080b1004213f432245538c222e2c60d837f15e1130654382b3152d05ce1ef824702e617c430286c90aa60f4c562429d920e0acc47b40698baa0624034804f0bc6155c45e897312fa25444a3816b01b501a60c4845b0982016c03485bb118e262c14e894e80d322f44b9897d12ea251c05884fd03e201a401087c1126e25c429f85fc853b07c4116829d0342175c4a145e392ba16ec4b244c18982155e2dd88c71316253c4b780cb12b5130645e897312fa25d41e9894688672c2450c826f15890d2634085bb0b7a2caa193cad7144e2a942e18a6c85cb05b40a4845b0b4a16dc58483ab0cb61a1c34682e509820c9c4da80d106ed046e366811a83830e9c1a4410d847a14543658349038204320cac0a30bd900e60ca8038880310cc20043cb85322a2214ec29d0bc50b16162855680df0e4c0374105820a030a0bcc44f02f106be1ef81ae84f7016c52340b3848e06ba051c0b3014500a602183111b320f2c259827b0375001e0148006837308b40dc41fb83f600021e0cd471aae0f04640464788ba33f20a7c14f1571164658482b915ed13c622d845d12ed100e0b18da8871f09cc576419587ee0ffc598414f87ee2aca01ccb3708062cb2006c039032a00340a7435d826e181c1ae8da8820b0e342c8810509e107de1c781f68aab0a0c68445139b02357c19f8bfc84df05b40a4826e89e3144c29a40e98af603a21eac8ad0b7222aa03cc243187a1b2202cc07900b2088427183d50a5d05ce0b98a19172e28020b9c5df02e62bec1d2c12515290b2e049823f0231094e1a28ac2843f118410f83a5114904ae5e6825318010026004812a84df090c22d827507fe034c137842105951356139827911fd0ec61c982b682f30ec40bc44d389a613c426a42d5948616ec50f41998aaa1b220c1c2d502c9001636686d50c0a174c0c186050b4a05b40c28199000919165888149159918de50c83f7143507f631b81fd0c89154e2a98a1a8937185c24d892c8c8b18dc51d46438ba61b1231bc3f707fe28d203fc461041e0ffc03f463187fe0ff41fb8b1e8aa3154444e454f8a9e2222316c6271695128631684de85df))) (q (ReplayFast.packedGroup 6 0x11c50085bd140d036e023805b003e008403480cf0166032c36485ff0c42036c09a86191b5213ec05281111122064c4454111804216f430a885481b7007c03486270166008426880cf00fe0444065c021110616f443b4069808e008443485bd10e5007e0658021088e011c02d801f06fa0e141c1834908ee0ca41f28375183e0c3c6dc401f8042111c33186050d461404060804700d2117400f82c513b211dc21a8475020a0fdc1ff83490742036c0528141199e16ec5a540db8042111c1a880da803f181435185ff0be60084280804700d2111c21c84df020a0fdc1ff8349003e11dc3628603162d007e01080c10a2e007c31685bb199d032e0108447008e01a422e80b3035e016c33186010b9e0544233838308ee0ebc19483e50836210c168819707d6330c22b814907560b14065842c82a30084223804700b6198c30286a300d206bc22e8151058a04d40b880a5028205fc218845708d211dc13581fc82e3008422383ef06a218a20a8c021088e011c02d86630c0a1a8c03480b308ba060c26f83ff05a900e630b8219007104ee22d894f09420ff46b884d31305044636481490bfe306c2f9855081730e3400040b787ee11d2050c2730221020e275839f01420b04041831d00da02dc20b80b9188104262f885f30c0a1a94331898d08d1041622d838507fa11a207dc4530d41032e0c1863b0aba294203cc16d00f10236682847507ee120c13588dc808f00840828047104e21dc0658891011a2dec64a820f061a1604409819f01bf01744454047819604140468021008e298452680df041e0c3415588e700ba296a06fca6112a232545264047811a189c06581050042011c107830d05560d0c1da813b02a6335423a4047811a189c065810516f6091c01083df08b6037c0848d9d0bfe17cc0a8819f099603ec09b80471b520df460c837881f733ac64a8252808f114402381371b5202940fc80fb045615a403d84cc82a30f7c66783b5086611d460d8383029215ca084c45b004225ec4b98945128e0ffc1c18435052e07c405684a108d222f435282590c31041608285bd0042032c4418021020a16f4065882d011a09cc4318627178e228c1078501061a21540f2881a820b032c2de808d0042189c0828a5512b229c41398bc7041e140418689fd0e7a23b2082c08d019600842308105041e0c340c841058462189c2de824707be037c0848273003204142b8894d09f60f7430c88c4821325b4508826b0ae5041611885bd04e600640888571129a1944056832081bf148428a853b093a160a065c21b011b00840468447063e11742318d9d0c0a1a8c06580df06920e14200856b020a030433a862904d611da082c14d0c3e041423a40df811a0084223831f08c6032c22e8d9d096e036c12185ff02da13bc1c986bd068614bc115823b029a13ec3148c9503e2324c58b841904a9036e4e985b713a9032e2dd85bd051e0e3c21d40c5871a1822046c57b018a091c010814d01960ab4046813307fa037c06d8a4d10b204140a483851715037e010814d07fa037c0b681050aca21dc4498849048604243644105882a10dc322869e81bf0ff422d8021020a25f441389470b4a10dc14d838503e211a435186a50d0a11ec31084230512330c2fd8972819700840a680c50506091c2dd8579055a15d404680cb07fa037c4c140cb82e20544118817302e2054411885bb048e0c9c5e383850aca032c0fc8431021e17620b9c28f0b7604144a78273022207c45b48b6708f6193a046c2ad09da025c1c9808d1b6a0b242aa41718b7600840838bc7105d05462dd80db178e295a062c57b02460314010866b071a15d4120820c82970e4c072412380420daa062c021029a031409189c10b76271a091c3fd0042048c097c4eb07261af407282408247008409985bb178e260a088c28f05490316010814d018a0df4072824109ca0ad2062c45b018a10bc06d84690d4618143648110818b0314065c105020e11d421a843715bd0316062814b0195044652685bb14ad041e01088850b7621da082c9670b7625ba06dc95b0b762542065c93d0b76250a05fc107004d00860918021017e16f4065817109c202cc55b40cb817e16f40918021019604142708b37132e04441ac8a7d125a28ec3208ae4819702fc14785bd0b76048c010846315da09cc0658341148607c411681f30c9e0c7c101840c819702fc2dd81230b7a00845a8846308ee0c7c1cd85810afe062416285090196290a05fc123004202fc0b884e1025d02fe01080bf09c2036a09dc967117a25d402e897a81b7041457e818912120d64278897714361afc31940bf8246062416280bf00420aec25b8243048e0c7c31a867514b21a641ad856d0ad6335463b8ce70c8d02fe09180210576118c25b8477063e05b40c482c50736160430d857f187605cc0a88349017e0e5406d8629019708f409d8534817f0dfc22e812308c6032c05f823d0c5105ce121812300420aec123835b0ada15ac63b8647028a09a429c8d1306fe0d220b8c0b300d104be0598a988247086c01080b3024615ec54c85bb1571048e10d857b024616ec0c4802114fe24bc09780e9167104be2dd8021025e175451e412f845a08741ee4123831200842bd89771622242409180e915f9048e52e816d01b618e2086c1490b4504262ff85a51925032e21c85248187) (q (ReplayFast.packedGroup 6 0xc03f80b3016e02f60018052816f22dc06788a88167000c4388a8d12c2141c1438068814f021c064808d80061212043c0030f55011e01c805b00062aec4388a8d008e258203fc003111e014c54d405b8006014c41588b50326220201cc18b0006021c03f805b00720a6c4ab882b0462029c09b896b048602344a580b303e2169422084fd015a30b414482cd0a7e1894212846f07b5029e001808712ae016c415823100fe00e44c78547014e252c0f88c2d0167001c4c340a7810e01fc046c003055a24fa043c18b00b6021c0018bc714a5021e02d808702ca17fc31080390536169404a806900fe091c001800715b632d414482ad141d021e02d80390316000c43085a5012a220203fc18b0006016c01c807f010716e44cd407f8072016c03f80030536091c2dc8a810a0e01a203fc00307ad016e0c58003007225e40108003111e000c52f80d702da0a6c2d2805b143a07c403f82df04862b2203fc0030bfe26d4564405b80060ab44e8402180062c4c001802112f100e60c5800300fe016c01c895715062f544fd830b14a501fe001805b0316218202dc18b00b501a6118879102c9016e001803900b622dc4ce823100322baa02dc03900b6000c0348bd51aaa252c4c38619015a13ec30a86210ca20ac410d899a80d308c422c828f02ca17fc30286270c321264310864f09f60a9413c821b00062cec1338a3e80b7000c01c882b17aa000c4298003045a0064440404781ae120201cc003031625e458a81171626008664a8ac8803f334c413400785ae007a001c0030042011c00385bd007201a402d823100fe071431384d1019e02cc2b8834b131a116c1c1846902121a943018621118a2f5430c894d09f60a44305407f8006011c00385bd0072086c4b14069904a071441640398042001c00185bb008e259418f857b041e116c0278d7105860a04417805b0072262c1c184690d4a17cc3108603118e04d42bc857504ba109c0d0801b129e02b423940398042000c2dd8007105e011c02d823112ca0c7c2bd820f08b6013c6b882c300d211a401c86a7118e11c409a845702fe029410180fc80d30084003831f06fa01a201cc003008e008400385bb12ca0c7c2bd820f08b6013c6b882c3050220bc09d84690a2e1a942f98839014a0fcc4a14003808e016c010800712ba00e4268820f019e25d41d588270c4e07142b88383069613c41a9846902121a8c352868507c60b440018bd50c32251c4a284fb015a06ca001c021000e209c1c1804712ba033c4ba88bd19e202ac290853f0226000c15c89708073001c18f8021104e00e41be838312e601a607280828073001c023895d01660c7c027897507ee116c02d897d086e00840918135007225cc23488270d4a188414489470262072a01cc007008e257418f802113b2007e1c68082800f01a400f80390502013c0e2804700b6198c2ff86cf00fe3344003837d011a16ec0728086811b00e4003838308ce0df403f804700b6198c30085cf004201a400f857b041e0a0402781c5043e2ccc2758bc50756122c56f82d102920fa2043c38306fa00840a98a1716062f1414f8c6f0ead001e00f8069004200e402781c500fe3344023805b0af6083c23a800704fe021c2dd810a810f052c3084007804201a400f80390af6083c023805b009e071403f8cd108ea0fdc00385bb166609ac51b40838af21d5c2ba810e80ff01a400f82810b7e06b404340078072198c30286a30bfe035c0108069003e15ec107804f038a11740b68d0b08ea04141fb86371b1e2b143d9822f07de07c414f80a70b4a03fc16f8245000d01a600f821b003e0084034857b029901a601c804700d20e0c041807f00b5020e02384c880ff00e4034838508ce0df400f8047010616ec072807e81072a942bc84eb0aea031203fc04700fe1302034c04700b601a41ef8039008e020c2dd823106a22aac10c80a5086a23d423a80fb029d020e01c80690106198c30286a3003e011c4d5810502962a4a041c047010616ec1a88a09015a2aaa041c047152a09ac500406987be00e4023805b00d2020c2dd8ab3029e0fc2041c0471a1602dc54b40698072011c00f806900b6198c30286a30a2e113c04185d906a1020e023802108c22a7c21b81051526020c0c84069808e016c01c804700d211d41fb808d156616ec54b408d8072198c30286a300d2041406b801f008e01fc2dd823114122a94157808311e901fe01c801f008e28045498183010623ba034c0390cc617e406b816d008e106421b8a9f141213a45484039804200e400f857b041e0714027807f07ee01a460d407f804222b42dd888a80d305240834039803e011c01088690b76086c43a401f808e008400f8b7b011a03045ea84990a42145428e820f0862114402d806900fe02f426285310a5e08ac1be803908e901fe02381410a9a1562034c01f011a126422884310042030410785150a422dec034807f017a032c0a48b8b098a0df4297408d803e011c02d80db0cc617fc31081110c4e033c26880b3011a04d430c8da909f602940a883830ae616542de8615145905461f78351143e28640c98a0a811b198c2ff85f3004202341c185730ade16f42ca408d9a0a198c30286a308ba0234234818303f90446023805b01b6198c2ff85f3003e0444135863b0282355447785bd11e50506023857c8223) (ReplayFast.packedGroup 6 0x175411e839b080e146429b841b10861314012853b04c2097c1088088800701dc001840700b101de0018189080e015a037c18900ee0144037827d05020486041813b0b720312081c18900dd01de11e815f00ee0e6c09382db03b614da03bc39b02be058c09680a300ee144409382b705c20dbc2794077842e040c29182e3024201da096c39b02ae11e208cc107037e16e407f40a3873614da044c0a3027204b40448195023109fe12a85b9048d06de0c4857b00ad053e0bf85b9029d02162cc81b68007000c042405180060142103c003040d09ee001835e8497000c125426f8006141a136c00314cd06de00181b684d7000c44042678006218212cc0031505095e0018b5284ab000c59e4253800624ca128c003111d091e0018b3a848b000c45042418006102211cc003081508be001840e8453000c47e422580062b4a111c003159108860018ae8843f000c575421d800622a210cc003165d084e001898e841b000c583420b80062d1a102c0031691080e0018b2283fb000c49541f980062c320f7c003169d07b6001897e83bf000c46141d3800625e20e5c003105507160018b148383000c57f41bf80062bd20dcc003162506d600188708367000c54d41af80062af20d5c00310a5067e0018a40833b000c515419b800628720ccc003147d065e00189b2830f000c4d34183800623820bfc003121505ce001891282e3000c48e4153800623c20a8c0031249053e0018930829b000c40c414b8006233a0a0c00313c104fe00188408277000c4f8413780060e1a09ac003116904c600188b6822f000c47541138006297a088c00315010426001899c820f000c594410580061f4a080c003163103fe0018b2681fb000c44b40db800629a2069c003144502ee40e85b91035025604f810118b10206001818f162901fe03f88c9015a233203fc0a90156269203cc003111e2204139887080eb08ec1b185d11b4501be001805712f2014458a85a51536242c14c8b0d14be016450e81f100f22b2202cc00315362c342ea802080af000c0c7805100ae01645a7899d0006014455e80c115d6090c0a486c90c0218f413681b503da27ca02cc003031e015c02c878b156a25842ea80e9140a2a3413d8373154d01660018057031e04fc2d280591256230c00185d511c223f4475827300dd01660018057031e021402880750baa0e6c07484e50a6e14d402c84e30a3e01cc6c540758006015c0c7807500fe2d044c78ae10006169404a8a7480ff000c1e985d51472252c65d8a0e80eb000c02b818f027e16942ea80e91456081456d406f8292034a02bc00300ea01fc03a806f00ae063c001899b00062a040018b530b4a0254574407580ae020400180748103000c03780570b72063c4ce8003192a2baa037c00300de000c02b85b9031e2af203fc18f169901d62dc818f169d01be0c78aba80af000c0c7805080a7001c107857b0059011e023895f0a822592023c543092d00b60c5802b800601fc05d8271005a011c0b3815f02c6001c107806f050a143c06d81df09de074c1af8c7d16ca2d8c69f8ca319fe2e84057802b00ae34cc0298dd701660a9432880751a760c140798a2303722a8203ac36d1a82089c624405380062c4c1b08b06808f000c03f80bb04e200b40b3815f02c6001c107806f0a1e0d7c023805301fe041a029c0af01b604146eb80b3054a193c32984710c0a083c1be805301ae36740c080fd083a02940bf842907ea01d41b68c3f18c6318460b8081044a08a2082c003143a2c5452f81f1071a30b457f4047800e083c05d815f076100b605d815f000e083c2018619005a181c1ae8049008d00b635a84590c7e094401640ff81fe04145e183031779041618483051b0503fe5e08d87060e35fa009c01303de03fc2d682fb1ac503fe18383008177000c283807f021204140b0815d000e083c36080ff0a1e01be03780ba81ff000c06d856d06be320c6818d5716da2dac65280ff1a4607846ac8593010228fc5898111157504160018507021201fc003820f0226045c001807f000e083c05d80db0a1e0d7c69181050a52048e2738c350029045e003820f00fe042408984ef000601fc003820f00de143c1af80fe8227044c05d80030a1e0d7c6ab8ba91ab2164c1848b26817715b409b860701760f3a089c00300de143c1af8d5716da2dac6ac8593147e2c4c2498aba82230d3c540406f80de15b2085cb991a3a03cc5ee4109800e0c3410740db81b6000c105410795ea2c9c2dc8b2881ff03fc082c5690482348a07fc0030a1a274207dc00313b5036e001888f10a608b443040cb80062bd444b823114d1032606489e90a8626e2064c5410a8a26fa062c00313a101fe003820f0af601fa060c00318c901fe0c5807e816f0d1c4cf40af8006115203fcbd5000e083c03f836f015d02ce0018a810b722a0a057c0030d66020e00189f280ff000c1b789d080a7000c041899c808f1194196403985061782003c18b000600e403f80030072011c0598053000600e402380b3016e20ac44080c110a6000c44786fd0d9202bc00388a08183000c14081350b56210205bc15b014d02ce0018871151a258454d814902da117c06b81870bf202cc2d2829509d201a450282ad196902ce00181171579029e001847e808f000c01c804700ff09ec0298860808f00e40238003014e)))) (q (q (ReplayFast.packedGroup 6 0x3a41098953037a16e44a481eb132103a63478984811b09b40624083811a03a411f8082811b08fc0288120810314fc2a2854110d20234040417981a202720b9c8bd015625ca0adcd6d0186361a0a6c5b90441052e1738240828b0b9c117414185ce0b6209fc2e705a504de1738136803b0bfc00e413b85fa007209cc381003904d6202801c82670bec00e413185f2007208cc3050039043e1fc801c821b0bcc00e410b85e20072084c2eb0039041e174801c820b0c2400e40bf8606007205bc115017d02060408892811b023405b40538312014a002c4450009030e17b801c8107030c11580510312061c0418197028215840a541019b6211aa056c10b015a2e0207fcb9501ea2df207eca2d04662c0207dcb85091a03ec071801d01b22eac009818b015210141dd80090b362ef207dc0e3017a014c03840db934a08cc4e5401380260c9400e40d3867a17a205bc05100f102be1d9810e815b03dc0788bea814f0c8c09d801c80f704b45f4833917d501e605e804c80eb0ae400e404d80ea15ec0264075815e00962d38024809b0644003804c803b007403c80e300e901e608481be80eb04cc00ec01d0d1e007403d80d300ea01e405380ad0b72226a056c079014e00740b7844b0a9202b427d85b2814f029c14980d300ea09dc05b8231054a19442f9860301b616e458e40db9952007205bc0d300ea09dc00e8a650c0617cc2dc865114da1ab405b40d3803a15ec24f40a58a0a14d203cc18f003b00740608106803b029c00e824b051e03f41398079041e036c03481ec80f316e42bd8074803b014408c80a7003a15ec101401d83da05b40db8051020e169408280790bfe17e431080db01f600742eb80d303420dcc27484730202034405283a3059501d64c080ff15ee043403a40ff8d1e03fa086c18f01fd01d603a88988213063c44340f9885211aa067c69b05520272065c1250c5619b2060c5a7195200aa054c1cd123202a451440ad815a221c42588950a56216a03dc18b015901d658d8075015a062c07f407582da038c0b78293088602ac30185f10be6174c3028651018203fc535823101ae367415280f903021074138807b028a029c309816909d2027409c89dd00ea2892060c6030be6194414980e3014e09dc15286ad0b72032c11889f70a9229b205bc54913ed02b60b980ad12220e5c2bd89030cae24542dc8916815b0f7c24f40a7958208944b48acf044a062c11280a7044a293c47c86030be20e5c302816515a22b5432b85b915ad029e0c78878811306ec2a581c680f31b240f640338066080430686b70921011e5cb8da7054d00b6071804706b601e42a3802d126a2e5c2f98651150a08c40508aec80f32d2c044807905b9022613d868f06b62cc453b8089124e180c2f8860502ca02da044c0e3000d01e613d80790d1e2cc203cc0e3005a249c5a586c50bee188c064836f14ee0a2451a404784f6011c0c6802c808f09ec03c8abf06b62a3c524804711e616a45588c25140e032411d836f00aa0b740868aa280f3063c1aa4065840e0702005c47d001613ca02dc05b03660a4c0a9405b851e0a640bf402b80ca016c071821b005501c607181da805702f4015406580b60194071817880cb038c053405b804a04c402d8189038a094c084829304b2087c0418093047e01940688071033e07c4116840d0be2193c2ef81f304aa09dc12b83a3196d01c613e86650d7201c46954065810609f411f80030736146431a86d90961016e01281c50262087c0d780c100b60624032825704b2094c12181c5155e08140018077033e079412a40658af607ba02dc025038a04c41ef8182804b0094028805b00a6001c268804c80b70194028849908a20874290853f029a094402d826a80cb0144044826b00ca087406781b504860144155820f0ac6072a032c051029a094413580650a7e016e2b3805b0369019602881ab04a2053409a826b02f603340568389036a04fc0288135011209f45f8858917d90096028825104d601940a6802500f2073c2e586910356091427d852b04cd0096028825100ca00940a6406582b6014a012c05102de00940da80650a42187429f856704390196028824303460194141813e83470144615817b193e0872032c051035605bc06680ad16b604fc03284ed04920872012c051039e00942ad80cf0b960a045e2821d048a033405681a301fa0ae45f441db839a02b40ce405b819e134410e805b041d065605e81788307062402b417980a6064209dc13b030605e40ca8bb4819303244fa85a70192279c2a389bc82e302f402940ad815a0914058814c815b02b40548170839b02ac056801883932aa41398adc80bb06cc0bf8223041a01740dc41ad98b20eda0cac18305da2efa0c1c13b02f20c0c1758bb682f30c1c18282ee8277072417a830905e635ca096cd491aa60cec5f740c3831e000a032c27304860f2c21f81f500ca0282046c44b0b61009605e819f00a206aa00cc8bb0032239465481828033236c0c185b911c615e4347801911ae0a04061857b0aea06b401288c9072e1a6c24f8c35090e025c0e68db48033060c46a818f101e08c446c80190af6237a023c047016d00de1d18036805700ac0c8408984de0234137808904de02f409a408984ee02f4135407782f207dc31a406f829e094a02cc19f0b72066a001c06f0006) (q (ReplayFast.packedGroup 6 0x106c421803f0a32147c15e83e500e613bc090405780b200fc28c84ed0b3e13dc0d84053831200f401b80570446074c10681f9197606ca01fc059014500de0158053006e00fc01e403780ba014c2bd8037029a088a01bc16f03220e6c30d80030252169c2bd80630b7200dc0cc80b5048e06f4059406382de06441cd861b000604a402c857b0372018c36a85d30b42019431a83e501ba08d401181a90189018e2a08059088a0a840bb84ce806f000c02c857b0b72066403180b1048e0f94170857f006d018e001857b03320e6c0b585a70b4a16842f985d30ca2018c04682cb01a213a408840638af607cc059405d8af601b410640538af6014c01e808700ba018c036c5b90415018e2dc83c5044101860c5807900a5017e59f81871605014619f820100a100766a28d4f003a2e9202dcd61177a00746bf405180a2285a02cc18f010501460c18a2c809304b4069807a806b00d46938d3502662e7a01fc18900f100f601f8051007a00642ea806e807f08a402680bd00b6054c0bf82730056053c2bd81fd022e01a40ef403d845200ac0a7857b03be05fc0fe803d178e054a01ec1df03fa052422f803d009a020c02781510d9218042e7803f0726139201fc3ab021e0f9a01ec17f046602f40a980a1029e193c302857b03fa1b240ef4031834a18ba00dc0590331005e6a780f517d9002e00d80e30ad200f4033818b001608ac34781eb183a1a6c28584a3068600c401f8017041e0fec246403d80ce0e44005401b80ce002c1c8801a802f00f400b80f501ee0df40058b8702be058c07f803f077e2e2415b84130b3900f6033850b0015005e033800b0a16019c34780ef06fa019c0c5803d002e017c04a8049007d017e1be803d002e03d45f68161179600fc1de83bf17d212245f84049989e058460983bd077e312c2448c50802f019c0c5800b01c608ac00d8017015900f6033800b04560d9401e837d0036019c0c5805e802f31c400b8dad013e01240d685b502a9017e07a80f701c6128c60e8597170d00f6033837d001608ac23580318d7a0c541cc402985c202ba00dc03100cd002e01e806701c608ac04280b70052017c09c806100da0b3c67184c701aa372c06d848f042e006c282800a80c3038c03e82be80bf02dc014805f02ce021401e80670316018c07c816102ba01841fa80ce80c3138c26e858501c60b3c33b8ce30d1e00042bb859b003601fc5ec8beb17a23004163812b00c1018e0148167016e021401e80670316038c11580b91c3201b467184c70bde372c2798c73094e1294247841f03f6018c00c8c011916032c05440b980520214071807d057e019a014c0b7010a00f4033822b0192123401480b901ae2ecc0838bab0952131427940d79c32131c63984f31b96123c07d40b981e200740868bf31c322fe2014c03d010a08ac03380c9091a00a4078801d01722fca014c0b700ce00f4042822b0192123429a80d71766041c0148baa81af08ac0338535019203b4039868f03fe055c07d40c9845603dc07a8b8701862e0c05cc0290a6902de042822b0a6d026607780e700e102161cb8066807b00f40718067031630743478066807b019c0c580e3010a00f404c801700da0d9a042c0670316021407780eb01c60e5c34780b7175624e406b8c73007e01d44d640b780921722042c067016e03dc1cb8c5b003a0414629808518b902de0338b91072e2e3c06180bf171a2e4c042c04918e63432038cbf317fa04ec5fd4007800e083a035c0210365018e064854900c5019e071819480c7038c2b4403f939a08c44d74035806a04640618b9a806b2e7400e8d24805307fc07c867919d1009e014803f0622330418c8cc70976009c6628063197a166401a4063833e00a401f831119820c640138063033900fe014803f00ce0c546584067807e33040338cc5098632bc0a185e480cf330403586690d1632fc0138029198a06841de814a807f32fc0138029198a00fc6608067006b01ac01a866880d7009c09f802880cf32fc01f818d198100fe0148315198e33140b0816718d2021465e40358d160512013c3df016e06ac03583df004e019c0008029198a01c466083150622331c65f8ccb0b32125404284b9006a135c6348bd30d5e00fc04f83d10046047c11b813702fa0ccc62c4071832e3312035c029198a0c6c1898317198e330465f8167197a0214634806b198a00a418d8cc702ce32f42cc8317197e0c4c66084bb010a31a40ac8c91028a018c0a0406b998a0f840ac8c90805333140148cc10216331c0838cbf0bba042405c4029834600041cb81a300020db431a8029198e19dc65f81a30002132c1b4806d0386331408a804d00d6149c01e803f1992085c5e98c69067e01c41de8c97043101ae0148cc7034600041b68c21199601b466280990b8e13b40f18caf197a089c2cb8110805301b426581c307be068c0008ccb198a04ec65f865d00523324666858d071a30141dc82390d6201aa0d5c1671979068e66280c3017e32fc33b8cc6832f0f840cb41a182c231a20cfc15f192106766628cc7196212ec0a28141882205020cbc15d1921063625f8cca830f16e4015818f0b7215244c58a73114a062c25e8adf04ee01a44f2836f1671060e0ce85b9145e112c34d819c8303228c42a84fd117105ee0618ba681d325d407480c1132503a6109818b117e) (ReplayFast.packedGroup 6 0x66ae8d4f191232ac08e832f13122b741ce814700820034000401580ce00cc6a78c89002a2bec1d289048067019c01280151a8a31fc1de8b3100b200ca00ac043039100260b08097012202140338021002e00a40b38061007a016400a8025018602fc004803315ba247c5988b3f078a2aa2019c135008d0026033800b0b5603345fb8009026a02a200ac097004201640b08091010a019c00b8029000a05740b38061007a00ec00585ab019a0054024813117ea33846b280331acd01260288cf4807715b401d802d06b6010c1e080478b722cca021c2790bcd00ee0258d57191a32b40ee81d519ee345c126826915150086014800502c2025c048808500ce059c030803d00c6008402c803b0cce03342d5856d06aa35a419c8d8880770164031800500ce030c01d856d06aa35bc6428d4b008e010a01dc005001616ac066803a804305840338097011605740b3803d004235146538d5d008e220c1348c3b1a0d011e09a887d04ee222a021c8ab1036060409285ab00f500ee06180bf1ad60cf45fb4029800a13b42974021802e025c1998c050126018403a802103c208ec40a8333019a213c05880708043024c00b8061012e01d440a8333180a001401080cd109e07ec058832b00e10086049809710fa00840ec81dd034e21b401382731115009e6a8813b1a9d00860028214802f001400b81e103ba085404b8061000a024c1998c050272005c0f081dd03c6008403a800107be033433381fb009200ec506860f14321a2c13b823880430ccc0448bf3042e073200bc097066630140028061002e025c09c809301160ccc002806118b2199c0388513027607340708c53013200fc0eb828a802f04e4199833106ee025403881cd051600560eb85328017002c25384ab04be12ac253816304c5002e002802b085613e400a40058af60014005804d0bd614a40b0804300ce0164014803d09f601840378265002e01ec010802d15522afc43588f28043163c0138aab004204e2013c5b9010d005e0058161000a17ac01480590086019c0378265007a13ec030804700b2002c0b080050bd600a4021806700de09940268529007a0084025802d0a8a163c2a181391665001600581610086019c0ae8059005200f427d80610b0214dc015804d024e10ac21884f709ea0c541bb8265012a01cc65b8083008e005c0028026808f011c05d835500da159c1ea40479122204c06f8876802f099400b808d05460d6c0238c8f04ea1b5458086431219011e562804711ed02360468aed04f22b32046c27504e62c5a00bc01718be03d40618be8810701ec0418aab15222a7c55f8ab3027209dc09a8d4e810701ec0418087952a0d6c43588ee81070a5404184cf0b7200b2041c6d50ba616e455486c511e501ee43988750b7221a2039c127062a12942bd84f2800b32cc002807a80df12b46df4067875a021a025c07302b602fc0988d688087002c02184af0005002e005804b00ce0134674404b801631ac01ac30f19b200aa005c029007a004c294804b09d613b401a800b003a0a8c41b401d803a01bc099817a80df2e8c08c8d468097012c00984a5005200f4030806f0a0a0052037c013009a019c2948059019a3454056808d0b160024041803501fa0a8c09c859117e5012e00980670a52129402c803d00c201bc2778035002a02946df805b00962244040888a809700f402e80bb045a012c431406f802600ac21584a50b021ddc279402982be0adc0b3806f00ce004c0538ce903a20d34014406f80b2059c01e84a50a52019c02680d90b3e36fc2ed803504fa016c1aa835b005a08c411985b9002a02944ff405b80b601bc5e081331ad10236046809d180203c45de409d81ee03d45c4408d97ce34ec0798ba08113085406640038202000a043c4db000502160448002810716d40014077893e000a035cc730005019e0ff800280cb142c00140598cae000a029c46d0005013e04e8002809b1a3c001403d831e000a01bc38b000500ae2358002804b2c0409a8afa8043000c16d8c4c8037146c00140059a32030c68f4003800a000c033804d009e00da002c0030af6019c081804c8007019c026839b00b214d429b84a509f600ac2d2801b006e074c0dc822302da018401e82a1088a000c00a8113014a140c0cd8065038207c406280050366150c23d811a800b04f413e8261041231b2001c067009a0e6c02c85350a6e129401b8025000a113c20d80030a3d001600d8223037207e40e9814908be00ac033804d0736016429a803700c200f422282a1077213ec03580210d9204f40028601099e173c29f858907ce0ea41ec401b80ce01340018067004a014c030803d00ce00ac0128077003606f413f407780ce013403b803680ff07a411a80a680f734741278d3a80f303a463a85a080a3358c60180511b0901ce6c18d61027635fa037c06f00b500b6016835480c30624030406f8232030c5d8406d90fa219c023888480c721ec02b804d00c6195c45240639052013442e88890b72228c2bd820f0b4a07ac426817902da1714368404b80ba013403682770b721a3c03188a500960f72036c04d0b7232a4442405d9092215402e80639952013202ec5b910ad015e1cb839b009a05c41cd819080a702cc089403f807e030c09d8d36807f349405f8d28806f00ac2d3800300a6015c1cd8059006e))) (q (ReplayFast.packedGroup 5 0x16402680610016003449a8011167d00360048001000a01941c9805900c200344948193120100360058001000a0e4c015843100ca01640268009000e003453c819314ad003622f8d9d006217fc2f9860300be060a005c00900020014032839300b22c5c5858193159900060268009000e01840078001001a24341e6800b0b410036004800500ca01840068907032623da006c00908be05b40028065000e004c055800d00f2296a009c00500ca01340048afb03262b0a000c5b9052a0024007845f000a01941c98059009a001c03080010026247c4768d9d00d217fc13886210512006426a89a111a2136447940138012003c22f800500ca01340038011166229c40638d9d145a17fc2f98b9715520e844f140118012001c05585c10be21814364816514a9003e002839300b20134004800700c2003c29685b9118a26244ac80ab0b8208c40de85f3129a1944152893b04760152007c009000a019407483ab072600ac218842b009a001c03080e302e625ec45e89730b4215041fd85f50f8219fc1e1837506722fea006c5a10bea19fc2f884450b4a0eac2a083fb06ae0cd43e0400b92f6002400385f10c0a05945304009800200f41074007807a00141c98001000e0304008809709de004c0058003009a018c032825b001e017406680150012224440d81bd10c50026002839300260034004401580ba02c405d8812801f00142778097072608ec03f4003800a13bc1c980970026000401c8283009a12cc0178169001e000a005c005002213bc1c980970026002c060804d00ca096c00a8555117100560608005105e0194456819311090046060884500220054026801708be0614068804e802f018c0008007000a0e4c4068823037a16e441080e51059004640f8015009a018c0008007000a019400d845f0c02173c2ff85f307320b4441e83ab07da052440881e70c02173c2ff83ab00220efc1f14015809a018c0008007000a0e4c4098065104e222c22f83ab003e17fc2f980110a9e0204072889080230a840b584410be61b3c6bd8175066e133a005c0050726025c047400580ee00060268001002a01ac01e81c70022013a000c057000a00040094005802a00f402b8059000a01ac2bd800b0ada000402d802d0b1600740918284802b0e4c00089df002a0e4c01a40158002157a006c4b30726104c0228b7b1b7d00260048c070b263022004c5870b12300a000c057007a057415b800100fa013a000c001006e014c000c05702c2025c048808500ce022c0ae816700c200f40148021002e002400a81290016008c04d8001004a003409a8ad904ee009c6a2400d84ba075c0d380fd007d) (q (ReplayFast.packedGroup 1 0x4bc0024003800600060028009000e01841c9804d00b20004005899f118e256c4c5897d052608c405585c10be61944152827712dd002e00080050726) (ReplayFast.packedGroup 0 0x60004004800701c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22594 : (runProg 6 (evenMask 217) (s22594,get4 s22594 0) p22594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 57] [60] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6523 := (m.poolC false [27, 57] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h103 h108 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u119 := (R u127 (R u120 (R u103 Z2821 103) 120) 127)
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u123 := (R (R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127) u128 128)
  have u94 := (R u95 (R u93 Z1484 93) 95)
  have u89 := (R u95 (R u93 Z1489 93) 95)
  have u85 := (R u95 (R u93 Z1490 93) 95)
  have u77 := (R u95 (R u93 Z1491 93) 95)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u127 (R u95 (R u93 Z1583 93) 95) 127)
  have u91 := (R u127 (R u95 (R u93 Z1592 93) 95) 127)
  have u87 := (R u127 (R u95 (R u93 Z1594 93) 95) 127)
  have u79 := (R u127 (R u95 (R u93 Z1595 93) 95) 127)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s22594 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4699,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1114,(R Z5432 u96 96),Z1114,Z1114⟩,⟨Z2253,Z7013,Z2253,Z2253⟩,Z3463⟩,⟨⟨(R Z163 u12 12),(R Z4844 u91 91),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u76 Z1455 76),(R Z5578 u87 87),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u113 Z2511 113),(R Z7241 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3713⟩,⟨⟨Z380,(R Z5136 u91 91),Z380,Z380⟩,⟨Z1834,(R Z5722 u96 96),Z1834,Z1834⟩,⟨(R u120 Z2762 120),Z7579,(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z4031⟩,⟨⟨(R (R Z745 u16 16) u31 31),(R Z5274 u79 79),(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,⟨Z2043,Z6720,Z2043,Z2043⟩,⟨(R u127 (R u123 Z3042 123) 127),Z7803,(R u127 (R u123 Z3042 123) 127),(R u127 (R u123 Z3042 123) 127)⟩,(R Z4415 u87 87)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4769 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1155,(R Z5462 u96 96),Z1155,Z1155⟩,⟨(R u45 Z2307 45),Z7083,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3528⟩,⟨⟨(R u65 Z227 65),Z4871,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1510 29),Z5612,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2531 49),Z7332,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3756⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z5163,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R Z1868 u108 108),Z5772,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2809 u56 56) u63 63),Z7638,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩,Z4171⟩,⟨⟨Z883,(R (R Z5313 u20 20) u87 87),Z883,Z883⟩,⟨Z2069,Z6826,Z2069,Z2069⟩,Z3093,(R Z4495 u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4794 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1248 u87 87) u96 96),Z5501,(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨(R u45 Z2337 45),Z7107,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3581⟩,⟨⟨Z290,(R Z5067 u79 79),Z290,Z290⟩,⟨Z1749,(R (R Z5653 u91 91) u96 96),Z1749,Z1749⟩,⟨(R u49 Z2588 49),Z7503,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3830⟩,⟨⟨Z504,(R (R Z5205 u20 20) u79 79),Z504,Z504⟩,⟨Z1946,Z5838,Z1946,Z1946⟩,⟨Z2958,(R Z7682 u119 119),Z2958,Z2958⟩,(R Z4243 u79 79)⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R (R (R Z5352 u20 20) u91 91) u96 96),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z2156,(R Z6866 u108 108),Z2156,Z2156⟩,Z3317,(R Z4536 u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4821 u87 87),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1356 u89 89) u94 94),(R (R Z5539 u87 87) u96 96),(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,⟨Z2435,Z7160,Z2435,Z2435⟩,Z3641⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z5097,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨(R u103 Z1808 103),(R Z5688 u91 91),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u120 Z2661 120),(R Z7524 u108 108),(R u120 Z2661 120),(R u120 Z2661 120)⟩,(R Z3983 u79 79)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z5242 u79 79),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1972,Z6463,Z1972,Z1972⟩,⟨Z2988,Z7745,Z2988,Z2988⟩,(R Z4327 u96 96)⟩,⟨⟨Z1034,(R Z5385 u20 20),Z1034,Z1034⟩,⟨Z2198,Z6974,Z2198,Z2198⟩,Z3392,Z4603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4722,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1120,Z5441,Z1120,Z1120⟩,⟨(R Z2264 u12 12),Z7024,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3488⟩,⟨⟨(R u76 Z172 76),(R Z4850 u96 96),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u29 Z1472 29),(R Z5588 u91 91),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2517 113),(R Z7265 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3719⟩,⟨⟨Z385,(R Z5142 u96 96),Z385,Z385⟩,⟨Z1838,(R Z5735 u96 96),Z1838,Z1838⟩,⟨Z2769,Z7597,Z2769,Z2769⟩,Z4043⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z5282 u79 79),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u103 Z2057 103),Z6728,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u64 Z3064 64),(R Z7824 u108 108),(R u64 Z3064 64),(R u64 Z3064 64)⟩,Z4447⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4775 u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1169 u31 31),Z5474,(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨(R u109 Z2314 109),Z7087,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3540⟩,⟨⟨Z261,Z4884,Z261,Z261⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5622,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2551 113),Z7362,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3763⟩,⟨⟨(R Z481 u12 12),Z5176,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5781,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 Z2879 120),Z7646,(R u120 Z2879 120),(R u120 Z2879 120)⟩,Z4183⟩,⟨⟨Z923,(R Z5325 u20 20),Z923,Z923⟩,⟨Z2083,Z6836,Z2083,Z2083⟩,(R u64 Z3169 64),(R Z4507 u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4802 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1315,(R Z5518 u87 87),Z1315,Z1315⟩,⟨(R u109 Z2357 109),Z7115,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3591⟩,⟨⟨Z295,(R Z5073 u20 20),Z295,Z295⟩,⟨Z1760,(R (R Z5658 u91 91) u96 96),Z1760,Z1760⟩,⟨(R u113 Z2605 113),Z7507,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3866⟩,⟨⟨Z531,(R Z5215 u79 79),Z531,Z531⟩,⟨Z1950,Z5845,Z1950,Z1950⟩,⟨Z2967,Z7692,Z2967,Z2967⟩,(R Z4262 u20 20)⟩,⟨⟨Z1016,(R (R Z5363 u20 20) u96 96),Z1016,Z1016⟩,⟨Z2161,Z6905,Z2161,Z2161⟩,Z3325,(R Z4547 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4827 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1368,(R Z5546 u87 87),Z1368,Z1368⟩,⟨(R Z2457 u16 16),Z7203,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3647⟩,⟨⟨Z357,(R Z5109 u87 87),Z357,Z357⟩,⟨Z1820,(R Z5699 u91 91),Z1820,Z1820⟩,⟨Z2669,Z7533,Z2669,Z2669⟩,Z3998⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z5248 u79 79) u91 91),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u103 Z2004 103),(R Z6507 u108 108),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2993,(R Z7751 u108 108),Z2993,Z2993⟩,Z4351⟩,⟨⟨Z1038,(R Z5401 u20 20),Z1038,Z1038⟩,⟨(R Z2213 u59 59),Z6982,(R Z2213 u59 59),(R Z2213 u59 59)⟩,Z3417,Z4651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4756 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1140,(R Z5451 u91 91),Z1140,Z1140⟩,⟨(R Z2268 u12 12),Z7041,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3495⟩,⟨⟨(R u76 Z181 76),(R Z4856 u96 96),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u29 Z1502 29),(R Z5596 u91 91),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2523 49),Z7308,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3726⟩,⟨⟨(R u80 Z393 80),Z5151,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1848,(R Z5741 u96 96),Z1848,Z1848⟩,⟨(R u120 Z2773 120),(R Z7605 u108 108),(R u120 Z2773 120),(R u120 Z2773 120)⟩,(R Z4143 u91 91)⟩,⟨⟨(R (R u80 (R Z827 u79 79) 80) u96 96),(R Z5295 u79 79),(R (R u80 (R Z827 u79 79) 80) u96 96),(R (R u80 (R Z827 u79 79) 80) u96 96)⟩,⟨(R u103 Z2061 103),(R Z6741 u108 108),(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3068,Z4452⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4784 u20 20),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1209,Z5488,Z1209,Z1209⟩,⟨Z2329,Z7096,Z2329,Z2329⟩,Z3563⟩,⟨⟨Z267,Z4891,Z267,Z267⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5635,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),Z7490,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3797⟩,⟨⟨Z492,Z5184,Z492,Z492⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5799,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R u120 (R Z2888 u119 119) 120) u128 128),(R Z7656 u119 119),(R (R u120 (R Z2888 u119 119) 120) u128 128),(R (R u120 (R Z2888 u119 119) 120) u128 128)⟩,(R (R Z4211 u79 79) u96 96)⟩,⟨⟨Z932,(R (R Z5334 u20 20) u87 87),Z932,Z932⟩,⟨(R u109 Z2116 109),Z6845,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R (R Z3207 u94 94) u125 125) u128 128),(R Z4519 u96 96)⟩⟩,⟨⟨⟨Z88,Z4807,Z88,Z88⟩,⟨Z1323,(R (R Z5525 u87 87) u91 91),Z1323,Z1323⟩,⟨(R u109 Z2361 109),Z7125,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3615⟩,⟨⟨Z300,(R Z5085 u20 20),Z300,Z300⟩,⟨Z1765,(R Z5666 u91 91),Z1765,Z1765⟩,⟨Z2628,Z7513,Z2628,Z2628⟩,Z3875⟩,⟨⟨(R u76 Z542 76),(R (R (R Z5224 u79 79) u87 87) u96 96),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1960,Z5860,Z1960,Z1960⟩,⟨Z2976,Z7706,Z2976,Z2976⟩,(R Z4290 u20 20)⟩,⟨⟨Z1023,(R (R Z5368 u20 20) u96 96),Z1023,Z1023⟩,⟨Z2180,Z6924,Z2180,Z2180⟩,Z3335,Z4567⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4833,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1413,(R Z5556 u87 87),Z1413,Z1413⟩,⟨(R u49 Z2494 49),Z7207,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3671⟩,⟨⟨Z365,Z5122,Z365,Z365⟩,⟨Z1826,(R Z5710 u96 96),Z1826,Z1826⟩,⟨Z2674,(R Z7542 u119 119),Z2674,Z2674⟩,Z4014⟩,⟨⟨(R Z692 u16 16),(R (R Z5258 u79 79) u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R (R u103 Z2024 103) u111 111) u119 119),Z6535,(R (R (R u103 Z2024 103) u111 111) u119 119),(R (R (R u103 Z2024 103) u111 111) u119 119)⟩,⟨Z2997,(R Z7769 u108 108),Z2997,Z2997⟩,(R (R Z4378 u87 87) u96 96)⟩,⟨⟨(R u29 Z1044 29),(R Z5409 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u123 Z2231 123),Z6989,(R u123 Z2231 123),(R u123 Z2231 123)⟩,Z3451,Z4663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1145 u85 85) u94 94),(R Z5457 u96 96),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u45 Z2300 45),Z7054,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3503⟩,⟨⟨Z190,Z4865,Z190,Z190⟩,⟨(R u29 Z1506 29),(R Z5602 u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2527 49),(R Z7313 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3735⟩,⟨⟨Z402,Z5158,Z402,Z402⟩,⟨Z1860,Z5756,Z1860,Z1860⟩,⟨Z2777,Z7633,Z2777,Z2777⟩,Z4155⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5301 u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z2065 103),Z6818,(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3072,(R (R Z4471 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4789 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1239,Z5494,Z1239,Z1239⟩,⟨(R u45 Z2333 45),(R Z7100 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3572⟩,⟨⟨Z285,Z4901,Z285,Z285⟩,⟨Z1723,Z5641,Z1723,Z1723⟩,⟨(R u49 Z2576 49),(R Z7494 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3820⟩,⟨⟨(R u76 Z499 76),(R (R (R Z5194 u20 20) u79 79) u87 87),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1936,Z5805,Z1936,Z1936⟩,⟨(R (R u120 Z2892 120) u128 128),Z7662,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩,(R Z4234 u79 79)⟩,⟨⟨(R Z959 u20 20),(R Z5345 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z2136,(R Z6856 u108 108),Z2136,Z2136⟩,(R u64 Z3277 64),(R Z4530 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4815 u87 87) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1348,(R (R Z5532 u87 87) u96 96),Z1348,Z1348⟩,⟨(R u109 Z2365 109),(R Z7141 u119 119),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3620⟩,⟨⟨Z314,(R Z5090 u91 91),Z314,Z314⟩,⟨Z1789,(R Z5673 u91 91),Z1789,Z1789⟩,⟨(R (R Z2653 u20 20) u56 56),Z7517,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,Z3881⟩,⟨⟨(R u76 Z593 76),(R (R Z5232 u79 79) u87 87),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1967,Z6055,Z1967,Z1967⟩,⟨Z2984,Z7720,Z2984,Z2984⟩,(R Z4302 u20 20)⟩,⟨⟨Z1029,(R Z5376 u20 20),Z1029,Z1029⟩,⟨(R Z2185 u108 108),Z6963,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3352,Z4579⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4839 u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1426,(R Z5570 u87 87),Z1426,Z1426⟩,⟨(R u113 Z2506 113),Z7227,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3691⟩,⟨⟨(R Z374 u16 16),(R Z5128 u91 91),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1830,(R Z5715 u96 96),Z1830,Z1830⟩,⟨(R (R (R Z2731 u85 85) u119 119) u125 125),Z7567,(R (R (R Z2731 u85 85) u119 119) u125 125),(R (R (R Z2731 u85 85) u119 119) u125 125)⟩,Z4026⟩,⟨⟨(R u80 Z708 80),(R (R Z5263 u79 79) u96 96),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R (R u103 Z2028 103) u111 111) u119 119),(R Z6603 u108 108),(R (R (R u103 Z2028 103) u111 111) u119 119),(R (R (R u103 Z2028 103) u111 111) u119 119)⟩,⟨(R u127 (R u123 Z3030 123) 127),(R Z7797 u108 108),(R u127 (R u123 Z3030 123) 127),(R u127 (R u123 Z3030 123) 127)⟩,(R Z4403 u87 87)⟩,⟨⟨Z1102,(R Z5425 u87 87),Z1102,Z1102⟩,⟨Z2244,Z7001,Z2244,Z2244⟩,Z3456,Z4676⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4700,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1116,Z5434,Z1116,Z1116⟩,⟨Z2254,(R Z7016 u108 108),Z2254,Z2254⟩,Z3464⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R Z4846 u91 91),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u76 Z1459 76),(R Z5579 u87 87),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u113 Z2512 113),Z7245,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3715⟩,⟨⟨(R u80 Z381 80),(R Z5138 u96 96),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1835,(R Z5723 u96 96),Z1835,Z1835⟩,⟨(R u120 Z2763 120),Z7585,(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z4038⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R Z5275 u79 79),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z2045,Z6721,Z2045,Z2045⟩,⟨(R u123 (R Z3049 u91 91) 123),Z7805,(R u123 (R Z3049 u91 91) 123),(R u123 (R Z3049 u91 91) 123)⟩,(R Z4423 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4770 u79 79) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1158,Z5468,Z1158,Z1158⟩,⟨(R u45 Z2308 45),Z7084,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3531⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z4873,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u64 Z1624 64),Z5614,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2532 49),Z7340,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3758⟩,⟨⟨Z459,Z5172,Z459,Z459⟩,⟨(R Z1869 u108 108),Z5774,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2810 u39 39) u56 56),Z7640,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,Z4178⟩,⟨⟨(R Z906 u20 20),(R (R Z5316 u20 20) u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u120 Z2072 120),Z6829,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R (R Z3104 u108 108) u128 128),(R Z4496 u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4796 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1255 29),Z5506,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2338 45),Z7110,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3582⟩,⟨⟨Z291,(R Z5068 u79 79),Z291,Z291⟩,⟨Z1753,(R (R Z5654 u91 91) u96 96),Z1753,Z1753⟩,⟨(R u49 Z2591 49),Z7504,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3843⟩,⟨⟨Z510,(R (R Z5206 u20 20) u79 79),Z510,Z510⟩,⟨Z1947,Z5840,Z1947,Z1947⟩,⟨Z2959,Z7688,Z2959,Z2959⟩,(R Z4247 u79 79)⟩,⟨⟨(R Z985 u87 87),(R (R Z5353 u20 20) u91 91),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2157,Z6871,Z2157,Z2157⟩,Z3319,(R Z4542 u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4823 u87 87),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1358 u89 89) u94 94),(R (R Z5540 u87 87) u96 96),(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,⟨(R u64 Z2447 64),(R Z7167 u119 119),(R u64 Z2447 64),(R u64 Z2447 64)⟩,Z3642⟩,⟨⟨Z353,Z5099,Z353,Z353⟩,⟨(R u103 Z1809 103),(R Z5693 u91 91),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u120 Z2665 120),Z7525,(R u120 Z2665 120),(R u120 Z2665 120)⟩,(R Z3986 u20 20)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z5244 u79 79),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1973,Z6481,Z1973,Z1973⟩,⟨Z2989,(R Z7748 u108 108),Z2989,Z2989⟩,Z4343⟩,⟨⟨Z1035,(R Z5387 u20 20),Z1035,Z1035⟩,⟨(R Z2210 u59 59),(R Z6975 u108 108),(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3393,Z4610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4723,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1133,(R (R Z5443 u91 91) u96 96),Z1133,Z1133⟩,⟨(R Z2265 u12 12),(R Z7031 u119 119),(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3489⟩,⟨⟨(R u76 Z175 76),(R Z4852 u96 96),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u29 Z1477 29),(R Z5589 u91 91),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2519 113),Z7269,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3722⟩,⟨⟨(R u80 Z387 80),(R Z5143 u96 96),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1840,(R Z5736 u96 96),Z1840,Z1840⟩,⟨Z2770,(R Z7598 u108 108),Z2770,Z2770⟩,(R Z4123 u79 79)⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z5283 u79 79),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u103 Z2058 103),Z6736,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u64 Z3065 64),Z4449⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4779 u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1201,Z5476,Z1201,Z1201⟩,⟨(R u109 Z2315 109),(R Z7088 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3542⟩,⟨⟨Z262,Z4886,Z262,Z262⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5623,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2552 113),(R Z7370 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3793⟩,⟨⟨(R Z483 u12 12),Z5178,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u109 Z1905 109),Z5786,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2882 120),Z7652,(R u120 Z2882 120),(R u120 Z2882 120)⟩,(R (R Z4190 u20 20) u79 79)⟩,⟨⟨Z924,(R (R (R Z5329 u20 20) u87 87) u96 96),Z924,Z924⟩,⟨(R u45 Z2084 45),Z6840,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3183,(R Z4514 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4803,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1316,(R Z5519 u87 87),Z1316,Z1316⟩,⟨(R u109 Z2358 109),Z7118,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3595⟩,⟨⟨Z296,(R (R Z5077 u20 20) u96 96),Z296,Z296⟩,⟨Z1761,(R (R Z5660 u91 91) u96 96),Z1761,Z1761⟩,⟨(R u123 (R u113 Z2615 113) 123),(R Z7508 u119 119),(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,Z3868⟩,⟨⟨(R Z533 u12 12),(R Z5217 u79 79),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1954,Z5850,Z1954,Z1954⟩,⟨Z2970,Z7694,Z2970,Z2970⟩,(R (R Z4266 u20 20) u91 91)⟩,⟨⟨Z1018,(R (R Z5364 u20 20) u96 96),Z1018,Z1018⟩,⟨Z2170,Z6906,Z2170,Z2170⟩,Z3327,Z4555⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4829,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1374,(R Z5548 u87 87),Z1374,Z1374⟩,⟨(R (R (R Z2482 u108 108) u111 111) u128 128),Z7204,(R (R (R Z2482 u108 108) u111 111) u128 128),(R (R (R Z2482 u108 108) u111 111) u128 128)⟩,Z3649⟩,⟨⟨Z359,(R Z5110 u87 87),Z359,Z359⟩,⟨Z1823,(R Z5700 u91 91),Z1823,Z1823⟩,⟨(R u120 Z2671 120),(R Z7539 u108 108),(R u120 Z2671 120),(R u120 Z2671 120)⟩,(R Z4002 u91 91)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5253 u79 79) u91 91),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u103 Z2007 103),Z6521,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2994,Z7754,Z2994,Z2994⟩,Z4358⟩,⟨⟨Z1039,(R Z5403 u20 20),Z1039,Z1039⟩,⟨(R Z2214 u59 59),Z6984,(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3422,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4757 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1142 u85 85) u94 94),(R Z5452 u91 91),(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u45 Z2297 45),Z7042,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3496⟩,⟨⟨(R u76 Z184 76),(R Z4857 u96 96),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u29 Z1503 29),(R Z5598 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2524 49),Z7310,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3729⟩,⟨⟨(R u80 Z394 80),Z5152,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1851,(R Z5744 u96 96),Z1851,Z1851⟩,⟨(R u120 Z2774 120),Z7609,(R u120 Z2774 120),(R u120 Z2774 120)⟩,(R Z4146 u96 96)⟩,⟨⟨Z830,(R Z5296 u79 79),Z830,Z830⟩,⟨(R u120 (R u103 Z2062 103) 120),Z6742,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,(R u64 Z3069 64),Z4458⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4785 u20 20) u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1215,Z5489,Z1215,Z1215⟩,⟨(R u45 Z2330 45),Z7097,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3564⟩,⟨⟨Z276,Z4892,Z276,Z276⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5636,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2556 113),Z7491,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3799⟩,⟨⟨(R u76 Z496 76),Z5185,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1924,Z5800,Z1924,Z1924⟩,⟨(R u120 (R Z2889 u119 119) 120),Z7657,(R u120 (R Z2889 u119 119) 120),(R u120 (R Z2889 u119 119) 120)⟩,(R Z4219 u79 79)⟩,⟨⟨Z934,(R (R Z5335 u20 20) u87 87),Z934,Z934⟩,⟨(R u109 Z2121 109),Z6848,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R (R Z3208 u94 94) u125 125) u128 128),(R Z4525 u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4808,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1327,(R (R Z5527 u87 87) u91 91),Z1327,Z1327⟩,⟨(R u109 Z2362 109),Z7129,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3617⟩,⟨⟨Z302,(R Z5086 u20 20),Z302,Z302⟩,⟨(R Z1786 u39 39),(R Z5667 u91 91),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2650 u20 20) u56 56),Z7514,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,Z3877⟩,⟨⟨(R u76 Z547 76),(R (R Z5228 u79 79) u87 87),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1961,Z5866,Z1961,Z1961⟩,⟨Z2978,Z7707,Z2978,Z2978⟩,(R Z4291 u20 20)⟩,⟨⟨Z1024,(R (R Z5370 u20 20) u96 96),Z1024,Z1024⟩,⟨Z2182,Z6947,Z2182,Z2182⟩,Z3337,Z4569⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4835,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1414,(R Z5557 u87 87),Z1414,Z1414⟩,⟨(R u49 Z2495 49),(R Z7208 u108 108),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3672⟩,⟨⟨Z366,Z5124,Z366,Z366⟩,⟨Z1827,(R Z5711 u96 96),Z1827,Z1827⟩,⟨Z2678,Z7543,Z2678,Z2678⟩,Z4015⟩,⟨⟨(R Z694 u16 16),(R (R Z5259 u79 79) u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z6541 u108 108),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2998,Z7770,Z2998,Z2998⟩,(R (R Z4379 u87 87) u96 96)⟩,⟨⟨(R u29 Z1050 29),(R Z5410 u20 20),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u123 Z2235 123),Z6993,(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3452,Z4667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4765,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1146 u85 85) u94 94),(R Z5458 u96 96),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u45 Z2302 45),Z7055,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3505⟩,⟨⟨Z194,Z4866,Z194,Z194⟩,⟨(R u29 Z1507 29),(R Z5603 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2528 49),Z7314,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3737⟩,⟨⟨Z406,Z5159,Z406,Z406⟩,⟨Z1863,Z5758,Z1863,Z1863⟩,⟨Z2778,Z7634,Z2778,Z2778⟩,Z4163⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5304 u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u120 (R u103 Z2066 103) 120),Z6819,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,(R u123 Z3080 123),(R Z4479 u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4790 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u120 Z1240 120),Z5496,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u45 Z2334 45),Z7101,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3574⟩,⟨⟨Z286,(R Z5058 u79 79),Z286,Z286⟩,⟨Z1734,Z5644,Z1734,Z1734⟩,⟨(R u49 Z2578 49),Z7495,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3823⟩,⟨⟨(R u76 Z500 76),(R (R (R Z5196 u20 20) u79 79) u91 91),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1937,Z5808,Z1937,Z1937⟩,⟨(R u123 (R u113 Z2921 113) 123),Z7664,(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩,(R Z4235 u79 79)⟩,⟨⟨(R Z960 u20 20),(R Z5347 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2150,Z6857,Z2150,Z2150⟩,(R u64 Z3280 64),(R Z4531 u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4816 u87 87),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1349,(R (R Z5535 u87 87) u96 96),Z1349,Z1349⟩,⟨(R u45 Z2383 45),(R Z7145 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3632⟩,⟨⟨Z317,(R Z5091 u96 96),Z317,Z317⟩,⟨(R u103 Z1796 103),(R Z5675 u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2654 u20 20) u56 56),Z7519,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩,Z3888⟩,⟨⟨(R u76 Z594 76),(R (R Z5233 u79 79) u87 87),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1968,Z6059,Z1968,Z1968⟩,⟨Z2985,Z7738,Z2985,Z2985⟩,(R Z4306 u20 20)⟩,⟨⟨Z1030,(R Z5377 u20 20),Z1030,Z1030⟩,⟨(R Z2186 u108 108),Z6968,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3355,Z4583⟩⟩,⟨⟨⟨Z141,(R Z4840 u91 91),Z141,Z141⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z5572 u87 87),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u113 Z2507 113),Z7229,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3707⟩,⟨⟨(R Z375 u16 16),(R Z5132 u91 91),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1831,(R Z5718 u96 96),Z1831,Z1831⟩,⟨Z2734,Z7569,Z2734,Z2734⟩,Z4027⟩,⟨⟨(R u80 Z712 80),(R (R Z5265 u79 79) u96 96),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R (R (R u103 Z2029 103) u111 111) u119 119),Z6713,(R (R (R u103 Z2029 103) u111 111) u119 119),(R (R (R u103 Z2029 103) u111 111) u119 119)⟩,⟨(R u127 (R u123 Z3031 123) 127),(R Z7798 u108 108),(R u127 (R u123 Z3031 123) 127),(R u127 (R u123 Z3031 123) 127)⟩,(R Z4404 u87 87)⟩,⟨⟨Z1107,(R Z5426 u87 87),Z1107,Z1107⟩,⟨Z2245,(R Z7009 u108 108),Z2245,Z2245⟩,Z3458,Z4683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4702,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1117,Z5438,Z1117,Z1117⟩,⟨Z2256,(R Z7017 u108 108),Z2256,Z2256⟩,Z3465⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R Z4847 u91 91),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z1461 u91 91) u96 96),(R Z5584 u87 87),(R (R Z1461 u91 91) u96 96),(R (R Z1461 u91 91) u96 96)⟩,⟨(R u113 Z2514 113),Z7254,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3716⟩,⟨⟨Z382,(R Z5139 u96 96),Z382,Z382⟩,⟨Z1836,(R Z5732 u96 96),Z1836,Z1836⟩,⟨(R u120 Z2764 120),Z7588,(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z4039⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R Z5278 u79 79),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z2048,Z6723,Z2048,Z2048⟩,⟨Z3052,(R Z7818 u108 108),Z3052,Z3052⟩,(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4771 u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1161,Z5470,Z1161,Z1161⟩,⟨(R u45 Z2310 45),Z7085,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3533⟩,⟨⟨Z247,Z4874,Z247,Z247⟩,⟨(R (R Z1627 u16 16) u31 31),Z5615,(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,⟨(R u113 Z2549 113),Z7350,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3759⟩,⟨⟨Z478,Z5173,Z478,Z478⟩,⟨(R Z1870 u108 108),Z5777,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R (R Z2811 u39 39) u56 56) u63 63),Z7644,(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R (R Z2811 u39 39) u56 56) u63 63)⟩,Z4179⟩,⟨⟨(R Z907 u20 20),(R Z5318 u20 20),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u120 Z2073 120),Z6831,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u45 (R u29 Z3115 29) 45),(R Z4502 u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4797 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1266 29),(R (R Z5510 u87 87) u96 96),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2339 45),(R Z7111 u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3586⟩,⟨⟨Z293,(R Z5070 u79 79),Z293,Z293⟩,⟨Z1756,(R (R Z5656 u91 91) u96 96),Z1756,Z1756⟩,⟨(R u123 (R u113 Z2603 113) 123),(R Z7505 u108 108),(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,Z3854⟩,⟨⟨Z512,(R (R Z5208 u79 79) u87 87),Z512,Z512⟩,⟨Z1948,Z5841,Z1948,Z1948⟩,⟨Z2962,Z7689,Z2962,Z2962⟩,(R Z4254 u20 20)⟩,⟨⟨(R Z986 u91 91),(R (R Z5358 u20 20) u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2158,Z6889,Z2158,Z2158⟩,Z3320,(R Z4543 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4824 u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1359 u94 94),(R Z5542 u87 87),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u64 Z2449 64),Z7174,(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3644⟩,⟨⟨Z354,Z5100,Z354,Z354⟩,⟨Z1815,(R Z5695 u91 91),Z1815,Z1815⟩,⟨(R u120 Z2666 120),Z7531,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3990⟩,⟨⟨(R u76 Z605 76),(R Z5245 u79 79),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1974,Z6483,Z1974,Z1974⟩,⟨Z2990,(R Z7749 u108 108),Z2990,Z2990⟩,Z4347⟩,⟨⟨Z1036,(R Z5388 u20 20),Z1036,Z1036⟩,⟨Z2211,Z6977,Z2211,Z2211⟩,Z3395,Z4611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4751 u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1134,(R Z5447 u91 91),Z1134,Z1134⟩,⟨(R Z2266 u12 12),Z7039,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3491⟩,⟨⟨(R u76 Z176 76),(R Z4853 u96 96),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R u29 Z1483 29) u31 31),(R Z5593 u91 91),(R (R u29 Z1483 29) u31 31),(R (R u29 Z1483 29) u31 31)⟩,⟨(R u113 Z2521 113),(R Z7275 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3724⟩,⟨⟨(R u80 Z388 80),(R Z5145 u96 96),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1845,(R Z5738 u96 96),Z1845,Z1845⟩,⟨(R u120 Z2771 120),Z7599,(R u120 Z2771 120),(R u120 Z2771 120)⟩,(R Z4126 u20 20)⟩,⟨⟨(R u80 Z818 80),(R Z5292 u79 79),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u120 (R u103 Z2059 103) 120),Z6738,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,Z3066,Z4450⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4781 u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1203,Z5478,Z1203,Z1203⟩,⟨(R u109 Z2322 109),Z7089,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3545⟩,⟨⟨Z263,Z4887,Z263,Z263⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5632,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),(R Z7380 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3794⟩,⟨⟨(R u76 Z488 76),Z5180,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u109 Z1906 109),Z5796,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2885 120),(R Z7653 u108 108),(R u120 Z2885 120),(R u120 Z2885 120)⟩,(R Z4203 u79 79)⟩,⟨⟨Z927,(R (R Z5331 u20 20) u87 87),Z927,Z927⟩,⟨(R u109 Z2110 109),(R Z6841 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z3205 u125 125) u128 128),(R Z4515 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4804,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1321,(R (R (R Z5521 u87 87) u91 91) u96 96),Z1321,Z1321⟩,⟨(R u109 Z2359 109),Z7119,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3613⟩,⟨⟨Z297,(R Z5079 u20 20),Z297,Z297⟩,⟨Z1762,(R (R Z5661 u91 91) u96 96),Z1762,Z1762⟩,⟨(R u123 (R u113 Z2616 113) 123),Z7509,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩,Z3873⟩,⟨⟨(R Z534 u12 12),(R Z5219 u79 79),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1956,Z5854,Z1956,Z1956⟩,⟨Z2973,Z7697,Z2973,Z2973⟩,(R (R Z4270 u20 20) u96 96)⟩,⟨⟨Z1020,(R (R Z5366 u20 20) u96 96),Z1020,Z1020⟩,⟨Z2171,Z6909,Z2171,Z2171⟩,Z3328,Z4562⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4831,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1381 u31 31),(R Z5549 u87 87),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u49 Z2490 49),Z7205,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3651⟩,⟨⟨Z360,(R Z5112 u87 87),Z360,Z360⟩,⟨Z1824,(R Z5705 u91 91),Z1824,Z1824⟩,⟨(R u120 Z2672 120),Z7540,(R u120 Z2672 120),(R u120 Z2672 120)⟩,(R Z4006 u96 96)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5255 u79 79) u91 91),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u103 Z2010 103),Z6523,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2995,Z7756,Z2995,Z2995⟩,Z4359⟩,⟨⟨Z1040,(R Z5405 u20 20),Z1040,Z1040⟩,⟨(R Z2215 u59 59),(R Z6985 u108 108),(R Z2215 u59 59),(R Z2215 u59 59)⟩,Z3427,Z4655⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4761,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1143 u85 85) u94 94),(R Z5454 u96 96),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u45 Z2298 45),Z7044,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3498⟩,⟨⟨(R u76 Z185 76),Z4859,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u29 Z1504 29),(R Z5599 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2525 49),Z7311,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3732⟩,⟨⟨(R u80 Z397 80),Z5154,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1854,(R Z5745 u96 96),Z1854,Z1854⟩,⟨(R u120 Z2775 120),(R (R Z7614 u108 108) u119 119),(R u120 Z2775 120),(R u120 Z2775 120)⟩,(R Z4147 u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5298 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z2063 103),Z6756,(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R u64 Z3070 64),Z4463⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4787 u20 20) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1224 u20 20) u56 56),Z5491,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u45 Z2331 45),Z7098,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3566⟩,⟨⟨Z277,Z4895,Z277,Z277⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5638,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),Z7492,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3800⟩,⟨⟨(R u76 Z497 76),Z5190,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1930,Z5802,Z1930,Z1930⟩,⟨(R (R u120 (R Z2890 u119 119) 120) u128 128),(R Z7660 u108 108),(R (R u120 (R Z2890 u119 119) 120) u128 128),(R (R u120 (R Z2890 u119 119) 120) u128 128)⟩,(R Z4227 u79 79)⟩,⟨⟨Z936,(R (R Z5337 u20 20) u87 87),Z936,Z936⟩,⟨(R u109 Z2122 109),(R Z6849 u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z3209 u94 94) u125 125),(R Z4526 u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4810,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1328,(R (R Z5529 u87 87) u91 91),Z1328,Z1328⟩,⟨(R u109 Z2363 109),(R Z7138 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3618⟩,⟨⟨Z303,(R Z5088 u87 87),Z303,Z303⟩,⟨(R Z1787 u39 39),(R Z5669 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z7515 u108 108),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3878⟩,⟨⟨(R (R Z564 u79 79) u91 91),(R (R Z5229 u79 79) u87 87),(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,⟨Z1962,(R Z6003 u108 108),Z1962,Z1962⟩,⟨Z2979,Z7709,Z2979,Z2979⟩,(R Z4294 u20 20)⟩,⟨⟨Z1025,(R (R Z5371 u20 20) u96 96),Z1025,Z1025⟩,⟨(R Z2183 u108 108),Z6951,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3339,Z4571⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4836,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1417,(R Z5567 u87 87),Z1417,Z1417⟩,⟨(R u49 Z2496 49),Z7209,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3675⟩,⟨⟨Z369,Z5125,Z369,Z369⟩,⟨Z1828,(R Z5712 u96 96),Z1828,Z1828⟩,⟨(R u49 Z2682 49),(R Z7546 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4022⟩,⟨⟨(R Z695 u16 16),(R (R Z5261 u79 79) u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R u103 Z2026 103) u119 119),(R Z6543 u108 108),(R (R u103 Z2026 103) u119 119),(R (R u103 Z2026 103) u119 119)⟩,⟨(R u127 (R u123 Z3026 123) 127),(R Z7772 u119 119),(R u127 (R u123 Z3026 123) 127),(R u127 (R u123 Z3026 123) 127)⟩,(R Z4399 u87 87)⟩,⟨⟨Z1096,(R Z5415 u20 20),Z1096,Z1096⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6994 u108 108),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3454,Z4674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4766,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1149,(R Z5459 u96 96),Z1149,Z1149⟩,⟨(R u45 Z2304 45),Z7056,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3506⟩,⟨⟨(R u1 Z195 1),Z4869,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1508 29),(R Z5605 u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2529 49),Z7323,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3738⟩,⟨⟨(R u1 Z408 1),Z5160,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1865 u108 108),Z5759,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2780,Z7635,Z2780,Z2780⟩,Z4167⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5305 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2067,Z6821,Z2067,Z2067⟩,(R u123 Z3082 123),(R Z4487 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4792 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u120 Z1243 120),Z5497,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u45 Z2335 45),(R Z7103 u119 119),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3575⟩,⟨⟨Z287,(R (R Z5062 u79 79) u96 96),Z287,Z287⟩,⟨Z1735,Z5645,Z1735,Z1735⟩,⟨(R u49 Z2579 49),Z7501,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3824⟩,⟨⟨(R u76 Z501 76),(R (R (R Z5197 u20 20) u79 79) u96 96),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1940,Z5809,Z1940,Z1940⟩,⟨(R u123 (R u113 Z2933 113) 123),(R (R Z7669 u108 108) u119 119),(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩,(R Z4236 u79 79)⟩,⟨⟨Z962,(R Z5349 u20 20),Z962,Z962⟩,⟨Z2151,Z6860,Z2151,Z2151⟩,(R u64 Z3283 64),(R Z4534 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4817 u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1354 u89 89) u94 94),(R (R Z5536 u87 87) u96 96),(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,⟨(R u45 Z2386 45),Z7146,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3633⟩,⟨⟨(R u103 Z330 103),Z5095,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u103 Z1797 103),(R Z5677 u91 91),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u120 Z2659 120),Z7522,(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3978⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5236 u79 79) u96 96),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1969,Z6449,Z1969,Z1969⟩,⟨Z2986,(R Z7741 u108 108),Z2986,Z2986⟩,(R Z4314 u87 87)⟩,⟨⟨Z1031,(R Z5379 u20 20),Z1031,Z1031⟩,⟨(R Z2188 u108 108),Z6971,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3357,Z4595⟩⟩,⟨⟨⟨Z148,(R Z4842 u91 91),Z148,Z148⟩,⟨(R u76 Z1453 76),(R Z5574 u87 87),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u113 Z2508 113),Z7235,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3708⟩,⟨⟨(R Z377 u16 16),(R Z5133 u91 91),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1832,(R Z5719 u96 96),Z1832,Z1832⟩,⟨Z2754,(R Z7571 u108 108),Z2754,Z2754⟩,Z4029⟩,⟨⟨Z715,(R (R Z5266 u79 79) u96 96),Z715,Z715⟩,⟨Z2030,Z6714,Z2030,Z2030⟩,⟨(R u123 Z3033 123),(R (R Z7799 u108 108) u119 119),(R u123 Z3033 123),(R u123 Z3033 123)⟩,(R Z4410 u87 87)⟩,⟨⟨Z1108,(R Z5428 u87 87),Z1108,Z1108⟩,⟨Z2247,Z7010,Z2247,Z2247⟩,Z3460,Z4687⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4703,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1119,Z5440,Z1119,Z1119⟩,⟨Z2259,(R Z7019 u108 108),Z2259,Z2259⟩,Z3467⟩,⟨⟨(R (R Z167 u12 12) u20 20),(R Z4849 u96 96),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u29 Z1469 29),(R (R Z5587 u91 91) u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2515 113),Z7257,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3718⟩,⟨⟨(R u80 Z384 80),(R Z5141 u96 96),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1837,(R Z5733 u96 96),Z1837,Z1837⟩,⟨Z2768,Z7589,Z2768,Z2768⟩,Z4042⟩,⟨⟨(R Z750 u31 31),(R Z5280 u79 79),(R Z750 u31 31),(R Z750 u31 31)⟩,⟨(R (R Z2051 u39 39) u56 56),(R Z6724 u108 108),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u64 Z3063 64),(R Z7820 u108 108),(R u64 Z3063 64),(R u64 Z3063 64)⟩,Z4443⟩⟩,⟨⟨⟨Z35,(R (R Z4773 u79 79) u96 96),Z35,Z35⟩,⟨Z1167,Z5471,Z1167,Z1167⟩,⟨(R u45 Z2312 45),Z7086,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3536⟩,⟨⟨Z250,Z4883,Z250,Z250⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5620,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2550 113),Z7354,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3761⟩,⟨⟨(R Z480 u12 12),Z5175,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1871,Z5780,Z1871,Z1871⟩,⟨(R u120 Z2878 120),(R Z7645 u108 108),(R u120 Z2878 120),(R u120 Z2878 120)⟩,Z4182⟩,⟨⟨Z920,(R Z5322 u20 20),Z920,Z920⟩,⟨(R u120 Z2075 120),(R Z6832 u108 108),(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3158,(R Z4503 u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4800,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1307,(R Z5516 u87 87),Z1307,Z1307⟩,⟨(R u109 Z2356 109),Z7112,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3589⟩,⟨⟨Z294,(R Z5071 u79 79),Z294,Z294⟩,⟨Z1759,(R (R Z5657 u91 91) u96 96),Z1759,Z1759⟩,⟨(R u113 Z2604 113),Z7506,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3861⟩,⟨⟨Z529,(R (R Z5211 u79 79) u96 96),Z529,Z529⟩,⟨Z1949,Z5844,Z1949,Z1949⟩,⟨Z2965,(R Z7690 u108 108),Z2965,Z2965⟩,(R (R Z4258 u20 20) u87 87)⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R (R Z5361 u20 20) u91 91),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z2159,Z6893,Z2159,Z2159⟩,Z3323,(R Z4546 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4826 u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1362,(R Z5545 u87 87),Z1362,Z1362⟩,⟨(R u64 Z2452 64),Z7202,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3645⟩,⟨⟨Z356,(R (R Z5104 u87 87) u96 96),Z356,Z356⟩,⟨Z1818,(R Z5696 u91 91),Z1818,Z1818⟩,⟨(R u120 Z2667 120),(R Z7532 u108 108),(R u120 Z2667 120),(R u120 Z2667 120)⟩,(R Z3994 u87 87)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R (R Z5247 u79 79) u91 91) u96 96),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1976,(R Z6505 u108 108),Z1976,Z1976⟩,⟨Z2991,(R (R Z7750 u108 108) u119 119),Z2991,Z2991⟩,Z4350⟩,⟨⟨Z1037,(R Z5400 u20 20),Z1037,Z1037⟩,⟨(R Z2212 u59 59),Z6979,(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3413,Z4615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4753,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1137,(R Z5449 u91 91),Z1137,Z1137⟩,⟨(R Z2267 u12 12),Z7040,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3493⟩,⟨⟨(R u76 Z178 76),(R Z4854 u96 96),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u29 Z1501 29),(R Z5595 u91 91),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2522,Z7307,Z2522,Z2522⟩,Z3725⟩,⟨⟨(R u80 Z390 80),(R Z5146 u96 96),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1847,(R Z5740 u96 96),Z1847,Z1847⟩,⟨(R u120 Z2772 120),Z7602,(R u120 Z2772 120),(R u120 Z2772 120)⟩,(R Z4142 u91 91)⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z5293 u79 79),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u103 Z2060 103),Z6740,(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z3067,Z4451⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4782 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1204,Z5479,Z1204,Z1204⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z7095,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125)⟩,Z3550⟩,⟨⟨Z266,Z4889,Z266,Z266⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5633,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2554 113),Z7489,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3795⟩,⟨⟨(R u76 Z489 76),Z5181,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5797,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R u120 (R Z2887 u119 119) 120) u128 128),Z7654,(R (R u120 (R Z2887 u119 119) 120) u128 128),(R (R u120 (R Z2887 u119 119) 120) u128 128)⟩,(R (R Z4210 u79 79) u96 96)⟩,⟨⟨Z929,(R (R Z5333 u20 20) u87 87),Z929,Z929⟩,⟨(R u109 Z2115 109),Z6842,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R (R Z3206 u94 94) u125 125) u128 128),(R Z4516 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4806,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1322,(R (R Z5522 u87 87) u91 91),Z1322,Z1322⟩,⟨(R u109 Z2360 109),(R Z7121 u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3614⟩,⟨⟨Z299,(R Z5083 u20 20),Z299,Z299⟩,⟨Z1763,(R Z5663 u91 91),Z1763,Z1763⟩,⟨(R u113 Z2617 113),Z7512,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3874⟩,⟨⟨(R Z536 u12 12),(R Z5220 u79 79),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1957,Z5855,Z1957,Z1957⟩,⟨Z2975,(R Z7705 u108 108),Z2975,Z2975⟩,(R Z4278 u20 20)⟩,⟨⟨Z1022,(R (R Z5367 u20 20) u96 96),Z1022,Z1022⟩,⟨Z2179,Z6920,Z2179,Z2179⟩,Z3333,Z4563⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4832,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1383 u31 31) u59 59),(R Z5554 u87 87),(R (R Z1383 u31 31) u59 59),(R (R Z1383 u31 31) u59 59)⟩,⟨(R u49 Z2493 49),Z7206,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3656⟩,⟨⟨Z363,(R Z5116 u96 96),Z363,Z363⟩,⟨Z1825,(R Z5708 u96 96),Z1825,Z1825⟩,⟨(R u120 Z2673 120),Z7541,(R u120 Z2673 120),(R u120 Z2673 120)⟩,(R Z4007 u96 96)⟩,⟨⟨Z671,(R (R Z5256 u79 79) u91 91),Z671,Z671⟩,⟨(R u103 Z2016 103),Z6533,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2996,Z7760,Z2996,Z2996⟩,Z4362⟩,⟨⟨Z1041,(R Z5406 u20 20),Z1041,Z1041⟩,⟨(R u123 Z2229 123),Z6987,(R u123 Z2229 123),(R u123 Z2229 123)⟩,Z3430,Z4662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4762,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1144 u85 85),(R Z5455 u96 96),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u45 Z2299 45),Z7050,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3500⟩,⟨⟨(R u76 Z187 76),Z4863,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u29 Z1505 29),(R Z5601 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2526 49),Z7312,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3733⟩,⟨⟨(R u80 Z399 80),Z5155,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1857,(R Z5750 u96 96),Z1857,Z1857⟩,⟨(R u120 Z2776 120),(R Z7615 u108 108),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z4151⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5300 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6798,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,(R u64 Z3071 64),(R (R Z4470 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4788 u20 20) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1226 u20 20) u56 56),Z5492,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u45 Z2332 45),Z7099,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3569⟩,⟨⟨Z282,Z4896,Z282,Z282⟩,⟨Z1712,Z5640,Z1712,Z1712⟩,⟨(R u113 Z2558 113),Z7493,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3813⟩,⟨⟨(R u76 Z498 76),(R (R Z5193 u20 20) u79 79),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1934,Z5804,Z1934,Z1934⟩,⟨(R (R u120 (R Z2891 u119 119) 120) u128 128),Z7661,(R (R u120 (R Z2891 u119 119) 120) u128 128),(R (R u120 (R Z2891 u119 119) 120) u128 128)⟩,(R Z4231 u79 79)⟩,⟨⟨(R Z957 u20 20),(R (R Z5341 u20 20) u96 96),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z2133,Z6850,Z2133,Z2133⟩,(R u64 Z3276 64),(R Z4527 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4811,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1330,(R (R Z5530 u87 87) u91 91),Z1330,Z1330⟩,⟨(R u109 Z2364 109),Z7139,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3619⟩,⟨⟨Z308,Z5089,Z308,Z308⟩,⟨(R Z1788 u39 39),(R Z5670 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2652 u20 20),Z7516,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3879⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5230 u79 79) u87 87),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1963,Z6053,Z1963,Z1963⟩,⟨Z2983,(R Z7715 u108 108),Z2983,Z2983⟩,(R Z4296 u20 20)⟩,⟨⟨Z1027,(R Z5373 u20 20),Z1027,Z1027⟩,⟨(R Z2184 u108 108),Z6959,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3351,Z4578⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4838 u91 91) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1420,(R Z5569 u87 87),Z1420,Z1420⟩,⟨(R u49 Z2501 49),Z7218,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3677⟩,⟨⟨Z372,(R (R Z5127 u91 91) u96 96),Z372,Z372⟩,⟨Z1829,(R Z5714 u96 96),Z1829,Z1829⟩,⟨(R u113 Z2713 113),(R Z7549 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4023⟩,⟨⟨Z696,(R (R Z5262 u79 79) u96 96),Z696,Z696⟩,⟨(R (R (R u103 Z2027 103) u111 111) u119 119),(R Z6575 u108 108),(R (R (R u103 Z2027 103) u111 111) u119 119),(R (R (R u103 Z2027 103) u111 111) u119 119)⟩,⟨(R u123 Z3028 123),(R Z7776 u108 108),(R u123 Z3028 123),(R u123 Z3028 123)⟩,(R Z4402 u87 87)⟩,⟨⟨Z1101,(R Z5421 u87 87),Z1101,Z1101⟩,⟨Z2243,Z6995,Z2243,Z2243⟩,Z3455,Z4675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4768 u20 20) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1154,(R Z5461 u96 96),Z1154,Z1154⟩,⟨(R u45 Z2306 45),Z7082,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3527⟩,⟨⟨(R u65 Z221 65),Z4870,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1509 29),(R Z5606 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2530 49),Z7324,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3741⟩,⟨⟨(R u65 Z441 65),Z5162,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1866 u108 108),Z5771,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2785,(R Z7636 u108 108),Z2785,Z2785⟩,Z4170⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5310 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u120 Z2068 120),(R Z6822 u108 108),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u123 Z3087 123),(R Z4494 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4793 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u120 Z1246 120),Z5500,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u45 Z2336 45),Z7104,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3578⟩,⟨⟨Z289,(R Z5066 u79 79),Z289,Z289⟩,⟨Z1736,Z5650,Z1736,Z1736⟩,⟨(R u49 Z2587 49),Z7502,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3825⟩,⟨⟨Z503,(R (R Z5203 u20 20) u79 79),Z503,Z503⟩,⟨Z1943,Z5814,Z1943,Z1943⟩,⟨Z2946,(R Z7670 u108 108),Z2946,Z2946⟩,(R Z4242 u79 79)⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R Z5350 u20 20),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z2152,(R Z6863 u108 108),Z2152,Z2152⟩,(R u64 (R (R Z3285 u56 56) u63 63) 64),(R Z4535 u96 96)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4820 u87 87),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1355 u89 89) u94 94),(R (R Z5537 u87 87) u96 96),(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,⟨(R u45 Z2395 45),(R (R Z7154 u108 108) u119 119),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3639⟩,⟨⟨(R u103 Z333 103),Z5096,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1800,(R Z5678 u91 91),Z1800,Z1800⟩,⟨(R u120 Z2660 120),Z7523,(R u120 Z2660 120),(R u120 Z2660 120)⟩,(R Z3982 u79 79)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z5240 u79 79),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1971,Z6451,Z1971,Z1971⟩,⟨Z2987,Z7742,Z2987,Z2987⟩,(R Z4326 u96 96)⟩,⟨⟨Z1033,(R Z5380 u20 20),Z1033,Z1033⟩,⟨Z2189,Z6973,Z2189,Z2189⟩,Z3359,Z4599⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4843 u91 91),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1454,(R Z5575 u87 87),Z1454,Z1454⟩,⟨(R u113 Z2510 113),Z7240,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3710⟩,⟨⟨(R Z378 u16 16),(R Z5135 u91 91),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1833,(R Z5720 u96 96),Z1833,Z1833⟩,⟨(R Z2757 u56 56),Z7575,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4030⟩,⟨⟨(R (R Z722 u77 77) u94 94),(R Z5272 u79 79),(R (R Z722 u77 77) u94 94),(R (R Z722 u77 77) u94 94)⟩,⟨Z2041,Z6719,Z2041,Z2041⟩,⟨(R u127 (R u123 Z3037 123) 127),(R Z7800 u108 108),(R u127 (R u123 Z3037 123) 127),(R u127 (R u123 Z3037 123) 127)⟩,(R Z4411 u87 87)⟩,⟨⟨Z1111,(R Z5429 u87 87),Z1111,Z1111⟩,⟨Z2248,Z7011,Z2248,Z2248⟩,Z3462,Z4698⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22594 ok22594)
