import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s31423 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900827139937992756) (lf 57349) (lf 57349)) (node (lf 135252212596902) (lf 8855401012569777553438) (lf 135252212596902) (lf 135252212596902)) (node (lf 1663131) (lf 963882478899740748) (lf 1663131) (lf 1663131)) (node (lf 2039929) (lf 936826793187803150) (lf 2039929) (lf 2039929))) (node (node (lf 5167521805) (lf 1135023665269669972) (lf 5167521805) (lf 5167521805)) (node (lf 125907571875973) (lf 8855392010868080934952) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315726437) (lf 1269780) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 127556503011396) (lf 3178761) (lf 3178761))) (node (node (lf 122056462254222) (lf 7822230214356251344912) (lf 122056462254222) (lf 122056462254222)) (node (lf 121510062301325) (lf 7527091332868290822190) (lf 121510062301325) (lf 121510062301325)) (node (lf 8855486620552901755048) (lf 17181925432) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424599)) (node (node (lf 127554691580068) (lf 8264916051025648255006) (lf 127554691580068) (lf 127554691580068)) (node (lf 16309199059) (lf 8855301946572114755638) (lf 16309199059) (lf 16309199059)) (node (lf 141303419347177) (lf 13153894408) (lf 141303419347177) (lf 141303419347177)) (lf 878294296917508126))) (node (node (node (lf 1597587) (lf 1080963977066709046) (lf 1597587) (lf 1597587)) (node (lf 1548467) (lf 6715389554328785485864) (lf 1548467) (lf 1548467)) (node (lf 16980353237) (lf 1008923972731666518) (lf 16980353237) (lf 16980353237)) (node (lf 141303956283625) (lf 13959299094) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 17043571204103) (lf 1135043456478969976) (lf 17043571204103) (lf 17043571204103)) (node (lf 15503909063) (lf 7527082324569524437036) (lf 15503909063) (lf 15503909063)) (node (lf 16443547845) (lf 747687708499165220) (lf 16443547845) (lf 16443547845)) (node (lf 3440925) (lf 134156257230956) (lf 3440925) (lf 3440925))) (node (node (lf 1466531) (lf 7896071233846752313360) (lf 1466531) (lf 1466531)) (node (lf 14027382927) (lf 900815591442022446) (lf 14027382927) (lf 14027382927)) (node (lf 110016824881924623630630988) (lf 1130537660177088582) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3309929)) (node (node (lf 130303739125925) (lf 783713205037154334) (lf 130303739125925) (lf 130303739125925)) (node (lf 134705007206597) (lf 1008906380545622070) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880243) (lf 1107993268392067080) (lf 16577880243) (lf 16577880243)) (lf 774711505823563816))) (node (node (node (lf 1105927) (lf 1008911880586788928) (lf 1105927) (lf 1105927)) (node (lf 16980091053) (lf 7379508369780556333096) (lf 16980091053) (lf 16980091053)) (node (lf 193520556818524) (lf 16844783624) (lf 193520556818524) (lf 193520556818524)) (node (lf 141304224653501) (lf 127554355527716) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6420178585566483398790) (lf 9297870661063897497616) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12101532530700077006856) (lf 9150449846254446313516) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15638257863) (lf 1130537658029604902) (lf 15638257863) (lf 15638257863)) (node (lf 3457325) (lf 8560226106682844512324) (lf 3457325) (lf 3457325))) (node (node (lf 8412526037914533249156) (lf 954842294296150032) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1712209) (lf 7084369478396991160372) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 140754334580840) (lf 130307497500845) (lf 130307497500845)) (lf 3416479)) (node (node (lf 130853629149350) (lf 9150404802561591132190) (lf 130853629149350) (lf 130853629149350)) (node (lf 1843415) (lf 8265096213702441074752) (lf 1843415) (lf 1843415)) (node (lf 139104933028021) (lf 78074720927756) (lf 139104933028021) (lf 139104933028021)) (lf 1134999476013858856))) (node (node (node (lf 9740205152082650513412) (lf 1008916280780783688) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 581699) (lf 819747499614322728) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 16845471756) (lf 1892581) (lf 1892581)) (node (lf 1157563659344150720) (lf 17181229094) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1543675923) (lf 7379472327789397770256) (lf 1543675923) (lf 1543675923)) (node (lf 1663115) (lf 8265105209906579554348) (lf 1663115) (lf 1663115)) (node (lf 108807751488355205353373736) (lf 16846274670) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3342661) (lf 9003056057440805912656) (lf 3342661) (lf 3342661))) (node (node (lf 8486322021408760414342) (lf 7084306415907579953182) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027432137) (lf 900818889976905780) (lf 14027432137) (lf 14027432137)) (node (lf 16040911023) (lf 78069083783176) (lf 16040911023) (lf 16040911023)) (lf 878300893047848976)) (node (node (lf 1387172460663054372) (lf 9150485867354883948574) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 778315) (lf 9150503904843137646664) (lf 778315) (lf 778315)) (node (lf 69827109511223) (lf 936825693676175372) (lf 69827109511223) (lf 69827109511223)) (lf 1008913530458210348)))) (node (node (node (node (lf 1138821) (lf 1008905279020367907) (lf 1138821) (lf 1138821)) (node (lf 35737953558581) (lf 8855446048566051340318) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321741) (lf 1008918475173527628) (lf 6510321741) (lf 6510321741)) (node (lf 66528306077753) (lf 11006148628) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 95117487743115) (lf 117660831432790) (lf 95117487743115) (lf 95117487743115)) (node (lf 8412670172896167502018) (lf 8855446054063609479208) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852630117) (lf 138004279394324) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 127556637229126) (lf 3293449) (lf 3293449))) (node (node (lf 15100797073) (lf 810727106220032016) (lf 15100797073) (lf 15100797073)) (node (lf 130305886822541) (lf 819750798149206062) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 1130517868833275972) (lf 7449976939) (lf 7449976939)) (lf 3318163)) (node (node (lf 11745468587) (lf 774706005782396958) (lf 11745468587) (lf 11745468587)) (node (lf 8929188018558074372242) (lf 8265042165009354391606) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9445818464107210014928) (lf 16375513096) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 878307491057238046))) (node (node (node (lf 1409359877) (lf 100066497904694) (lf 1409359877) (lf 1409359877)) (node (lf 1466539) (lf 9297933724652820332584) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 9298240000213807661152) (lf 6510338135) (lf 6510338135)) (node (lf 2072827) (lf 1044942872669356054) (lf 2072827) (lf 2072827))) (node (node (lf 9731956875) (lf 6346391609265000529936) (lf 9731956875) (lf 9731956875)) (node (lf 1646665) (lf 7084369473998944649260) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 137999715598372) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 1044942872669356088) (lf 3178789) (lf 3178789))) (node (node (lf 88255274414891845003001860) (lf 7527172381168909221904) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16040681671) (lf 918829989951537198) (lf 16040681671) (lf 16040681671)) (node (lf 132507057873069) (lf 1130531063778312272) (lf 132507057873069) (lf 132507057873069)) (lf 3408241)) (node (node (lf 846771849111306380) (lf 7527082316872943042590) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12618104422856248672326) (lf 1135007170112225334) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727597867093) (lf 1098987168514752520) (lf 68727597867093) (lf 68727597867093)) (lf 878307491728326696))) (node (node (node (lf 4764803079) (lf 1080971125838446656) (lf 4764803079) (lf 4764803079)) (node (lf 1040449) (lf 8855247895680004816936) (lf 1040449) (lf 1040449)) (node (lf 1843423) (lf 138001997414408) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345000124) (lf 135250937036836) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 44531361898505) (lf 6715371526736136437776) (lf 44531361898505) (lf 44531361898505)) (node (lf 14027399367) (lf 7896107278036934131756) (lf 14027399367) (lf 14027399367)) (node (lf 16040911015) (lf 2056248) (lf 16040911015) (lf 16040911015)) (node (lf 3178809) (lf 9076843027138708570180) (lf 3178809) (lf 3178809))) (node (node (lf 88859811084653856798556166) (lf 9298167898639304491024) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62128917192781) (lf 819754096684089396) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855504637150434525356) (lf 1130538762775740532) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3539325)) (node (node (lf 12282405043) (lf 7527136360068471586846) (lf 12282405043) (lf 12282405043)) (node (lf 15101239497) (lf 9150548936441364922432) (lf 15101239497) (lf 15101239497)) (node (lf 139104664461493) (lf 140746883760140) (lf 139104664461493) (lf 139104664461493)) (lf 783720904101576748))) (node (node (node (lf 9597722763) (lf 954875284275494988) (lf 9597722763) (lf 9597722763)) (node (lf 1630403) (lf 7822320299542938452008) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 936833944040112140) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 1153049059096592422) (lf 3162371) (lf 3162371))) (node (node (lf 5704687637) (lf 6715398548333900709904) (lf 5704687637) (lf 5704687637)) (node (lf 44535388872717) (lf 8855446056262632734764) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915945) (lf 16846340214) (lf 136904835915945) (lf 136904835915945)) (node (lf 3260743) (lf 1153055658985029712) (lf 3260743) (lf 3260743))) (node (node (lf 22542605918217) (lf 8264898036627138740254) (lf 22542605918217) (lf 22542605918217)) (node (lf 16174948553) (lf 8265096207105371308084) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946257) (lf 108856348950536) (lf 62129856946257) (lf 62129856946257)) (lf 918841536031588368)) (node (node (lf 1098981675319574692) (lf 7896125284738862252062) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810643) (lf 8855446071655795523656) (lf 1810643) (lf 1810643)) (node (lf 113038991888536552793096246) (lf 1153029266142167052) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 1135001675037114412)))) (node (node (node (node (lf 1138823) (lf 1116991674574110772) (lf 1138823) (lf 1138823)) (node (lf 66524816023607) (lf 9150666011339979096094) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369941) (lf 1135019264740130892) (lf 8389369941) (lf 8389369941)) (node (lf 1693419988264484920) (lf 16375513108) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 112711552835717) (lf 1117015865977405536) (lf 112711552835717) (lf 112711552835717)) (node (lf 8412670172895966150788) (lf 1116985075021316136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 1269782) (lf 6778560549) (lf 6778560549)) (node (lf 3408145) (lf 130855843250256) (lf 3408145) (lf 3408145))) (node (node (lf 15101075601) (lf 8264961079325340647440) (lf 15101075601) (lf 15101075601)) (node (lf 8707854109071898132620) (lf 7896071250339426730030) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943787) (lf 1098986071620747332) (lf 16040943787) (lf 16040943787)) (lf 3473761)) (node (node (lf 15772016811) (lf 7379481342685233922078) (lf 15772016811) (lf 15772016811)) (node (lf 12544308438262509879364) (lf 8265096208204882935862) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1153054011731804368) (lf 114354578456584) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 1008895937332641822))) (node (node (node (lf 4630618117) (lf 918839888039215168) (lf 4630618117) (lf 4630618117)) (node (lf 2056363) (lf 7379481348182792060968) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 1135030259856408672) (lf 6376054815) (lf 6376054815)) (node (lf 1711436585663037532) (lf 140753058463766) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 11745239183) (lf 7084261372214724771856) (lf 11745239183) (lf 11745239183)) (node (lf 57729796874311) (lf 9150404810258172526636) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 16845684774) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 140753058463800) (lf 3326245) (lf 3326245))) (node (node (lf 99517145063557) (lf 900799098767605776) (lf 99517145063557) (lf 99517145063557)) (node (lf 16040648847) (lf 9298122879135705120814) (lf 16040648847) (lf 16040648847)) (node (lf 139104396091621) (lf 140751448268880) (lf 139104396091621) (lf 139104396091621)) (lf 3252619)) (node (node (lf 8707709974640019669132) (lf 9150395795362336374814) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16577650887) (lf 8855337980866691924032) (lf 16577650887) (lf 16577650887)) (node (lf 112434528969722038816768052) (lf 1098992666072973320) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 918826693899681832))) (node (node (node (lf 11208351879) (lf 1135012670153392192) (lf 11208351879) (lf 11208351879)) (node (lf 385055) (lf 7084369471799921393704) (lf 385055) (lf 385055)) (node (lf 17248821457) (lf 138004279394312) (lf 17248821457) (lf 17248821457)) (node (lf 141304224751857) (lf 1098968476816965668) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1225023080250851340) (lf 7822176171160722800656) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 15638012101) (lf 7896125292435443646508) (lf 15638012101) (lf 15638012101)) (node (lf 1908841) (lf 16845946950) (lf 1908841) (lf 1908841)) (node (lf 3506497) (lf 1153056757691367492) (lf 3506497) (lf 3506497))) (node (node (lf 127005338443943) (lf 1080943083862753296) (lf 127005338443943) (lf 127005338443943)) (node (lf 53331750363153) (lf 8265006135112823734324) (lf 53331750363153) (lf 53331750363153)) (node (lf 1957999) (lf 140754334695542) (lf 1957999) (lf 1957999)) (lf 3441023)) (node (node (lf 16308953267) (lf 8855301933377975222302) (lf 16308953267) (lf 16308953267)) (node (lf 1745097) (lf 9150593972437638709312) (lf 1745097) (lf 1745097)) (node (lf 9298276040563618513076) (lf 9395699724) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 864785697394393132))) (node (node (node (lf 13624270987) (lf 1080976073842098252) (lf 13624270987) (lf 13624270987)) (node (lf 46734412161093) (lf 9298059825442386935848) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 1130537656284774412) (lf 1892515) (lf 1892515)) (node (lf 3260675) (lf 15570108472) (lf 3260675) (lf 3260675))) (node (node (lf 1302683) (lf 7822203192758487072784) (lf 1302683) (lf 1302683)) (node (lf 100344237589254090412032012) (lf 1080958477025542188) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835899561) (lf 138001863180344) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391821) (lf 1153056760912593012) (lf 3391821) (lf 3391821))) (node (node (lf 57727112241161) (lf 6420241643651337650206) (lf 57727112241161) (lf 57727112241161)) (node (lf 132505178579145) (lf 1008905281033994292) (lf 132505178579145) (lf 132505178579145)) (node (lf 1657386792662171728) (lf 90163711868936) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 1116982327450206224)) (node (node (lf 134153036538020) (lf 9298077834343338311710) (lf 134153036538020) (lf 134153036538020)) (node (lf 1827027) (lf 9298239987019668127816) (lf 1827027) (lf 1827027)) (node (lf 135805995245751) (lf 1153056753933271052) (lf 135805995245751) (lf 135805995245751)) (lf 918841538044854318)))) (node (node (node (node (lf 1204363) (lf 878307492667850806) (lf 1204363) (lf 1204363)) (node (lf 66524279119913) (lf 1116979577463177246) (lf 66524279119913) (lf 66524279119913)) (node (lf 1024093) (lf 1117009264277127252) (lf 1024093) (lf 1024093)) (node (lf 16712130805) (lf 11140382742) (lf 16712130805) (lf 16712130805))) (node (node (lf 918828891648401546) (lf 123153758814275) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 98531217821732469624815622) (lf 8264925065921484406828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 138004279394326) (lf 15638241445) (lf 15638241445)) (node (lf 3277077) (lf 129757942218856) (lf 3277077) (lf 3277077))) (node (node (lf 319523) (lf 819734305474789392) (lf 319523) (lf 319523)) (node (lf 16040730827) (lf 9298023799943902789678) (lf 16040730827) (lf 16040730827)) (node (lf 68727060930637) (lf 140754334285892) (lf 68727060930637) (lf 68727060930637)) (lf 3162467)) (node (node (lf 164929764360204) (lf 8264925058224903012382) (lf 164929764360204) (lf 164929764360204)) (node (lf 134704470319301) (lf 963870384271835190) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896691) (lf 891820483057057800) (lf 16577896691) (lf 16577896691)) (lf 1116999920575774750))) (node (node (node (lf 11074117765) (lf 954870336271843392) (lf 11074117765) (lf 11074117765)) (node (lf 12953559213) (lf 9297942731852075089960) (lf 12953559213) (lf 12953559213)) (node (lf 1826975) (lf 137999849668616) (lf 1826975) (lf 1826975)) (node (lf 1711436585663037532) (lf 11006312484) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 96217938911367) (lf 7895918111459421437968) (lf 96217938911367) (lf 96217938911367)) (node (lf 44535120437257) (lf 7527136367765052981292) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798631) (lf 1130512369261789222) (lf 7986798631) (lf 7986798631)) (node (lf 3260711) (lf 8560181070686570725444) (lf 3260711) (lf 3260711))) (node (node (lf 125906229436549) (lf 9298077826646756917264) (lf 125906229436549) (lf 125906229436549)) (node (lf 1071971074081079438) (lf 1008901982499110958) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 139104396091565) (lf 1130537662458789992) (lf 139104396091565) (lf 139104396091565)) (lf 3449251)) (node (node (lf 96218744414351) (lf 7379517371482252951582) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430150857) (lf 7822338327135587500096) (lf 14430150857) (lf 14430150857)) (node (lf 139104664576181) (lf 1099005860212703240) (lf 139104664576181) (lf 139104664576181)) (lf 1008898686447255592))) (node (node (node (lf 40134926016521) (lf 107215269642304) (lf 40134926016521) (lf 40134926016521)) (node (lf 21475369016) (lf 7896026211044618059816) (lf 21475369016) (lf 21475369016)) (node (lf 843877) (lf 138005219033096) (lf 843877) (lf 843877)) (node (lf 141304224555201) (lf 114360350015526) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 114908697059469) (lf 756683910691487760) (lf 114908697059469) (lf 114908697059469)) (node (lf 1679563) (lf 918828890439909420) (lf 1679563) (lf 1679563)) (node (lf 66527500509225) (lf 16846225512) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195205) (lf 1153035867104346182) (lf 3195205) (lf 3195205))) (node (node (lf 127005875364007) (lf 6346436652957855711262) (lf 127005875364007) (lf 127005875364007)) (node (lf 12396716465226405969936) (lf 864790092957876276) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175194343) (lf 891789696731021320) (lf 16175194343) (lf 16175194343)) (lf 774708755769425936)) (node (node (lf 31339638464533) (lf 7527172388865490616350) (lf 31339638464533) (lf 31339638464533)) (node (lf 2040009) (lf 9298276011418640646208) (lf 2040009) (lf 2040009)) (node (lf 2023543) (lf 129751768203276) (lf 2023543) (lf 2023543)) (lf 918828892922937388))) (node (node (node (lf 1140957195) (lf 963886881576763476) (lf 1140957195) (lf 1140957195)) (node (lf 97926681115943859833552900) (lf 8855355982071061905448) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 10403037198) (lf 1990851) (lf 1990851)) (node (lf 3449251) (lf 16509747256) (lf 3449251) (lf 3449251))) (node (node (lf 19059671060) (lf 783705508455759888) (lf 19059671060) (lf 19059671060)) (node (lf 121510062301381) (lf 8264952088618760306734) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789159081) (lf 138004682096696) (lf 132506789159081) (lf 132506789159081)) (lf 3244369)) (node (node (lf 57728185999369) (lf 7379472335485979164702) (lf 57728185999369) (lf 57728185999369)) (node (lf 132505178546321) (lf 7379562420672666271798) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192107217) (lf 891803990382395400) (lf 132507192107217) (lf 132507192107217)) (lf 1135014318145765392)) (node (node (lf 65424767508503) (lf 9150539910550412492830) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728715) (lf 9298113888429124780108) (lf 1728715) (lf 1728715)) (node (lf 1117028513516011702) (lf 114358739402766) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 107214061682734))))) (node (node (node (node (node (lf 90119) (lf 918841538447507508) (lf 90119) (lf 90119)) (node (lf 16510279858) (lf 9150548917749667250206) (lf 16510279858) (lf 16510279858)) (node (lf 9224371956932425629850) (lf 8855446073854818779212) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440393833) (lf 1153029266276384782) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 42334217707533) (lf 116561319805012) (lf 42334217707533) (lf 42334217707533)) (node (lf 125908377247941) (lf 9298113868637915480104) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 2056212) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 129755526299716) (lf 3211529) (lf 3211529))) (node (node (lf 1302673) (lf 8855247882485865283600) (lf 1302673) (lf 1302673)) (node (lf 130306155323533) (lf 7896026214343152943150) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150634525732254580904) (lf 891820488761327684) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3359067)) (node (node (lf 127554691580068) (lf 8855211861385427648542) (lf 127554691580068) (lf 127554691580068)) (node (lf 14295916691) (lf 9150449851752004452406) (lf 14295916691) (lf 14295916691)) (node (lf 132507057856721) (lf 13288128520) (lf 132507057856721) (lf 132507057856721)) (lf 774708756708950046))) (node (node (node (lf 7158066364012550996100) (lf 1116992774085738550) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1548459) (lf 7379472340983537303592) (lf 1548459) (lf 1548459)) (node (lf 16980353229) (lf 1080981566769725526) (lf 16980353229) (lf 16980353229)) (node (lf 17249018101) (lf 15570108438) (lf 17249018101) (lf 17249018101))) (node (node (lf 25840603766799) (lf 136352529105016) (lf 25840603766799) (lf 25840603766799)) (node (lf 14430036103) (lf 8264952087519248678956) (lf 14430036103) (lf 14430036103)) (node (lf 16443547813) (lf 1130494776941264932) (lf 16443547813) (lf 16443547813)) (node (lf 3473693) (lf 17181802604) (lf 3473693) (lf 3473693))) (node (node (lf 1351717) (lf 8265006115321614434320) (lf 1351717) (lf 1351717)) (node (lf 16040845521) (lf 7822338317239982850094) (lf 16040845521) (lf 16040845521)) (node (lf 110016382146554406048989228) (lf 1130538759688732742) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3178861)) (node (node (lf 103915460010125) (lf 6715425577628246376478) (lf 103915460010125) (lf 103915460010125)) (node (lf 1098999269653364932) (lf 9150666024534118629430) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16309182643) (lf 140750642249736) (lf 16309182643) (lf 16309182643)) (lf 783718705078321192))) (node (node (node (lf 1006706695) (lf 1008911876090257472) (lf 1006706695) (lf 1006706695)) (node (lf 532535) (lf 7527082322370501181480) (lf 532535) (lf 532535)) (node (lf 1585320401457348688) (lf 107762541953032) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 139104664527037) (lf 129753378816036) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1187857) (lf 711647914417700880) (lf 1187857) (lf 1187857)) (node (lf 114912455614661) (lf 9298023798844391161900) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 1130538757541249062) (lf 15638257831) (lf 15638257831)) (node (lf 3506477) (lf 9002947964452679057476) (lf 3506477) (lf 3506477))) (node (node (lf 8412526040113556504708) (lf 963849493550907408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 53331750395977) (lf 7379517383576880857140) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127393965) (lf 1130537662727225452) (lf 139104127393965) (lf 139104127393965)) (lf 3441021)) (node (node (lf 130853629149326) (lf 9297978755151535980574) (lf 130853629149326) (lf 130853629149326)) (node (lf 16711868617) (lf 9150539929242110165056) (lf 16711868617) (lf 16711868617)) (node (lf 136905641205941) (lf 639588116658765836) (lf 136905641205941) (lf 136905641205941)) (lf 1135014319756378152))) (node (node (node (lf 9740205152083120300038) (lf 1117002671837872200) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 614467) (lf 8265006128515753967656) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 85221546852364) (lf 1925349) (lf 1925349)) (node (lf 1157563658807279808) (lf 1062940778772758566) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 115460667555987) (lf 7527046280379342618640) (lf 115460667555987) (lf 115460667555987)) (node (lf 1679437) (lf 8855401020266358947884) (lf 1679437) (lf 1679437)) (node (lf 132506789404873) (lf 16375832692) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162439) (lf 9076843033735778336848) (lf 3162439) (lf 3162439))) (node (node (lf 8486322024707295297670) (lf 7379454321087469649950) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101206733) (lf 7822338320538517733428) (lf 15101206733) (lf 15101206733)) (node (lf 1080995317913796782) (lf 91262015422472) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 864780748316999696)) (node (node (lf 1387172460663054356) (lf 9298059819944828796958) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 680011) (lf 9298077857433082495048) (lf 680011) (lf 680011)) (node (lf 66528440148023) (lf 140746884055052) (lf 66528440148023) (lf 66528440148023)) (lf 1080971124496269356)))) (node (node (node (node (lf 1204357) (lf 1008913530995081268) (lf 1204357) (lf 1204357)) (node (lf 31339772813353) (lf 9150593953745941037086) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389402717) (lf 9150666036628746534988) (lf 8389402717) (lf 8389402717)) (node (lf 1693419988264583272) (lf 458772) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 112711552835723) (lf 1080987066810892384) (lf 112711552835723) (lf 112711552835723)) (node (lf 7822338331541218279556) (lf 9150593959243499175976) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 138005084798996) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 129755660517446) (lf 3326217) (lf 3326217))) (node (node (lf 1581201) (lf 7084369458605781860368) (lf 1581201) (lf 1581201)) (node (lf 8707854109071898132676) (lf 7379562416274619760686) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 1044942876092203076) (lf 16040960235) (lf 16040960235)) (lf 3375457)) (node (node (lf 11611234443) (lf 6641611579735509680158) (lf 11611234443) (lf 11611234443)) (node (lf 1744981) (lf 9150485880549023481910) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837160) (lf 16509747208) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 900827138461597726))) (node (node (node (lf 2483101701) (lf 107214598553654) (lf 2483101701) (lf 2483101701)) (node (lf 1466523) (lf 774711503340535848) (lf 1466523) (lf 1466523)) (node (lf 8523620447) (lf 1080987064327864416) (lf 8523620447) (lf 8523620447)) (node (lf 2056435) (lf 1044949469739221014) (lf 2056435) (lf 2056435))) (node (node (lf 96216999387271) (lf 6420178585559972954128) (lf 96216999387271) (lf 96216999387271)) (node (lf 44535120453701) (lf 7822239236948668891180) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 1130511269615927332) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 140750642249784) (lf 3195173) (lf 3195173))) (node (node (lf 99517413531813) (lf 7822320286348798918672) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624729743) (lf 8265096203806836424750) (lf 13624729743) (lf 13624729743)) (node (lf 139104127639757) (lf 1130533262801600592) (lf 139104127639757) (lf 139104127639757)) (lf 3457393)) (node (node (lf 1062952877763674276) (lf 7822230222052832739358) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14430134471) (lf 7527172407557188288576) (lf 14430134471) (lf 14430134471)) (node (lf 68727597867061) (lf 1107994367903711240) (lf 68727597867061) (lf 68727597867061)) (lf 900812295390167080))) (node (node (node (lf 2617434119) (lf 1116998271643877440) (lf 2617434119) (lf 2617434119)) (node (lf 450607) (lf 9150395800859894513704) (lf 450607) (lf 450607)) (node (lf 15101321425) (lf 114359611817992) (lf 15101321425) (lf 15101321425)) (node (lf 9445872513899808129212) (lf 17181212708) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 44531361882121) (lf 7084306408210998558736) (lf 44531361882121) (lf 44531361882121)) (node (lf 15638012103) (lf 8265042159511796252716) (lf 15638012103) (lf 15638012103)) (node (lf 16577781959) (lf 13154607172) (lf 16577781959) (lf 16577781959)) (node (lf 3309881) (lf 1153049061109858372) (lf 3309881) (lf 3309881))) (node (node (lf 88859811120682653817520134) (lf 1008885489824694288) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 53331750395921) (lf 7379562419573154644020) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007368015970476) (lf 140753864188020) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3359103)) (node (node (lf 12148170899) (lf 7822284265248361283614) (lf 12148170899) (lf 12148170899)) (node (lf 16711950549) (lf 9298122889031309770816) (lf 16711950549) (lf 16711950549)) (node (lf 139104664330421) (lf 90169349013516) (lf 139104664330421) (lf 139104664330421)) (lf 878297596391964716))) (node (node (node (lf 11476770955) (lf 963882483530252364) (lf 11476770955) (lf 11476770955)) (node (lf 1663171) (lf 8265042157312772997160) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1130517865075179532) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 13153894456) (lf 3187075) (lf 3187075))) (node (node (lf 10182981059645083369476) (lf 7084333429808762830864) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 59928820162573) (lf 9150593961442522431532) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108608430249) (lf 2097307) (lf 128108608430249) (lf 128108608430249)) (node (lf 3293511) (lf 1153056758496673872) (lf 3293511) (lf 3293511))) (node (node (lf 57727112241189) (lf 9150341752166807830558) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027399313) (lf 954862085505450036) (lf 14027399313) (lf 14027399313)) (node (lf 62129856913489) (lf 114354578178056) (lf 62129856913489) (lf 62129856913489)) (lf 954870333050617872)) (node (node (lf 134153036538034) (lf 8265060166213724373022) (lf 134153036538034) (lf 134153036538034)) (node (lf 1810635) (lf 9150593976835685220424) (lf 1810635) (lf 1810635)) (node (lf 136905775538359) (lf 9076734909961325903884) (lf 136905775538359) (lf 136905775538359)) (lf 107213927465004)))) (node (node (node (node (lf 1204359) (lf 1135006073083625524) (lf 1204359) (lf 1204359)) (node (lf 66524279136297) (lf 9298239963929923944478) (lf 66524279136297) (lf 66524279136297)) (node (lf 761941) (lf 9150593983432754987092) (lf 761941) (lf 761941)) (node (lf 1693419988130267192) (lf 140750642249748) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 774698310208405636) (lf 1135030262339436640) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1630279) (lf 1134999473530830888) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 2056214) (lf 15906709733) (lf 15906709733)) (node (lf 3457297) (lf 134154378182736) (lf 3457297) (lf 3457297))) (node (node (lf 123158188507280) (lf 8855256889685120040976) (lf 123158188507280) (lf 123158188507280)) (node (lf 8707854107422429315212) (lf 8265006131814288850990) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023324234301610) (lf 1130537660042870852) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490145)) (node (node (lf 8633859947400709554314) (lf 7527055295275178770462) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12544308438262509879316) (lf 9298113876334496874550) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153054011597586640) (lf 127550328602632) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 1008893184392585246))) (node (node (node (lf 2483200005) (lf 918841539252813888) (lf 2483200005) (lf 2483200005)) (node (lf 2056347) (lf 7822203205952626606120) (lf 2056347) (lf 2056347)) (node (lf 1843423) (lf 1135043453995942008) (lf 1843423) (lf 1843423)) (node (lf 208915598835820) (lf 91270471270436) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 96217938911371) (lf 7379409277394614468624) (lf 96217938911371) (lf 96217938911371)) (node (lf 44535120453641) (lf 9297978762848117375020) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927751) (lf 91269867438118) (lf 7449927751) (lf 7449927751)) (node (lf 3162407) (lf 140753863868472) (lf 3162407) (lf 3162407))) (node (node (lf 125906229469349) (lf 8265060158517142978576) (lf 125906229469349) (lf 125906229469349)) (node (lf 16040845455) (lf 963865986225324078) (lf 16040845455) (lf 16040845455)) (node (lf 132507057823949) (lf 140754334384208) (lf 132507057823949) (lf 132507057823949)) (lf 3342711)) (node (node (lf 1062952877763625100) (lf 9297969747952281223198) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 135804116164807) (lf 9150485886046581620800) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028083) (lf 1107999865461932040) (lf 139104933028083) (lf 139104933028083)) (lf 918841537642201128))) (node (node (node (lf 13355835527) (lf 1135014321366990912) (lf 13355835527) (lf 13355835527)) (node (lf 1040431) (lf 7379517376979811090472) (lf 1040431) (lf 1040431)) (node (lf 1843409) (lf 138004682096648) (lf 1843409) (lf 1843409)) (node (lf 141304224751809) (lf 140748494667812) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1225023080250851336) (lf 8264898028930557345808) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 15638077641) (lf 8265060173910305767468) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642313) (lf 13959913552) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522881) (lf 8560226107782356140102) (lf 3522881) (lf 3522881))) (node (node (lf 100616656707719) (lf 9298275985030361579536) (lf 100616656707719) (lf 100616656707719)) (node (lf 62127843385361) (lf 8855301945472603127860) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826572574767) (lf 9395339272) (lf 69826572574767) (lf 69826572574767)) (lf 94568939282476)) (node (node (lf 16308920467) (lf 9150449838557864919070) (lf 16308920467) (lf 16308920467)) (node (lf 2040021) (lf 9298167925027583557696) (lf 2040021) (lf 2040021)) (node (lf 9298276040563618382004) (lf 107761535320076) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 878307491996762156))) (node (node (node (lf 13624500363) (lf 1117004870861127756) (lf 13624500363) (lf 13624500363)) (node (lf 97926090784102505085681668) (lf 900812292907139112) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990891) (lf 140747891376140) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 15838576696) (lf 3293443) (lf 3293443))) (node (node (lf 1269907) (lf 7895990169053459496976) (lf 1269907) (lf 1269907)) (node (lf 100344827939109294114947084) (lf 1116987274044571692) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108474212521) (lf 138001997414456) (lf 128108474212521) (lf 128108474212521)) (lf 3490125)) (node (node (lf 31338833158153) (lf 6641602572536254922782) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912724066449) (lf 1080962875072053300) (lf 114912724066449) (lf 114912724066449)) (node (lf 1657386792527921232) (lf 1062939679260966920) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 1116999919636250640)) (node (node (lf 1499191) (lf 918821193858514974) (lf 1499191) (lf 1499191)) (node (lf 1827019) (lf 1080973870188331080) (lf 1827019) (lf 1827019)) (node (lf 135805189939383) (lf 9529638926) (lf 135805189939383) (lf 135805189939383)) (lf 963877534318641198)))) (node (node (node (node (lf 1335435) (lf 900827140072210486) (lf 1335435) (lf 1335435)) (node (lf 66524816023593) (lf 1134993975972691998) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101305037) (lf 1135023662786642004) (lf 15101305037) (lf 15101305037)) (node (lf 141303956300009) (lf 891803990382395414) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 918828891447050372) (lf 123158389571680) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12027736550504384708614) (lf 9150368781461153497132) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443613413) (lf 138004547862550) (lf 16443613413) (lf 16443613413)) (node (lf 3277079) (lf 130857453863016) (lf 3277079) (lf 3277079))) (node (node (lf 1351843) (lf 7379562399781945344016) (lf 1351843) (lf 1351843)) (node (lf 14027415695) (lf 864786794422992942) (lf 14027415695) (lf 14027415695)) (node (lf 68727060930605) (lf 1130517868967493702) (lf 68727060930605) (lf 68727060930605)) (lf 3309923)) (node (node (lf 164933992292364) (lf 8855220868584682405918) (lf 164933992292364) (lf 164933992292364)) (node (lf 14832804037) (lf 8855446061760190873654) (lf 14832804037) (lf 14832804037)) (node (lf 16443662547) (lf 936856480001851400) (lf 16443662547) (lf 16443662547)) (lf 1135014319085289502))) (node (node (node (lf 13221601413) (lf 963875884313002048) (lf 13221601413) (lf 13221601413)) (node (lf 16980123837) (lf 783718702595293224) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 1269768) (lf 1843297) (lf 1843297)) (node (lf 141304224719085) (lf 107763145932836) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10671480967) (lf 8264852992934283558928) (lf 10671480967) (lf 10671480967)) (node (lf 57729259970569) (lf 7822284272944942678060) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 1044926383417786406) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 9002902928456405270596) (lf 3309863) (lf 3309863))) (node (node (lf 6641602578041397330052) (lf 918813497277120528) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1071978771065159822) (lf 1080959576537169966) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507057627309) (lf 1108013062084804712) (lf 132507057627309) (lf 132507057627309)) (lf 3187075)) (node (node (lf 131403384971407) (lf 7527091324072197799966) (lf 131403384971407) (lf 131403384971407)) (node (lf 16711868629) (lf 8265060184905422045248) (lf 16711868629) (lf 16711868629)) (node (lf 134706483601589) (lf 1108013059601661960) (lf 134706483601589) (lf 134706483601589)) (lf 1008913530189774888))) (node (node (node (lf 9740061023700435124228) (lf 918844288233209928) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 17248559293) (lf 8264961092519480180776) (lf 17248559293) (lf 17248559293)) (node (lf 876647) (lf 17181925384) (lf 876647) (lf 876647)) (node (lf 141303956250817) (lf 127554489745446) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 14026940559) (lf 6641602564839673528336) (lf 14026940559) (lf 14026940559)) (node (lf 15772262603) (lf 7896161321232462676012) (lf 15772262603) (lf 15772262603)) (node (lf 108807456308923179341512744) (lf 15838961772) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227973) (lf 9003056051943247773766) (lf 3227973) (lf 3227973))) (node (node (lf 6715398561535624495238) (lf 6420223629252828135454) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12396716473473078755344) (lf 7527172400960118521908) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 132507192058031) (lf 1044912086343319560) (lf 132507192058031) (lf 132507192058031)) (lf 878296495001272336)) (node (node (lf 64325255864357) (lf 7822320294045380313118) (lf 64325255864357) (lf 64325255864357)) (node (lf 1117015867253227720) (lf 1116998269160849472) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 69827109511283) (lf 134149814779916) (lf 69827109511283) (lf 69827109511283)) (lf 918841537910636588))) (node (node (node (lf 3020005387) (lf 1008922877850550356) (lf 3020005387) (lf 3020005387)) (node (lf 117111747322053) (lf 9150503887250951602216) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990819) (lf 16845488142) (lf 1990819) (lf 1990819)) (node (lf 3482023) (lf 2097208) (lf 3482023) (lf 3482023))) (node (node (lf 19059671052) (lf 7084360451406527102992) (lf 19059671052) (lf 19059671052)) (node (lf 130306155323589) (lf 810743598894448686) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835670185) (lf 138005084799032) (lf 136904835670185) (lf 136904835670185)) (lf 3391829)) (node (node (lf 128104447402149) (lf 7527046288075924013086) (lf 128104447402149) (lf 128104447402149)) (node (lf 8855446076609772716176) (lf 7527136373262611120182) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 141303419363561) (lf 1062940778772611080) (lf 141303419363561) (lf 141303419363561)) (lf 79173293203472)) (node (node (lf 65424633159703) (lf 9298113863140357341214) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056403) (lf 954875279644983372) (lf 2056403) (lf 2056403)) (node (lf 9150697582724241866934) (lf 127552879132686) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 819754099167117364))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954862087988478004) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16510279846) (lf 9298122870339612098590) (lf 16510279846) (lf 16510279846)) (node (lf 1810525) (lf 9150593979034708475980) (lf 1810525) (lf 1810525)) (node (lf 66528440393785) (lf 9076734911060837531662) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5167751181) (lf 1008923977362178134) (lf 5167751181) (lf 5167751181)) (node (lf 117111747289221) (lf 9150548923247225389096) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 16844783636) (lf 7047258181) (lf 7047258181)) (node (lf 3227913) (lf 17181474884) (lf 3227913) (lf 3227913))) (node (node (lf 1581215) (lf 9150395787665754980368) (lf 1581215) (lf 1581215)) (node (lf 130306960629957) (lf 8264961095818015064110) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150666052579047833768) (lf 1130512371275055172) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3391835)) (node (node (lf 15570641062) (lf 9150359766565317345310) (lf 15570641062) (lf 15570641062)) (node (lf 16309215443) (lf 9298023804341949300790) (lf 16309215443) (lf 16309215443)) (node (lf 141303419347153) (lf 13959299080) (lf 141303419347153) (lf 141303419347153)) (lf 878296495940796446))) (node (node (node (lf 1089541) (lf 1116999922186387510) (lf 1089541) (lf 1089541)) (node (lf 1548443) (lf 7527046293573482151976) (lf 1548443) (lf 1548443)) (node (lf 1135030266232471756) (lf 1135024762298269782) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 16712114409) (lf 16375513110) (lf 16712114409) (lf 16712114409))) (node (node (lf 9961448974183116652550) (lf 138551552360572) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 15503777927) (lf 9297969755648862617644) (lf 15503777927) (lf 15503777927)) (node (lf 15369543845) (lf 11007123492) (lf 15369543845) (lf 15369543845)) (node (lf 3490077) (lf 135255903092846) (lf 3490077) (lf 3490077))) (node (node (lf 29140078370853) (lf 8855301925681393827856) (lf 29140078370853) (lf 29140078370853)) (node (lf 14966988943) (lf 8855355985369596788782) (lf 14966988943) (lf 14966988943)) (node (lf 139104396091627) (lf 140750777180230) (lf 139104396091627) (lf 139104396091627)) (lf 3244397)) (node (node (lf 130304812884133) (lf 7084360459103108497438) (lf 130304812884133) (lf 130304812884133)) (node (lf 1761367) (lf 9298276005921082507318) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 936857579513495560) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 810740302842593320))) (node (node (node (lf 1543577607) (lf 1008913531800387648) (lf 1543577607) (lf 1543577607)) (node (lf 532527) (lf 7822230227550390878248) (lf 532527) (lf 532527)) (node (lf 193520556818512) (lf 138001863180296) (lf 193520556818512) (lf 193520556818512)) (node (lf 9445872513900345131228) (lf 130852890460196) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 9346855575561) (lf 6346436645261274316816) (lf 9346855575561) (lf 9346855575561)) (node (lf 13490512069) (lf 864785694911365164) (lf 13490512069) (lf 13490512069)) (node (lf 16577847527) (lf 140754334040102) (lf 16577847527) (lf 16577847527)) (node (lf 3391797) (lf 9076734940747651481668) (lf 3391797) (lf 3391797))) (node (node (lf 30239724216359) (lf 8855446040869469945872) (lf 30239724216359) (lf 30239724216359)) (node (lf 62127843418185) (lf 7527091336166825705524) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368016167116) (lf 140754334613612) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3473789)) (node (node (lf 130853629116558) (lf 819742002056183838) (lf 130853629116558) (lf 130853629116558)) (node (lf 1761481) (lf 9298113881832055013440) (lf 1761481) (lf 1761481)) (node (lf 136905641074869) (lf 9395404812) (lf 136905641074869) (lf 136905641074869)) (lf 92369916510248))) (node (node (node (lf 9740205152083120300036) (lf 1135017070347386952) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 680003) (lf 864783495888109608) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 882790748511567884) (lf 1990885) (lf 1990885)) (node (lf 1157561459784024256) (lf 140748628885542) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 3556941843) (lf 9150359758868735950864) (lf 3556941843) (lf 3556941843)) (node (lf 59928551710733) (lf 9150548925446248644652) (lf 59928551710733) (lf 59928551710733)) (node (lf 132506789404841) (lf 16846323828) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211591) (lf 1153049061915164752) (lf 3211591) (lf 3211591))) (node (node (lf 1384489) (lf 7527028273677414498334) (lf 1384489) (lf 1384489)) (node (lf 16174948557) (lf 8265060178308352278580) (lf 16174948557) (lf 16174948557)) (node (lf 1974385) (lf 180232) (lf 1974385) (lf 1974385)) (lf 878307490117713936)) (node (node (lf 134702322573477) (lf 900806795349000222) (lf 134702322573477) (lf 134702322573477)) (node (lf 1558297154291384394) (lf 918844283602698312) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 69826975260727) (lf 8707745985290935238668) (lf 69826975260727) (lf 69826975260727)) (lf 1116987276527599660)))) (node (node (node (node (lf 1335429) (lf 1080962877555081268) (lf 1335429) (lf 1335429)) (node (lf 66524279136309) (lf 9298167906335885885470) (lf 66524279136309) (lf 66524279136309)) (node (lf 794717) (lf 1080976069211586636) (lf 794717) (lf 794717)) (node (lf 13872496543863466164280) (lf 13959299092) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 95117487743109) (lf 1080987068958376032) (lf 95117487743109) (lf 95117487743109)) (node (lf 8412634141899923931268) (lf 9298167911833444024360) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 17181925396) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 127557308317776) (lf 3244301) (lf 3244301))) (node (node (lf 1843345) (lf 7379517363785671557136) (lf 1843345) (lf 1843345)) (node (lf 8117504253868195217548) (lf 7527136368864564609070) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726059) (lf 1130531062973005892) (lf 15906726059) (lf 15906726059)) (lf 3408225)) (node (node (lf 15772000427) (lf 6715398556030482104350) (lf 15772000427) (lf 15772000427)) (node (lf 64327135158293) (lf 8265060179407863906358) (lf 64327135158293) (lf 64327135158293)) (node (lf 1085498367919587536) (lf 2097160) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 918841536971112478))) (node (node (node (lf 4630585349) (lf 900825489529700416) (lf 4630585349) (lf 4630585349)) (node (lf 2056371) (lf 6641611585233067819048) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 9298276029010826690656) (lf 6510338079) (lf 6510338079)) (node (lf 2056427) (lf 1098992666072973334) (lf 2056427) (lf 2056427))) (node (node (lf 9731956871) (lf 6641539514444890226704) (lf 9731956871) (lf 9731956871)) (node (lf 57729259987013) (lf 8264961094718503436332) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986815079) (lf 1130537657895387172) (lf 7986815079) (lf 7986815079)) (node (lf 3227941) (lf 1044949469739221048) (lf 3227941) (lf 3227941))) (node (node (lf 95119098552453) (lf 8855337954478412857360) (lf 95119098552453) (lf 95119098552453)) (node (lf 16040681615) (lf 8855392014166615818286) (lf 16040681615) (lf 16040681615)) (node (lf 139104127639725) (lf 1130537660848177232) (lf 139104127639725) (lf 139104127639725)) (lf 3482023)) (node (node (lf 1062944631225090188) (lf 8264952079822667284510) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16577650899) (lf 7822320312737077985344) (lf 16577650899) (lf 16577650899)) (node (lf 66528305913909) (lf 140750776483848) (lf 66528305913909) (lf 66528305913909)) (lf 900827139132686376))) (node (node (node (lf 4764917767) (lf 1116998268757762112) (lf 4764917767) (lf 4764917767)) (node (lf 450591) (lf 9297969753449839362088) (lf 450591) (lf 450591)) (node (lf 15101305041) (lf 138002668584968) (lf 15101305041) (lf 15101305041)) (node (lf 9335178535360133824700) (lf 1044925280483213348) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1224988445433233416) (lf 7379454313390888255504) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 14027399365) (lf 900814491930394668) (lf 14027399365) (lf 14027399365)) (node (lf 16577781927) (lf 16845930564) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 1153052359644790852) (lf 3350935) (lf 3350935))) (node (node (lf 100617059377319) (lf 9150666003643397701648) (lf 100617059377319) (lf 100617059377319)) (node (lf 62127843418129) (lf 7527136372163099492404) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298226494919463764140) (lf 140754334679156) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3383707)) (node (node (lf 16308936883) (lf 7896071241543333707806) (lf 16308936883) (lf 16308936883)) (node (lf 1843413) (lf 963875881829974080) (lf 1843413) (lf 1843413)) (node (lf 134705544077493) (lf 1153011673955860492) (lf 134705544077493) (lf 134705544077493)) (lf 810742501865848876))) (node (node (node (lf 13624254603) (lf 1008918477656555596) (lf 13624254603) (lf 13624254603)) (node (lf 1728707) (lf 8855337967672552390696) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 1130531059214909452) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 13288128568) (lf 3195139) (lf 3195139))) (node (node (lf 10256777031044682629126) (lf 7379481334988652527632) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 59928551661581) (lf 9298167914032467279916) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789388489) (lf 2097403) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342663) (lf 1153055660595642472) (lf 3342663) (lf 3342663))) (node (node (lf 31338833174537) (lf 9297915704756752678942) (lf 31338833174537) (lf 31338833174537)) (node (lf 16175079633) (lf 9150593965840568942644) (lf 16175079633) (lf 16175079633)) (node (lf 62129722695761) (lf 127550328324104) (lf 62129722695761) (lf 62129722695761)) (lf 1008913528579162128)) (node (node (lf 134152566751396) (lf 8855355976573503766558) (lf 134152566751396) (lf 134152566751396)) (node (lf 2056413) (lf 1008916276150272072) (lf 2056413) (lf 2056413)) (node (lf 136905775440055) (lf 1153035863212032012) (lf 136905775440055) (lf 136905775440055)) (lf 878307492130979886)))) (node (node (node (node (lf 1335431) (lf 107214464335924) (lf 1335431) (lf 1335431)) (node (lf 35737953542185) (lf 1080950780444147742) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369933) (lf 9298167936022699835476) (lf 8389369933) (lf 8389369933)) (node (lf 141303956300021) (lf 140751447654420) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 918813498284261508) (lf 1135030264486920288) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12027664485213765386246) (lf 6715398563727063498796) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443580645) (lf 16844783638) (lf 16443580645) (lf 16443580645)) (node (lf 3522833) (lf 135253889826896) (lf 3522833) (lf 3522833))) (node (node (lf 1335331) (lf 9150404794865009737744) (lf 1335331) (lf 1335331)) (node (lf 8707854109071898083468) (lf 8855301942174068244526) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 1130538759554515012) (lf 1941613) (lf 1941613)) (lf 3514795)) (node (node (lf 1417261) (lf 7822203200455068467230) (lf 1417261) (lf 1417261)) (node (lf 14295916741) (lf 8265105215404137693238) (lf 14295916741) (lf 14295916741)) (node (lf 1990771) (lf 129749620293640) (lf 1990771) (lf 1990771)) (lf 1008913529518686238))) (node (node (node (lf 4630683653) (lf 954868685058244672) (lf 4630683653) (lf 4630683653)) (node (lf 1126003272882405530) (lf 8264925063722461151272) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1827031) (lf 16844505096) (lf 1827031) (lf 1827031)) (node (lf 208915598835804) (lf 8707610890496253411364) (lf 208915598835804) (lf 208915598835804))) (node (node (lf 10671480971) (lf 7526983229984559317008) (lf 10671480971) (lf 10671480971)) (node (lf 57729259986953) (lf 819749698637578284) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 137999849816102) (lf 7449927719) (lf 7449927719)) (node (lf 3211559) (lf 140753998102584) (lf 3211559) (lf 3211559))) (node (node (lf 99517413499013) (lf 8855355968876922372112) (lf 99517413499013) (lf 99517413499013)) (node (lf 1071978771065159878) (lf 8855446057362144362542) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 132507057823917) (lf 1130533264412213352) (lf 132507057823917) (lf 132507057823917)) (lf 3408249)) (node (node (lf 1433647) (lf 810734802801426462) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951430) (lf 9298059838636526469184) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905641320629) (lf 140751447654408) (lf 136905641320629) (lf 136905641320629)) (lf 954870334661230632))) (node (node (node (lf 13356032135) (lf 105564056043584) (lf 13356032135) (lf 13356032135)) (node (lf 1040415) (lf 7527091329569755938856) (lf 1040415) (lf 1040415)) (node (lf 2105569) (lf 138005084798984) (lf 2105569) (lf 2105569)) (node (lf 141304224686305) (lf 1153049058962374692) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1225023080250834952) (lf 9150341744470226436112) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1044949476249747652) (lf 9150503889449974857772) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66528037642281) (lf 16846028880) (lf 66528037642281) (lf 66528037642281)) (node (lf 3547567) (lf 9002947965552190685254) (lf 3547567) (lf 3547567))) (node (node (lf 127005875314855) (lf 1116971880881782800) (lf 127005875314855) (lf 127005875314855)) (node (lf 62128917192721) (lf 9150449850652492824628) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194347) (lf 76969572139016) (lf 16175194347) (lf 16175194347)) (lf 878288798419763216)) (node (node (lf 8929043885775664726162) (lf 9298023791147809767454) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1843401) (lf 1008911878103760960) (lf 1843401) (lf 1843401)) (node (lf 9150688575524852891828) (lf 114358605185036) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 900814494413422636))) (node (node (node (lf 7453250302387237781643) (lf 1135019269370642508) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97926681079912863791333380) (lf 7822338313941447966760) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 140754333827084) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 15972810808) (lf 3350935) (lf 3350935))) (node (node (lf 1269899) (lf 8264925050528321617936) (lf 1269899) (lf 1269899)) (node (lf 114912724082885) (lf 1135001672554086444) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803273) (lf 127553751547960) (lf 136905372803273) (lf 136905372803273)) (lf 3178833)) (node (node (lf 57728185999397) (lf 6715389548831227346974) (lf 57728185999397) (lf 57728185999397)) (node (lf 132506252353741) (lf 1116991672091082804) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107241) (lf 140748494503944) (lf 132507192107241) (lf 132507192107241)) (lf 1134986279256350736)) (node (node (lf 31339772698647) (lf 8265096195010743402526) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056415) (lf 1135017065716875336) (lf 2056415) (lf 2056415)) (node (lf 1117028513516142806) (lf 90169483231246) (lf 1117028513516142806) (lf 1117028513516142806)) (lf 1135014320159031342)))) (node (node (node (node (lf 1597579) (lf 963877534855512118) (lf 1597579) (lf 1597579)) (node (lf 11511056563710617616424) (lf 6420241649148895789096) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 16980386013) (lf 8855446079352376918102) (lf 16980386013) (lf 16980386013)) (node (lf 17249018103) (lf 458774) (lf 17249018103) (lf 17249018103))) (node (node (lf 918828891648401540) (lf 1117024662070427760) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 14430052551) (lf 783720901618548780) (lf 14430052551) (lf 14430052551)) (node (lf 15906676933) (lf 138004682096662) (lf 15906676933) (lf 15906676933)) (node (lf 3293463) (lf 135255500439656) (lf 3293463) (lf 3293463))) (node (node (lf 1368227) (lf 7527136352371890192400) (lf 1368227) (lf 1368227)) (node (lf 14966988999) (lf 7527172397661583638574) (lf 14966988999) (lf 14966988999)) (node (lf 62129722466349) (lf 1044943975603830854) (lf 62129722466349) (lf 62129722466349)) (lf 3178857)) (node (node (lf 1351139264859242508) (lf 9150368773764572102686) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 16443482325) (lf 9150593966940080570422) (lf 16443482325) (lf 16443482325)) (node (lf 16443662515) (lf 1044942872669356040) (lf 16443662515) (lf 16443662515)) (lf 86869874860062))) (node (node (node (lf 13221798021) (lf 963875879145463872) (lf 13221798021) (lf 13221798021)) (node (lf 12685058221) (lf 6715425583125804515368) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348688) (lf 2056200) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224719069) (lf 108862657576996) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11745222791) (lf 8855148803294062952464) (lf 11745222791) (lf 11745222791)) (node (lf 57729796874249) (lf 8265006130714777223212) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 1130531060959739942) (lf 16040927463) (lf 16040927463)) (node (lf 3326247) (lf 9076689904751377694788) (lf 3326247) (lf 3326247))) (node (node (lf 8412526040113757855906) (lf 9150539902853831098384) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1071978771065127054) (lf 1116988373556199470) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 139104127590605) (lf 1130538761970434152) (lf 139104127590605) (lf 139104127590605)) (lf 3219847)) (node (node (lf 131403384938639) (lf 8264961087021922041886) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761493) (lf 8855355995265201438784) (lf 1761493) (lf 1761493)) (node (lf 139104933028069) (lf 140753058463752) (lf 139104933028069) (lf 139104933028069)) (lf 1080956280485314600))) (node (node (node (lf 9740205138888510980100) (lf 954873085252239432) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 17181450428) (lf 9150404808059149271080) (lf 17181450428) (lf 17181450428)) (node (lf 942183) (lf 738675560435449868) (lf 942183) (lf 942183)) (node (lf 141303419248833) (lf 134151559610406) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 14026940557) (lf 6715389541134645952528) (lf 14026940557) (lf 14026940557)) (node (lf 13758980235) (lf 8265096202707324796972) (lf 13758980235) (lf 13758980235)) (node (lf 108807751456828358694338600) (lf 16846258284) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260741) (lf 9076843028238220197958) (lf 3260741) (lf 3260741))) (node (node (lf 8486322024707362447522) (lf 6641584558137745408030) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12396716473473078722576) (lf 8855337974269622157364) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175194287) (lf 140746883694600) (lf 16175194287) (lf 16175194287)) (lf 878297594512916496)) (node (node (lf 64325255864341) (lf 8265042151815214858270) (lf 64325255864341) (lf 64325255864341)) (node (lf 778333) (lf 1135012667670364224) (lf 778333) (lf 778333)) (node (lf 69827109511271) (lf 135249326424076) (lf 69827109511271) (lf 69827109511271)) (lf 954870334929666092))) (node (node (node (lf 5167489035) (lf 1080980471888609364) (lf 5167489035) (lf 5167489035)) (node (lf 125907840344261) (lf 9298077839840896450600) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 1130531059349127182) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3514795) (lf 108864805060676) (lf 3514795) (lf 3514795))) (node (node (lf 156136825323532) (lf 7379508356586416799760) (lf 156136825323532) (lf 156136825323532)) (node (lf 114912724033677) (lf 7084369475098456277038) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579048063176) (lf 138005219033144) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3539285)) (node (node (lf 11342758052) (lf 7822194193255813709854) (lf 11342758052) (lf 11342758052)) (node (lf 5839167571) (lf 7822284278442500816950) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074449) (lf 140748628738056) (lf 132507192074449) (lf 132507192074449)) (lf 107212048416784)) (node (node (lf 135801968418983) (lf 954849990877544478) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728667) (lf 8265105227498765598796) (lf 1728667) (lf 1728667)) (node (lf 1117028512710705334) (lf 134149948997646) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 864790095440904244))))) (node (node (node (node (node (lf 1106053) (lf 954870335466537012) (lf 1106053) (lf 1106053)) (node (lf 135252212596902) (lf 963857190132301854) (lf 135252212596902) (lf 135252212596902)) (node (lf 6510321749) (lf 9298167931624653324364) (lf 6510321749) (lf 6510321749)) (node (lf 66528440295481) (lf 1153035863346249742) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 81000834017446539126980612) (lf 1117010368419266646) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 125907840311429) (lf 963862687690440744) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258149) (lf 138001863180308) (lf 7047258149) (lf 7047258149)) (node (lf 3260681) (lf 114362497499206) (lf 3260681) (lf 3260681))) (node (node (lf 1843359) (lf 9297969740255699828752) (lf 1843359) (lf 1843359)) (node (lf 121509793800333) (lf 9150404811357684154414) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150666052578913616040) (lf 936856485035114564) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3440987)) (node (node (lf 15570641060) (lf 9297933719155262193694) (lf 15570641060) (lf 15570641060)) (node (lf 14430134419) (lf 864791192469504054) (lf 14430134419) (lf 14430134419)) (node (lf 141303419314385) (lf 15570108424) (lf 141303419314385) (lf 141303419314385)) (lf 878297595452440606))) (node (node (node (lf 872488965) (lf 1135007172595253302) (lf 872488965) (lf 872488965)) (node (lf 2056381) (lf 8264916056523206393896) (lf 2056381) (lf 2056381)) (node (lf 1826911) (lf 9150666047623862812768) (lf 1826911) (lf 1826911)) (node (lf 17249018089) (lf 936856480001851414) (lf 17249018089) (lf 17249018089))) (node (node (lf 96216999387275) (lf 6198817656675055681552) (lf 96216999387275) (lf 96216999387275)) (node (lf 8486466154191170060422) (lf 810742499382820908) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041038983332) (lf 16845668388) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522845) (lf 936856480001851448) (lf 3522845) (lf 3522845))) (node (node (lf 88255274378863047984037892) (lf 864770301748576272) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040730767) (lf 9150503890549486485550) (lf 16040730767) (lf 16040730767)) (node (lf 132507057873101) (lf 140754334302278) (lf 132507057873101) (lf 132507057873101)) (lf 3285391)) (node (node (lf 130303739076749) (lf 7379508364282998194206) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426780905495) (lf 1116992771602710582) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 1044943972181000200) (lf 2007157) (lf 2007157)) (lf 864783498371137576))) (node (node (node (lf 2617319431) (lf 1080969474624847936) (lf 2617319431) (lf 2617319431)) (node (lf 532511) (lf 8264952085320225423400) (lf 532511) (lf 532511)) (node (lf 193520556802128) (lf 108862053597192) (lf 193520556802128) (lf 193520556802128)) (node (lf 9445872513900345131196) (lf 134151425392676) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 44531361898509) (lf 6420223621556246741008) (lf 44531361898509) (lf 44531361898509)) (node (lf 128106595147973) (lf 7527172396562072010796) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 1269816) (lf 16040911047) (lf 16040911047)) (node (lf 3424565) (lf 1153035866970128452) (lf 3424565) (lf 3424565))) (node (node (lf 88858040197222780681601030) (lf 9150593946049359642640) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388905489) (lf 8264961099116549947444) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298240007368016167084) (lf 1130538762373087342) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3506557)) (node (node (lf 1071952929991475342) (lf 7379562407478526738462) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 2040023) (lf 954868682575216704) (lf 2040023) (lf 2040023)) (node (lf 139104664461525) (lf 1098955282677137420) (lf 139104664461525) (lf 139104664461525)) (lf 107213659029544))) (node (node (node (lf 1006739467) (lf 109964250038344) (lf 1006739467) (lf 1006739467)) (node (lf 1614019) (lf 7527172394363048755240) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 1130511268005314572) (lf 1876163) (lf 1876163)) (node (lf 9482761497348356702400) (lf 1153035864956862502) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 3556941829) (lf 774698309201002512) (lf 3556941829) (lf 3556941829)) (node (lf 59928820162629) (lf 963864886713696300) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835915977) (lf 16510050422) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227975) (lf 9076897076931306881104) (lf 3227975) (lf 3227975))) (node (node (lf 31338833174565) (lf 7822176178857304195102) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027432081) (lf 918833288486420532) (lf 14027432081) (lf 14027432081)) (node (lf 62129856946281) (lf 107756703105032) (lf 62129856946281) (lf 62129856946281)) (lf 900827137522073616)) (node (node (lf 103366241173668) (lf 7822338308443889827870) (lf 103366241173668) (lf 103366241173668)) (node (lf 1827037) (lf 954873080621727816) (lf 1827037) (lf 1827037)) (node (lf 69826975031351) (lf 9076680866765797359628) (lf 69826975031351) (lf 69826975031351)) (lf 1116999921515298860)))) (node (node (node (node (lf 1597573) (lf 1080971125033140276) (lf 1597573) (lf 1597573)) (node (lf 35737953558569) (lf 1008893186406088734) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241820749) (lf 1117004866230616140) (lf 6241820749) (lf 6241820749)) (node (lf 1693419988264583224) (lf 15838576660) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 112711552868493) (lf 1117015860944044067) (lf 112711552868493) (lf 112711552868493)) (node (lf 8412670170696942895236) (lf 1008898683964227624) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 137999849668630) (lf 7852564549) (lf 7852564549)) (node (lf 3244303) (lf 129756331606096) (lf 3244303) (lf 3244303))) (node (node (lf 1843393) (lf 7527091316375616405520) (lf 1843393) (lf 1843393)) (node (lf 8707800064226900869260) (lf 7822284274044454305838) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943819) (lf 1130533261996294212) (lf 16040943819) (lf 16040943819)) (lf 3440993)) (node (node (lf 11745452171) (lf 7084333437505344225310) (lf 11745452171) (lf 11745452171)) (node (lf 64327135043605) (lf 918834387998048310) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731837136) (lf 107756703383560) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 954870333990141982))) (node (node (node (lf 2483134469) (lf 900827140743299136) (lf 2483134469) (lf 2483134469)) (node (lf 1400987) (lf 7084333443002902364200) (lf 1400987) (lf 1400987)) (node (lf 8523604055) (lf 1117015861346893920) (lf 8523604055) (lf 8523604055)) (node (lf 2072701) (lf 140751447654422) (lf 2072701) (lf 2072701))) (node (node (lf 10671497359) (lf 6715326490739862650896) (lf 10671497359) (lf 10671497359)) (node (lf 40136939708425) (lf 8855256905078282829868) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 11141341222) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 140751447654456) (lf 3309861) (lf 3309861))) (node (node (lf 125905692598437) (lf 9298059812248247402512) (lf 125905692598437) (lf 125905692598437)) (node (lf 14966907023) (lf 954858786970566702) (lf 14966907023) (lf 14966907023)) (node (lf 130307900154029) (lf 1107999867945271376) (lf 130307900154029) (lf 130307900154029)) (lf 3277173)) (node (node (lf 1062952877763674252) (lf 8855247890182446678046) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14967038151) (lf 8265042170506912530496) (lf 14967038151) (lf 14967038151)) (node (lf 68727329169461) (lf 1044949469739221000) (lf 68727329169461) (lf 68727329169461)) (lf 918826688060915747))) (node (node (node (lf 4765048839) (lf 1116999922857476160) (lf 4765048839) (lf 4765048839)) (node (lf 1040439) (lf 810740300359565352) (lf 1040439) (lf 1040439)) (node (lf 1843421) (lf 127553751547912) (lf 1843421) (lf 1843421)) (node (lf 1720444884563640414) (lf 1062939679261130788) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10035389073414974177288) (lf 7527028265980833103888) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 128107132035269) (lf 7822338316140471222316) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 13288824902) (lf 15503777959) (lf 15503777959)) (node (lf 3408193) (lf 1153055658179723332) (lf 3408193) (lf 3408193))) (node (node (lf 96218610196615) (lf 9298239956233342550032) (lf 96218610196615) (lf 96218610196615)) (node (lf 62128917192777) (lf 7822284277342989189172) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007367613317292) (lf 140753998405750) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3408255)) (node (node (lf 12282388627) (lf 8265006123018195828766) (lf 12282388627) (lf 12282388627)) (node (lf 16711852233) (lf 8855446067257749012544) (lf 16711852233) (lf 16711852233)) (node (lf 9298276040563618513108) (lf 91268860657676) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 819749701120606252))) (node (node (node (lf 11476787339) (lf 1008918479804039244) (lf 11476787339) (lf 11476787339)) (node (lf 1613893) (lf 9150485872852442087464) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 1130533258238197772) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 13959299128) (lf 3219847) (lf 3219847))) (node (node (lf 10256777044238822162438) (lf 7527055287578597376016) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 100344827939109294114947140) (lf 1008900882987483180) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789388457) (lf 107762541953080) (lf 132506789388457) (lf 132506789388457)) (node (lf 3457353) (lf 1153056760107286632) (lf 3457353) (lf 3457353))) (node (node (lf 57728185999399) (lf 756691607272882206) (lf 57728185999399) (lf 57728185999399)) (node (lf 16174948497) (lf 9298167918430513791028) (lf 16174948497) (lf 16174948497)) (node (lf 13577312605488510992464) (lf 11006148616) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 1080971122617221136)) (node (node (lf 1098981675319574692) (lf 9150503881753393463326) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810587) (lf 9150666034429723279432) (lf 1810587) (lf 1810587)) (node (lf 136905775308983) (lf 1153055654421626892) (lf 136905775308983) (lf 136905775308983)) (lf 900827139535339566)))) (node (node (node (node (lf 1597575) (lf 864791194952532022) (lf 1597575) (lf 1597575)) (node (lf 66524816023605) (lf 9298275992726942973982) (lf 66524816023605) (lf 66524816023605)) (node (lf 761933) (lf 1008922873220038740) (lf 761933) (lf 761933)) (node (lf 136905775554793) (lf 11006148630) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7527046280383705464964) (lf 123156242088032) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12027736542807803314182) (lf 7084333445201925619756) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638241477) (lf 138001863180310) (lf 15638241477) (lf 15638241477)) (node (lf 3178773) (lf 17181573200) (lf 3178773) (lf 3178773))) (node (node (lf 303139) (lf 9297978747454954586128) (lf 303139) (lf 303139)) (node (lf 14027415751) (lf 9150449847353957941294) (lf 14027415751) (lf 14027415751)) (node (lf 68727060930667) (lf 140750642962500) (lf 68727060930667) (lf 68727060930667)) (lf 3539297)) (node (node (lf 59926403915789) (lf 7895990176750040891422) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443416787) (lf 8855401025763917086774) (lf 16443416787) (lf 16443416787)) (node (lf 7986913395) (lf 17180327944) (lf 7986913395) (lf 7986913395)) (lf 1080971123556745246))) (node (node (node (lf 4630814725) (lf 954868679756505152) (lf 4630814725) (lf 4630814725)) (node (lf 12953559221) (lf 9150368779262130241576) (lf 12953559221) (lf 12953559221)) (node (lf 14967038111) (lf 91269867290632) (lf 14967038111) (lf 14967038111)) (node (lf 208915598770268) (lf 1153012775078117412) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 11745222795) (lf 7822131135164449013776) (lf 11745222795) (lf 11745222795)) (node (lf 57729796874309) (lf 7379562415175108132908) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798663) (lf 1130511269750145062) (lf 7986798663) (lf 7986798663)) (node (lf 3227943) (lf 7674737355146901635140) (lf 3227943) (lf 3227943))) (node (node (lf 125906229502117) (lf 9150503874056812068880) (lf 125906229502117) (lf 125906229502117)) (node (lf 999913480043151502) (lf 9298167915131978907694) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 139104396091597) (lf 1130534363923857512) (lf 139104396091597) (lf 139104396091597)) (lf 3424633)) (node (node (lf 61026049777679) (lf 7084369466302363254814) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101255893) (lf 900825487046672448) (lf 15101255893) (lf 15101255893)) (node (lf 139104664576213) (lf 1062977062656868360) (lf 139104664576213) (lf 139104664576213)) (lf 963877533915988008))) (node (node (node (lf 108862792384647) (lf 105561572532288) (lf 108862792384647) (lf 108862792384647)) (node (lf 1581121) (lf 7822239234749645635624) (lf 1581121) (lf 1581121)) (node (lf 17248821457) (lf 135250333057032) (lf 17248821457) (lf 17248821457)) (node (lf 141304224686273) (lf 11140530214) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 9731956877) (lf 9297915697060171284496) (lf 9731956877) (lf 9731956877)) (node (lf 1663051) (lf 9298077842039919706156) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 15570526312) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178821) (lf 9076734941847163109446) (lf 3178821) (lf 3178821))) (node (node (lf 100617059360903) (lf 1134986279391297552) (lf 100617059360903) (lf 100617059360903)) (node (lf 12396716473473078755400) (lf 9298023803242437673012) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192090799) (lf 882782497342062600) (lf 132507192090799) (lf 132507192090799)) (lf 756694357259911184)) (node (node (lf 1482805) (lf 864777998329970718) (lf 1482805) (lf 1482805)) (node (lf 2040033) (lf 1080969472141819968) (lf 2040033) (lf 2040033)) (node (lf 9298276040562678857908) (lf 127552744914956) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 900827139401121836))) (node (node (node (lf 1155085) (lf 112163273293900) (lf 1155085) (lf 1155085)) (node (lf 97926681115941660810297348) (lf 8265060171711282511912) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 747682759824424974) (lf 1925283) (lf 1925283)) (node (lf 3416479) (lf 16375513144) (lf 3416479) (lf 3416479))) (node (node (lf 156136825323532) (lf 8855220860888101011472) (lf 156136825323532) (lf 156136825323532)) (node (lf 130305886871749) (lf 7084360467899201519662) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803241) (lf 138004279394360) (lf 136905372803241) (lf 136905372803241)) (lf 3211601)) (node (node (lf 57727112224777) (lf 7084324430306089467934) (lf 57727112224777) (lf 57727112224777)) (node (lf 132505178579089) (lf 1135006070600597556) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419363565) (lf 11140382728) (lf 141303419363565) (lf 141303419363565)) (lf 1134996725959720976)) (node (node (lf 65424767508519) (lf 8855392005370522796062) (lf 65424767508519) (lf 65424767508519)) (node (lf 1826971) (lf 8265096220299510841420) (lf 1826971) (lf 1826971)) (node (lf 1117028513516142774) (lf 9529917454) (lf 1117028513516142774) (lf 1117028513516142774)) (lf 95665967882286)))) (node (node (node (node (lf 1335443) (lf 1008913531129298998) (lf 1335443) (lf 1335443)) (node (lf 11511308765289750364200) (lf 6641602578033813061672) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 14832804045) (lf 9150593984532266614870) (lf 14832804045) (lf 14832804045)) (node (lf 16712130793) (lf 13288128534) (lf 16712130793) (lf 16712130793))) (node (node (lf 1171471) (lf 131954482593904) (lf 1171471) (lf 1171471)) (node (lf 15503794375) (lf 7084360466799689891884) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 138005219033110) (lf 15906676901) (lf 15906676901)) (node (lf 3391773) (lf 130857722298476) (lf 3391773) (lf 3391773))) (node (node (lf 1400995) (lf 7822284257551779889168) (lf 1400995) (lf 1400995)) (node (lf 16040730823) (lf 9150485876150976970798) (lf 16040730823) (lf 16040730823)) (node (lf 68726792233005) (lf 1130531063107223622) (lf 68726792233005) (lf 68726792233005)) (lf 3211625)) (node (node (lf 95119232770189) (lf 9297942726354516951070) (lf 95119232770189) (lf 95119232770189)) (node (lf 16443416773) (lf 9298167919530025418806) (lf 16443416773) (lf 16443416773)) (node (lf 16577880275) (lf 1098986069003108360) (lf 16577880275) (lf 16577880275)) (lf 107212987940894))) (node (node (node (lf 107763146522757) (lf 963877535526600768) (lf 107763146522757) (lf 107763146522757)) (node (lf 16980091061) (lf 7084360464600666636328) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457348688) (lf 10402332680) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224653533) (lf 114360215797796) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11745353871) (lf 9150296708473952649232) (lf 11745353871) (lf 11745353871)) (node (lf 12101532530700077023300) (lf 8855301941074556616748) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16577798375) (lf 1130534359494672422) (lf 16577798375) (lf 16577798375)) (node (lf 3391789) (lf 1153030369411907652) (lf 3391789) (lf 3391789))) (node (node (lf 8412490009117514285188) (lf 9298113855443775946768) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1071978770662473870) (lf 1135002772065714222) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139104127590573) (lf 140753058881640) (lf 139104127590573) (lf 139104127590573)) (lf 3391869)) (node (node (lf 96218677297294) (lf 8855256897381701435422) (lf 96218677297294) (lf 96218677297294)) (node (lf 16711950551) (lf 918839885556187200) (lf 16711950551) (lf 16711950551)) (node (lf 139104933028053) (lf 140753998102536) (lf 139104933028053) (lf 139104933028053)) (lf 1116999921246863400))) (node (node (node (lf 79791760605864921497911300) (lf 963880284506996808) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 565315) (lf 9297978760649094119464) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 10403020812) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157563659344281824) (lf 135251071254566) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 114358941237388) (lf 7084324422609508073488) (lf 114358941237388) (lf 114358941237388)) (node (lf 1925323) (lf 954857687458938924) (lf 1925323) (lf 1925323)) (node (lf 108807751488355205487591464) (lf 15973179502) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3293509) (lf 1153049061244076102) (lf 3293509) (lf 3293509))) (node (node (lf 8486285992611741450374) (lf 6715371534432717832222) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 101553901350691461164236816) (lf 9150485879449511854132) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16040943791) (lf 9529573384) (lf 16040943791) (lf 16040943791)) (lf 810737552788455440)) (node (node (lf 64324987297813) (lf 8855337962174994251806) (lf 64324987297813) (lf 64324987297813)) (node (lf 778323) (lf 8855355999663247949896) (lf 778323) (lf 778323)) (node (lf 69827109511255) (lf 17181016076) (lf 69827109511255) (lf 69827109511255)) (lf 1008900885470511148))) (node (node (node (lf 3020038157) (lf 1117009266760155220) (lf 3020038157) (lf 3020038157)) (node (lf 112713432342661) (lf 918826691416653864) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 137999715434516) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 114362363281476) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 7527082309176361648144) (lf 1302559) (lf 1302559)) (node (lf 130306960662733) (lf 7379517380278345973806) (lf 130306960662733) (lf 130306960662733)) (node (lf 9150666052579048063144) (lf 17181139000) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3408215)) (node (node (lf 127554691580068) (lf 7895981169550786134046) (lf 127554691580068) (lf 127554691580068)) (node (lf 14430150867) (lf 8265006136212335362102) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363537) (lf 458760) (lf 141303419363537) (lf 141303419363537)) (lf 756694358199435294)) (node (node (lf 12282380454) (lf 8265105202209998159902) (lf 12282380454) (lf 12282380454)) (node (lf 2056395) (lf 8855401037858544992332) (lf 2056395) (lf 2056395)) (node (lf 1112522164304265398) (lf 135249460641806) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 878307492533633076))))))
set_option maxRecDepth 524288 in
private def p31423 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x126c8115047895e0a5a39cc02900c11c1e05b80228e030ea41f287010e721c1a822c06d08051c9e25790088d733cfc7ef45e9865e100a25cc16d008e12e430285e887e705f4281433d83ba181410f433986720fcc19e421f82da07dc10f80648d37012407081fb074e1ae480f46878d361c9c34350278982409a821c5990be94106249850b0aea152281fc459052d3d2e34586cd0dda0a52399c11d1e9517a603285970bd21ccc35e5033847206a2147c267051d3fb6133803b20651cf616c833a80cb0464032466d808e12e47f645238a12148a03cc73d0cda01e4002503d81c203ba81dc46f08e2008a81cc26103f63fe480f9015a02a1baa81bc04900c140d6134849300760b1c819c3090519409e24b9026a06310d42014f8784d212fc1658f86a05f07f411a502d88b23ed2399c6cd0e65058608e8160a057130416384970a053f1608c804700cb12e47e2406380c6000403250298c76153a813c2c709f9409612f802d04ed408e2cc863b0b9d40860c88234a03f046425d814aa03b12dc7da501b84c2046425d814b053207cc1d285fa9fd707d430481dd043e3faa80cc007002e12841cf828ea02f1b6437250158e121aea809c6e30dad40462628f33201f11cc2b1500d89021372805c4dd20130a5c803cfa70e3940162a3900388e6173a800c68b0d9a1bb414b429584c20a527ffc599094211f238cc2670e313ff601680609ff707ec7f54ff9896e0e9c14c4ff79fbe01243908ff580c21a2638486889fe7125431285028067045c0194ff18b9e07342a74feb82323faa7f7c11903ee05bc0a58fb709bd1a3e398868e9fdb04640b681491f7601827f5c4b10096052a35cc0ef0d723fa6393869a83e304c40f6c1f1044207b27a5c0551e953f9e167849709f9175e08d80390275174e16c83368a9f175c23285d28a97153c231854a9fcb1d14360c72d0d813f8e2d585ad17893f8619e833500e203027efc4af09b93f7625281429fb701a40494fd98b3212842e84fd788f6008a7eac46108c6158a371c73b0dc60a5a093c117005e065c0934fd38b323cca7e8c06901813f3e03480968bfb18a433045f98bf211b42fe4e919d1e3a442b38e8c82c7047426681629f9b06ac0d9818b01293f2e03480949f9303d404a4fad9f5a3a327e3c11f0316008a7dac0491f693f160fb814a9f87005423e4fc189760a5e13082968e5f1c9c3974fbf839208d27dec11d099211f27ddc6d30d0124067dd89070b5224027ddc5ab0b5a24fa7dcc05f0d571aac39e86829f6f1b4c38e4fb584c20a5c02f8fb38dc61cec3404fb1857a0ac46244faf831206fa645ccfb03b2322a7d6ce930c063a527d5c47d0c56167c201474385a213f239fc4bd09fd18c620c86310cef1cfc33b87378e1a1102318c4190c61183e3a1860f0cf319e439b4fa9881618c213ac25f04e93e9e39d86e29f4b0fbc200830c9f47045c09346b38c561aca364c25f090a0adc13a46b38b36100a019c1d9090e00cc094421f843e1acc39d86c89f43062403780c09f3f172c324409d886e040204cc099001202727cec41f04f60c327cdc5c70b6e11f27ccc5df0c9d3e5e28f86368da31c4c38a86d09f2b06240e14f93880e10f2325c4230c953e4631486490c96166424d847c8cdf0014337866c9f1f125c1444f8d893205ec2804f8b890e049a6f9c0cb008a37cc7104f898c763d0a7c3c3b1054d37ce0228049008637ca1d0c3990742100a7c2c43b02253e0e03781b901813e060e882349eff107c1884f7d839208027bdc3ab08053dde1338f769ef3099c08d803d00453dde1488361051d3dd620f84029ee708dc0894f71894a00f41464f6f8e7a1aaa358c5990bf519d633a86b080eb03d403a4f6d8186044a7b5c4c7099e07027b4c41b05b20d8c1864f67825a008a70fc3211ecd37ce70f83211be53d9e18f81c29ecb04740b14f638b5219dc39f8f089ec31cfc33b8f5f8e1a11127aec0bf03853d6e6698321199d3d667a384429eaf047426781628d1b1cc434646998e4e1a62392c7310e493d562cc85ce98533d54614853b15d93d5629b854315d13d4e2c285811d193d4620e8f4f847e3d36314864a8db31cf436c4f4b899e05827a4c69f0e191afe3a086be9e8f3c0438646df8dbe1c243574f45820a27ca7a1c42306251b1e11c8f2a8d431b1c39c86a09e8304145df4f3f8db21cf438f4b0b8492094c5854f3d8312070279dc4bf09f9141e0c48541025e06aa282c50508c2141a79cc67d0e8d3cde03b8f358a2a3caa799c4c50bed3cc639f851b0cee1ca42b9472b84aa26e233dc67b0e553cbe7808f249e5b047c09082349e5706240d74f2984460702793c6290482150c3264f2588323c8e2d586349e431b3c34fc7410d3d3c7e11e818902563c7418181aa9e3b04ac11e81a88d8b1d043624f1b84d609b42014f19812204d40d84f039e0615ca78bc51b03353c5620c8f138a3618da788c1c91e1f062411e82349e1b106407c4f0b9e021b3a784c4190c691c66250828e8da71cec359467f8cfe1b4a335c66b0e32117a783c13103053c162b886371e071ca4780c7410e7d1d2e3a6874a8d4b08f40d5467d8cfa1a9277fc07f01f63bf60688efb8d3e1d043484ef99df22b5404088e49df301fc04289369def103407c444785b60c2a222c44707ba111277ac513045e100a779c2df0669) (ReplayFast.packedGroup 6 0x1440ad51498e660ce28a3c5ad09aa184a03ac2e100e9403e236900ea28b105431b51438b3e0e228a0c49f027944fe17983e10879078610681e0a27b04f4251849f0c9944ee20a8f96a273053c011513786de1574058833aa26b13dc0c342a5854a0ce2899c5c10c9144c617080a900e944be0ab81fea25b14d4294847ca257169c78451298b5e18d2893c12b0396079a888c2412221448e0469122a24b04ac0f351238112008a890c12b02f9447e0e481eaa23b1354738511b893a0a3a88cc41d0c9143be87782eea223107488851178992057288ac38301c5444e0b48e5a8dfb1a9c37e51118caa43ea887c1a9221b127c0a0510b89aa15ca884c4190a2a18da883c63b0355441609581e8a2070a8423e51018b4e07aa87fc2131ce143f60288022a1d7119487550fb8a723d3287cc08f035d43de1298255132143d611481aaa1e716a478450f1872e100a07ec0e901f943be3668746a1db128c09e50eb88e61512874c14d037d386e24c813c9af304f409d8461000e057a6b4c4d91b79358e70d8d69009e01346b14d699c3635e40258d689c37011402380491c35439e24a90e68d5742cc3558062a09717542e781c920954176028905ca09b1a0436983149be737cc03043158962011c18a824b2099439e25e857b0c4213fa872c57d0a0141d61c790749fef01447fb50e3863e0c42183c03b060e0a32870c039027d433625290cca1bf05ec0a050dd82be3c440b050db80760a2a86cc60900521d0a86bc4a5007a0a4286ac0271f69434e0c98234a1a314440c950cf88e6118c2ea5049804e010c8244df39be6018a866c03d051d3dee1d78f7a8e630b0c398505b8956416a865c49104ea3e8c17181951f9d1b8e37186a8a193125c167873180761cc2853c17b214d42e624b90b88bd30cac2f446858df21a12863c4950c4213f2862c49104e93eee25a8027018a3eea861c2af052d42fe25990bea1830b3c28050bf804e032c7da50bd85b6144a85dc4b5008e03247ddc1b700be3eec0a450b9858e0a3285bc4cf02bd3ece14b8fb300b942d61718297202e09d2859c03503b204a2858c04b03ea4132857c4a3028142b60e48202a15708f47955031893204fa1bfc37f206142a620f9060a0df12f483750a789861264852c16102be0504788813ea14712940a050a1894a04fa18ac4b102e20522187c30f07d60c5284fc4cf0162057a84ec53b0b191ae624286b92035426e83582d907ce0cd282ec1bd09923d927fbc1bd1fed40fe82e901a80d71434035435980620ba41ac46f7888219c4386435986b21bdc37a86d91f4e40fa84cc56b1c89425e0e481e6a12b13340af5093832211f2848c1c30452063c01180e3211f0fc41fc833aa11b0fdc2008336a01712bc242900aa1171444035c06b0325422625e84930aea13fa843c49309fd421617386c8a107125425f861709fd420616c830aa0ff1074322507d893a0a4282dc2970ad6416a83dc5990c2a417a83cc4830c12137280dc031203541de12e822103fd41d62478276a0e710e4080507183ea3f02837c57b09f941b625f8617208541ae16c830c89c31be436d44df89c2116426f474d8c0e1d3216ec2dd00e940fe81f8274a0d318941d15067869229b282ecf3f204540e68118485006a1c7c36c8276a047121426d5015898e0a9a7e0cfc1202a407a80dc2e90d911af635e8fc09fff13c430f86250b4a11f27fcc3f107f20cda376c2e100451af637686bd02913fde264815e9f170f9c7c54fef8866174a7cfc4cf054d3e6626082a69f170fac19b4f13809e406a77ac40d08811d362588fee8e870ad47fb47418962417210fc047043d1cee3168ef48e63099c83344b983ee12e219ec04706791cb61338ffe8e37013c81c471584c23fe2389c1171f151c262058f128e0b18a47cf4703885e3e62139c4970e8504a608b812884bf097c139427984be09e20a3c119028d0a661308298829304640a4429b84c20a6a36ac61520451a9e36a86a68d2b1b5434a46f38e2a1c4a366c7150de51a2e366868a8ce71c2433946eb8e121baa34ec7090d391bbe39686ee8d271cb434946718e8219c2378c7410de10f963a683e48df31cc437c46698e7619a222fc71b08bd0f9638183e48ce31c141f240058ce20012334c669000919ce3398004a00b18ec24d9004a03f013c80f4fdd82363f72093c48d024d3f060278fc0813b03c404e464b8c52192a019c17500653e3e1338f8e9f1b130c7c64f8380a23e0a071c0f301c5169631585a48327047c0c9415f823a057a0aec11d02b9050e08d81428283046c0a0413d823604f209fc11b027d056e08e815a8517099c145429184ce0a42289c62d0a25192631486488c8f18a432346458c521912153c269054d075609081d4871309b41c4413b823604ea080c0f102011936314864c851b099c146428984ce0a227abc0551ead3dc61338f709e4f108c793506785fa0a327dbc229040106ce33285bf0cc5052e25881191f6e052a0d6c1ad044606ca832c3eb0675418e2ae858c814b019c0524fed893a3fb235ec6cd0d79418616c8310a0bf13142fa4feb82de3faa82ec16f0c0e01947dbcfb709b9416e80384daa0b30fe41da50578872415616c8334a0a70e4438686fb8e821bea828c0ff0225413e21c811284ef097c13b504d8232052a825c23f04694126062805ea047)) (q (ReplayFast.packedGroup 6 0xfbc07a849300ba03bc027802304ce09a46658ccf040e334c18682e90556216c61d80cb0092123427c8358891b317c1338ccb05d211d4249822f044a15240d48ceb01e21e341338ccb04d2333c155862709fe05940bd8caf049a3f02103c0f501e60174027802301de000c2c18269199e099c6658475092608bc11283ef04560b4c354919b0c4e187c3248ce7198e151c0d48f8d233e32bc10081f71035013e02e80ef0006124c117822507de046c23b81a9009e160c16986a90a8e049e8cd8206809f0894117811b035211dc02e80030926317c20083ef19a6049c186804f0a91049e08d8ca5005e0474657822504560b44640828f073e338c0f781df0f9a01fc09387a502ce331a093c11d195e05942468c3a81df03cc07a903a80bb30ec0778165024e332c62f800308020fdc7c38cd301960ae402e82cb199e01247f384bd06693f9e249835986b2159481e84fe80bb30ec00180ef1f0e0594249805d08020fdc25e84c106693e1e0b284930b060b4c2808aa1998e130c0b68cae8d5b11ac2a6469b8dc21a2c6f941178c7633aa077c1271996009462f822f01de12a425e84c3098207046678c3b022e4662346c2a905960b4c66790bf19a503be0938ccb004a000c2498c5f190203bc2ba850b0d1a0aa416582d3199e334c7d28c3b007e012406582e90a92017c09a812d0d06290c36c80e904bd03be640812719960094001849318be337c34d8c3b207a1aa466980cb057242fc66782cb0a0603bc0bd8cae8d53124c2c182d309f91a6e01f81278006124c01e8ca51876021c1688127009e40f427e468d801a003c249822b07fa16562ba850b09fa3ffc280448d81de333c25d82b31f69081e313864881df011c7cc8f8719220e9467380e1234207ec34380ee824f320461d84c3098212fc6578595199d045e07a80f1018603140608c7880bb1404027c58119d5000e027805d199600f46528c3b0006021e0b98cc68007013c66d8c5f00ba332c01e8ca5032e30ec01281270d5a1abc3468689022e335c1038cd305d6032c15e80870006017a103ccd7194a049c357868918762c0466782b5040d045e01e8ca519b6317c09386af0d12320461d8025001a003c2468b01022e333c26184bf195e1656673869b192112361688c5f19b632940cb8c81044a08bc0d7840107de08ac1888cd31f1e0bac1cf8ce303de077c5504117892e329466d81270d5e1a24354848d022e2c0466785950afa3f9c81ec62719d516561308cdb08020fdc1f783fd0e76337c23e850909661652580c321192231e406291a0840f438c093405d98be336c0278225045e06bc20083ef04de122c1768313207a065c6528c3b004a468c02e822f04560aec15782b919ae333c6698e1b063e3e1c190817b1c3e337c673820718f2331c65781b703ee2c028d1cc3b044a08ac09891a305760abc66b8ccf098246940f551a39876009402ec2750dc21a2c03f805d21830114648503d87de1004137831318be336c176848b009e0094112822f035e468c61d903d198e43045508131144a05e40b68cd7195e130c8d28ac704ea1b8434582cb05a6333c6698049019601728d2c2a91fe5430664090c101d22b1c56782bb055e0ef466b8f99199d40f6640826f07de0ff467183a32079468e137803f009d4686022805aa337125431284fca1c71abc3448df2a18303a41e88acea07b0e3c56745958b2a19aa3e5c04520791f261d88202809f1f2c027478384d20cfa163c0f501e20b1a027c04f044a08bc0d7840101e60fbc07a80f119b6317c66f8ca521c6065c188831304ce008c08e81c1195e1f240db8c79058f0d9c060404f844a08bc0d7840101e60fbc07a8cdb18be1f2c652819721c60c441898267004604742348caf218205941638127199e1aa425d804f0da605240788783064e0d9c63c80a30eb1430608e8caf08e211a43d0816b19ae15f486050e3994a065c07980f521c60bac1768cd31996099c011811d08d232bc14682cf187606040b487a08f97317c66d8225045e06bc20080f307de03d408d8f792336008c1898ccb02ca09a4176848b0062333c3ed807f233e09d43708c3b0d161f2a8cfc2af1875466e07980f52335467627c82d4a33704fc08d84670045438e07980f50fb21f6c0114c65a1c60bac1738c64a1c731a41768d06858f10041f782c721c60a32163c2c7030146661578fb48f97012402f47c981e603d43e587c900451c16210823f0e09465e04280faa32b05340c251938a4e14cc23e450f8c5a143c2015191823e04740df518f831e070a8c6c26704d60c2a292c5310a4a11f28c5c5b90b9211f28c4c42908562f328c3c46d08c217528c2c5370625460e0a681ff030a08a42bd81c0a30310348b9517f881a45cc8becf49088145ee2069179a2e645de7a484428d2b111406886950e2d45d621a9059067d1cf61b2873ca2e701fc07d5171885610b44eb516f85b20c4a6d7cec11b5e0abc769516d85720adc6de516b9d8e368c15e8ecaa2d305340e25167815a0a8c19c51659fe2079a8b1c4a3028545860a7817ca2bf10d4151833ea2bb02c48adc55d03853e5e2048f591f2d2e2e29b830a96bf05341024b4397162d7c1088b429717085c1048b8aa2b305347db81c0a2af12640a15155899a05728a9c40b1e4545461c380e2a29f049410c84d51c99453611d8f4ca297) (ReplayFast.packedGroup 6 0x33d634186d9061131de07980f50082011c0118c7701ae1d5a389c48704d23ee42a58063010e03d404d8fc9032a030c67a87130d5e1a2402f80470086035c63b4cf599b603d404d81a71949152e031802b19b5121e0318cdb090e142c2a54675a01241e22a5c08719b603d46678049095e19d4015805f0d061a2436c8f6f0e421b8c184809b00760d646658c8109b63f7c13b90750aca18041c58ce3200a152a184c2e306060c2466986c919951b8e0438cdb032a069c3898ca4805703d401546758092336c07a80c30cea009401680950612332a33ac0c3010e336c07a86e3012a467c04982e30612334c0ca81a719961b2465286e10cea1c4a371c0c3095e021c01c8ca50dc600ec6658359095e42d2243c06319b6121c0618ccf19be01247d9802519e93ece20083f7233e0cd267ac4af010e336c01c8359194a416c66983030dc702640ca86e30e25318e0ca809a890f018c0438cdb01ea121c015c02500550b0e667811d00a23ed407980f5004a00b40118267199500ae016802b1996329418481a70135018e1618ccf0006010403c808719ae0ad425790d5095e0ad4800806318c51cb62428274891b142c2bb8562890f404c6678cd719be12ac7da42c38e5a000c02a848d00a6001c0438cdb063e0b0c2438cae85870b0c017448799be121c001804100f2052435d868900be32ee66b82bb1995052625a8149154306dc63c448d8006014c02a8041010e336c396831f091a337c6658caf18f2335c62f82bb1f751236161848c8e5b000c029822f00aa06fc00a808719b632bc63c8cd718be324466984b1004e0af485d904919be1a0c34086890a16131c36c86d30e42406c7fd8ccb19ce1cb4671848309b615942b146179eb218da246c2fb1ee1021e66d8c3b010e04662468cd6810f0594200822507ee0fbc2498087189e000c61d8aa1097e33d402a80511976142c2ba90890232186c30b86490a8a0d8419b4cbb99be05940438c4f1876000c67a8055199e2a8465d84bf09260aa468ec61f0a0532ee2598165010e313c61d8c5f004e000c02080791f652a8661d8aa1197533d6657816d198d32ee0438165189e000c00390310926005c20083f71976422428186a905960cd265dc11b092608ac1fe86250b4a11f429483d90231313e01c91a2810f30ec0438ca4987f462c0f54c379976313c61b816f187d32ee65d8cf502e232ca3e4c4cf0e6601543e482a69a1734741578d0a997705e40b68cbaa347127c0d3813ea33f0c0c7e4454b844a0fbc2a58549093619228ccc0f301ea11d423b80228253128409450e3845e089407a8095013200e40d550b7873e17527dcc0f301ea047402a8022806f124401b8fb91f4542c620083ef01ea0264049904d80760c2a031c17900c5311e1e890d6944b311c03f8a2489c3138413a503f89960a9a81dc48102e2136a816c4190c6d404e66b82b5199d3ffe02a90b69faf03c40894fc184ae044a2cac493002a005c11583fd097a16527c3c3bb189d0466249850080f3000c62f807918f2031461d40798082014c0288c3b199e32bc64884bb023209840138c81198e03840b690b100f21ad26f9c269066d31761348334989717bc1014c47919e02144624c438aba0702580c22f01ea03c406083310381049e09384fc8f57017c34186d9205a09d2094c2cd02511a6e249822507de1404282846b0c4a189c3248544824f08941f78126890f00ac0138c5c822f0c7c1dd82bb056a045a1ddcc47055a310a1b9c37305760af4683437398960adc62142078d06016a094c39f0511045e18f8d02809f142c7de40339996334c017c49d040d000e0278cd70006123461d4003809e335c0178359022e009462f800300660aa461d82bb057a0ad46658cd3199e00f417d8ca505120eec09486af0d122c02019c04f19ae00bc0128c5f000630ec6f98033198d0d662428487199600f4652428d826a06a2019c6890e421a0c7b786d9004a00cc665848504ee406c1c58cd306b21374146860719cd0d6625584af19be0c7c667428da0f2338c36a8cea806700f465280331901045e0178003093a127c01f402f81e603d41ac802308ce03d40798359004609a4667802f009e335c001828d19960ab461d8049095e121462f8031022e0e2c8098276822f00bc0278cd700060a3466580f501e60d640118c3b062a317c08b8ce306e612360bc8cc686e709a466782ad187600c4640869b20e90d66001802f051a332c0278cd718be08bc112811b03520d6415d8c3a86b3335c08d8ca5023a32bc0b581810f561e8403f80850eae0dcc3d8411799ae0a34665848518be00c41348ccf022e18046638c3b02f21d0a08bc1170b9d0c5607980f508f23f5a146c49d059a081e17d828c805f013c66b80f301ea334c1038023023604746528caf090e12c40b5802f06b2136c38e86d3062a30ea1ddc39f1902077c6714359857a30ea017c003009e335c07a80f3040e008c2348477044a08bc08d81a9023a32bc2588ca502d60d6466980ef045615942a38ceb0c76338c01782a90562134c1478ccf054e32040f783bb03be2042017ccd319ae046c652811d195e05ac62f802f1876032c023904d00bd0d666698c5f08020fbc665830d056e40fc2b28548840f334c0278cd718be10041f7826704d2332c18682b705d2017616a885a809f317c001840101e6))) (q (q (ReplayFast.packedGroup 6 0x11842fd4fa39f4607ba824c2351e5a063423e4c5d84d631722cfc59f08f9410603b80d4a07b09ec185503b80de064a81ac18d217940761b0830ea03713e42c6501380ee1ada805c69f0b2940061b08f9c9ff70d848304ff58dc6079a7f3c1c903fd3c0e28c834d1e063f0a7eec1c919013f0e28c91449f7704cc0c34fb9883245ca7dacf1508323ce48b94fb388fa3e7c0ac82009f4708a40d84f9f8bd617b423e4f918aaa156423e4f6f85ae19c27adc12b030d3ca621a833a9e2708f409b8557831206aa258c5570ab611f2181c62306050dce258903a822f045c1b946b985621ae277ac2ad2015347602490c29a0700a48d043bb88464612161c2c3077533d611e910499d7015484f4713847e1c4a355c41b0d551046208912899c700d483a4cdf8932437a38ac04d0e29318e21c8c62891b127c2464cd384d23ee2667c03d2141332e02a8f9e997700f47ee4caf88120d242214417882e465a22bc45706f5328678091011e11324611f85cb03d532060a681fe98f30fe41d14c77882645ca2cac4170b29318e05f81008767132c1d982a698bf10ac2204b0183961b7a550c4291de91eae794825c8e630b642118f270a863d0c18881ad094200f47bb85cb02811cae127872a8e27170432346e38452088409581aa8dbf07040e1806921f91af611e90f503d11ade20c80fa8d5f14ec0d746ab85b20d8c18846a981f61a6e35387490c6d058e02881628a97152c19d468f8a86192a346c36520c1165604080fa8a973f440298334892316d423e448d8072069c0a1430585ee0c1420144878936013a1acc41f05b20dfa18ac4bf1a39010607980f500810c261d885f8860718ec167c4510cbd0b0e15a82bb1a05052e1b085d2829307d40a540a58b7e1922043c2fb0a8900ae0158c3a80bf080c7ab40438a76025201bc053160100ce00b8fc2805f0d842a2402b806e336c052802f0292337c01582cf000500ae66d805f0056010c0528ccf006600bc20083f71fda332c04380d7066d021e0438cdb01ea025404982e3032a069c65284910585052666d802b00be00bc6698043014a333c0198049010e03d425990bf1f6a0a5c62f80c301921b947f6809318f21b647b78ccb034e432c652402b804e00ac62f405f805e334c66d8043014a333c0198037010e0b44665802d00be12fc1ac80ee80bf0c0c01b82d1199600b40178cdb00860294667803308020fdc243805f066a005400b8cdb0926021c11283ef0a1615d40a4847d1f2216642a2854719c60b8c0ca81a7091e3294161c2750dbe3e8a02fc037090e187c18182d1199600b40178cdb0086029466780330092021c20083f7062a0c2402f86810da63e9c7898caf066e010c04380a519b6333c019802f0612123466f84b30585123607a80f1037a035c060430999a6333c024840107ee03c406180c918f23f4419a81b5037a0c246574487805e029420083f7066a021c0528ccf19b6010c019802f19a600dc1688ccb005a0d642438ce7096e0c0c7da80f10186032463c81bd1fa1121e2438ce686b3339c1ac80c918f20144243ccaf0e3632421acd01d19cd0c0e01b82d1199600b40178cd319b6010c0528ccf006601242498087080208bc11283ef000601e462f830d002e005402f868d05d21a0c3408cdf0db21b4c28584bd208209d423e8fe70352123c0bd8ce3198e32bc2cc806519cd0b3e25e8ceb029310041fb848d017a0cda017c03705a6336c01b8043005e332c01680a5199e00cc024808702920b8c18180790f55052666d80a5006e160c20083f708a60dec06e80db0006165419f402f859e00ba019c2a9055e0acc01940a5890e0aa41ac805318f209a40218fb9195e011c01b808719b6165466f8149036e1adc347854b00f2029462f454b855209a47dc80f5206a332c15c8cd30b060c0c34d809b034e05f2243c35900a631e413480431f7232bc0238037010e336c165859519be3eec0a48c5f0d7600ac34490bb00be334c061919e86b309a40218fb9195e011c01b84c1010e336c07980f50006008c8cc802b206a046c6658ca509220d6403086830db23dbc8628fa305c6318a1acc49305520ae466985830606049c2a24043806e336c00380030076332c02182af0572333c66984c1207a1aa2021c0070006320401c8ca50076332c0128087198e43040218ff50d5d0c2625d86bc80c71514048854680871244859403799b6018c01b82a91fda32ea01bc03719ad010608d8039004500de0318487008600dc66d8ccb19a6127439840378086018c0438cdb01ea0c24003804119a60c0c8cf809b018606540d380368613010c24383590612010c243826900c6021c11781c1195e334c66f80470a9600e40c082c906422a84518454b99b60c0c04380f301ea467c011809b0186046c0ca8037806e3292184c48700c6010c1848359863e334a184c2691f7200e411783090386061c7ff430985263d6a021c063090e152c021803b061200e40438ca519960d6464086ab198d0c260438cdb018603246658c790662337c255856b20461c7c36c8f6f06121b8c04c40438a96121c1348063010e336c7dc87131ff6010c63b8cf500bd31de07980f50082011c011811b1941010e031854b0e263fec24382691f72021c09181811f66017c0218c769ff7336c07a80c301261b8c36f830898ef31dc02f4fb399b6) (ReplayFast.packedGroup 6 0x30bc1098ba0a4bf062411e8235005614540d58137186e48cc61d4c379e7a1cfc61b525d8992158a92dc23d0b9214fc3235233898648ca92ac4c309fd4916329825ca48739e46c581791d39468e14f8338a13f1adc84f91a2a47b0d942c751cfa25a46ce289847ca13f01dc3574cf5a47a25a2248c6210cbd018e03184911ed9224e0e685f68923318c67a40639126473c2488cf5236605640ab8105023a018c20a909f245218ac316847c80c7018c11e91c38cbe097287fca09137a282c26a90fea367124467a8063020a08f412e81890cbe157484584cd2366283c8dcc24d174146ce12a8969137a282c10985e11cf1018e67a8105092204740318157236618b423a9228a367072410191c3213f1e5412a889a80c733d4248818900c6070c26481610186062490d823d0abe00cc0e691b880c7124467a823d04ba196c0c4909f00c6427c237811d0e0e072c8d68da587f6038a031c46b08c208f40314895855a3692248d121047a33d412e88951e7a12448d9521b800e004411e8137035606a42a08094a367157432f44919fce06240df8f3d1c322a3c44d8897245646b4383855f0ac204d42484e1984aa093c4de489599ea062444a46a988321aa231cc7490c71010e02181a899eb486c06192551c32488c8d98155022608f40e480f1238a33d4095921b108221140c39243040546ce92a80c30226486c92a8e19244604ac8d9522381864914089922324b30724926815ea48b2c4c531815d2296130c92280a320e6273a70cd21b24aa38647f38b7e9c33448490d925514c62c4c0a28e612436298c0a28e5704262f4470c81f91cbe486c5318e570c36396e72d81791aed495644991cf160946ce0c384c324463d92582cb05020a46ca6afcd5f1b82032c6fc525187ce0fac19f51b3a36648b2919d23709fd46ce11e825d2466072410191b3099a057c02880171ffe04749289255246e13fc92bc5870af60ce291bc23d246d495692280a324a7094c50752459abe49146fb5251839208f48e1861b238a46cc61dc1191875493e61e8cc902f23362926c4cd0405492e6af8d53018e3612924c5cf03d1491e16c833ea48b05e46fd52438b32125423e51cf825608f40f3841904521b8c78e8515239d4906272847c960b3f9c582522b999232c40b68c3c960b04149158b05049a2662915c105049648aa91fcfa11fa206ba91ec255151d48ee14e9239886a0cd26bacd751af948de09b849503d1470e0e491c2a46b34046a0817918b548ce919824b245946668cc8f0ca46748ac58252318712100a917c6b71df60332916cb3904aa2662915c2511379489e0e4922703fd46d621c91b4a44f080c266815f2447014483951c3a3863e7a910d21b1f672f541298b12966f2c4c1258b7e912b02fc0df4893a4422254449921b17a608f4911825d244e2cdc0ab8159245208cc315862d1f6611f420a865ea453030c78891ad01ea00ac03c80230a2a02448714b37966e2832913cfe724452cde1288b3680c704d40d580630351489604f915aa44748845068b9f849a2e7a910d21b020a2f4a07bc69f01ed487e31081eca43b02fc7ca521b84ae47227aec5150ae52e265cd8b8909a62e72789c1891eb9105629a8f1285d7105417586369aeb35d40b58dbc9f6707248e18f110c563eca849d0931e1148661278a5aa42f16548b98ad29ebb15747ae5215930231dc4fa52138b82484611f911ea41f14e43288712a41b1a7c07c520b8a721b8a7d9c1c91e2218b47d950c1999e07b2248d0c1092207b2904c12b0359481e09981eca40b0b641898ffb21990a962b080230e0e0a925fec34d17f9480e326918b2403064428951b3a36628d28ffc63d1e36462a8fec13103cd47ee31d81eaa3f301dc07d51f7955a31dc5c851f581023bf28f9c63b03d947c611e81b123df08a40f351eda0560c3a8f5c5370c95479e8f38980a3d33ed461551e79f6a28228f2cfb51735478e14e8338a3c3093c5564b0184522c028eac4390aba47528efd0cd23bb0fa41fc8312a3b7463c01151d9839644528ebc12303d9475605f873ca3a7048485f51d1818643528e7c0770d514736780869f08321adc31b80772397145485551c98186044c63191c6a37b3c0434f823d0832328435b8637045201dc8de51c7848a092459c51c58c5a063411a51c3847a04dc2e181e8a38310d439e51bf813e41ca8dec515035d46ee11481eaa37316d40f550c1826e43028dbc09f020146d60809145817645128d9c25112d146c67808636a35f2af47da8bce8e0f02f438351ad81e6072c78740b9883246a407c40b3817202ca8d5c13503d946a679c8f08a34f066c8d2c6c10d45468e2ca8b8ca3430dc484e519f826a3f2a8cccf3921e5465e2e781eaa07b107c81e518589da16328a2c0b5004544a627d8184a20b43d487ec229194143d680981aea1bf072465050d598c6044a059c0b300451e0e1358782a197422c862c229044607aa861c1cd0b491f7e3ef87e108f9222e445888d08f943062e181ec8a270b7c28950bf8396008a85dc23d1e1e3cb485ac1cd08f91a6e20c869b1f7142ce20a851f0c6e1d1c33e84168a970b642a550938b4e07ba845c1c1213e070a200c3ef080242c418841939e5a424c11a4073a116064c0398310a14300e47ed509f80a20582790cf2104b141d60e6823497ef16545fb505b88ca)) (q (ReplayFast.packedGroup 6 0x1c4e03191e100c6030c04c87131bb214741278b8c8e27093c5cd40cd819a1c4c5cf823f039207ac31d825c8e27018c9108b9f047e03345c481c90e264344211864d0b7217247f3807902b2408403f87de8e27018c5cf823f019a2e2438992b1020a1f84211864d0b9237446a992ad19e92e260e490e08fc3018c06180991ba2030c0318099173e03340e48c910e264ac40828d530fc22fdc3518cf50d8205cc0cc47e1a4422e7c11f81c900f240843148f2d00c6030c3f08ae915d62b4c7f3834d02b2462c93b40cd8e26018c9589221173e030c8eb80cd18562a3c617923309aa49847388dd10a0a026494e918f06c2108c16c863b209903368eb871300c64ac40829221173e08fc314862f1df6145431d802b03d63cb411481cd019a434492591f70a7a01fc3f08c29144e13548f28e7124aa0702066c063173e030c910929d1bb63744880853d019a0f442828dd7171218241268a0a819b03349569218a203018c91081ed093e1524235850b21953bee3898063256204145cf92a12202108c77d807723ee47849029264a3ef01fc94a4efb973e08fc21192a100c6488477d8dd1254a1a4434f824f23ed3bee5cf823f084619342e492a100c64ac408292211df648649528d53255b05b40bc8dcf24aa375a952c0c3231e001c01d90e104524a2c04f80d105b20d04185510180c6030c04c90d11bb2374494a91010a3a09544f552a1847e172c210864c819b018c77d80cd01aa027c1a08d5ea52b2ab4513821315d5485612a8794a3af4ab45cf40cd819a3bee348869f04aa4852389d2b1020a2e7c3298efb173e194c9508063173e08fc2e08649084643443894efb80c62e7c11f85c10c92108c38291d715de30ac60b8c0918ee3bec95251d780c62e7c11f85c10c92108c86892950e27101438991d70d4645ca8ebc51523ad4a560319294a5632e7c957c657255b08fc12e52ab86d2138c14f82d498f3107c63c83128e7b157439e52a998c648826bec16f1af94a9e12a91e8a54b0d3404180d4a547126424a81eca543018c513805907b22b2a8f4d1e915dd4a7e667830ea53702fc2ae81c4a29345240e2529988e611ac2fd5291823e04740e04fe58452072c03a4f178a363c5c7f28632a4cb39cc71c81971ba147260bb8d7ea273079c1f1813e80eb1c1c0df8075227144065cd824d14112e7e5cf80630186472455e8bd31f721a9c3a4922102263ed489d8bbb179d2e7e0828b9ea04318b48104b9fa4c62e7c0e4910125312e7e0828b9ea3cb157c2b0847ca3774a3c9324b9f80c646ec8f391e5173d499611b8fdb251a070a8f2c063049a47928ddd26324424a64932855d046e488412e865b2352169c0f88063018646ec04f8fdb0b4e01fc20c869b1ba23bfc28a81eb068207342c684e50bee37743029290a4cb08dc910929924ca15747dc869b0d461454349929aa53b4a3c8c7529b80fe48840f582290382070c845809f098603441a0858ca533018c94bcaef020a4a5612a8980a52709345564bbba3aa2eea880c237220246a2948cc2f049e2e728ddc2372376070a83ac62b20e94a3e01c81eca51b08a40c791fd01254a2e94581c2a31f3f6c0498011031e463c945c1bf09920582925c07f15d5434603f808115a501be03790d09abf492c6af80c501923752944c5e10c194a1e34f9172a50b0e1c2015283886a491a940c5d90c1549fe0f583e30d66173a93ec11b024207a2881c33b06720b7c881486d90da21bc01150e187c643840f3527ba2763f9493d43e383ce128c0f542f18de21bec17883e30721488e16c8365067615549114d6185b2358293dc0830a3e067293cc4230a6e193293bcdd11bb63754304837b05a6375a8ebc6c123ae067293ac51521530d948545273a0c20c2c01d8fdaa443499c910527184a62f52937cfd1000e3f6a936c41f0615170e26985728b6b170c2da8f90a4d710e439e5267820a499a934c5150c95499e929922c97ef31dc5fb4a999302094454c52658b4e46a68d48fb8a4c730c412a8a0ca3cb479455646398d4e18e28f3d1e71419497e03f922ea4a7094492950d387fe01c416f90d2a46701fc577522980fe2602911c3650676156423e91931ac31284185488d8d461b040ce414584960512420c0cb1ac105161298ba080c7051409581ed111a47240318841108a051409592230a5a462c5ea82531626054479e84bd02fd488e0a2812b047a079c3718144a2273f440038fcaa113422472091131b0d486e04f80d0a11342240b881771c65447615091cea20f10e478d4145911a47440a250ff845207940d54145911a018c06191c914c62c4c9118fe716fe051472b821317a217049078f27179e2eec1a68e5907b20dea7fad1f303552236031888d047a097409591f31cc304ac11e8ff49b1b363473081691c9542266b7816b1aed30de14890d7007606a2446c105111a33d2582c25512d122360318b05031208f412e86570ca618a484481c91e2200ac28a81ab023604dc61b923302ae48a4448888d09aa335a844c063160a062411e825d21fe041432b86530c5246b4061925f211204840e691070992058400880172436013c85581ab012a0794793510783123e54845846f0e0d43fe11e8135220e46aa844c1891e7a498c84490ff04aa30bc88e8c2aa11308f439f9089026e06aa931d26104aa282c10989bca4c3) (ReplayFast.packedGroup 6 0x141c2a18f2708463cac2ab9267817a0ccc19691e500821aca8fcc65f141a15dc20c921923f23caa931c2551359498611c924500c609544d68a0d24073ce4901525f8aa2193a925c22b040516fe2df8f26a4671a7c8eb4f39a3ae3ce4208522f825a061a8e8c11b023a05fa8d2c32720e541361ec8cca814b108405241e381d2078a7c4c12d012206b25ddc65b04b92e860e78202828b3ecc0a291d0973b14dc3224145828a4a5a5cac20904222db25c8c21717391ad61218249174116f6133826b17360eea13cc4230b7905160a281c78186051c08941bb8aa2071a0a3cc631f65051691780c3028a3ecc91981bb0132041403f865300c637440a38b91135a09345a341479ba2195c826814d1b9e07cc0da8dc501d2039c0ee81d91bb6372c31d8cbb1bb2374c2458d53008e051c35a86d904f2409417382a906f637520ddc10500c64134082807f0ca6018c0618bbb03762e465c88b94998f128c5cfc03902852e565d0820d185d2e465c8820d04aa26f25c8ca0b049a2e720ddc1050186018c03f8bbb0ca618a470580e9198e06ec5d08c1706b217e45cf8e788377331c59b81bb0bc239e42fc835904aa27d20ddccc717220d642fc81bb17292eee5dd8dd11b8a0b640ec81dd1b96376c65d8f88977705345dd90e9234a3f6a91ec359230d48ce8d781448b7b14f42de8644a42f195c8d7c23b04b93ece8d78fb32459471e260847ca35f3ecc92951a5807205f28c7c4230a6e1a328adc4230a6e0b6493950d18442080a7fdc5bf0c893ece0828fb299eb09149384a99897e08123d5c19b234a105a0ddc5df1cf105160dd814524c506ee0a281bb13024a4c0a280c31f8205140dd898100c62a8c67a8abd15323fec3d5865b04aa434254cc1bb028a2a6284fc0c31f81378e126909e97a709548dc4bbb845232020ddc1451f723fec35387490d461b0403f80630376456a59bc25514151eae0a6855d0f5506ee67a84f7246505160a2810517a609246184145820a33d40dd80631bc605148688249231d05160318de3238e051459b8aad04122af259bcfb90d4e1d2489d8b37049246ba59bcbbb166d46be1048ba0828b471c90b86cf247a1adc353874904b246bc0a2913b17762c4a91ecb8d00fe090c556521788321a7c7808fb90d6e475c90b863715ba01dc93a51e9839e32028e3c4f7232a3eca8d7cabd04922bba7d9d1c71f6506ee08291ae80df06ec03751afa3d209248d752338332048c0c34cf5818648cc67a8112a46704145318c63048a28d267ac88d19e948be0828cf4911b0414446522982ae06fa912c5f5040548860e78234911b2234931521583123cac0d592078072445624c81409597073c88a488d911a3fec9338acb04b62234031865f240e26b420c92150c6e1d1c33e91d72405485603189ad0a2a3cac03b86b70d4e1d242089202a40f018c12a91fb96e2481c3a3867d23ae47ea903cb71082247ea565cacb24c539ee0928ddf0bae392a565c88d04ba08e47fd488da4c6499c4468063083239ec32d9207242a016490c8fb90d6e485c56580cb06e239ba90cc6a70e92456a90ad267111a35fa903c65b04b6018c6bf915b0e8e19f435b807701963cac2c28e6ea2b7456c12a89ad1e4a282a8adcb711e4a30ba73dd267111a39ea602caa304322baa446c063111a196c602825516e208646174c05935a0864505488d84ba088c11c92070432456c5758125111a145428f91e11809456e20c921500b205cc0bc915b1f721adc90b8acb01960dc427a8e8ca2b7016420c86a30d261b048ad809f24420954577923317da486477f5221a45226044ee80d12433067427a83410a2a164a90ad225242a095492f8aeea42b48a4917520780c6413682689aca4070f4c4fa51fb87a6305a8fbc515061d479e35387491e4947862ae923ca3af104c8ddc0e901f1463e55e90a317a13cde20c869f1e023cda84fc063168e196c5ce85ab1e4a46a43a38aad0cfa062484f51018b2a3ce47e150d195de30bc851c5ab2351413612a8b709e6f1adc79b8636819b030c066488d80fe22347dc4ffba54e479a7f2c03d21453bee34f8f011e1a07747844e01892a17426f1cb7104922d426f0caf916261a8610a8e7a83c71a840f14639883218e435b4c29835e06ac01c90ae983f006c006809497ef00e40f34b9f973e30bc2f18c20973f17842f38c1e971b01fc55e47e19bc236440628e0080c7030c03192a902251c4e11f800f187d033604c90d11bc501d6007913880c748840668fdd173e488411f80cd04ba4ac4314806301861c4c28a863b005607c479692070fc201d444d8fe503d501d6061806324422e7c11f80cd2562041412e87130c7607c490387e10c5214540158f2d171a08a40e5921500e92e365cf823f019a4ac412e91fb0e251f8628a802b23764a345cd8fdb20ea013c0df4713973e08fc910806301864a843898897113630ac91987e1084619345c685c904524a348fe8b888fc32bbc04c8c090a3a3762389cb9f254208fc314922100c61c4c03b90d100f2108c796864d0b922e2400791fd04522e32389cb9f2442018c061871308461f84090822905b22e341338f43173700740078092971b08fc32685c90b7247940e0815124051f865cf823f084619342e492a10c52488403180c323fa1f845c4c42305b23fec1478f428fc34a3404980f50469)))) (q (q (q (ReplayFast.packedGroup 6 0xf9c9594ddd945609544ac4d8b8e9a232646c824f11911d363a6842b08821c34780917f1e1228a23a6ca93235228aa0dac62303d900de0fb860714b900961ec829d065e0cac1b4843b004a4c6c11b8657006e06d42c0804b084a46848c2866d827e4c3a0dac0370cae0a74029832f065609a41b4858d205606d201bccd3006d06d611b810500960fb4212830f00d23f6c7e891d31e1d012e918927e804b0a7414f8053065e0cac13483690552159421d931b046e195c95b80032622163428a93150b32499c0298003046e00940eb810520ea00240dc81b51cb63a54468866d1aee35946c38d7f1b16012c3a6466d819637446e7866d1bb94c462c09310a6370a74197832b06d210ec330823f0596163428a863f0c7600ac98cd23103d54c5e211830aa463072c9185315801a002c0e6923123261092989c5310a6e0a42988c00b256e47b4212927f246308b40e69230a61f44e47f881eca2cb45940f6530d850a3f6a985c90f04862472983d30711514b9608d92e4a6133dc40f65307882e22d2982c131007d4c0e3bf9301848e1e9a97fc70d0e2e1a7c33f825925db272420b897692c34bb44b052fd88d211dc2a646ad88c21ab2462c8c5082e233a97dc1ad03563f341148bf691d3093447452f9961a165447540098012001c06050f1873a43c2512c6950102289297bc03b23de06a297ac34b17552f8e497834b17c54bce24e858ca5e318dc46b859514f9412611e9048a5df4ab494d8e5b1afe39c473782bd12c547b68f6858ca5db09144ad52eb882e2aa2974cae92242026a973d05906694b9608e817ca57b1a7c20b4cdb92fe26144c392bd12f931966328cdaa5c70cac96f52e18236127c85f854ca5bf3dec1ed50bf847a068409a90bea54b1274144529ba5364a944b5821112bd4a76122929ca57f0c5c7bd82a321c6000a318c23d241204ac2ab91128a3f147c31848d1914e235446892bf11ad4b7604288b4a5b72aa48bf890aa5b310a422052d786a20d0c46752d5847a00ec7d152d388824b2e965870ca5a312ac26d52cf826e125435e52cd8b0213bc147830e9197232c12288c69cb74b3472d8e56a59b4b346c3816f1afd4b360b8816d1ce14b2e34f80faa30b14cc8c252c9854e11b41c452c788fa4a445ca52c580464b0e0e580e29d1f0d2c9538e8f05da39fa960c0511fcd4afe21685a90c614af62d484290c614aee1a88be2a5733cb485fd0bf04693c2e7858258a56f2fdc9478ff1093612542c652b588da11842e752498236048492452b387d60cd2958c4d90c253a5674a8d851cb23a347378607043d4ab612382512553093457e52a786961a52924c47b08d24922952c21b041e2702041c90b1552020c5bd529d92b6083c4c6529b92c2274c10989b6a52f0d441a58b1ca52b0d2c53340838696020c34a52938e2e4a3633f825897f3102c204840717f149de528824d12c149d61fc833e8b3307ac2cc9266a4e747648a2526787c6465a472c953126e44ec47245fb88f211bc2fd45c3868a170a930c47908ce17527fdc4211ff539ee1248247141d1eae042851d0f55394e15083b499eb10847cd8648838f1a7c78086b7205a01dc0e341e38b5a078a5b7c14d016206fa570c1570409225e570889716dd2b862d58ae0972b2e5467a847c9c9b03146f64b699cae2da471c4de18032004c060459f9e36167c2014cff842a08645e84cf5806600740604c05845207fa5c6c1d504692da60b48d7e966f08647264ae9826205f2446c5a103a91a862108f4c81fb104c07e45c58b8a07aa066c0cd0d42283c446824717a922368d780cd24c2223454746a1819a041467a8c631671051628a9214819b0334061811318c60514066806319ea3782066cb05019a1a8412b80630186044c1228c6315f12af687691410bae32ec63c46a1819a1a840a240cd80c6033455e8b5095c316a45b44abd80c6041493140cd971a49840318145157a498459b8ae924ce08ec314814515d613540318c05019a33fc75884230c9614f427f84bf0c92461c75a83590bbe2b8259bc14500c60494933823b24e6394c10c8105166d2e369308063028a49d455ecabd171a39ea93ad24524cd49ce87691410c8d49c60ac8204a4cf22340a2524584764912052c23b014949860b28144a4830a8c02b4fab89963eaa90cc14d253501ce28880728d1f09043474147825a051a8fdc5511c3146e61208234a1eb0c9c8304fb389de490279ac4f70309378e24f854483c7078c8eb4b95803600540604b058472097244bc5ad1829071e28a81ac828f02440d44145838e3ecc0a28147151e041444b45a38b460e1c0ea4897941e46e458280c30472097432b8c2b112e226c0c4814d21d238642a88b951e6a30225cace19031243a42a18f270846141c2ab9267035d2c1611c8c31020a283c12e8b95160a378c32f4b958472018c082825d1862062470c8b050cbe48642bb90f4960b018c8fd47918482150c6148f26828f1e440a38b048f231e440e34b9197222d445ca8b46972349845ca8b90a4c32f441068b7ea3f30744100506587ce419270cc14d1e79074e31581d304691e467d98145020a386493080c3047209740c48063029a09548748f3d0aa247e432b8a090f2227ac79ac34d0b2a1a8c33d919502fa1344096856f1f963cd23c8c23904ba09540a68f3d031243a48fc87950f22) (ReplayFast.packedGroup 6 0x2b3c66648cb8a66194432d80252142432c2c085151f0a0b6421c8335017e075c1e3861d1996061474a8e5b232e232a865c58d2076487a850c533004a428432890cb0cb63e1294bce951cb64a52865c6ad087202ec1e38623054e07b4779849f0a99428629990718c4e163281dd0cd21420c3a7e7cc4f219a41aa77ac93b068624c2567c0491de91a1e0c2858d0d5a3d92299c025087614cc3438ad50cc208dc0828ad506ca4cac7e792cd159e16347f8c51500553f3e09891fd03e200fc2508ff0959f4b941b292cd0b1a061488d8f83213641d413490ca8d0f2b3c32b843b0a66044c05d80bf01e208fc31480250d0e161c0c2818702623a3c23784751eca40ec7df4e8f822603c479691b507b638361c392c28d0f2b3c32b843b0a66044c05f80ff004a4cbc0b2809f07b60e947478f531b0a388470680e1008a340c34380ec9ea73d4c1a1891b048a23b27a9c93b1d27092448e4e8f8132195c5d58e6f1baa3a3c77c863b1ea618247494e8f888a1c3434f91811d1e2b641248ab897570d441a59297048a2eaa567c0251f9e0d0421d8661020a027c92c84450e1a3c0434f8695230202045674fcf8a6610ec33082371f9e04140b28025084a496403c932f087623146c28cd51cde39fc710931125c6166474381c9039a0abc83885f7099a396292ccbf917c622a412a88e697c7105c34f86a70e1a1d24222913b06862f8a5fcc8b51453095449d48c586a20d2c4ec825517c914ce21d8025118a2b543308365046e4cac5fc85150a6616040828a28a197133c8c94a298056103421d90cb11a2465c222870d0d3e3c048c086371451465e1a88a710d36288a865d24f1cb601448cb8f8320ea08d42e781c921961ccc266918526212fe61b282d9062247b48c24ad586ca456a462c02525ae161c1a0843b15aa195c2068113017e02ec04f84450e1a1a7c9988ad71cb6231256bd25922952b5604f843b0cc204145fc84450e1a1a7c9989306959f2b5c56a90f3159d4c1e98382551276105c4735331888a1c44349870d0d3e289406980591dfe165456352f7813e4bdc987ce5b263e289498752f780a2465a96bc025265e4b5c32b8629013e10ec04c811301e202fc05d92f7007e04e482c858d0c7e4c4484a8e5b252a28944655059a0b2140c2609184a5af009421d8661046e109496b858d0a2a1ab4801802b03d608b40e481cd0bee4c461ed92e3086a4b9a96bc43b0cc200942128237262208ac116905987b64b8c21a92a3066a0c5482c5295a5ae4a54466519782be11b48cb532f9ee20a24996c4a103d9465e028815f229611840e491969eab07247f3820302f63d540f4532ba56e3f6a98cce6f1b0a05b472c53138686243e127890ea007126c801854c9f9f4adc7e75311a5aa140c0f5846d0b9d4b5624a849903d14ae62c0830b0373125c1474025804a13e47ad81b8979317842f38bc8a54f2efc49392a720fb2efc040892699b73d1c31a432f865e093c1248082865f0cbc1218927231245fc562432f970e091458441b987b2009427c83690b1a145401581b905aa099c1978657030a061c028813121ae0b6419a923b07ea109c21c8f83081a08dc22092b9046a1c3405b81c91e02336c9938255118222fc87988b699b71034220870d1e021a7c336825522fe336a336c527049a18dc5d44527a2e62622197c369004a13e40dc82d50b1a10ec330866d262506e601284f906d2163428a802b087609a4195832f053e41f411b865725ca061496a8527232641d40dc903aa5ab0a7411b8425009541f621d8369004a13e42c6832b065e0a7428a802b0cc208fc31f863b263119b60988186804b0f640124281807a4b52012c02506d20a04336931105aa163484e907ca6234c4432b866d05020da4012858109a24614082932b05b20b4418540f7888203dc386532b881a08f47e581af215608a47c18c05078a4c960f585a7264a4c9c21584410e1a328412a88c0a64f230c12888f8a64b4c9498e9326a65316544f75327a6464c7a992c441088a10b4214834b13d14c8e386870f0cf24c84309821319422ea2990cb3d04a2286298fca3b04a225ba98ec2552637094c98ac24f13194c46336823d05020da401291850876198429c864d0b924c4416a829105b2413c19a53118876198411e853906d2461432685b90b9217f427190ff26224c54034908101294c5611e81af215608bc0c69049220e2e52988c26705220b6419a83f7209143fe11e90fea5e7014491f466d85020da4012843b26220b54979866ca6230a041b4843b09da19b2987c42b081a4c42336d2f7046e195c33652f78cc2044c11f8439016a02ec89c916598ba474a140c02506d20a0411e813522ca4bdc16a5165850204d411e858121a747bc0d54281887600941b490d305aa0a0401e930f046e195c8b2530f8cc207b431d858ca1a710ec012800d001e0da48c2858109c613b4869920108fa4acc0e68661046e4c3c01e81e6a61f0da4012843b0b02138c27690d3230a48049598661046e003c006847d039a02fc04f81eb03ce4adc2d39205081a4c3c28f842b26231104386869f04aa4c1a28fc8c312ae239c49d842d0a3d4c3e747930f085611048bf870d19422b5a987cc1123522b62869c00d001e461400480f108720cd4779847d039a4acc330823721a54ace006800f234308fc8c5864ca30b)) (q (ReplayFast.packedGroup 6 0x1d621d80750cb6044c03a86510cb60094199832d0aba15fc2bb83d9010640ec0da40839196020a03ac02500de15542ac83310aba15fc2bd857700ea08dc32b82a524de0cbc200830f20ea2e54252932c865f49bc004806f0522496419780791f7614a683a8b94865f3fdc72d929525ed0a4616a90d7265a0a42152c10500e909f616a826704fa11f203ac43b022610ec330823f0bfa0094037855d0afe15ec0788da520ea4174799915b030a027c0eb9297078a0cba012c075004a0d942c292cd05490bce4af824f12dd0a9603a80250b0e3d6c2c2823d05e648fc0288e5b047a48fc96080cfa63a4c7a012c2a5004a01d411e80cf031210540e0852905b214ec84e926d0356130c13d91ec8a53009417980750a66033c0c481c1047a027c96685150b0214a47ad873b03da06a40f385a700ee3f2c0e4803b0e660b54462869521ed1cee28a802b0312070405b80bd077a0f44665832521ba11bc97040cf80ea009429980cf0b023d6c28a853b07a20e5c72d805115ad0e5e2069295088a1c3434f8f0125e1033e03a80250a6608f4179858d247e014c8c2839705b249b4346827b00ee014404f92c122423ea439d8351088a1c34388869f0d26033c02c931f0d6e09544b6473b95fe0944318c9b9049e27921cbc533047a48fc26892c12226103431881af04520ef4992432587ea0ffc19a407585e6009421d807506ca0da4192858506360e5c1cec65b02250e5e950843b0cc208dc1cb80bd0cda16ec04c8003077a43c4463822d03fe080c0ac85f4872f10ec9508661046e19b42e685bb072e0e74463873b03923f9c9268b948cdb07ac0e488c680eb01d4152c65b05e63e1203ac2f3004a10ec03a858d0a2a3bd405e80b7022608dc32b83d1077a362c16c841f20623f6c11481cb0382332c19a83f1054a061c0f28f7907450a9616c8335084e0fc420f9291211611bc152828520d60e8c03b85a70cda43de7aa863909d919b620684410e1a1a7c780866c9fb7107c0f5839f20d62fdc7ed5031839232040f390e1199e0c3277ac43b004a01d42c6851500560bcc089926f046e195c1e883bd1b160b6420f830d072a0e7c0f5822d03920c142138fa91dea1114386869f1e021034336c66d04aa45cc9054fa99eaa09549934ef586a21034220870d0d3e3c0487b866c9b171ab446381c9040607ac2dd85f480eb00942c0807505b2107c346930d24d9144e46084ed84aa255a03ac43b004a16049508661046e0bcc289920100ea13b48c188c689db4a8c28184c3097e3df4463407589c613b480d8a2503d616ec03a92c6944b08a40e4908a8a2710ec01285812542198411b82f30a2613e446381c91fce05ec0f348c7918a1114386869f24cd144e01282f308764a8c2c092a1081a00243308237206244e40f68229039207342d3851322962e542718d8b263223164628ef485e700941e9802508764ae421d92cf0b1a4adc05d80bf004a4b3c21c8c5d24fe2b5c7f38e5b0b1a145405a80f1013e4c4c94a84450e1a1bc478088c7046e195c20688c9144a49cc03b809517ee4a3c11685a721e23ea416b82f314f949ce9859273026a4c1c1cf81ec944b103499848c7887602fc04f86610a662894463531387a20092985c11b023e06a2983c135007d4ae62c292b8a56f14dc95b527fa5ca49fc0c352cf804a10ec2c092b9a5424ade0828660a4ff04c49395267881a4c1c8b9920b246f09541268ab4a41726248b2c24f12e942fe12a8a3a9eab22bc12788c29deb3d549898ef49eab24c4127890c9d2b239c12788dc9b4b03c47df45338a724a82012c0250cb610ec29981128a6b493c74a4533804a14cc29a83650c4e427229ac0250a6608f429a858525f602d411e8135012a06bc114862303d514d601285330c4e16340da843918ba02ec05a80f1023604d485f914523a63692012c533004a482c29a83650a76427432b823d1eaa4b3c8b281891e7a06ac26191ed8256140a8b2c365213a14ec16c8009247e4ae402991849eab0d9484e82d9047a10e405f80b50176317419a9165025613bc0be8f551ead459684e84c10a7608f48f68503256e474c91b4535a416195c299823d08764c2c2128535064a161418d92cd222606bc88ec229045e49fa29ad20b004a14cc11e8657087614d405e80b703124b8c0d48003026a41d41ed9267086a459229ad30b2416444c21d8657084a14cc11e9249004a0f6c995858d0a2a14d4015911d00a24b048909333a63a396c98f511d886a317411e8fa11fc241d488e532b847a16049678631035e0c54117823126214c2e082920aa5c74adc04a520b8a6608f4012843b0cc214e490582d906ca108c93c93170622172496bc03b051d4b3611e80b7031242ac0d580390129482e21d81130a6610ec33085390bfa08f401280f1087202d405d83db2416163419092c31d1e02547e6846708de4a9c90490a51fcd4b0e11e8135235643fc0f352a784da11e423792318bee0ed2905c3db1c1a08f40788f2d087214e42c392cf18ba41648da920b23f93d4e08f81aa97572de41278bb695ff2bfc1278b20918f231c12988d891972eac7a945338a66194432d802511960d041b2832506363e14041c0bf01e2027c21d8425078e187491882030106465c5f1930aa32f01fc34a4083a1964a9c1278082a1970914850c24915393a566688c3d19b2) (ReplayFast.packedGroup 6 0x10ec330823f004a0dbc1ed81990bf21104387867905e60fac2688581254613e416584e3073a0cbc8c28533255a169c2dc929b0f7e184c3cc43eb847e163431d927d03d607b40e690d725560b541348524873b13e41cbd2ad25364bfa179c36f016207148a481510672423c08e901b04d218ec2dd42a5804a040c21d827f0cc20dbc9508c910b960f4421085810a6e048411481c9039a0fac2fd915d04da0fc42928335099e0614977427f8216009213ec2d90b1a0b44165918506150666215842d0852281a067ce7f1b0a0abc74340838e1a1afc0cc90ca80e70ce48d182a107b500ce00e8fbc804b00cc2ac855d0afe15ec2bb82a5004a10ec179808300e610d41e385d30cc20a8c1cb8f65019d01ce152843b00e6044a041c2d90aaa156411f92a1262e108c041826704fe0c448d0801b065e024a039c0330aba0a9431880731f5105761cf81ea80e700cc318865b0cae08dc17985590aba15ec15280731eb605749994073806615542ac855d0afe15ec2bb82a5004a10ec200839d24920f6c03981eb039a09f47ab80cf9cb606140674073881a169c2898fbb030a173c7ab90751f1601ca289c15d1cb61d321cec2d90aba107c9368073231a0e7c141907524fa3e42179c2a508760e74152843b05e6044a19dc42b085a230a179c0330aba15fc2bd8577054a009432b8513077a0f141cb82f306750e5e1de82370cd90cee1cb8f5b222e0cea179c23705e619b60e48fda85e719b47ad91171cb60bcc94a84450e1a09542e68a928a27195c019855d0afe15ec2bb82a5004a18c434385128c6308dc3184513881a144c1cb8f550b9a10b439b4687846e18c43368f5b222e4cca336c0991abd18c60e4820320f607aa2e6c69f0d6e01dc11e90fd035d16ee8618524872f10347aa8397085a45f21cbce95082e243c49d433b9cb62322019c2a508760e7401941e591d222aa035c2551635015e21a833e806700cc19d843b054a061c09881851f763d6c8e88025022608dc32b805703ca0ce42c68269099e01546698f5321220e5c83282c505b2464c186806b20e90e5e2c68f5b2006447c34341e586d216141ed84351c1a1e0c6d281e522ea42b47ab41e58b3213344dc4057877a0f44665833924a23bd41a083650bf611142dd81e50e1a224c0aa922480670a9419d8025072e0d041b283690b0a111438686bd046e195c02b83bd0b9a3e540198e5b1fce033a019c7a91ee204dc66592511dea0e8c2d385bb21fe00cc26690ad1f521114386869f0cda18c499482f300b213646c3466d888a19b4376c251217d19b61288aff00b2095433693228b9b1a7c3768ccb24a23bd42fd85cd0b7600cc26690ad24cd224e4498e811d29224e206869f22e6482c12a859515b100ce2fa90ad02c2057490080328ddb103472d8fe7119245cc6ee40578d7a195c11b83970b0a0da41b2834108760a9419d802507b6492421284351c1a1e0c44988d125861ea409b8917067e015c376491786ca4afc150862b0f7d224e21a89171dea0ed42cc84cd0392224a48bc2a1200d234620684450e1a1a7c72d81c51fce2324179930f22e6028c50e439788760a9419d80250672163428a8113046e195c4688f53077a332c72d81c51fce358448b909d072d3d4e7a9851500563cb419c826920ca0f6c96f8e0d05460b7c17082d91f5a4b8c97092a5007d23460128f5308760a9419d858d022608dc28a802b1e5a195c19c8269053e0f4480388d1225a073483a81a103cd401e7ff8733144a3f6e2cc820291a3396c7f388d1122f0bcc6ee88e5885a45fa28fd2e50a050cee0129257059613041348587211e4194313858109a20a9421d92a31372140c07192e5022608dc32b81eb03ce47f42d3812b02f63f9c7d683db1f320e7c2dd8e8f210200cc20682df0676109c220870d0e1e3c0433c8d5f11ca182c28f8f090bc2245a7d6c2691e520a8c3764f5387ea0ffc19d4f338e1a110a77ac3f124e93a3e008800701253a065f18ca1127136960a791da9b17133c23e49b9824226e26b0cfff1fce23224dcc229039a46ca35ec2a51f0914a611e832f0d7a07ac09b85289197231c0bc82bb1cd5231e74082af1d1123168038d1c85030a0414547bf88fa06348e747a9847a4bea1f5c3f907d617ea39dcd870cdb36041568d828bf74c241d145b588c20a9a299c23f0c9914a60e68f90854b00948394083847e15542ac82d9084649e498b8d6125660a3a037d2930889009601285770aba15642aa806f047a020c29482a50d7a04dc5ca81cd03d514a6082843b004a15dc04192a107a61982041c0250aee15ec2bf855d0ab2155403780830cae196c7ad8ff71cb6103411e832f06660cc419681050a6616d4869823d026e43345ca830b061e0fbc29445b584fa073498f81eb0856169c220870d04aa3c04784896c8a6708f421d8075084a4472294c19f20e9020e29480250af601bc7ad8ff71cb615dc11e832f0876044c05a80bb0a6616d48d580828a671ea412487c68a5310ec01285770ab21554199806f047a0cbc2fe86610af63d6c7fb8e5b066215fc08980f123fe3f9c93c91ab05223a3c94a92a70bf63eb43df432f82363d4a03ac23d0356467c0d7406f80ea00942aa85590aba15fc2bb83d3254201bc196843b0cc208dc08282a507a219b4200926d050614a2152c5cd0b762e52041d1d303d5))) (q (q (ReplayFast.packedGroup 6 0x1c8434485fe922f0574866481d807231b4062832118f91d061cf85ce8dd7011c3a0461f863e314a274c4cb09d117fe15d8ffc8293011c134862d0c56046c4b0847d08fe128c2ff861f09d2327c6a486090291187e315861e8bff18ac2ff861f89d234f22ffc62b05763454274c3b10bfd12e615a82bb1a09019611681ff02ca0fd41fd81850c3e12e425484e909ca12f426083b500ca2a4c6a840659ac608b40ff8cc919a208c40e08065191e32fc0fc83a7103a2e642a98b9680cb019435d86eb122e324a40ecb071606177c584471b9a320abc62d44b9823608b40ff81850932187c316862b07ea0fec4b0847d04d20ed438d86250c4e13ec50e8ad71602349c40e82af192e33c468983a7097120766208c3503ee0e9c40e471b830a0fd41fd8269076a08b40ff871b143a2b5c57f8b0198b2348c1578d1495ff20940fb81fb19292b5e61c8cb9055e32da38dc269045a07fc0b282a909f21c6c5498cc507ea0fec13483b51aa207dc412c82b103a177c4124a938c52115432f471b996a3254679871b19f928761fa83fb04d20ed411681ff1036217c43385e719fa330c0fa8c9e8c3f18ac25f861f0bed26e668086071aa1131e2638ce092c318b4315811b04ce129423e49359a3e34341578c5089c312142418d1286bf0b9c24584e106bd1af611d86bc925b0d2428c8396925312f42648180922f01341d3829a921f146c1cb48e984723cda468c2d91ee9231e11581fe9127088466581fe8f8b04144d947c38f8624b41a189348f870d441a58bde8f5308dc12e47838f0635cc6ca81671af51e0e3c1817302da38d23c1ce4f02d2398a3a6c34f06aa24a236fc23b0c8d1af632c86488d5b08f40958fa28d1b106421e8f471e111a1e386869f1e021adc816807723ed183e30786348cdb07348f28b008a671704299406f842e01ba30bc23b0cae47aa052c6530149185629590bc8b8f14f42e3864c8aab231c15d82b51cf90c0e2c283028a5318547e943eb845e00ac28a8225035d0e7694886de872f102c30b433386861112179c24f15f9074e07981d2854b093412a8b0885231c3455041b584a61e1a056c7a704921f12054c249048a090c58440838996410a039c42b085a25ba019c0730aaa15642bd8577004a0dbc21d8033015a02a41968333010647440c28f5b030e417409881c9021606d430e90ac836b19842fe81b5072e026a0dac23f000647fc0f54083806601cc7fb80250aba15ec72d80830cb602bc1ce4139881a4b4a041c07300663fdc2bd8e5b0666009405480ad015e15542ac855d0876042c33085fd01ae08fc001930323fe07b41f581eb001e04e485a403380e615542bd8577004a0dbc06f810b02060a4432886230c3a0f4c1ec83c7036a4a3c20690cd0246020c79a8f5b1f76332c7c58ff92102430c019809a810700941b7819908821c3434f80df251e01dc2ac855d0af615dc1798529054a42047c58fff1cb6081433680830c6119b612a8513849a2982179c01702be396c35b87c2854b026c008815f05e50a46039802506de042c06f85550ab215742bd85770876198414891d1030a3d6c0c38131054a026c16c8397a62e108c13391a0854b08fc008801d1eca462c88f429188760094039836f0216198411f80df0aaa15642bb829105b24c5c93c808f04ce4384090918a852301cc012836f0af615742ac85550876042c33082a51cb615dc11f8103081a0a4421a8513065e0e5c1358df28a27258421684410e1a1a7c12a8a7f082e28aa152c23f023a445c0af81c9002e30fa148c02500e60dbc2bb843b02161984950840d047e040c06f85550ab215742bd83db054a0cbc046829104d20e5e8c58528854b43840e482a485e7066410284410e1a1a7c17992ff253a18c2179c247049a4bac5bd407380e600941b782f305b20e5c79a8513015e0dbc89a83d307b20f1c66590cd213601dc206819925a518c64db8531849e275a289c3391e5241321cbc0730c4e00941b780730cb61944179858d072e02bc1e3819907b20f4c30e80b1015e14540da840d1f9e46146758e5b040a14c21cbc02506de16341cb807285e701cc179851309ee3d6a2ddc13503cd14c622092ad0e1a46c44b6451380e60094179823d0cb60dbc3118627235616341cb80af016202b405483eb83d607248e98ad7255a396c3c042f380e61944012836f05e613dc79a91350b1a04c435683eb00aa0f641e382a687d70dbc2c68fbb0a9a11d48e883391de602b405483f125890bce17980730ca21ab42c0865b004a0dbc0818397016202b40af8e5b073b187498f8205049249da1cbc0df189e06d2179c073004a0dbc83842a583320e5c220427f9b0a05a472c427d897e4b9a039c43b04fe198411f85fd004a0dbc152827d00e607241f181e703d6046c31d85b90b1a0bcc21a9167078a383462e91030152035c011800323fa4162179d06d215909f616c8537262e108c346858d04fa0b7e24b92d680e70a940128103087609fc330823f0bfa0dbc179843522ce0f147068c5d05be01cc2c685150c7e18ec298802b24fa07ac0e6910301524c44011816303e24cca039c3c5265e10d462e8e0d22ce4a8c03980a901ae000c7969059260a008a039c3c50672037c0398f291eae140c17092e885bf0dbc21a8c5d016207148a48151226e0ce408e82df1f5a462c0f842f3881a) (ReplayFast.packedGroup 6 0xcd408d83f50c560ffc316805d00ca0a4c25185dd0b8a0cdc7fb85b1079e0f2c30c45b180ba08b42d88a85152217642f3820114b918663d68a6b1f22419a2eec3b9076e1eb45338a6b08fa0d24536855906691716251829300ba18b41ff862b07ea08b42d885d90b8a1edc54385e114b208047de83348b8b1764316862b045a177c2f187c714c208047de83248b6333a48368cd88b070e2c3168629095e40e42b2854519b9154e257856d204513a602e8d43189e31c2167ca7d0f6629d423e85a909ce29ea14cc62914d229c42d48a6f0c4e34ca0bdc5811a65057667d805d0f6618b4315822d0236126423e84c3097e08046608d4903ee2952000c17b00020194167815d18b6340425790790e3a3e9c14c8d1882bb0b3c0ae9234859f00040bd84e902ba019422885530c02187468a82cf159e31622a9c4830c52197c2b2924f095e136c38e8fa7199a0a6461e42cf99fa05e462c417b89d2057469e8b9909d2057469e8d0d0c5605ec23085f5074a3264628804d00ca00b4927867482f713a40ae8d3d000233dc68685a700ba18b4315822707da08b41fd811b03d60e8c644814103ba0e3c0078a4508fa3144266816d197900062a98001090a12040bd4001859e1c7c38e87210db23e9c34480011a26315414cc4af1a3900067d384e900ca0a640008c87188a012439c40018946019431586290b06173c1c582770002411a2c1c6230c323542167c4af00ca18ac314858309460a6426d84dd0aca180416785cf07163464646803504ee1b843458c5b009217fa14cc4a3095e13a4032862b0c5216c467e8cf1190a186401a85cf071609dc36b8fa70b8a30d464a83a5009a0a622e2ccb502e231022d8c17902de30e4251862b0c52316430c85cf077a30d22c1c06519f6160c0bc8c548b07136c26e85650c020b3c6a644e989d2057402e858319ee176414983f5045a0fec64c83b504060e9c0fc8a588b07057492744e9999a13a40ae924f00ca30f425b8565118a408a274c15d09d233622a9c15d19b113a627485d90a6b2b5c4dc44e982ba0a4c29a44b9845a07aa167c629059d0576169815c843f3e9c68e415d82ba017424c84b900ca08c410f8f8d038248ac5398a6d0aa628c210fc58719d9057602e849909723382032c2a9043e05747b8806509d2116c38d44e989d20acc1578d0889d331341558c4480cb0aa40ae8f7100ca087c6248d050572346c270cd2708b7114422d44b9897a43920aec21f00ca0aa40ae90cd08fe114c583845b8c52116a23fc05d07fe0fb41868c4f0615116e31385870cbd057610f82a900ba089c116847f0a0a116c903815d043e0174154847f0a0a116c627806507fe0fb41858587160d116e02e83ff07da116c667830d0b060c4a23fc21f00ba0fb41fd847f1fca41a223fc227045a171222dc231044e1aba10fc45b00ca0aa402e8227045a087c49a445b80ca0aa402e845d1fca433422d845d897231241568c4486073ec462682b51a35019603282a90605116e113822d02b90c0e02e8227045a333410fc9171fc905ee2708d0f06063462032c065057630f202fc1ff00bd0196043806518a1021e08d84991605019615c802d1a520aa402dccf700ba18ac314822d193201143e48cbd03fe05b40fa8a6100be34f47e286bb0d12016c40e80650c0218142ef8d3914b2128c1de85ce80cb05b4314805d14be297410f83d303ae295c85785af1a71017e31584e880bb08c4116806502f6017415485b1099e332c4b0808708b6314415c805f1a51116e1548ccb046208b415d82b700be3132043c2a9199608c41168c451a1a0af4684805f9c3e0ec402f405d810e334422d805d187a01940bd81650236116424f84a319b2117423f44a5808a17fa23fccc919ca324c3048045143a137a22eccdd19aa159c18f8ce088b7333404380650236129202ec08700ca046c02e84a308b5017661e806502f6059408d805d08ba16c4267845912c211fc66c856d09b61c7c36c8521199916c60438cd08a4300b484244a5894a116a22ec45d093e337222ec08700ca046c22dccd108b318b431582691b15017661e808700ca05ec316862b023612a44b0805d08b2347c69a8269093e11f222cc06502f6021c61e84a912c2046c02e84ad010e18b41ff823307ea0fb408d8cd119d23374134849f1f55017602e856d19b101761ff834107da145418584a902ca18b43158ccd05ce11647dd847d04d2017222cc3ff06820fb428a830b08b2116c01682e704ea1b6c36e86d90e4a1cbc38f852119b212b426f860108ba34846a483b1186911762d485ab08ba11642d88b6716c62d6c30085dd077230d469e860919f9021e61e806502f6021c66c46759e960182043c06502ca18b431584af056a19d413384a512c23ef42668cc90e4e41e4043860716023522043d00d09be1594341862d0c5233740438cd48d0715ac67046758cea33346728485005a01240b2862b0c52128c2ff87430d06180436c85cf07162eca33ac2b5095e01240b28aff0cea33c257fc165056a12bc024900915fd30d63158bde95ff120c2578fdf204641e4300856515fd2f7e26685f49767121415d9024973318746a04b4396862de45a5820d17652c1e38d8d26960718b43158269238d1c9e15a80490e4d2c06252862b0c520e7c2e786231aa12bfe5498d0095af18a430082ce943b)) (q (ReplayFast.packedGroup 6 0x3e941f683c5094716a479c8341083209a400b800f04ce112c405888505aa134430585d90bc607b440f90a71ef9112e2258440890b008400b800f003a21b455083c510d512064348f39100511fe20d823288b311d4237846708f21db4880888a889b1db4031880a889710ac214888885d71a7c78082eb0d6d0ba63aa834b0f190a6617482e70d5109ee34f8f011e1a0e3c7844001801e0074000885b053209ec3b380950102165434f86a70e1a1d24550902d10c211541338de905ce114c6f6427b821a09ea1b9c26704da3c0478485a7074509ee14c800110b609ec20c886108821c3434f8f010d6e105c784902d05ca1f5c28a867106fa21741e988630b56173440042998002216c13d841910be0f0443084410e1a1a7c7808f0d0d6e3c2481682e50ce20e341de885c84f70a6442f83c104f50a6621788668003000414c83730f16318c3f78245020a20ba1b9c42d06c6218214cc233083609ee430842b10cd000620c829906820004229886108821a3413d870d083e1a7c42e838f1e1909ee20c826704da1104346870d0b4e1a7c786838f07462172000c2990832099c000827b0456089468b845119de2184220870d19423bec400400186821064133822d044e000468c8cab08a2218467884410d1a1c340ed8ca110010a6620c82670466106c4308687088109ee13d886102bb1144226815c84f70d0413384450d1a1c342d3869f1e021adc81680770a2a31e442e8f39100209ec3c5824d103607240f58237048e20ba13dc3410d1a169c222870d0d3e099c780902d0a2a1adc03b8c7910ba3ce440087170cfe09ec0828259105d09ee0828103105e1d9c122917f0fde1f5c78f8f110f5a083c40d423384d6099c8c6830d0a2a05ee03b86a882bb099c68b8d1908963c6a0a4c50b0a1a070a043c5550e7501962e5911e80bb01745458c2709ae2faa02ec05d1512134c535405d89aa13645f4405b883a1af2025c06311a500d61a58c0a806300d41ec8001006a00c402e8fe507fe08cc11383f507da18a402d827b0095016e0008c47006b089c00090cd073e017425c8fe4806300041e283bd219900060a4808719b2046c0a4803508b2128c0188087187a0004032856d199a148436c871f19ca493c26f8609199100d666680010062019461e8149010e33642b685210db21c7c01a403199ba00c4000805d189e33341748c60806333340a4808719b230f4016814900020d0423f8065090a1b2437086d90d161c7c02d815d02f600c42b292d082bb016c0ae8c3c80b705240438c3d0236336466e8171093e1164658403184d218b4315811b093e131c23e4001800200c402d8c51010e312202dc03119aa000402d8d1f0002138202dc031010e343466a8087005a0b2402d40318532335401880010c3e3122018c031029300046684031853233540188481063e0b24268806500ba08b467c817906e61f240ff8c9d197e294c0fc814886e7133c2658cbf0dd6351a14cccd50062120426880650ace12ac6668c3d249e136c3908689094a324a01ac373196100c60008cd1010e336418f805d046200c401a82ce806300c4666415d894a326a018c031090a09a4032862d07fe08cc1fa83ed0236338466e84ab093e13748118fab0aca14d2018c06500ba1c7c36c8cdd189e3184018872d05c605ec2c28cec806b387c7ff400189d23334000847f052618b41ff862b07ea046c0ae8035093212f423e829909ce158c19b80bf19ba0b9c43b82550f19139e2bd8cec853318b431485750a8900d666c815d00020a4c1ff83f5066e01747fb8cb1053200d2167ccb1053305c461e417b8c5a18a46f1415d852600041924035999a000423f826100ca0174316862b0c52046c641803502ba122c0bd849905320b9c5338a7d0f661ebc53f827508fa1b5c25484e7097a12fc2718a7b14f215a428b8d470bb619aa14cc17b093205742458c83006a000423f806500ba046c14c82cf071609dc370868b206e3132167c62b0c5218942e742998c5a18ac1f6862907f60e8c6968299071e0b3c54187b50a3211f42718a8082f705746418035000211fc032805d07da18a41fd817b09460e8c2c184af0aa634b41c78a8314ea146481c4553a10a3cfc2a945839a5234e4173838f14e905ee0ae848b190600d4000847f04c2019402e862d0c5618a408d817b0b0634a41738a7d0f661ebc53f827514f2145c23e86d70ad212a43698d370cd63ef42628cbd1a7a179480f458382f60574000847f00ba13a4173856d14f113a60008cd482f705742458515190600d400080650c5618a42b2817b095e136c81c871f07160e3c36c8593210a34b431185ce82f70574000847f0526019402e8d2905ce0b54533415d9906000423f80650c5a18ac314815d1a56127c2a2856502f634a4257903907160e3c69685cf0c4634ca0aecc83000211fc032805d0b0616c42e2815d09d20e3c53487b519ba0174316862b0c52046c627849f18da11f4271854482bb01741748a75071e057469c45c5800211fc2c185b1190601742e282e914ea0e3c67245c5990600042c185b109a20a4c032805d09d20e3c16a8a688b6318ac31484a30b9e180431186251a821ae46a2805d189e31d22c1cc83000211fc149806500ba18b41ff862b07ea0fb41fd811b0746128c2c185dd0b8a16c453383cf14f516c61fa83ff0526) (q (ReplayFast.packedGroup 6 0x9a4133837702b90656133826d03290376017814110f6099c136829901ba21bc0cac41f074503760a081951122106423a846f08ce11e4172902d22763c8c28a87df089a202c06e920885cb05043a3867d0b2a1db4081810b0f2a091c422429982820654317847508de119c0108017001e11e400e85a70ba23c240eb8747089a19f40858367108a21b41218417103e1f7c0e48233847a44920cac02f02820f4c43d4141805e0d0413381950466111438687170d3e3c0433f8f0d0d6e3c2481680770b4e145463c876b1f721f7444181410f6a1ab440381dd04b2095441c81050f1d05061a0802f04661114386869f0d6e01dc780902d0a2a099c78485a718f206543b5800102ca0164007869f0ed63ee43ee8f01205a14547848f0d08ce1734403814103ba077c6b84233832a00bc11988690ed60bac2ca4233801e00740ca809500020aa41bd8341083211bc233823305d60a643b48fb90fb60f9c30084450e1a3c048168f230a2a0b9401992090a061ecc02c8d6885330a647af42eb8682112a119c23300010b963b0859510050656017834101ba0dbc172838d0e1a1a7c780902d032a14541b382ed05d61f8c25184191e460f4c44e42eb9e020d0420c82eb0fb646f44018f2307cf0f4c43942ed90d20bac43e41959e12169c317847508ce099c0ca8547082e1c24176438d86821112176c87118f221f2172c36f005e0d0400082a908de119c1348267010e13f417282ed083e0dcc7af42ed8206042c3c7824710710b96222870d05320f4c434423384d2099c7428587010d00be1a0838b005e08cc222870d0d3e3c047868f09071a0bb41b7834102060d9c780902d0d3e1adc20c83e710e21e5c172842d0ce10f9e780902d0a2a0bac78a847f09010bb61a08001046611143868f01205a145434f86b700ee0aa413382ed06f645bc1f38485094a23a42558fb90e121dba255c1050f0a09543f544a588ea11bc134801704d6007408280c10ac60cfa242c2ed005e099c31786631d090bb61a08233088a1c3434f8f3907160bb41b28f01205a145400082a90c5e12143b48be30b9a1d6a242cf01205a145434f85951f7211fe2e687da85db1d842ca8365090109ee11b8bba846700bc79c800108ea11bc2338479089a202c06e836704660dbc4454233801e008400e801710da18bc23a846f08ce11e413385650a3215141198de5241202143ef423388ce11bc154826904ce05762808086805f3ce41a0800104e209ec3868445089a0d9c437400182ba11fc176887b1e721134000836b005e0bb40ae847f10f609ec39a8233000218bc233826908f2099c242838f07b20f1416a85cf1122221471684d11daa0e9c305448582ba11fc176887b000246641ec889088ff08cc193c45308aa11242278d311a663c6a176c3d10001071e082879482bb08cc22281c702ba0004133870d0d3e3c0435b902d00ee145480e41c7805e071c38682998d3e3c0435b82ed2059071e119844482bb08cc222802f00021c3413d84b8805f00bc1ec8000805f08cc14c848504d208cc133802f1d8e106403b815d038e21cc187909b0a2a15442bb8f051139071e0ae8233005e0a64000841908ce003c040808505d61dcc3f3889d095602bc3cc842d08861c3478081c7205a050428a85cc82bb01dc119802f053200042638327010a05747b08f0882bb08cc0ae8299064e0bac133802f1a0e3424317846f08f216a423f84251e3610d42fa888310f2177c762447f805e08cc14c841904d211fc62e9185084e0dcc799447f8b5608cc133802f1d8e0a640008479088a1c341dc84a520be15ec76286031d810c9e119815d05320004317847f064d131e1338ec70c5e119c134826b08f23e74187909b0b9e14542a885771d8640b42d4874510fa19ec75386090add12ae134826723391296780902d0a2a1f8c251c5cd101d00be00084a306d600ba251c2330532121635b844b8d3e3d7a017c2330532000401783610ed20bac1b4876e85d710644968fc30a320f84877402f80ee0bac0178081089500be000862f08ea119c2c2802e889700041b0823302ba0a6422580010c5e11fe1e88424889709ac133831310e60c9e7b0826704da3c2487985a7074621a2175c00106d6099c119829900020b4c2228da31d961c3434f8f010d6e3c2481682eb0c123aaa175c2670ee60bac06283711c06227419385671d990bae3b9800f04ce007404a8873010237a214cc2330002057414c836b089a3ce41e8887a85330004119815d07a22244317846708f2099c43d85cf0b523b0a0aec26702ba1154763423380020a641ea844b07b20bac1a0823311223d8c23f42eb85d6112c23f83d107aa21ea057c26904d610e4057447f88960f14317846708f20e2c2e7847f07aa224223fc7350e1a099c2d48ecf1a26344422a84a28897106423f82eb0e1a0f1422540af815e0cda23fc41908fe1c3439a84ab08960f0c242447f8d3e3c041a082670d6e01dc8168515061e12e487983d910e50a6600083410832099c14c84a508fe08cc255870d0d3e3c0435b902d00ee145418784b987a221a2255c441089610ac1dc888288ff0d041e4847f10d108ce43d886f083e08ca252c299000209ec386873507b212161ea838b083218bc23384790b9e121444884410856228a242c3d50682099c87987470cfa1adc03b84850466) (ReplayFast.packedGroup 6 0x71c1b68116821302bc0e3800f003a13a44198109012a1d94040885908de11e413383d707820f341ea884f107e17d414c85df1bcd042627481090f12095442c4109815e04240e34567802e000c78d8227046200c40d4409b815e071c224844f022e005c007801d0c52444478d809b0005154e43b80810ef913a612480af038e033c1ea8866836b114c6348c6b089e112478d40af89d209242b384e9036a02bc2a9856f081a20cc21585798b9a110a2b7c2490ec9154e0da84e90ace154a20cc2550f1102be20c80ae85330a6441741b5883215bc057c0af09d2045c2ae81b504aa13a22b7c4e90ade045c2ae82530eb915be274834b0ace045c2ae82530fe113a608b84190ace21dc274857b04d2099c2b782d510cd15be1348267068614d674681951cfd13a608b856710ee099c274834b06861df443385350aea3a8c1738e8489d33a5c20cc11704d2099c2be841906d2021c433441989d2045c124841889d313a408b857f0f5113a62b381170afe15bc2748567068215e42a9c1050216154a2bcc56f081a0d042a885790bca2164215844304aa1c2c3c4874b0e06193c41f85d9086e14822f2c1170ace15fc2b7824909d3171443b800f003a13a404d87eb010a377a2bcc84f0492228a2b7c1170af215fc1a085670ade1794172810b0b8a04142a945e59ff61034222870d0d3e03e42f280e9248a20e22f2d2450ffd15be2b782490b8915be08b85790afe159c7fd824904ce21dc40a888301d2384c138836910cd10fe21f87fe81bb03744414567822e131e2b383e70afe131a26fcda309be36b22b3c5c50002045c2ae82530fe915562aa85671dde181475845678c06182475a45559d663bc43038eec89bf0ab46de413984a21e5a093c79704aa227a08bc1390186049c23784750ac6045c2b785e5018609ac133855504aa159c26f45e584d6099c2aa85670b8904e6093846f08ea158c08b826904d6099c2f280b11f160cdc1868427086601dc09c81c68bcb11d42378563022e15bc1c645dd9542176e20692ca8b7b20942f085e31111143601881aa824f049c23784750ac6045c2b784a389be09542e2412788de11d42b18117024e15bc25142eda2da45aa093c2ed055211bc0938433038e045c23391af0ca613f408584810a190bb623a846f024e10cc0e38563022e15bc2de840d0216120417645bd8b7a19941ec86188b7b46bc251c4a304aa187a251c85906e7091c3cf4323847e44ca093c62908de11d42b181170ade09a4135833701620dcc78d8405083a071c240812705db071c08985530b7a219a093c46f08ea158c08b826b04d20cdc058862906e63c6c20e81c7090215bc23382a9022608ec286825d0ca613f208bc4530bca0c8c2ed82ed05520dec08b85c504aa469426f4117855211bc233826904ce108c78d8127022e342c7c342ed8bb6179419184a306f60bb42118f1b01e2198a251c5e50cea1772136c26b04ce09b487884a28ceb0d841a081c7081a16f6222870d0d3e11bc23c810507a20f641e285530b7a1e7c2fa80dd049a42b441545dd8bca469408945db838e09a413385dd08b619c40e3862905da18a42ed45dd8c5217741348d2704ce1c6a338c45d1269198e43382550f15187e12487888c33219c124882e8bcb042c2f28859048e040c3cf45e584aa092408187888bbb0bb42edc361000210341a085c510ca21d4215836b08861de42e6d00b0e19171600088a48b7b220c12a878e8b6309244524583800221d22b7c26904d610e405f83368acf150c98b455588ea119c135826717360c3418784230a8d154e206842b08860954386875520161e32240c4810ede0d2c438453584d2099c1b582d48a4309a413683b489030d242404519a2ee475a28bc7c306921d32286c26904ce14346d782ad056a366a286c26904ce3adc0ca8ed28a174af438644e98482137429c86a124c1131e263868f0b79139e108825889c33c443f6443f881a10fc386869f23ae0f4c41c44df80021e6a26ec2410a72191a26dc24121f5131e1bb83e788460f9a1c9d1d70dfa0e4a0e3c89b038e092442244b98842195c29c914c838f071c44d44ab8a72155a0e3c255038d129611b911e894710841d144858cca0332240c3550ed111fe3868f01082111661a58442889b090c124882a8833157412987ec87cf09ac1338b8a871b1d5412a877c86e7005c0078fc900050c9e43b913b0fd50bb6000886485d71e7c05187f885cb00044294299906609c441c40dda3762052017c43318b90006000802f019f033c134826b04da0c9c22a8449089e0aac6928d270805033e13384550892113c68c8d171e3500be000826901ba00bc15c82ab1b0500be000802f019d065615d889482bb04ac11e91ef1e39033e1348267019d0376133802f01ba39fa0a0c2bd1b31037613482671cfa000415982671b0100be000802f028221ec06e87bb02ba065414c82a908de119c134826707a6140c465429986de003c010801d002e21b43dd82a90c5e11d4237846708f2222c28085450a32135c6db4195801e008400e801710da000413482670eda116404a808100b235646ae8d57055a161c6ad415d828203743dd802f10f60d04000841f06e61a440ae844d0eda075c02c9041083e18bc23a846f08ce09ac23c8267032a0c4c2d385d12352188c3ef853b01990576154846f08ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10ac39b40d98232134406d80310306027c1678ced046218ac1138629045a079c52081df0c46174424d81ab14460b0c03b815b0682114406c8a6b0d2a23320adc11909a2036c0188183059e08b411381e71482077c67686230c5218ac2e8849b046206ac51182c3038e0ffc1f6830b19aa115406b929514d5036e08c84d10062061c06d8ced07ce18b41ff83f5045a056c028833f066e15fc92e4127824e33b42288031044e18a41168a93038e16140f481df149a293c50f8a47058610ac17e8f971485036e676811907ce13440188231044e08b41dd8a93249e061c20c83030ce215fc2c281c7024e070c0f480db03be287c16182fd013110666768119077613440188187249e29cc22a85fd04aa04144b143bb877604641f3841919da1154018822d044e188c0f4811909a218a4927843f148229345278a47060619c4215840b088215fc093870d1492287c7808708887f188c0ef44198232134467686230462070c92783bb006208b411381e9017e077c527825512b90eee1dd811887cf08b43e483bb89a200c40c3415ba12a080c0ad438d8a3633720b7c1e71fb105ae0b7816b195105be018817502de328a1b9c031045a089c0f4832583be28f20b5c17502d632d208cccd919da18b4315862902320bac22d862715260dcc0188cc9194e077c61e8cd502e60c921b9c00125ca3eca192ca4105720acc666902b19a1046600080310c5a18ac113822d03d24b543108325160611f4261811902fa141208cc4e502310c96238851e85d7188470041df8062077c6548cad03ba31fa0efcc8b03b6077c64242e58926099a161c031194e31840cb8cdc84db2fd45b08f3917cd09ae4f189a704d33ce44ed42678b02151a0e3c62b0c5212843a0413986063362093c0310462089c0d48fed02810466282857b0b0e0c92084c4610be9037600081af035601a47b340cf800206240e48f11235a03d41f58bf700464b049144057854245d2020c2290446079a017c001093e013a010c0010082000a007c21b04b100060078249001e0dcc00780010b62008407886290842441a010c103020e00840178249001d00be0e3840d111200044528057005e1c3434f80ce80af071c02b809b9e922a82010c107038e1034081800f078e0084386869f0492015e3be81c701f6460402b809a819f103400780dd047e17040f581c90899003e0078859019e003c0818418819f003c3b280cf038e2164215840d02120464221870d0d3e46043e981130c5211bc23c8139024e093c1ec83d1103217d441c90ad23ae1ffa09cc0f1001e216413483c7077a10dc953883923ae094c27087fe824f033c0e3800f10b210ac3b281090232044c0788629049e2064093826d07b6484c21f4127801e413c067c00f07aa033c4174119801e0d041a5835510660f9c4244109801e0b9204dc00f0b8a154c3f586650d1d015e03b826b04ce17141dd8552805f1034010c09b04d209ac2208445084e0d0419a401d86aa1112007c10b001e1df40078021003a026c129921d0eb90086007838c802f194c347400f820a003c27486530945003e007879904aa228a007c601003a026c01085d900ae041408c800f1c32042421a8520801f00bc04d801d1e7a041430082c30472097432f86290ade11bc00b82c308ce180427f800f09aa335c85284c682330b0c09340578042026c23a846f08ce09a41358479020a2e5408c87f90bbe015c3f9411988de11d423c8467172a046401781c7058611bc09c83551bf237dc30286071bfa37ec169919a8043180408280210ace11bc23a847908ce2e5404d826904d60cfc21a85f51bfe046612982ea8043153430082c3003a08e4017809b1f2a062408c8e19160a15f432f86290042339c11a40218042003c23c81d51e3a1b8c2a18fca8afb180423784790bed046600e8189020a1804161823904ba15f4237801702c20b0c23384ff020a007411c802f04d211e413385f50cbe15bc31483c5205e04647c386628afb11bc233860109fe15bc09384d51d3915be3e382550f011536082854d08de11d423c84670136007479e8b950c0209a413580570be9159e3c382550ff1153600e809b08ea11bc2338479020a3cf45ca85670a9a37fa2b3c46f08ea041423c84670136007479e8b950f0e37fc12a82ea8a9b397c0db8ea485870b0c00e850d8cae2c12274cb0500391166215845882ef35d40b481771cd1131e7208d8702e639c2240d2870e190c9e215917a803b00bc0e3801d0682042c082838d081a0c9c3f5879f085a45e2193c02f038e00741a0810b020a0e34206842b08861c3434f825522e61e12174cf591e450b0e08284a284ff02c40e2401d8216026c133801d04d22e6c84d4097813e1a5200ec10b001e007404b827f005e071c222870d0d3e0b0c3b484170eb50b0e01781c7230209fc3ed80811ba90a66215917e84ff042c134809b04d60cd421c8427005e071c24082e9005e071c20682990cae09fa14cc09b08ea119c2c7825d0476153213fc44104aa1c344528f01064d06d633b8636828308c4286411785620502017c09b08a600ba088c2c31a7d04262de88251146179c44340af84fe38fa04dc117098e026c14c85830136042405781c708ea119c0078267003a113c2248111012a159c2a68c651e3606d404280810eb506d613381b518de0b9c6334299815e) (ReplayFast.packedGroup 6 0x3c4314849a873b0e7412187fa82d70f040b543f780fe02043ec4373848a1e8a1b8c2470efd0b0e1be81a4832f08f41c6416b87ae11c423d85f502d60924235417f9e8e4b620b3c1670f9d05ae08e8121040105262058440815f38246e281971c1d005628d834f072d000e0018567002a0524087810b02d600dc234847b0c5217441ff8477001a006c04982c300fe151c97e8c7106e23e74057416b88d211ec31485d10236144c3af8cad006e3534092865f07ee1d5a0a4c56708d211ec0018629002a17440a48ce4802b159c00182270c5211dc234825d0cb6151c1b9801523a205fc0b587c086e711dc23486290a8e11ec17585830c52077c1b98cdc8b07077c3e645678006089c1c6c1210236079a0b5c38d0f79005608e811b02d63362001c11f0242005411d800282ff047408d817e82cf209c28d8820802b00540b392e5023a046c2b38d8d0f41159e972800d0036160c2b381690216024a2b3c11d0236065c2b34169823a046c6e78d5302d2372a2c1c11d023e1f0428d87bd020a1dfc1288c430f45059e08f812104b6000e11a810b000502be05788a1102616b444040af82ce20142d48810802b00ac7968015015d15f6723856f9cba05a46c445298c360802133c47708d2047408d908904ce39ca057c237015e14a408d811d02161d6409285679ade38e40b68e328a53042c3af41678b5616bc43f40af823a046c0be810b0ead00560158f2d08ee11a400a854725fa0d94006801b0186024c11b811d02364b940578dcb1b9e37440b387a50f82076c31c40afa5ca047408d8137015e032c6bf8d6f02ce35da00ac25b1d45000e00680150036024c0014525823e048411c832f1fe208d2289c7710eee16ac3af44c78a860904197449b84763cb2021c239001a047c08d801b00860cba235c2431051116e08e811b16d108261048258882b003400d80930d1e307a105c20b042a205a1fbc4f923a10e7608e812103fd0dce409851b101907ae3328f4c82931f943e685ab0fd104de03f87a0809704b40be4025804a0fac29291ad031208dc1158bf706e609740f581e70256439c08d80cf0a52339c61d80f10096144c4b740b787ee0ff41da404b81e209544af85e10c4625aa012c525031208dc7968f0f016e04dc02580b7031208dc83a825d034e07b424d807501ae009411b825d016e069c0f6863b031241d424d85251e1e012c21d8149235a0dcc048839d0b9e15142358a251eb60f44863439d893608dc12e863b177618842a28f5b08d628920a4c1a703da18ec2bb86230cbd01d60e1804f037d012e05b823704ba012c03a81a723e501d602580b70a4a3c4478781890d4a1b8c87f80391e4e042c03a404b816e149478782371e5a062402581378d4a04dc01c800080eb3f2c28f928a809702dc0c4823720ea14948d6825d034e07b424d8075011e02442978373073a013c25e8929211211540254075816e069c0f6849b0b4e145403a80770a8a052406b8415021e018a20ac10f0c72252203ac0b700ee062411b90750a4a3cb48d6825d0cae197420a82cf00c63e541b980d701224a3c03a89490b4e145431c40b78a4a3c447878189046e3c740d48135098e116c05b928a8aa7150c32f44c7846e06240d485252156127c83a8f2d087e3e540288f3c82eb131c2a981752391154e6b7854d82f238e2292c237045a00c40f3417f82fe42243d045218392033c315803102820c940f4451f8022001c04a414b886a0a740a5419183221852274c36720c113861a884448963103462f44a380fe469c8c0402f83123e540df8f2b005e06a2177c27105dd121e11f8648872716ac10b860e834b104c0748392834306840d2823488fb07b46678c7888f33c848b94475880e1102000c0010cd911be000904888cf00043df445d8002468222dc00123a511360008cf4887f00048f244198002488a1fac0011f210fb600091b487cf000438343bb80024512059c00101650e7600090ba832700040c9437380020e72027c001009d0c9600084868607000489642cf800212c2118c0011f3d07de0008524838f00048c941b78002462a0b7c001224504e60008fc6824f00047de411980023e6a06dc00108f9008e000802281b3197c0664037845a036c01b8ced0c3a04e406c8119059e1344018817f06063ec4093845c827307fc184403781b2046401b8c3d057a335201bc0db0232036401b813918720ad41908cb8827333b406d811901b200dc116820102de04e462082b5064233ca0b7c11901b2316415a83211a4504e601884d102fe0b3c30381f714ba188c1b94037838e036406d811909a233b4018823102fe06fc549803702de32c4268862b18f606dc670857f20be0ec409c416f8232036c1678ced0062089c314822d147628e451b832502de07a451685ab07750c9608c80db059e18a451c8a3b01b233b4192860907770cdc22a8a34866f102c2158cdb08810c9667882bb188100de01884d102fe0b3c11682011962332401b8ce8838f046406d82cf09a233b4018822d0c3a188c100817f19623324018822d044e07a419281f719d1036606d811909a200c40c1811901b60b3c67681c70232036c1678a73045a03642ec82010377093c52940d98232036c1678a73085618a4538840b08821c2c3a580d90462094c32781bb1461071e22a8a6a836b102c21581b482b7)) (q (ReplayFast.packedGroup 6 0x1bda0bfc40b02fe3c8a1c1c38311a111762d38f2687070e0c08e4261821e117442b8469082609841eb884c88d3117408783cd106d10be269860a84c30f0422e883d04ca0984131842f0bbe1c02233c1050f391176123810704921e7222dc5cb1e4d11662c785b30231113616c8375083614dc32a918f262e191421fc03b0e3110661458289000e16d21facf25042e3c2a0d2c5ad03490fb60e48c4a87cf08dc7df43bb825e13bc0c3411583920f8c08a90ac873b4764090416d9d6236f40b68e68871b0e3476582af1dbd0e3615d82b51d7d0dce95d8c0686e3305c6188f3916e1083e2e6820e865f0d8c7f743038a56006a175c0531f310b9644b8b6d182616bc61642cf8906171210fc21f0d01099e17d92a4846332045af814d0452176492f81c0844f10ac21689fc842b14ec363420f88121162105c43306c641520fbc35522f507a625f861b09f9000e00185d083bf000c0ef40cf8006033a06ec00301b900060018000838f000c23341b7800611720cbc0030b3d05ee001844c82df000c21f4169800610620b3c00307e9048600183ec823f000c1f3411d80060eea059c0030165046e00183028233000c1674115800608c206dc00303ed02b600181c68087000c0db4023800605ba00fc0030231006e00180da801b008c001c11d024207fc08d80ad023a422423b800d003e006c11f846b047a0b9402187830006083c10d882309ea059a021c01f003611ac08e80ad023642240b2847108d2487c281401f88b602b200dc00304ae0474056811b211211ac090821b042a082c2948810801b046c09081e7000602b4006863908b5003608d811f023a02b4844846b001a16040d5857b0b0e1594001847708e211a408a847b0c360f5c31084f50ca2006c10a82671cde39dc71c8e751cae39e42448125096a14242cb87530faa1f7c33583430e46148a00dc39d000500362358003023a02b408d908902ca11c4234812109fe116c30d8621042a083c0f482050ff5000e001810b001a0e3408e80ad023642240b2847108d2047c23d8225044e0dcc00d823f003e140c425845b0426205c1e8904b0c8615f200fc11d015a046c844862708d5006e1138373001b0474056811b211211ac09087fd02d202b4425821908b5000e006801b0006007c3b18641047201dc04a832f098e14543548776803f11ac001811d015a046c844816508e211a400f80430c45007e0018197003e2144235811d015a046c844847b0ffa0bac30f884b02f608641b88e508c3f0474056811b211211ac09081698c36080430f4003815a003400d80030fa2024c3b1807f02d1190e42588510b5220d230fc20b08b515be2118b9c88d7187c0564371815a04742b740ada5ca02b20bdc84b0b561ff2056c0ad0236000c11c811f035614541b8846b0f8205ec32043718c8618a41b883730f4d190e3bf93010f82047c08d80030c8208e403b81ab0a2a1aa2320c11f023640cc00142eda2d60bb477282bb1b6918e610a821b1021188e31384fe8c3f047408d8d8c82ef05dc6ba8e3702e2395230cc43b04ae435230ac355121d155e09785568c1f053c05e81c48c0b165460845fd884619322f5c4d700b20b0202ac0550b7917961ac8cca8bc317ac0e8820287030e044684521892a124c32241a38346067c81743258e2a405c67141df81e605bc1f5402f828218b47ca8189037e18ac0938493249e089c315802f00ee05047ca8189037e0c9428a91910a42174487481df0d5229322e8c189037e055c31482410ba205bc07992208ba30904314818907d63e040174521847a14822e3c22903a201d22e2c17921b1068601881a0832b0adc0ca45bd8062429a032c23f00c916c621185c68283089c0a045838a5e40d22b3c031194d0a06952828088cf0fd42334525801a1c4a280c1d10b4912ae1a8835514d9126e21a873c882b073c0ff43f78482150c87c43998c5246e206bc0d703510dce292800282d70904255401f82d6030c314801f04823cb42928fd6803f030c006801b0126007a09bc03300c5007e2388469023a046c1b98423082a0b648c7801f061a0d8409b401f86e6108c1fb8439018605ac24d8fd70c520b64201841508d2003400f82fb1eee0e64322401f86e6108c20a80c302d6126c7eb83f7231e10e431482d9080611c4234811d003e11ec08d856707123e7409bd2e50a02422409b456785b211dc2388469001a0d64631828f0ac648ea20ac16b0936030c1fb8fd706e6108c3148469001a3cb4320843905b22e247a1839508050fde24d816b1ed90f2634f870d195d0ede20680fa8417082c3fe820f0ff50dce972800302d6047408f83f702d21ee43d387a10f620d2c8cb809f037e0dca0b5c0c308aa10540b58567021e160c22983b707ae212c42386290b6208fc32187fd1bda37bc1a985ad105a0f2441a45b198e63cb21dbc3d710961074238846908f619147a6823f0baa0edc41d88550bea177c6f8458380fe02043e8868f1061159e087911108aa030c20a85670b060fdc0b583d708d211ec42587fd0b62175441a80e90b5a371a2d8c16b08aa030c20a85670b0620c488883d707ee212c238847b06da0f241db88550bea20b441d85df068e37aa2c1c3d7083a11a423d853706ea0c3c85b8644826f04dc6ef4567847e0e32289c34d23ea165224dc11f023608ec0d4800288d7) (ReplayFast.packedGroup 6 0x23b41298930807f10ec01f811281c7024416c82410a863c9c2118f43240a0a1c0d885d5045e1aca01fc3c701da10ec1e28037007e05dc347854f081a040463180f105b210d414a85d9075a088420180e306020bfc17c8727071a12fc27e84990359038e2e990571dd23abc70a8db51db2047426282cf01c63b940e7827316860abc7634295886a0ed41c3812082ef0b6421a866708461c84090403f878a0f1c0bb85d901e200dc21a80ed05b20eb420184050846088421d8667012204046318e9705f200fc0968505071a1c9a110c35106aa2fc45f78b5d07262ec20bbc43b078e03b421a8101076a0e1439191871e4e199c1f4809118c60f140bb8221007e04b42828555071a2c7c129826c8443433413381ac82ef118416c8311061a415c02790cd097a0a540bb81830955040663180f101da0b641e28037078e10d421d82a307560ec47bd84230cca153c11087250a9e10ec33280e3039e04047ab8321052a0d441aa826d04922ec214acee91d5e399c7758e15067a36d2110c3c507620eac1508c63078e024419884650b4a13f4110822903a202747ab83210aaa06a4866812d05da396c53740ed878a10ec28b872c809b0f141bd83c7074a38bc76c804d1c2a36d407080ed1fd21ba414d8295095212bc1578ee504e63b1a396c3c506f60f1c3328e968e4f2c2c136433185420cc404e472387d214bc048809d23ba43d43914725823a022a198c52f01220c84198830f0e47160c143801a8e4303cc942471f96162edc1228b208e3b2f1c38dc245165d0b7645688b71e722302045c2dd0116003238ac18d035d1b6e36d89010c691b76333854f1dd2240436e47138b0e396a383cdeb1b66031470247018cba27e201ac35500691bf637e8b5517b216bc5e146fd9fc62d5c2d48b4e8dd70d541a58bbc8dc7075423681608dbb254c36dc905082224f236bc255124d150612988ea8a5f1504297801a85bb0b74006466f8cde05b2369c5c11e4d1b260e485f308dd1af612482f384a60bca26fc35106962f921c6c38d09bd1aee6da8e4d1c0d0b7609c82dc8d730d4497a46af870a1692352c12b22c11a6e29c8f2a8d13073c1cc4683849e2e12335c3c506f519762d785a9136119661a18f928c3724dc1a4894c8bb716cc58282608b6b041413045b389ea098432c865d0b6613d413084690cae0414341819922f61a322d9c4f504c2196423485b5020a16cc01281890cae196411d85db0c36150c79387911c3243a48f4907b15c203722edc199081a186c2a18f2b00ee176c22183551846093c5cb461b881a066430d84430b9a1a222dac5b504c101060208ff48c3719ac30d8c1c8d0305348fc463982b2064a130c63904c21a0434d89cc8d43004c153469b84aa2f32340c1070c7105a616c86b302d118e634086390492091c6318a068d2b4604348c69f0e1a0072343d1bf232d0ede34f83b68cdb14fc296801a8c43479c35b461580ee0eda27ac4f50c4218545024621820a13d45e5862118c6091c502462189ea2f2c1228b3089eb13d408784f50c42098608382608c432f340838255139913d6310825709e918860898c630c7213d22e7c5410b9d13d6310868109ea19722d9c9ff04aa308227ac5b308d21a1c348835109ea04140cc846922fe2b94564850b07a22b6a27ac691068211a41a8865b0cda15748f085910a2a13d434d8ac88d2311a420581050332110c386869f1f721a36573825512fd19b623480990cda377a343c5b308d200943438341069604140c482390d1214ec10a81ab012215748318cdf1e791a264f4825518011a1e11c81050332102c2e884428b6716cc32ecc21020a09544ff45b388d21a1c08285b306aa28044728ae28b67102c0cc85b308861c3434f8fb904aa2b9a22fc65d08bd1a1e2058239020a066479b870d08861a0e1aa8a0104aa308a340d0d50c4119d61b282d920263dfa339c69f220919c61a8917a822b08f407881c9238a0452310c5b50c41171626a82190c2516d608285c504aa16d2337c1791af919b6040807f15a116d62da8a068cd70d545fe46698c563e02130c249048e281a002c2610009198e130866888bf098422f465d84c219ca323c2610cdd184626986108c871aac88d8f688c833bf435b4639848a092459946238e1a1c5c77d928c8c432f341298b108c3f3d84879461b86aa0d2c5ff461584aa30922e8cf370e1917164cb8253140d16d61288b328b6725fc30a8a008b3702146f843a188463c9c16c85430806166c8ee9061074212847bb800b0711167e13783908a531a3c0d98f268a4719dc791450ba1e63d1c23a429f8a7210e431480f11e4e108c8c782d906ca4c5c35984a1074202440b381c7051e0a7c82b44e3a3ae1a7c3868474898f137429c925b0b72059c0e384e30b1111a623488b918c623cc1228105124111de27a8f9888d309544a144678a1632ba131c27b02250986130846704c6215c63182450fed098613082630f39119e130826308cd0986130840d08d10996120868f05124a94250864684c70984206826504c610ac37b430b8c5203c416c8365231e108c29b840306160e1c01d812084c3098444c84770492210a23bc26108ee098412a8898896b169c88f448985b2400223dc20d03c511de082879288e30d8481e43b98a2e110a1acc359077200da235c5e9076911a61328263085a))) (q (q (ReplayFast.packedGroup 6 0x4e600c83c70a0a10d409c83c7003214147468e6f0b5a037426d41bb837629ca163c0912482022a09cc517095618742e940dd82f2361204bca3704a225aa038c5f3040900661de8018809f14bc06e4019803200fc1e382390876013c082843500e214ec91f80530bee15ec04b4071878a04e4038826d8aa648fa09cc06d04fa04e405b82c702c60ebc2fb4139806e030402880ff2242461c35940c19bc21abc7e88fa108da3c745c6404f878a00fc21d8239078e0064082911300f2013c32b813701820d2c1a8813881831034136404fa2260dec13e865f009e01c602885f7153203fa027c03701823e8491f80710cd212a431f8f7b2472013c327427d886a01b41dd80510bee193c13e80fe877701b43578fe10992193a1d7c4bf01fd00661de8018850f267c4c59153133908861288253143626d48a98a18833f001c09686af030e130c0be4019850e052c0cf8287003200fc1e382390876010429d85870afe0eec7c481850b060a6c0aa83ae808300dc21a82d90cbe3c9c211854300821c847c491870116054c07f419f850e052c143801906ca0a1c00c8341078e01b421a92470c9e404426483b5070a14bc0cf8220875f17c400d43ab870a1402143c3c5007e1034082801906820f1c21d84570cae04dc136c4450e1a3c0436d826d04a2095459f8b3d1e4a2bea136c081050d006601f83c7047210ec00c83c51abe00dc048826d07560eec29d828f053617c42f9801b031a160c22381ab0c9e0fbc0d1429b840a0a6c10143ab8cbe3c9c21185430e32420214dc1cf02a6022a136c03f0032357c03b83c5020a0a6c32b853b081a398436d83510e5609b214dc3c7078a01b4364404182560102036cf570cdd006601f823908760f146af80190c2a195c14d9257007e195c6af90db006e0f1c21d922f1eb602542a7806d094d0a6e1e28037075e0eac1d8829b040648bc09682290b0206aa36dd2cb088918566af83c50a2e067e222870d0d3e185200cc3c5006e00fc1e3843b0032195c0cf92570a3e061436d846d1ec9067e1d783ab1eae012c14d40198a3e00dc357846d05421b6c25f84c3016e012c0be91210cbe02540cf83990032075236dc239245e061c7ad8fc9012a067c00c8b8c8d9310d419c8ff920220ed2253cf290d9215dc2bd812f094d1b2621a8f2905360e140b346b9853a3e2a359cf270cbd1abe7b280fe8cdf03fc26081848a0317c428040ff830a03fc0be464f830a05f424c906e82732f941298b1c81bb04e406e43fd93f23c8c4fd4387870e04e41fd429b884a02547e4904484e71b1c14d81aa828318ac297814082e30ff4139416d82da19bc6cb81711cc918767ff8e5a8bef01440c245cf831208e488786c68b77074c00d45ad820a00fa26dc6ed09b5168e0d681a90a5e08a435745199eae452c88b915522e9137e26f825112ce2574208896c89bf28cc51c841114591376287856289b725bc129895a898b01cc327931e895306bc24f81a8889719a4297440582de3cf21fdc3fb0b4608d21ffc3ff247600da179c61d076909ce1c285a3238a006a0f3c35506962c920e3c0091abd02ee0bc80d2816b103428c409d97ba41f435b403f877a10ec08980b5013a00fc05d890b049e249a04ec43b21aa10ec089809d016a00fc05d81c706a20f145d541c784e600fc05d868f078e02d4179409d8876044c04e8273007e02ec21a83c7016a0f140f3840509ba071c2dc85f7097e1c7c150838c880b1ae4179c2f3080902761c980b5013a23ac05a83df84a6249a04ec3c7007e10ec089809d07bd10165e38bdb0c3e2f721efc43b016a1bac396439388764352139c03f006609ca1c7c23d1e310a06390811e824f08bc0c686c9024e3eda0e3d25b09ba136c2dc83e91ca6071a0f3c28909420a0205ac3bd087602d408941358492090c4e240ed87be11d205ac0b51e2600fc05480bb847a07248a885bb024102d61e380ed007e027604e80b5017608f4706800d026a02448d581e723e207342a185ce867b108c0db4331873e45ba186c9cb23ae269217fc28501220c3a176cbc723ae2d62167cb7723ae306a151cb7523ae306214ac6510d1d08868ef81ac81ff126427e409785b20d9419a403f877a3e141e2803f012e0a7c20683c701fe0f1c01f8097053e153c78983650876198414a86fd05da088214ac43b0cc2153c14a82a3042e3acc2d682490e350a8e1518f39049230ca151c24918310a562a782a3059e0a5412485a904da0bb61a88ee8859f09245ba42a384922daa04bc43b012e044a14dc0391f95025e01f8f13012e0f14132891f123a23ec48d83430896475a132c249048a23e204bc3c5081a099435c84450e1a1a7c14d86b9169a41cc04080968537165407c80e91771099601f8f130536111412482648537092426f42658e1a1a7c38e91d704c903fe07f815b02010a561248b76850f279c4d48f3913e109961228afa84432eb45a58f39176906c65e38b591e722f72080c221128101361a589d8807f0ef41e2843b022609cc1e3803f081a318c026868f036203fc3868445069e23dc122892481ff1a7c78086db127e475c483404d98c603fc01f83c704e610ec28b837b009a1114150870d1e02385408081770dba099476382ed071e466c7744273878e10ec332422192123ce44ab41b1925623f479c892e82ef250412988f08203) (ReplayFast.packedGroup 6 0x64082833b081a00941e283b90e1a1c3c34f8679025a09540b1c1d3116d04b64aa890911b2086409640b7807e01040128105078e0ef400c80b70032053e12a80c0823b00ac08e83ea825b25444aa89411212451c46c4041877a0102077c70d00d33c0403440b792aa2504484847b1231010601f823904ba010401980b68183093c45740b7807e041400c80410cae040412a82dc80830ef41e28019008200fc08280c1078e02dc7ff850502ea43340288255009d03061e28019008200fc08283c7016e141472d40b791b20954453406d89aa182a034d1090ce501460438930808300fc0208b04809f22ac12988c280830f140208069007e10ec0368105009e08e405b805104d902de33780b6809f08e42f78c4b040a178411481cf00a205540a3804e80db00dc0208069007e08e421d83c700da067c05b805102c61abc07784c301823d6c21b8387076902de01b817d030a03fc32f812b097e3c9c05b923c808301a40a58069007e10ec0a781710472055409685ef077a0102096c29b012204b40c390c70b4505c60a78069087605c431384c3218e1aca0b8c14f1eae01a421d81871eb604bc0b892830cbe3c9c92e83bd219d05c601f82391eae10d492384c902e20bca0a7c069086a06140a782a1097a491a0a7c1850c4e03fa034c03f047210ec2d681a102ee068c034815500a23e0c91f814f004219a433683c30cbd01a60be8185225204bc275865f222601a20d1c5ad02ee00fc11c81a10876068c0aa80511f0648fc0a780210cd219b41e3865e834706840be8185025e068a0d4c5f123f105de1e2843b06f606840d48155007e08e40bb90c703d2189c27e41e989e2124c7ea865f20ca19320bbc5170b5a00647ad833b081a110c1de870d02ee1a7c0e981d584aa475c48441d3a3ae22b20d4c1a102fa061409781a9034501a603485f1003619b438a4069a3f23edc03441a9830a13ac169829d086a1ae48f18ff9211a13720d1c1e9040906862d6803f0472068c6f081a900a23e0c91f8fd1029e3d940108f1d08da07540d041a9830a0f142d681a308760dec313827c83470f1421d837b086a068c7ab908d1f163fe419c850f24b9068e0c286270c9e068a00cc019160a00fa0d1c37b00da0ce20a8c2510549053e7d08fd1035102566fd8d87018a375a00cc03f047200640c48025012a053c10a853b012206ac0a88f3d19be0d948314151803215740a7c43b007e0f1c00c8095024e009411c814f1e7a160c0c481510f22197a0a8c1890a0e051c0a885bb023d053e21d803f078e006404a8127004a062411c865f0c52108c3c88147027310d41968280824f3e547d784c9028200940c484350aba0b641de865f01c6108c3c88721029e022a04ac03f003206241e38239087601e404a866900e2049c0b9866d0236197a093c019007e02540c490e91f5e3e540388079047219a40128105078e10ec2ae865f0c5219b4817921518520ef41e284570a2e04e47378e8d00e60a1c09380b51495025601f801900f20f1c21d809502e6068c32b8577012f16140c4823907fe08d404b83bd0849068e01f8019012a05cc03c8189078e10ec32f8629073218fc04bc239004a06241fd84350bd2100c1968f3d012e3f2c005888d08d5025e05e8435004a062411c81a90346047c2e781d302a248c204ac0191f2a157401f8019031201e421d83c70cbe0e647ca8faf099208e401283fb012e19ac04a4097886a18a431f866d0806168419483b4812b006401f818900f208e401283fb08760f1c32f84350442147c9458f950abe0e647d784c9020a06ac2ab80390b7a006c04a859d0b420b8432680970d72145c7378e8d088a1c3434f82870546095413942878c0e18247734273888a1c3434f82a3049e2702110c6291f2a1b1c31f84030632357a038c15900e1068e005812d0dc505ce0c4823904e504de29d8552824f27e412a8c1880f300ac03c811d8a2a438a04bc62908420dfa034c66d035d00661e2803f0032049c01b83c7087610d40b9831b012e195c282837b0e62108c03480910e42047400680511cb6136a04bc12702e60d0401f8019078e08e421d865f026e1614082923f012e01443894173807e00640d1865702e6145c2a187311e4e108c8408091077a1c620b9c019024e10d42d681732632136a0d1c1a306a210ec01f8019024e0f1c32f8137086a08e40828009058e08840ba8e5b221a4bca110c5810af644540d6854b1f99068e21d803f0032049c1e3865f026e10d40828097263205ce7ff8ff700a23f8209cce6f2632037474684c30a06126471f81731b09025e039840d012d049e1e3803f0876049c32b813702720d0483984450e1a1a7c78083bd04420a1c12a82cf2642187c5974097812e110c3868f010346454c51c825112d9068e516825112b904e621d8127026e00fc32b803700320f1c6af813906960d4416381a30af6495c260920723823ffc281837316b62f8424a85ab0af9068e21a8c3b1cb605d47ff85191ff2068c1da42c79462094c5394139824e00647378139263203747ff92571d1904e601f81270cae0064206843b026e16b403984430e1a3c041de84de824f00fc21a803700320f1c21d85050cbe04e41a0845705b21cc479384230b5a02441de8721058e022c28c915f0aa2403c7ea85d5024e0f9c8568c3b0bb21114385874b0989)) (q (ReplayFast.packedGroup 6 0x102c96c870d046e01a20f2c26f02ed03be04e80a902ba03bc11b842d081611043868ca103920792077c10b046e102c077823322fe22aa119c42b134103be4b8812d01de4b620aec09d08de11e404e846f048e0274054815d08de10b420584410e1a1a7c78080fb1e1243cc2d38233047a447c9544233961e40b428a8077152e42cc8548b0c82bb02742378479013a11bc23e809d015211bc216840b08821c3434f8f010466091c11e862f0876199c20580fb21e63c2403b8b0f0b4e057488f83d1145e141457e84d504263ac2119c42d0c5e091c19b40a9813a01ac25080a904aa2cfa054d2af021612ac216840d08821c2c38687110d3e1bec33d80a9025a093412a848116762c2447c837d06aa07241198a3b2216145407d859507ca01dc59482d7094a108c2358312815310b405441e5885a07948bf84a68957095459e40a984aa02a2253c24d152912864cf84a113424c6c25285b9215a2f7c7f344a1821622ac00c89a1053225c2240cb0900ca2cba035c09d08de091c035447d848e2c5223cc247162d11be071898e88b31c3411b90de866f2c642058677066d1096455835513350cde58a8709152d02a621288f8813b040c04e80a9066e041457b4337820a2c6c21588eb066e2c341a584090af10cde08288eb08b22c6458d842b22fe2a5c11e8337096a1af222cc8eb01e218a458d842b22fe093c54b8afd1e4e072485681ff0b9216e4266846e853b108c14e4447a3022a6a04ec09d015204141298b5887f710ac0fb43dfa2fe2a7a1ced17f154907ae1aa9196813b040c054809d020a07aa125c5e3123107ae1ef843b04961994206825317ae0d541ce812d25b21c343888693237a2f740f5907320fa486a1cecbd706aa2b1474b807f1f6a128c28e8ddf17ba14545df83011e9d092e1ef8253073a04b420692d90e1a0fec1259227170d0fee11e812b00d22f74236853925f50e761298ac523021a7c386840d25b20984222812186a20f145db409d820a02a404e8253124e2f5c1aa840d02422b1400c918908861c343888693087246f45ee86d320fa46dc06841219f6a128c3d58bdd0a2a04845df438fa2fe2afa090c23f0b8217f204ec0a904a60e749078bdd025a08f4550870d0d3e328404e8229039614ec1c78120873b2b1449391810d3e1c3422c42f38bbe179c48a42839e021a7c35b863700ee145423e4171847a437a0b3c34b22f502a608180a8822b08445a240ad8ab20b640b88167015a0a0c93640bd9802178c5c740a9848a0fec12280bd048a02a408a812d04ae10ec0f5840d25b21c3434f82490b2a2ca20f5c4230a860a7c0f54115849204541aa834b167611b459440a9848a02a41ce812d047a2a8438687170cfe092400784e7167e28ec584812b05e50e7620690a1088e092423c91a90436169c2d48a3b03e20e7459740a9815209141248b3c88db08fc01991ea88d7169c2cf41158d0e2a72054c115048a02a41fd409b81364602054d213015111661e38aa104c1111e1248b3e87ff2bd48c08956822b09141fd83ff022a02a21ffc0bd07fe13d42148249084b45fc54e43ff87da02a21fdc24915f50e1e8a08e1b0b150c96884867483bf26041c389ac815739dc7358e1d1c1639b41928e78800718a40018f110156077a02ac36f00a9046e21085b702350c8e210832287df05547db41ef847e28940f7427f8aba09fa13cc651084614dc1bb827908b219121f3c1c925aa13fc92a84bf1ef90f0e82d92990a910eee2f69270875f042c1d74387824a25a20f5c23f0a6607aa15fc257057e0e1c5b6433d8a7a0cf2177c34505dd0ee627b9194876b049452d417387a2332a01fc173007d0ebe1da83af020609544e743b584920eba15fccff042e2a2a01fc189007d081e15f80490c8e081a01fc6a5007d062e0c59130875f040c73d8bd4871b0df40d243878436291a1c0c1251b990dfe2dc80da86e74a947c78592865b05bc8d14323848219349508c28863743fc614431983121a220f3c1e711dd0bce0e48f0121250b860c78fbe85bb09144d040b38166049a167c18916dd0b1e20b88de854b0da46f642a39792177c5c142a18b22163429c8660838b092412389f280ab02c42ae833920c601540e2429d8ca60c8a14dc481088907be02181ee850f127425086de84fb02c4001422384464572139c34904e61b0c0cd427388121bcc366913e84db0d241a588f684430d0c1a588e083d3061c7b8838c83a7105c55a41cf86860d245f941a3882e26220d0c9ed069e276201ac0350c35067e1b484c682ef0d4c2f54173847a449a0b8c62b0701050612381348273090434d412d8032176a093c18921d10156669805480f3030c03c40cf847a033a08ecbe5069e303208dc2410a721932071c2450492091c4d040bd849223e205bc24504922ca204bc23f00861922020c4171589001634c8004807f008c78e4019807e08e412e803f008210ec00c80970472062429d81ab042a024432d855d06ca049c08f8f3d0b1a02f407985bc812f00fc0208019031208e408e80970cd201c408d81730aba3e5204bc03f0032010421d811d0cae196c2ae8f95012e05ca00cc03f008202dc0388019028200940c4843b086a0ef41e3865f024e108c3c880e30272386200cc0b7007e010411c8189023a19a4038843b078e197c3368173077a01040c490e9007e) (q (ReplayFast.packedGroup 6 0x93412a8b871fba42b488f8a650bb2169c0364057885a45fc019824d04aa3f7448c405580ea015402b8c631152042c4bb80bb8492262202bc24700ea01542068161085a11043868f010c6a169c02b810b027d015e46f824d094a237202ac0bb081a318c02b8167216606ec02a82330426317c4f982630291084e8598c630e1a1a7c78080fb1e1218dc03b85a70a2a09240a081ed042627ca119c23304e709244fe4233a16608cc3868c5f08ea27cc131c42705b244da119cf0121e604c61248a1880ab015c0dd810b02ce42cc05d840d18c627244eb917106ee06d422085150e1a1a7c78080fb1e1201dc2d3830f03da333c09880548377059c02b80bb00ea318c21d811304f6109202bc0bb00ea103463181670376042c02b814b04661c3462f8aa1140e0fb40a042339e021c24115c2491429052e4e8851b036a275a02bcc6300ea02ec0b381bb2166015c2158199142a27cc50c814b13ca0d3c30f822680af10342208f4700ad06ee45e851b036a230a0b3c0bb00ea318c460810b13aa092450d40bb8176103421684410e1a3c0434f80fb082e01dc0b086350c6e169c28a824702ce042c0dd81ed049a09545df8b8704270ddc1dc929e8377103412381bb03a709545e341bb885a11043868f01048e43cc0bac25517b5059e0b080bb00ea318c21d8263085a09544aa850b128102ee05d816180ea13b40858247029f09545ee40bb881a01d421684410e1a3c0412386350b4e1c2405d80dd8216132205dc925094a09344894075817601d4216840d08821c34123923701ba04fe12a8ac481bb08dc86f80d384aa2bd205dc8e500eb030c03a8c63072609ec22c80bb22fe3ed413940bb84f608dc631898306aa111438690df241501d605d842d22fe103405d842d08821c34780803304663f741278075094d02ee63180bb08de45fc2158a1a817710344be8987130a02ec2858747085619f426e40bba1e6261a055cf0122560a0a043d17f158501d655590f31561015e1f2816721e62612028c08100fe25ea01ac629039244bc88f909707ce0f8c2dc8e5b004218e2019c4cd05c200cc6318035077a4a842e5842107a2324428085f9033214540f690c50746141411581cd093e0fc41fc8075013e05bc28c8f6b066a0d04028808700ae243412688b280af1114388867b0d26131c2b980d302f202aa028c505010e06ea01ac43b18c6044c019852500a2134428292a305a60b2c16883c524aa1cfc01982e1099a318c0cc823f04ba4c640e085b30452431487085a72136103401a84410e1a1c3c34f86790c26182c10985df03a62e3a028c40905c2318c2928e5b02ea1ccc6678057029e014202bc0330876318c089852508120b8402b84c7085a118a02bc033099a08fc12e8175199e0b8472d8733187610ec1ed8355010e111438886930cf6015c22b80dd1cdd015e21a8ccf0e6618a4211833d05b204fc201800700720eb41c291dd02c205bc28a900500ae15cc055809f0175102617084cd18c6149411f83c50bf210ec089825d081216cc1a082c9096a13141d392428a4f09544a844c7a2fe131a292c2e118c601cc464917f1456093c5104519847e289489c90210a4913360198c6308763dcc8e1839285c30b840e4912f047e18a490885b907c6425c85681ff099a143e010819285c3318c21d81c91ee642b40ff911f0b3213341de904281eb03d4170403398c610ec7b9839300660972280c39f218113fe5c9824f183501060208bbe89bf101c550837d20a50b1e163891c81bb037474644dd8a4e230a26dc355069e24ba264c25517ad03de20680f6898f2bc41278aae88c7285412789be829702c40a5433d88c2118c19e447185b211c2262ce6d1b0605e474444b59c4238746b282d302f2388a255c5df14c10a0621a82d90501128e906870c836f3bbc76f83a71c61064611f853724f2108c2e485b9023206442c684e5036d11a671783a71db1102672d81750e66333c16a428d831208f414643e593ee1c244be41678e120f920adc4d5250103be0ae80ef0812056c0ae806b013a128c085861708d20664128897f02ce27a2204c09d00d605740ad82510811128e08584f4881308dc500810b08d213d42d9812d12fe1eac251926913d1056e0ae840902b5129e1278ab284672bd41198af2881302740358251081112868be84168903083c454440982160064204870d0d3e094c0d14409881211141a5833b088108ce2858ade82b708cc0ae806b013a056a23ecf310e11056e1e3810b02b511e650d846b849e270a0adc01902b622d44bd829913e5056e235815b00320ef423c846f084b109445f447984a62622237d1a922fe10ac11385a91431056e30b840d003223044c391810d3e056c50d446b84a6006450a88c30d2a262222cca1311821a544c34425916e0cec28543e59422142c4fb43258d3e3c04192433780ee1222189c24502a109ce2158a1484db1474042827282bb0574119c25100d5079e269834f0ae505760358245013a01ac0a8c25313ad01ae034809d1316095457d406980d20274035827b02a209540ae415182ba0544085842b081608dc21284430e1a093c86f898c82bb05444d08b3b021610b420588f906aa110c22c824d161105460a88255133e484c98a415193422cfc909815081df042c09640a984da079a034c15d021602a40ae80ef025a) (ReplayFast.packedGroup 6 0x103404380ed082e052e34f870d25b103b60818e9281a302ec04380d106963d041228c6316510346081810501d902ee08280bb010e10a40818121029609240684121881a239c2bc8ad881770414214917b081a021c08184430e1a1a7c16384170137092449d408780ca048404d808706a204141e88ab704922b32043c105010d029e2148af505d22bca043c40d0852048422187170cfe1c3434f809b014e008405d814f01f601dc0ad81610492463c0bf808682c30924560415b814e0e945628af309ce003c1228ab514562a74640814d16be30142d085f50ab607020a7caa704922a7a04dc09b0241052e12488de827f09244854135864a0a42090c135020a040c0904135820a040c0538927048a475447c40ef9276254423388e681a3083c55c40a78852041405d80ef014e0344124838e81a3318c06840a798c602740538b3b048a2f5a053c40d06aa07dc22180a7158903be08180ef02430924631854081df040c076c92718c60992068c1f704a6092454b40bb87a6019205bc105163502ae8eb869f0e1a03b40d240a78e1a1c5c34f867f04b2091410b844680cb01940828c63014e1c74215824922fe2aea053cc63020a019408188f1048a247a032c103014e019421584e300ca10ac082802107be23ea032c02100ca1a8c34f86930e1a2a842da810520e6249c562809f00fe048406840a78206318c1248257013a475c34f870d1542098421b8f39080e41cc04f8265048a2a7459f8eff03d60d2c59d830b016d01968eb890918ee2a9a02ac90712063c5446d403583ee230a010c40d004100ce220870d0d3e0914976402183ae00cc01a8021013a0c4c0344033821600ca01ac1d700420944034403383ae0084077809d00d209441298aa10e1a1a7c26e4021806a0f4c01a80550066318c2068065017604d405383bd0042285c50190b313de02ac1484021806a015409a83bd014e02ec032840d004200cc631814b216604fc0cc80ab0e6d04fe4f4813f12c9052e502813f12d904d6010803318c604d205dc0210066318c05d406598c600cc010803500ca052c206816d006a015421d81908297090c4ba40558c320086019803518c601540858977081a00844ea90b313920ef44e692d9029604ce192870c8043103421d8021032101560ba803318c6103409984f5085201548bf8441118222c43868237194207248bf8f5480ab05d409984f5081a00cc631898712ee4b6411b870d0d3e32840e48975049e1372019c03507a6091c01a803302b6103402a842d029e110401981c90e1a088c650414f821601940a7415b82c200ca09fc00f0da24b6202ac247085a103422080350066042c0ad8065027e1c3412a8f0100a9056e019810b085a10340ad8033021600d40c7842d08821c4433d92a10a2a09345288b811706442c1e8834f16f1063e01a8033021610ec0c88193014f07240a691e9225e2ba400680a7031e43a20c9c40d085a056e0ad84408323042c332870482b71c347808247049a2e045c28f15155100ce01a83d318c610ec7e0840d02b605d427a92d9032200cc216870d0d3e3c041268fdd25b6056c12a819302b608dc12a83ff0c6a169c88f91811231064e20583fe832300cc7ee923682eb0ef401a40558876197c3d4805482b700d4631843b026602940894133806a172c01981f1192207b486281cd039604cc02bc16f023e070a02acbd70e122f7201acc6300ae00d44c48c6300ae00d402a815b255e09244bb415b98c6015c01a80551306056c631921322c9056e2158c6300ae00d44be8055047e261423a824f0e1e25d433c911f0b4e3f74856815b12b100d601a805700aa4abc123813e806b015401a921300ae48da01ac05500ae48dc11f8fdd04aa00d4515407584aa2bca02bc07518c6015c2068055004205b6631846d028205b40cc84410e1a1a7c20b81c482db08fc314911f0b7207241f19097225e01c42874021a55e275c8b8917f088222c4386869f082e272429b8377004203d612789b6804308fc31481c9225e447c84b83e30b7200840c9811902b2080425f858c80eb015403a80f518c6484c0a04111849227ca07ac07500ae01549098c6301ea26dc4df829d04da26ea07acc63078e06648bf80f5053a14c207ac0f504da274408588bc81eb272408588b480eb01d412b8c6300ae015411f8629087619941218167223e03d4088816d02b2410c856416d839244bc100841520da00341248f0702da25ba088c23f0c52447c2dc81c907c6425c07a912f18c638347ee90ad1ef2420c03883c503260ec4124811113c9059e12489c480eb015c206805502ce01d421584410e1a1a7c20b8c63039208fc21d8175021619944e4864b084614ac04b815903fd05d67ee803280eb318c03a8a1482cf015c631846300ea10ac8bf80c1049e042c4db407598c610344eb810b09ba1a444614057848e015402b8075255e074a03ac25500aa015c20692af085a08fc8bf8441124e1c3434f80fb008201dc29b833d06ee108c93c830f03220c442d385b904de333c16d8119049a137c0f78b87179a17cc8564057848e015402b840d085a45fc220870d0d3e105c909807502c3042c0a4c25501bb09345c3407594520a7436b405780ae0374216917f0a4d015e216917f00ae01b4085817480db09544aa405780aa08fc02b810b081a10b4220870f0cf2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2308c79077a0a9c28b837b0a69005600e83d10392019400a88b30532279200ac02100ca07240268073002a103402a88c106a2074a00ac033242e005202acf2300aa1d1a0e9c8c1064e286a039c1c900ca070c45f89e100e628620e1c3d300390156032840d0cfa1bcc0f58440809b26d44d38073115900d633c8054802b00741e880650392070c0e9834f088a1c3434f81eb0e161d2c01a824f009a005411881d483d70f7421584dc83ab01940e481c303a600d412981f71155074e45e8a1500e70d44193401580ca07240e18073002a0d3c26b847d14360fec46041c383de22ca039c1c9006600740328021014a08ec2108505227a07ac0e1914f114e01cc8bf41c3943210ac0fb88be802b01cc4b6801512c504861ac837a809b07dc457401d809a007456f804d003a019412a897c82030d2c8bb40ed81da0482026c04d003a08840108255154d01461aa9176809b019400e802112e6013402880ab1309015610c92b080a30194019810b1152196c01089731e72475c4c3869f0c2e1c3404c805112f60ccc1a582a512f10136032801d1306019400e802112e6101c0e488a906aa475c34f870d088610ac4c4401d8042019401981c9009a040400e88e500a9007645b840d1356460434f86a70e1a1d241fe801d13ee185c0ea4101809a0724032802103a60404472840d1356460434f870d07b2089c22183510385040608088b683a700cc11d8bbb03a507564f3820f13f9074e026805500ca23944fb822703ed015602681c900ca22dc12a8940809b015402681d503a607c420887470cfa46020f8c04d00aa07540e9806503e202ac12a8c3283e302ac50b41d380ca00840e981f1085a142c12a8b7483e319748d441d3804226cc216839c809b084c0e4804d03a608840f84213839201340e981f1042602ac03280330c2e101c1ec89ef06960a6a109c1c9009a074c03281f10066185c96e80990cae03a46e441f18066185c32b8065004207c4216917f039907c604c8021115a01fc4d48369069637b20e9c1d500aa019401081f103a608840558a1083a7074c0ea41f183a623944d741d386aa101c14d404d80ca008402681d503e22394135404d80aa101c0e4803300ca00840f8821303a6185c8bf829b085a01320e9c02100ca084c20381d3053602ac11083551421084e20388b3042623f2111c6170cae0a1c1444221880e084e07481c483e3101c0ea83510535075602a81c900ca0084203833b03e21104386869f03a9080612a890883e322b405588be83df27941fd89de83cf264412989e483a72d7447e89a7085a07da02ac1c900aa074c0f383c709e907ae45682991369079e0e4805503a60194010842915421c3434f917f23ae22b4080c2550201074e90b8032839b22b40ba88fe8397072c5504055878e01540328407033211040e5d2330e1901560e481cb078e008427a842915421c34780917f00a9072e92280328393042c01941c5885a128c2204175885a05d20e1c26913c5070623f8aa0806701940198f84832309345a04135978e02ac5ed403380ca00cc09a80b1032106ee8be8251032506460c881a384aa094458d419380d6475c587413580ca10ec09a8112831f05fc4c241738d3e3bec8eb89fa826b00cc05881928223094c03540bb869615e2020c3c90b2900ce032843b0226068c05d818f0066103412a806522e245f4020403380ca45c44c7840d006502ee03281a322e2044405d817303220ef420684410e1a1a7c07d8077231e09545ee813517990696129898e8347063c0c9c06501c5063e05d83d1022202ec1b7827f0aba0ce41de8cca82e7044405d837704fe157424d8173067105d620684a0822310340ba842d08821c3434f8111031e0954020418f817604440ba84c9081a10b4220841f0e2219ec386869f081a03ec03b848909d214541e9825517b6079c5db417580ca04440c78174832305444c7418f80ca10348b884410e1a1a7c07d807702c30d9c06f411182c202ec12380650222260c4f684170d3e1c34550818e82230194088897b06921114386869f0492068a088c0650f5604420c7c3bd140105b61e9899c82c3091c05d8161049201941e889e482c301940b0834f0455058620684450e2e19fc386869f083e0194010836703223bdc07d807720d632ec71f81d904b102ee0328021017610340b0816d085a1104386869f031d05b64d289cb02da02ac34f89d30e1a0f1c55089cc831f063c55d91d7153d063e20b8ef7177203a45a6417592ee272413689d082c3091c05d8065032210340328161044e279c22087170d4e105c4be4161a3ae02ac34f870d154212c450383c7143102ee0328021017610348b884410e1a1a7c17681750042053e12a89a4817702ec0a7824700ca09244fe8f390156286c50c827905b902ee05d8065004205840c9840d22e21104386869f031d064e1238065049227f450a80ab069e28641ec89e48323008406840bb80ca0084222870d0d3e058405d818f85da05d612a816da3ae272a05dc161088a1c340328247017505860328021029e26940adc25516b1053e0328021048e034612489b481771a7c8eb8272810f134c30881dd0c1501960828065010e040c1de8260810f019404380bb01a2053c1a5835107a22b1a0a7c10311c608841e8806481db239c1a58ad881a310a48bf810501a2) (ReplayFast.packedGroup 6 0x42c00a800d0162000c00a800d01b6003c000842d005e0954011402f802a003413e800f000200bc06e400d801a003c000842d081a06ea017c2550001003e1238001802a00bc0588003002a040c017800122e2036c4e880b1081a2724007836b01be01dc9658cae801f000400a8103139200bc8b880db13a2271c00689cb0cb21c347808fc313aa09f43184001802a00bc05880010007023c0b040018002003400a802f01b6040c206800307c210ac11389f3142a2794199870d0d3e1bc407d91d7014e01dc8e589b48007005401780db0206003c006840d08861c3401f80030492047201fc0f9002900d64d48caf135d00061ec8000805f040c017898f02060542017c10301c5003e0d083430692277a006c3d30001000e38b867f0e1a040c0b98258800300540c580ab0006042c000802f01dd00060858003015603bc00a8035001e0dac0c580b101be02340c481bf02ae0034565810b0002000c055825516ea091c5ec8f391785000608580008007042c001402397ba2f5c4968bbe8007000c01181490155008e12380aa80070004055801503160624017824700062b2c01f8341004500fe216840d088609543868b591e5e2f72001c2550361000600a818b03120fdc120800f0876033c07981a30cca000c068806d24b630dc01f836b0162037c8a480010ac2157c0b7873f012e010c16a83e906121692068c0ab048e0642001c0cf015600540c58003048e056a067c0ab048e033c12a8134819f003c00a818b048210ec21080d30cca3d34324853f0a5a16dc0bd836b01620cb2055c10b020602ac09889d2815700540c5810301a2035c05589a5087619844eb80f519da033a06bc0150316040c05580d1134a000c31840d1822202ac00a818b0206034411e8119005f08f40c480cf0062035c01741198232139c0b341198d9e3cdc235811c815704f408180f30156272a069c18906f205ac08d80d3025e13e408c82a0827b02ac00a818b02060624007827302822b2c1b580238162037c0df81570045044600a818b01f3040c13e814081e70f4400740ef849a091c5c1407588520ba2007c10b0206003c0e1800f020609540d2400f821603cc081818f034603cc03a810301f20d3c00780ef049a091c5c340ef834601d400a810301e603e41a7800f088a1c3478084d30876199401b82cf04fa14140778d3f048e3c445ac400f802a040c4eb84450e2e19fc00784e712de0b3c4e240f997ae091c50a40f38216071421580750206068c20680f3069e10f43868f01022203bc12a80f900290446127801504fa09540818249136d03ce08182550492274203ac10b00ea040c0ba407580ea044408180f304a62c5a079c24701e50446088840d085611043868f0104923c941298b1880eb04f403a8bdb048e040c50c40758346005421d86650d1e04f403a8241088a1c4433d810301c62f5c5df85c30a2a3d34210813502b90716081825501e504f6081813c83872edc12389e4834b09244e341a3802a036c0c5c10b0315063e50c824717b5062e081813d02eb01cc076413d81c601cc0d2411d943647344da40f9849227548e689a481e709244e940ef82063c940778bdd048e286a077c103049209544ea40ed81c6275a072c2490d05036e2ae80b11f29034e29c8322815b0d9405640a7881e0bba044c2290635021e1d282a280eb073c08e4033887200ca039c247034501b6046828c80d303cc18c405580d62be2026c1d700d100d6044818a806703c41c1401d8c520e8200ac015003a01940e48033085a0954076403392f612044c4401d8066007400a83bd006a0f44564403580ca0074019840d002a4b64386869f009a095401a8acc809b25e401ac33701f500ce019801d00ca00541de868c8067070c0328033003a00540108aa10e1a01b402a804d069e008400a8065038601b402a840d04aa00d2036caa10e1a00740328033002a185c036804d130501b600e80330476107c16c8aa10e1e19e4388867b0e1a1a7c0e1840d00ca0054010834f00da01cc26980fb00ee15cc28a8f43073e1932039c01500e901b64b98989130a03e42ef808680ab25cc0c78986809b013430b832501a5013612a8af0806b00840538aa6802b00741e88015085a072401a917f04aa24c201ac0150392008401a81c3085a19c420682010a4601b201ac015085a19c40e4804d006a01cc2764035802a10b433881c909da070c0268015085a19c420681c90066007403280210476195c30b8421227a192404c85a700aa05d40e68441119e00d43874055920a235477c8380809b00542168671081a072400e8021038601544a78775120e254c23384db09a624e422181c5083e1c3438880e701ca0edc377867b00ee01ec02681650279013600a842d0ce207240e1805512a60084483894f003a141446b804d229d015600a81c9085a19c42938015081a10b40e4806d08821c3434f80fb00f601dc388867b0dde008400e805501b6071407280e702ca1084338834f09a60954077877b027b04f41378f5d22dd04f610382c081b710b4338820080ab007421080330476005421686710392008489e82010a0a00540e4842d0ce20154036c42d0ce201b202ac05504aa2362039c033003a08ec32b8617084219248a685b701b613940c284cf03d1015609284d9166d013621d8cbb228204ec2eb813d21da)) (q (ReplayFast.packedGroup 6 0x1dc09c806b0492025a037c24f027d0076006800f003e0054053824103121034550870d0d3e03ec03b806f003900fe0ac8404803b003400a840d014e2a84386869f01f601dc09c801d041e0054035800d04aa318c12489c8803b0954124800d18c622c2007c01f003a10340068015014e10a4550870d0e2e1a7c33f80fb00ee00fc3638543001e16545c7824d1e89003e0078105118500fe006840d01f601dc09c806b007e08245c7859512310076006840d003e0054053824103122a84386869f01f601dc00e806f8d8e0fac254852d0cd2006c0ac85611e7900760068015081a029c550870d0d3e03ec03b8139085201ac01f801d0b2a30341aa806f07a6303a00ec00d18c60072032cb5f20be386200fc00d003e1034039806508561104386869f01f6475c127807709fe00540da851504921b1c5be4073803e1034032842b08821c3434f91d700ea09240394075801a0054206842b08821c3411c82551e6e04144fd4073802a007c206806508561104386869f014e475c00681f3178a0954631807280cb007c053806503962a840d88623183501960068015014e08e40e58aa10ba2306a00fc087081a10a4220870d0d3e007c0068015048206242a180fb00ee06ba027c23b002a062400b8f270a86461c614855720861a042ea404d820a11e200fc01f014d010608280c1041e26ea00fc033081a007c21584410e1a1a7c082825502c6072c10789e680670e4c006401f814e02c400f80a70162103421484410e1a1a7c02082470156318c006401f881a029c21484410e1a1a7c00f81050155007e20680a708521104386869f044216545fd401d924e091c461400d814e01d4214804d003a003421c80f1009e023c05480650066007c04e40a9809a00740068439003e03c459f8015081602ec0198b28811f013c006801d003e005414f808f013b083c1248b0c811f007c2068b2902961652027c001003e013a026c0a7001a0414026800d003e02740e58249161d013600f800d013a072c597401d80ea007402680c3011e098412480ad0152003400f806500d6027458c817f07a62c5a054c40d015102b606180b5015a021a05ac01f081a10ac1aa84430e1a1a7c1248192815b007c006809d03962cb2054c0c30856007c05484430e1a1a7c12492f8809b007400f80010099029e0008086803b007c59d801f001a103421c809d01e20054000812d003223e4214835508861c3434f859501f62ca403b801d167e029c05b406b887614a2019c3650a7602b423882ff24d600dc019401f84a600340828245003e003404e8001002a04b40e08bc702fe0f4c5ed403f800201ac493401f803e0914006803f020a0054006843b17ba1a3c793829f036500fe006809d00ea000400a812d17ba117401f401f848a007a058c1cb128101d6082800c803f000400a812d0852003400f810500d7000483e8bbf081a040407d4041885200045e3907d01d203da00fc105124d00360008075008200344cf88ab134201ac00f8015025a07044ca820f132604cc00a801f008201d4455806b1342083c4c9853b001a267c09681c1132a13842388990801b0054020807511562684035801f025a02c4124898f0972185c107800c8163268414a80ce80eb094c03a407380e605c44db407580ea010405a89fd07a6010400a812d081628640bf80b125b102d600a812d00822a840e080b18e1a46f44da4075802a094c0968041003e230c50d807513e6185c07640758a721034214834b048a020422189d70e1a12e432b86df0d3e27f42d380fd05e226d4138819f13c901ce4d281c1139501060398041002a04b4128825500d62cfc0bf80b080e7010400f807309720052027c8f9009b0924475404184a209540358221165d007e00f8041142a094c4cd4041810e02d40268041009e0d5400f80d104a601ac4cf807502d9034600a85431e4e16fc2d38253133a103496c85df0e1e19e4238842f03cd02d6214804d0082013c1aa801f016a26d4010845b143610341cb84430a2a1c34388869f1e021bbc35b8f0900ee169c35683d118f225bc0f289e4816b007c026804f06aa02d450d807507a6286205ac041009a103402783550852110c386869f01f601dc00a841f0a860cc4793404d810e010400f80b5009a094c0108aa10e1a03448de8a1a81a327f401083a50876108c36985431e4e169c26f826f21020d841ed40b5809e007c05a80d104a601ac4cf81c11329034600f804f008202d400a8f270b4e094c03582c3132902d6214835513fa02d44da4041811e0664027801f01a201044f940d184a6033e1078992815716544f9404f809e007e12a8251015610b459d801f025a07dc54e401f84a202ac59d80cf165e007c59f806b16760d5403a80b187a62cf200fc40d016209440558b3b019e2cbc1aa842d0886093458480730e1e19e4386869f014a2cf411d806b002a150c79384710b4e03ec59085c500ee134c51d860b0bb206bc0c683ef003d033e0358355085a02d2058c0ab04a209542168b2900822cea055c25104aa23e201ac9a90b9a00d2053c40b06aa188c22140978b2a2dea047c019002901d62058074811b062411c86c707d6112a043c12d002901b62618204808701dc10a403f85862f1a017cad502d1008e1258954801f093448c400d964e0e345914003810e2f6c2f18b868003) (ReplayFast.packedGroup 6 0x40c1e08055003203ea02acc6302060f1c1e083bd020a03cc05682590d9e1a7c122805523ae04da0acc249048a01ba0a9c24900e504e629e830281f705740a840f381e6040c0a840f3803203cc06183c701f602b41de81e30271045e63180a88203040429a8195022d051e1d882c5207d04c62f184aa824f3dec96441018a6a040415c82ab1b4d04066ce82b31d7102de88d828b0e3217f2053c101016e029a080c0a7020e091c4f640f1821a036e29388bd020e056206cc41d090d019e033845e816f043c5de409181b60494078408b84aa0402044c23b0bf901a612a815a80af106c8404041845e08940158515035642c200bc10b0472097402b81010032005c05280410235015e02b81010032005c06c40578202196c30b82150232029403b86210032046a00bc11b002e046479385a70a8608e40c48c290356048c02b874f0ea21b1433c81e101120474268919480af08e428385430d8e024404b801702321a3c04585b300ae047423d83bd0279015e0c4814d00d206a402b408b849e1c0c8fd811c8113025c79385a7002e0464044811d041a4a22044c0971e4e169c00b8119011204c42ef860a81133c9c2d380170232150c2118629047202242ec860d0432034c7c4816302b60a0409340898a863c9c5d08203040a08a4044814d02a6051c91f808a815b02dc0b38161003202b20b0c16f016e059c108801902c102de0b780b702f601d410b80ee82f709240b740b7803205bc056821b016e3f740aec24502b905be0a8816f003200820b7c15102de00640b3416f82a205bc0549219022502a60548253013905de24b849d0b25023e12a808e82eb0c5c201416d857205b2000c001075d036600080d882e70004172417180020dc20b7c00109090176000805c82db00041af40cd800203320b5c00117a505a600086b482cf00045c841638002494a0b0c0011221057600088f482b700044cc4159800225120abc001111d05460008922829f0004499414b80020d720a4c001168d04fe0008b7e827b00044fa413980022f0209bc001165504d60008c148267000460b4131800227fa097c00113b904b600089ea823b00044de411b800226b208cc001141504460008a088203000445d40ff80022eba07ec001179d03ee0008bd081f3000440440f780022a8a07ac00116c903ce0008b5081e300045b640ef80022dc2076c00115d90396000898081c7000456940dd80022b7206dc00115d5035e0008a2681a700044b440d18002296a067c001151903060008a8e8177000453b40b78002234a05ac001151502ce000835a816300041ab40ad8002251a055c001166902a60008b12814f000460140a58002283204ec00117a9025e0008a0e811f0004615408d80023022043c001186101d60008c2e80e700044a5406f80022ce2035c00115dd01960008bec80c705340be401b8c5618b400d406181fe1412028c0012459013e7b885e5219901361958f7a80830004901403f8002283c1298998806b00049314033800204341d7402585fa436a011c00103bd008600082bf17a22d4410c8a62803f1c0450b401d8866100a00cc00100c500561548060801f0bcc011400d80020ed45564001801a318c0078001004200340128f84801f000400c8015003a143400f81050066003c12a89b2803f007400c80150a1a003c0198b76803b00640068015003a3c4c124800f029d006600f804f0031007e007801d003e09245a9401f803a006401a820f014e10a400a840b003e003c006835504920e5c2218b4d0a2a1c34388869f1e021bbc12786b71e12010403b85a715960f4463c8b4b04de0a140bb8255147e02cc4d2403580a20076007803f0019006601a800f0032007412a87c4803b00d400680150472029c00e85431e5601dc2ee401d801e00d40538019020a103496c825500dd006601a800d002a062400c801f001e2ddc0528105136a09345a4801d1e4e1e442db8064803b003c48480a7085210340078b7306aa110c386869f003900d6007804d00e601ac01a801e80e70134028c00f049223ea026c0a708520054206801f001e24245b98051009901ae1248b56806b029c2148015001a01ac12a8c63001e00d2026c90916ee16540358b66803f007c026804f8066005200fc40d003e10ac220800f001a005400c824f009a095403981051366013c4d14073801e0414037c70d0d3e22b42ca89a8809b007c206842b08821c3434f800d18c60954124830c808309245a0401f801e00344848b73003e2ddc7da8aa7006600fe5ac824718c626d200fc40d001e2dac00a80a708522a841be870d0d3e1bec00f8f270a86169c1c8826f01f601dc37b82d71e85007e00780a715421c3434f8909003b16545b3400f8002007c007801d002a00fc020803304aa0132020c0a7007e093c020817f04920f4c5c1404181ca00fe00a803f00662ea4126804c807f029c55087170cfe00fc0bf83d3174e08245ed403f97ba08245d44033801a04b411c85d115410076019800d001e00540538189047204142068aa10e1a1a7c79b80fb00ee0fac2548669003a0954460820f13e200fc046401d801a1b1c582843b12ae181404683bb026d003e007801d00de003400a80a7081a2a8412a870d0d3e093c07d80770d8e150c020406f803e003c00e800d002a029c037840d15421c3434f824f01f6))) (q (q (ReplayFast.packedGroup 6 0x16bc1b0813d02420a9c0808e8a80fb146c7398565019a390c0ed8ea10922061a03dc0e50aca033432980a503ae04b493d8f030246008c268818680d336d40818ed8808f196c6ef4029824a0012013c047002a00a40138dc480cf04f412a813280c301d407785ab010d00b60168184809b368407f8daa80973b1476b81031b6501266d480ff1b6101161bf80d8808705348ca8061097e12f48ac402d830e332c0714025826229742f38a908043178c2ef8091175100160028e410042009416482cd1ade38f471d8049005a17fc257821e804b010c012402d9ade00142a68e40804b008400283c507b20f446b78e3f1c8238e40c38179016a181c3048e4b1c92391c83d86d52132012a010c0051c82008471f80fd1add008622980051c82008471e812f1add008665280251c76008417a82f90ace3dec6658005030242247198e411c12385c71c8feb03ea391c0689019028e0812012c0051c8201446b740219ade385c0028e41025e014407e80451c7a38ec71f81291c12391c01480e10906008420c802504ce0f041e383b11b96390c724831f064212b430185971c8a37d40ab850900cd00862b38ca507360e5418e8174800b35bc0108e3f009a38f416981031c76432400282fb035a382470b80e11c7200b40148dcb009201a403d80b90c4a461c2a7919b0002088c056407b9c72382472381ed03ba03dc03f80b280d338e41c5839f1c8e07b40ee80f901d603dc03d8696800b013471e80211c7e0b4c0818e3b1c12385c0708e39005a00a48648dcb00923e3c094838b07360e542fd8e4703ba03e407a80eb00fa0012016c0c50043392c22a804d1c7a047c01084fb09d602ac1688e3b005a01240478e4b016603241a680191bea01a40a786e50db205440a9848b091e0e2c72190291c8d01a67258567194a12dc25984bb1c92391471981bd20ba19942b181fd0a2201a2010c0211b96032c02180b280430084021c4551c950086055804d1c7a047c7258627009a38f41e283d11c2e38e405c80210216096c2d98043074e392425f9083210e391c2fe81728157013471e811f05a238ec2b284f9015637d406f8d1d0dce1be405882e71c86160472540438132010c71c40df896612ec7228ff71c6502ae2b2811f00920324076814b1c861bd42ba8fa71c8a12cc0a7404d859601346b780df02ce38fc09f80ab1c76125c81583bf079611dc003828e82cf114c02640df859602ac0b385048157013416580aa818b114c71f40ab82fa0f04665404d809a37d40628e3f02ce385c1658d6f01be04fc06482e31c76409c8158e090aca0594055404d818a38fc0b38e170596159c6528053009a35bc09f8e3b204e125c815839b060e38242b281651f1e372c17180cb0155037e04f8e3f1ade04fc0648e3b00e642e401d80de818b059c06285871c9503161908df5059614140b4836700e60b642b38ca51ade03146e583011ef6332c0be416980020dea0b3c6271c95058e6dc8ee1023e3b6a0b0c10f00e504f613989cb021e04f20a5c2a902950576154827682a70aa412f4151855209d20a7c2a9052d02c615480b080a30aec028405980b201420a4c34700a105161a98050827f0ae40284137856e0142097c2b500a1047e159805082230ac40284103855e0142080c2ad00a103fe155805081fb0af402840f189a60142067c2d1019d03b6016816c81b3036405c401b8036065a071d0cd00dd035e0668072819f0f347c7404f81e2023a01ece9101ae033a018c031007a334c162804e81af3a442b5856d1d3d0136260804d054d02363f0808d1082370a063c34500a102e600080fa8167000403940ab81661a146814091812230642d78b74812316a42d58b6a811b03240638d5480f305dc147406f85aa0404028406984b608d2032c01900d2005c07b806501c501a607181d7024a08640ec81db002e024432980b901d9019609280ef020a00d2028c05100ca2edc032805101fe095408389c680cb043c032810f020a09540974051848e0924028810713c900be88883750a6e100432a856f083a10cc017405184920192025c58d011d010e00b80fb004100fe02881050151005e04e804b02ca040c0858073160a08e401f8189002e03bc02180870ca6195c3c88075011e01e4046821909aa0e642898e71013e485429f85c680872c1408180170c5e05c40858073007e03bc02183d30cbd010e32d80751e4a1d1c33e85950d6e010c0464017960a040c01f810b00e6012c082825502ca08e408d8017025a04442ca86530cae1a8c06b8119011e19ec26a834d1ce205142b9403f820a00fc12a806e8097041405580fd009604140b180688223046c052812d2202165404786a70cb61d24792811881fb041404b804b00df0944037404b831203f487491e9029a012c08f410984aa021a081c10b01f70064039409d813a03ea07ec10501f705ac045c097049e0472039c073020a054c0a84073811601ca00fc01f021e05ca00fc17301f6041c00f40fb848e1bf2071c1050157030412a80d2801b00340a440818186020204ec169020a027409f408181020214071407b80f6198a047c0ab011e0442055cc630156041412280fc813b093c04e40f388ca042206bc0d304320462067ce990ad23a6a00ec41b05b2007205dc0cf01ae42cc05d408580fe02140a740a982b202a202ac10518c6) (ReplayFast.packedGroup 6 0x9c6d580fd1dad012e025804d027e047c75e40899dbe03f46d6408780b200b42fa4085897a0012001c5f9000600a2040cd6b1ace04dc6b64057842e0452018c1850062061a000c057000101fe7a8800080eb41fc0004073819e0002017c02f000101c688c8000803b0074000406d8c860002035c44d0001019e105800080cb0cbc00040618d56000202ed1110001016e1e6800080b30f04000405587aa0002027c10f0001011e083800080870db4000403f86c6000201ec44f000100d620d8000805b0f5c000402b88920002014c029005636cc09b8dba8057014409f8ee280533b246d080fd1d89009e088812f1b65008e7cc80488033114c000401780b6010c04840159ed20002006c45500010016282804f09f90006059802b020a005c00080150032008c006803f004e001412a8084804f030c8a085d71c3604ec83181c6804700ac0008097004d003601a802b020a005c00a8019005200b40028023049a0032016c0010056196c00b8015003245042eb8e1b008e164c1b2808080530004015865b002e005400c83d900520e1c0028023007e196c2c7859109262eec18a90d08053000401580150032030c00b855d0ab200a47fb815f1af23a3c0028d5f007e008a014c65b20ed005e0008029002e13dc1e383d907a600b200bc017002a006401e808700c246a4035403d84aa00f4082802a805300ac0828028807b009c01ac01501ca0064051811a8053000401f8027002a03941b290b30259009e02c80178002485c0154015802e00aa000c001013a022c015806502ca017400b80c30132020401a81d7019a023c02a8dd11aa6019c01e863b005237646e280e901ce07640028cbb22c6374c245815d0dc21a2c01380151b9e02840a680091b810196015801701860264040803503ae03346e88065000a43b401e806783ba371202ec05d00550006015810500e2000403a82550231000603880cd0cbe00ac12d8105002e00d40eb808f0186027400085b100ce0f44078806d00e601dc0c39195012a00240a1407381e2375c5cf818680cf00ac00b803503ae2af4002808504aa008a000c0cd006a030c00085b3071a019a000c3c5000101c601580cd0ca6017600b810500ba095404780e51f6a029202ec08f010e3ed4035402b8186044c0158116806b0064077808b006900ae015909e80b3022c0524043818e016c06d403d80e602640408dda800300040538059242e01542118001014e016490b805505b200f41d583c700da08ec12e80b90c5201cc00b864d008604e405485f3011208140aa8d79013d0156039808f028a0dec03f4043807a0eac05380730002016490b808f028a0f1c036804300e2017409c837b1d1900f6000805904760f1c90b806d04ba02e40538073002e0ef402a91870c7a18ec867803d008643b402e800500ca39c201ec629086a158c01e845705b202a419f926f001202dc7a140a98762492c7bd4059814e03ec1de83c702e6153c05380730002005c12b83a503e639dc6c48e2500b238443e5869d0d96087407480dd235204d2053c10b0003015400081128147428c08c406d8a0a013c034806d09f9027e032800480d314140278f3a80930124034409181222fe204dc09b02c2237a04dc091048e22a2048c10700e500fe1b7836d06ca024404b862f00e6005c1b483410102190435b809f01461a8c01f86930aba035402c816b002e45a405d4097a42e0422048c36d06de4142045c10518c602a2044ce6d1afe04bc738408580d6030409280ee807b163401e808e80b705140a480a6809f13bc027805b0066114c06b404f80b6013c74b405b809e13bc27984f108aa1254249805b0cbe1994000823b0bfa01fa02dc4510cbe199411d805a80ff01cc00b809901023752034c0691d8d016e00085fd06f5013e02d84ef09e601fc0538149009d01fe2498497068213bc02d8057011d016e019805b09e6051424c8497092612542788073010a043c063814500e60d0403f893703da0fd447f408589e6051403983410109016e27980c7028a0d0424b8493092a0224045807300b6015c49c408b821602262798145016613cc06381450682125c249810d00fe026c042c4970926015a03fc057123901f67638db500a23b9203dc07d00f604fc09b8d9280fb3a9c6c880511d5901ee6c780fd1d51018e715813f1c51012602480ff023e368a024cdad027e3afa01cc0391daa36c40818ec2807300e475d811f1b3d00e609f8048805741cc05f81588053075c072802b0072029428d8e7300c63a842d781db027a001420f8cbb005245ba031c0e50072029428d85a70c661d14360806300ee066a031c0e50072029428d807f1bb100e601580e50052075c16c8f43197602bc93281d9000900ae07280c3025a021428e8dd9005300a412980968053075c07280770aca033406180290ca600ac03d80a5000a146c01c819d22c61afc75087290b5e15c409e83cf028900a60ad802903ae046403e8e73041a047404c80631d4216ac04480a480fb056c01480e503ae146c28e80a5025a08ec2fe808b00c7331c031407b81ca01dc2b280cd0ca6029428d8e7303b63c5a015c02900f6056c0eb8565019a194c015848d0c4e061c014c0e503ae034c2eb80288057154405280e50a3600ac0eb85650186183c03e8cbb00723a0c8b1814322ae3a842308e99007a)) (q (ReplayFast.packedGroup 5 0x81401680170022014403d8021003e181c0448eca8023332c01690cd0021008666581f903f601ec659800a803f24540a28ba28037003c02780590066098400c800d00aa022a007c019001a0154001802d010a0014007401380ce01ca004c3b30026450a002c4c10009000e02a804300660034023805b0006006c024807906e60024032401b80061644007c06700e60122001c01b00a6003c02c805b0006004c0198047005600f402782611abe332c149802d127a22fc1be84130862093448a8205118e176402f91430752100c7b786fe8037003402c8f99202a1642008c18321120814012400f80b200b402d80030066011c00880070a3e3a3c29d800f1996006c01f81b9006242244b582551521006e29d90cd007d003e01980110a3e3a3c29d800700b6000c006800f005a008400d801f03da43340244021805a40642a792b500de39847f9401b807206e4010401180b2016c0018033001a003c01680770022006c7f690cd087e16240f69015003e00860b18021025e04446d840219b5203f476a401b805a01bc028807b19960a9c80a84cb0b1200a4102851503f21aa45d2401180b2016c00682df0045003e02e806b0131000e3008055001a00f402c805b003200440178ccb008a000c2608f99000e0084019851f05d6013c130801b040a003c01d8ef080430174290803502860fca007c601004207b495185030256357c048809b001e166a010c60112021bf4010808d0e0e052402b401b80b2004402a805b0032003401780030982332c30083090bea07440ff40038022015402c805b003200340178ccb0066013c01e802b008e180400184cb01e60c242fa88c708e6006c1948590808b004402a805900b60064006802f009a011c0278033008a016430080830007015402680591996098430082050282000a022c02f199609847cc82eb0a3e41b4102803b1dd63b4409f8dbe807718042ef80bd001e052435d402f80923e3c0304011807a00ac0068047009e006402c803300aa016c008806500ce012400481b900c1004601782610c0200ec95a82a70022001c80c806d012614ec000403b805e00ec83580010a763a3c1538f990996155201dc03719961804866800b03da231c6a585f90042353a01ac04500fd002e01a803b060a446c040800b000e049a047c01700f9022609f81371b79017e116805e804f009c7718dbb023e3b72040c2f72549018e006806080a30204031805101fa389a004c55d00110186047808900c2047c6de408f9dca3b640978db4811706dc013846900c30444044403f806a00fc840403b80c2007401d828f08ca11843508388809b016c02c8418804f) (q (ReplayFast.packedGroup 3 0x23a004c003005a016402a8037001a0014005801900b6002466580690066231c00e804d011d003e001802d00b2015401b800d007a0014005801900b6002400784cb054e001c665803322360044463801d21d6021a008d05b253215142a38015003a069c020400f8996003c8218071044a0904449801d0785003e2658f4d00ea224c358400b80aa0064001802d000a01a4031400580320154001802d006e016c02c800f0016021400280130095002e00c802b0052009c20c800b1a7634bc07e8c56801f013c02c803304c2015402d800f00360044001805900b601540278037001a00ac019801904c2003c00d807d1996) (ReplayFast.packedGroup 1 0x2a8003005a016c02c800d0066006400280690016132c1538007001e002482d828f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31423 : (runProg 6 (evenMask 217) (s31423,get4 s31423 0) p31423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h64 h76 h80 h88 h103 h108 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u31 (R u29 Z1468 29) 31)
  have u25 := (R u31 (R u29 Z1473 29) 31)
  have u21 := (R u31 (R u29 Z1474 29) 31)
  have u13 := (R u31 (R u29 Z1475 29) 31)
  have u61 := (R u31 (R u29 Z1476 29) 31)
  have u95 := (R u31 Z1553 31)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31423 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4432,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1408 u92 92) u95 95),Z5299,(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u109 Z2326 109),(R Z5806 u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3052,(R Z7120 u92 92),Z3052,Z3052⟩⟩,⟨⟨(R u14 Z262 14),Z4666,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1754,Z5399,Z1754,Z1754⟩,⟨(R u49 Z2523 49),(R (R (R Z6186 u24 24) u74 74) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3351,(R (R Z7646 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R (R Z776 u75 75) u95 95),Z4831,(R (R Z776 u75 75) u95 95),(R (R Z776 u75 75) u95 95)⟩,⟨Z1965,Z5523,Z1965,Z1965⟩,⟨Z2677,(R (R Z6532 u64 64) u92 92),Z2677,Z2677⟩,Z3719⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z5217,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u109 Z2115 109),Z5659,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2877,(R (R (R Z6819 u24 24) u68 68) u88 88),Z2877,Z2877⟩,Z4192⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4498,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1485 93),Z5315,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2361 109),(R Z5856 u127 127),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3089,(R (R (R Z7335 u24 24) u75 75) u88 88),Z3089,Z3089⟩⟩,⟨⟨Z305,Z4722,Z305,Z305⟩,⟨(R u103 Z1808 103),Z5434,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2556 113),Z6350,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3454,(R (R Z7679 u24 24) u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4853,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z2010 103),(R Z5550 u127 127),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2755,Z6592,Z2755,Z2755⟩,Z3799⟩,⟨⟨Z1128,(R Z5234 u127 127),Z1128,Z1128⟩,⟨Z2179,(R Z5701 u127 127),Z2179,Z2179⟩,⟨(R u113 Z2934 113),(R Z6846 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4254⟩⟩,⟨⟨⟨Z88,Z4534,Z88,Z88⟩,⟨(R u93 Z1535 93),Z5342,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z5988 u68 68) u92 92),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3199,(R (R Z7506 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z347,Z4782,Z347,Z347⟩,⟨(R Z1844 u44 44),Z5461,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2604 113),Z6440,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3531,Z7742,Z3531,Z3531⟩⟩,⟨⟨Z933,(R Z4888 u127 127),Z933,Z933⟩,⟨Z2030,Z5587,Z2030,Z2030⟩,⟨Z2779,(R Z6672 u64 64),Z2779,Z2779⟩,Z3875⟩,⟨⟨(R (R Z1196 u88 88) u95 95),Z5255,(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5733,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z2985,(R (R Z6889 u24 24) u88 88),Z2985,Z2985⟩,Z4306⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4572,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5362 u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2506 113),(R (R Z6056 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3313 u127 127),(R (R (R Z7577 u24 24) u64 64) u88 88),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4803,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5494,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2654,(R (R Z6480 u24 24) u88 88),Z2654,Z2654⟩,⟨Z3641,Z7805,Z3641,Z3641⟩⟩,⟨⟨Z986,Z5197,Z986,Z986⟩,⟨(R u103 Z2057 103),(R Z5616 u127 127),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2832 103),(R (R Z6737 u68 68) u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z4000⟩,⟨⟨(R (R Z1329 u25 25) u30 30),Z5274,(R (R Z1329 u25 25) u30 30),(R (R Z1329 u25 25) u30 30)⟩,⟨(R u45 Z2303 45),Z5758,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3006,(R Z6984 u92 92),Z3006,Z3006⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4449,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1414,Z5303,Z1414,Z1414⟩,⟨(R u45 Z2331 45),(R Z5810 u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3067,(R (R (R Z7203 u24 24) u74 74) u88 88),Z3067,Z3067⟩⟩,⟨⟨Z276,(R Z4692 u127 127),Z276,Z276⟩,⟨Z1759,Z5408,Z1759,Z1759⟩,⟨(R u49 Z2527 49),(R Z6212 u74 74),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3357,(R (R Z7654 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u80 Z812 80),(R Z4837 u127 127),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1969,(R Z5531 u127 127),Z1969,Z1969⟩,⟨(R u49 Z2682 49),Z6540,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3756⟩,⟨⟨(R u93 Z1070 93),(R Z5221 u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2133,Z5667,Z2133,Z2133⟩,⟨Z2887,(R (R (R Z6826 u24 24) u68 68) u88 88),Z2887,Z2887⟩,Z4212⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4510 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1493 93),Z5325,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z5864,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7356 u75 75),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u103 Z330 103),Z4769,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1818,Z5443,Z1818,Z1818⟩,⟨Z2575,(R Z6360 u92 92),Z2575,Z2575⟩,⟨Z3488,(R Z7691 u92 92),Z3488,Z3488⟩⟩,⟨⟨Z907,Z4859,Z907,Z907⟩,⟨(R u103 Z2015 103),(R Z5558 u127 127),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2764,Z6608,Z2764,Z2764⟩,Z3827⟩,⟨⟨(R Z1142 u88 88),Z5238,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2210 u44 44),(R Z5707 u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2958,(R Z6853 u68 68),Z2958,Z2958⟩,Z4272⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4540,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u31 (R u29 Z1557 29) 31),Z5348,(R u31 (R u29 Z1557 29) 31),(R u31 (R u29 Z1557 29) 31)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z5996 u68 68),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3207,(R (R Z7510 u24 24) u88 88),Z3207,Z3207⟩⟩,⟨⟨Z360,Z4787,Z360,Z360⟩,⟨(R u108 Z1849 108),Z5467,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2614 113),(R (R (R Z6452 u24 24) u88 88) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3581,Z7757,Z3581,Z3581⟩⟩,⟨⟨Z959,Z4896,Z959,Z959⟩,⟨Z2044,(R Z5597 u127 127),Z2044,Z2044⟩,⟨Z2783,Z6704,Z2783,Z2783⟩,Z3879⟩,⟨⟨(R u93 Z1281 93),Z5259,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2279 108),Z5740,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2990,(R (R Z6916 u64 64) u74 74),Z2990,Z2990⟩,Z4314⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4596,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5375,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2510 113),Z6070,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3317,(R Z7622 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u14 Z478 14),Z4814,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1937,Z5499,Z1937,Z1937⟩,⟨Z2663,(R (R Z6488 u24 24) u88 88),Z2663,Z2663⟩,⟨Z3647,(R Z7816 u64 64),Z3647,Z3647⟩⟩,⟨⟨Z992,Z5203,Z992,Z992⟩,⟨(R u103 Z2062 103),Z5633,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2843,(R (R Z6770 u68 68) u75 75),Z2843,Z2843⟩,Z4016⟩,⟨⟨(R Z1355 u92 92),Z5279,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2314 109),Z5779,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3023,(R Z7000 u64 64),Z3023,Z3023⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4458,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1420,Z5307,Z1420,Z1420⟩,⟨(R u45 Z2335 45),(R Z5816 u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R (R Z7235 u24 24) u74 74) u88 88),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z292,Z4700,Z292,Z292⟩,⟨Z1763,(R Z5416 u127 127),Z1763,Z1763⟩,⟨(R u49 Z2532 49),(R (R (R Z6246 u24 24) u75 75) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3393,(R (R Z7663 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u80 Z823 80),Z4844,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1974,Z5536,Z1974,Z1974⟩,⟨(R u113 Z2720 113),Z6558,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3761⟩,⟨⟨(R u93 Z1083 93),Z5225,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2157 u44 44),Z5688,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2891 u88 88),(R (R Z6831 u68 68) u92 92),(R Z2891 u88 88),(R Z2891 u88 88)⟩,Z4234⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4518,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1497 93),Z5330,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),(R Z5868 u127 127),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7387 u64 64) u75 75),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u103 Z336 103),Z4773,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1824,Z5451,Z1824,Z1824⟩,⟨(R u49 Z2579 49),(R (R Z6404 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3496,(R (R Z7722 u64 64) u92 92),Z3496,Z3496⟩⟩,⟨⟨Z923,(R Z4867 u127 127),Z923,Z923⟩,⟨(R u103 Z2022 103),Z5575,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2771,(R Z6626 u64 64),Z2771,Z2771⟩,Z3854⟩,⟨⟨Z1146,Z5244,Z1146,Z1146⟩,⟨(R u108 Z2223 108),Z5713,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2970,(R Z6860 u68 68),Z2970,Z2970⟩,Z4278⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4546,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u31 (R u29 Z1567 29) 31),Z5352,(R u31 (R u29 Z1567 29) 31),(R u31 (R u29 Z1567 29) 31)⟩,⟨(R u108 Z2478 108),(R Z6008 u68 68),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3301,(R Z7519 u92 92),Z3301,Z3301⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4792,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u108 Z1858 108),Z5475,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2628,(R (R Z6460 u24 24) u88 88),Z2628,Z2628⟩,⟨Z3618,(R Z7768 u64 64),Z3618,Z3618⟩⟩,⟨⟨Z969,(R Z4900 u127 127),Z969,Z969⟩,⟨Z2048,Z5603,Z2048,Z2048⟩,⟨Z2787,(R Z6712 u64 64),Z2787,Z2787⟩,Z3883⟩,⟨⟨(R u93 Z1293 93),Z5264,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5744,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z2994,(R (R (R Z6971 u24 24) u88 88) u92 92),Z2994,Z2994⟩,Z4326⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4608,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1723,Z5380,Z1723,Z1723⟩,⟨(R u113 Z2514 113),Z6092,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3323,(R (R (R Z7637 u24 24) u88 88) u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4819,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1946,(R Z5505 u127 127),Z1946,Z1946⟩,⟨Z2669,(R Z6496 u92 92),Z2669,Z2669⟩,⟨Z3672,(R Z7852 u64 64),Z3672,Z3672⟩⟩,⟨⟨Z999,Z5208,Z999,Z999⟩,⟨Z2068,(R Z5646 u127 127),Z2068,Z2068⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6795 u68 68) u92 92),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z4038⟩,⟨⟨(R (R Z1359 u74 74) u92 92),Z5283,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u109 Z2318 109),Z5784,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3041,(R Z7036 u64 64),Z3041,Z3041⟩,Z4388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4472,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1428,(R Z5311 u127 127),Z1428,Z1428⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5851 u127 127),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u108 Z3081 108),(R (R (R Z7320 u24 24) u75 75) u88 88),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4707 u127 127),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1789,Z5426,Z1789,Z1789⟩,⟨(R u113 Z2552 113),(R Z6272 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3417,(R (R Z7673 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4848 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z2006 103),Z5540,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2748,(R Z6568 u64 64),Z2748,Z2748⟩,Z3765⟩,⟨⟨(R (R (R Z1116 u21 21) u24 24) u30 30),Z5230,(R (R (R Z1116 u21 21) u24 24) u30 30),(R (R (R Z1116 u21 21) u24 24) u30 30)⟩,⟨Z2170,(R Z5697 u127 127),Z2170,Z2170⟩,⟨(R u113 Z2921 113),(R Z6839 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4244⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4528,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1528 93),Z5338,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5980 u68 68),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R (R Z3183 u30 30) u61 61),(R (R (R Z7501 u24 24) u88 88) u92 92),(R (R Z3183 u30 30) u61 61),(R (R Z3183 u30 30) u61 61)⟩⟩,⟨⟨Z343,Z4778,Z343,Z343⟩,⟨Z1831,Z5455,Z1831,Z1831⟩,⟨(R u49 Z2590 49),Z6416,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3503,Z7735,Z3503,Z3503⟩⟩,⟨⟨Z929,Z4874,Z929,Z929⟩,⟨(R u103 Z2026 103),(R Z5580 u127 127),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2775,Z6664,Z2775,Z2775⟩,Z3861⟩,⟨⟨Z1186,Z5248,Z1186,Z1186⟩,⟨(R u108 Z2270 108),Z5718,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2979,(R Z6871 u68 68),Z2979,Z2979⟩,Z4294⟩⟩,⟨⟨⟨Z160,(R Z4552 u127 127),Z160,Z160⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),Z5357,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2490 49),(R Z6024 u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3306,(R (R Z7570 u24 24) u88 88),Z3306,Z3306⟩⟩,⟨⟨Z383,(R Z4798 u127 127),Z383,Z383⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5480 u127 127),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2648,(R (R Z6472 u24 24) u88 88),Z2648,Z2648⟩,⟨Z3633,(R Z7775 u64 64),Z3633,Z3633⟩⟩,⟨⟨Z980,Z5193,Z980,Z980⟩,⟨(R Z2053 u39 39),(R Z5607 u127 127),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u103 Z2819 103),(R Z6722 u68 68),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3990⟩,⟨⟨Z1321,Z5268,Z1321,Z1321⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5750,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z2999,(R (R Z6977 u24 24) u88 88),Z2999,Z2999⟩,Z4334⟩⟩,⟨⟨⟨(R u14 Z249 14),Z4652,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1737,Z5386,Z1737,Z1737⟩,⟨(R u113 Z2518 113),(R (R Z6122 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3333,(R (R (R Z7641 u24 24) u88 88) u92 92),Z3333,Z3333⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R Z4825 u127 127),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨Z1961,Z5516,Z1961,Z1961⟩,⟨Z2673,(R Z6520 u92 92),Z2673,Z2673⟩,Z3691⟩,⟨⟨Z1009,Z5212,Z1009,Z1009⟩,⟨Z2075,Z5653,Z2075,Z2075⟩,⟨Z2869,(R Z6809 u68 68),Z2869,Z2869⟩,Z4044⟩,⟨⟨Z1370,Z5295,Z1370,Z1370⟩,⟨(R u109 Z2322 109),Z5800,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3048 u127 127),(R (R Z7110 u24 24) u88 88),(R Z3048 u127 127),(R Z3048 u127 127)⟩,(R Z4420 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4436,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R Z1409 u75 75) u92 92) u95 95),Z5300,(R (R (R Z1409 u75 75) u92 92) u95 95),(R (R (R Z1409 u75 75) u92 92) u95 95)⟩,⟨(R u109 Z2328 109),Z5807,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3054,(R Z7136 u64 64),Z3054,Z3054⟩⟩,⟨⟨Z263,(R Z4672 u127 127),Z263,Z263⟩,⟨Z1755,Z5401,Z1755,Z1755⟩,⟨(R u49 Z2524 49),(R (R (R Z6188 u24 24) u74 74) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,(R (R Z7647 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4834,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1966,Z5526,Z1966,Z1966⟩,⟨Z2678,Z6534,Z2678,Z2678⟩,Z3733⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z5218,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R u109 Z2116 109),Z5660,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2878,(R (R (R Z6820 u24 24) u68 68) u88 88),Z2878,Z2878⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4502,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1486 93),Z5317,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2363 109),(R Z5859 u127 127),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u108 Z3090 108),(R (R (R Z7337 u24 24) u75 75) u88 88),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z308,(R Z4728 u127 127),Z308,Z308⟩,⟨(R u103 Z1809 103),Z5438,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2557 113),Z6352,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3455,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3455,Z3455⟩⟩,⟨⟨Z883,Z4854,Z883,Z883⟩,⟨(R u103 Z2011 103),Z5552,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2757,Z6596,Z2757,Z2757⟩,Z3810⟩,⟨⟨Z1138,Z5235,Z1138,Z1138⟩,⟨(R Z2187 u74 74),Z5702,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u113 Z2939 113),(R (R Z6847 u64 64) u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4258⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4535,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u31 (R u29 Z1554 29) 31),Z5343,(R u31 (R u29 Z1554 29) 31),(R u31 (R u29 Z1554 29) 31)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5990 u68 68),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3202,(R (R Z7507 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨Z353,(R Z4783 u127 127),Z353,Z353⟩,⟨Z1845,Z5462,Z1845,Z1845⟩,⟨(R u113 Z2605 113),Z6444,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3533,Z7745,Z3533,Z3533⟩⟩,⟨⟨Z934,(R Z4893 u127 127),Z934,Z934⟩,⟨Z2041,Z5588,Z2041,Z2041⟩,⟨Z2780,Z6680,Z2780,Z2780⟩,Z3876⟩,⟨⟨(R (R Z1198 u88 88) u95 95),Z5256,(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,⟨(R u108 Z2276 108),Z5735,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2987,(R Z6890 u92 92),Z2987,Z2987⟩,Z4308⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4580,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5368,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),(R Z6058 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3314 u127 127),(R Z7583 u92 92),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4804,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1924,Z5495,Z1924,Z1924⟩,⟨Z2660,(R (R Z6482 u24 24) u88 88),Z2660,Z2660⟩,⟨Z3642,Z7806,Z3642,Z3642⟩⟩,⟨⟨Z988,Z5198,Z988,Z988⟩,⟨(R u103 Z2058 103),Z5618,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2835 u127 127),(R (R Z6766 u68 68) u75 75),(R Z2835 u127 127),(R Z2835 u127 127)⟩,Z4006⟩,⟨⟨(R (R Z1330 u25 25) u30 30),Z5275,(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,⟨(R u45 Z2306 45),Z5759,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3009,(R (R Z6991 u64 64) u92 92),Z3009,Z3009⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4452,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1415,Z5304,Z1415,Z1415⟩,⟨(R u45 Z2332 45),Z5811,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R (R (R Z7227 u24 24) u74 74) u88 88) u92 92),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z283,Z4694,Z283,Z283⟩,⟨Z1760,Z5409,Z1760,Z1760⟩,⟨(R u49 Z2528 49),(R Z6224 u74 74),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3359,(R (R Z7655 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4838,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1971,Z5532,Z1971,Z1971⟩,⟨(R u113 Z2708 113),Z6546,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3758⟩,⟨⟨(R u93 Z1076 93),Z5222,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2136,Z5669,Z2136,Z2136⟩,⟨(R Z2888 u88 88),(R (R (R Z6827 u24 24) u68 68) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩,Z4216⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4512 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1494 93),(R Z5326 u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2385 45),(R Z5865 u127 127),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7371 u75 75),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z332,Z4770,Z332,Z332⟩,⟨Z1819,Z5447,Z1819,Z1819⟩,⟨(R u49 Z2576 49),Z6364,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3489,(R (R Z7696 u64 64) u92 92),Z3489,Z3489⟩⟩,⟨⟨Z920,Z4861,Z920,Z920⟩,⟨(R u103 Z2016 103),Z5567,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2768,Z6612,Z2768,Z2768⟩,Z3829⟩,⟨⟨(R Z1143 u88 88),Z5240,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u108 Z2217 108),Z5708,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2959,(R Z6854 u68 68),Z2959,Z2959⟩,Z4274⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4542,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u31 (R u29 Z1564 29) 31),Z5349,(R u31 (R u29 Z1564 29) 31),(R u31 (R u29 Z1564 29) 31)⟩,⟨(R u80 Z2470 80),(R Z5998 u68 68),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3208,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z366,Z4788,Z366,Z366⟩,⟨(R u108 Z1852 108),Z5468,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2615 113),(R (R Z6454 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3586,(R Z7758 u64 64),Z3586,Z3586⟩⟩,⟨⟨Z960,(R Z4897 u127 127),Z960,Z960⟩,⟨Z2045,Z5598,Z2045,Z2045⟩,⟨Z2784,(R Z6706 u64 64),Z2784,Z2784⟩,Z3880⟩,⟨⟨(R u93 Z1286 93),Z5261,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2280 108),Z5741,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2991,(R (R Z6947 u24 24) u88 88),Z2991,Z2991⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4600,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5377,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),Z6072,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3318,(R (R (R Z7633 u24 24) u88 88) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R Z483 u12 12),Z4815,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1940,Z5500,Z1940,Z1940⟩,⟨Z2664,(R (R (R Z6490 u24 24) u64 64) u88 88),Z2664,Z2664⟩,⟨Z3649,(R Z7817 u64 64),Z3649,Z3649⟩⟩,⟨⟨Z993,Z5205,Z993,Z993⟩,⟨(R u103 Z2063 103),(R Z5637 u127 127),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2846,(R (R Z6771 u68 68) u75 75),Z2846,Z2846⟩,Z4024⟩,⟨⟨(R (R Z1356 u74 74) u92 92),Z5280,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u109 Z2315 109),Z5780,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3029,Z7014,Z3029,Z3029⟩,(R Z4368 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4462,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1422,Z5308,Z1422,Z1422⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5844,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z7256 u64 64) u74 74),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),Z4702,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1765,(R Z5417 u127 127),Z1765,Z1765⟩,⟨(R u113 Z2549 113),(R (R (R Z6248 u24 24) u75 75) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3395,(R (R Z7664 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4845,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1975,Z5537,Z1975,Z1975⟩,⟨Z2731,Z6560,Z2731,Z2731⟩,Z3762⟩,⟨⟨Z1091,Z5226,Z1091,Z1091⟩,⟨(R Z2159 u44 44),Z5691,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2892 u88 88),(R (R Z6833 u68 68) u92 92),(R Z2892 u88 88),(R Z2892 u88 88)⟩,Z4235⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4520,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1498 93),Z5333,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5872 u127 127),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R Z7489 u24 24) u88 88),(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R (R Z3180 u30 30) u61 61) u64 64)⟩⟩,⟨⟨Z340,Z4774,Z340,Z340⟩,⟨Z1825,Z5452,Z1825,Z1825⟩,⟨(R u49 Z2587 49),(R Z6406 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3498,(R (R Z7731 u64 64) u92 92),Z3498,Z3498⟩⟩,⟨⟨Z924,Z4871,Z924,Z924⟩,⟨(R u103 Z2023 103),(R Z5576 u127 127),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2772,(R Z6628 u64 64),Z2772,Z2772⟩,Z3857⟩,⟨⟨(R Z1147 u88 88),Z5245,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2229,Z5714,Z2229,Z2229⟩,⟨Z2973,(R Z6861 u68 68),Z2973,Z2973⟩,Z4280⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4548,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u31 (R u29 Z1568 29) 31),Z5353,(R u31 (R u29 Z1568 29) 31),(R u31 (R u29 Z1568 29) 31)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z6016 u68 68),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3303,(R (R Z7521 u64 64) u92 92),Z3303,Z3303⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4794,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u108 Z1861 108),Z5476,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2645,(R (R Z6462 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3619,Z7770,Z3619,Z3619⟩⟩,⟨⟨Z970,Z4901,Z970,Z970⟩,⟨Z2049,Z5604,Z2049,Z2049⟩,⟨Z2796,(R (R (R Z6719 u24 24) u68 68) u88 88),Z2796,Z2796⟩,Z3915⟩,⟨⟨(R u93 Z1299 93),Z5265,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5745,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z2995,(R (R Z6972 u24 24) u88 88),Z2995,Z2995⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4612,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1734,(R Z5381 u127 127),Z1734,Z1734⟩,⟨(R u113 Z2515 113),(R Z6098 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3325,(R (R (R Z7638 u24 24) u88 88) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4820,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1948,(R Z5507 u127 127),Z1948,Z1948⟩,⟨Z2670,(R Z6500 u92 92),Z2670,Z2670⟩,Z3677⟩,⟨⟨Z1003,Z5209,Z1003,Z1003⟩,⟨Z2069,(R Z5649 u127 127),Z2069,Z2069⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6801 u68 68),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z4040⟩,⟨⟨Z1360,(R Z5284 u127 127),Z1360,Z1360⟩,⟨(R u109 Z2319 109),(R Z5785 u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3045,(R (R (R Z7056 u24 24) u75 75) u88 88),Z3045,Z3045⟩,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4476,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1431,(R Z5312 u127 127),Z1431,Z1431⟩,⟨(R u109 Z2357 109),(R Z5852 u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3083,(R Z7323 u75 75),Z3083,Z3083⟩⟩,⟨⟨(R Z298 u78 78),(R Z4708 u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1791 u39 39),Z5428,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2553 113),(R Z6276 u75 75),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3427,(R (R Z7674 u24 24) u88 88),Z3427,Z3427⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4849,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z2007 103),(R Z5541 u127 127),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2749,Z6572,Z2749,Z2749⟩,Z3773⟩,⟨⟨(R (R (R Z1119 u21 21) u24 24) u30 30),Z5231,(R (R (R Z1119 u21 21) u24 24) u30 30),(R (R (R Z1119 u21 21) u24 24) u30 30)⟩,⟨(R u108 Z2173 108),Z5698,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u113 Z2927 113),(R Z6840 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4530,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1530 93),(R Z5339 u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2435,(R (R (R Z5982 u24 24) u68 68) u88 88),Z2435,Z2435⟩,⟨Z3195,(R (R Z7502 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u103 Z344 103),Z4779,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1834,Z5457,Z1834,Z1834⟩,⟨(R u49 Z2591 49),Z6426,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3505,Z7738,Z3505,Z3505⟩⟩,⟨⟨Z930,(R Z4875 u127 127),Z930,Z930⟩,⟨(R u103 Z2027 103),(R Z5583 u127 127),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2776,Z6666,Z2776,Z2776⟩,Z3866⟩,⟨⟨Z1190,Z5249,Z1190,Z1190⟩,⟨(R u108 Z2271 108),Z5720,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2982,(R Z6872 u68 68),Z2982,Z2982⟩,Z4296⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4556,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u80 Z1648 80),Z5358,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2495 49),(R (R Z6028 u64 64) u68 68),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3308,(R (R Z7572 u24 24) u88 88),Z3308,Z3308⟩⟩,⟨⟨(R u80 Z388 80),Z4800,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u109 Z1905 109),Z5488,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2651,(R (R Z6474 u24 24) u88 88),Z2651,Z2651⟩,⟨Z3635,Z7784,Z3635,Z3635⟩⟩,⟨⟨Z983,Z5194,Z983,Z983⟩,⟨(R Z2054 u39 39),Z5608,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2820,(R Z6725 u68 68),Z2820,Z2820⟩,Z3992⟩,⟨⟨Z1322,Z5270,Z1322,Z1322⟩,⟨(R u108 Z2289 108),(R Z5751 u127 127),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3000,(R (R Z6979 u24 24) u88 88),Z3000,Z3000⟩,Z4336⟩⟩,⟨⟨⟨(R u14 Z255 14),Z4656,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1749,Z5387,Z1749,Z1749⟩,⟨(R u113 Z2519 113),(R (R Z6124 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3335,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),Z3335,Z3335⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),Z4827,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨Z1962,(R Z5520 u127 127),Z1962,Z1962⟩,⟨Z2674,(R Z6524 u92 92),Z2674,Z2674⟩,Z3708⟩,⟨⟨Z1019,Z5213,Z1019,Z1019⟩,⟨Z2082,Z5654,Z2082,Z2082⟩,⟨Z2871,(R Z6813 u68 68),Z2871,Z2871⟩,(R Z4045 u127 127)⟩,⟨⟨Z1380,Z5296,Z1380,Z1380⟩,⟨(R u109 Z2323 109),(R Z5801 u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3049,(R (R Z7112 u24 24) u88 88),Z3049,Z3049⟩,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4442,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1411 u75 75) u92 92) u95 95),Z5301,(R (R (R Z1411 u75 75) u92 92) u95 95),(R (R (R Z1411 u75 75) u92 92) u95 95)⟩,⟨Z2329,Z5808,Z2329,Z2329⟩,⟨Z3056,Z7150,Z3056,Z3056⟩⟩,⟨⟨(R u14 Z267 14),Z4676,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1756,Z5405,Z1756,Z1756⟩,⟨(R u49 Z2525 49),(R (R Z6192 u74 74) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3353,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4835,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1967,Z5527,Z1967,Z1967⟩,⟨Z2679,Z6536,Z2679,Z2679⟩,Z3735⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z5219,(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨(R u109 Z2121 109),Z5661,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2880,(R (R (R Z6821 u24 24) u68 68) u88 88),Z2880,Z2880⟩,Z4196⟩⟩,⟨⟨⟨Z35,Z4504,Z35,Z35⟩,⟨(R u93 Z1487 93),Z5318,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2381 u78 78),(R Z5862 u127 127),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u108 Z3092 108),(R (R (R Z7340 u24 24) u75 75) u88 88),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4732 u127 127),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u103 Z1810 103),Z5441,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2558 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3456,(R (R Z7683 u24 24) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z894,Z4855,Z894,Z894⟩,⟨(R u103 Z2012 103),Z5555,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2762,(R Z6598 u64 64),Z2762,Z2762⟩,Z3813⟩,⟨⟨Z1139,Z5236,Z1139,Z1139⟩,⟨Z2189,Z5705,Z2189,Z2189⟩,⟨Z2942,(R Z6848 u68 68),Z2942,Z2942⟩,Z4262⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4536,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u31 (R u29 Z1555 29) 31),Z5345,(R u31 (R u29 Z1555 29) 31),(R u31 (R u29 Z1555 29) 31)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z5992 u68 68),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3205,(R (R Z7508 u24 24) u88 88),Z3205,Z3205⟩⟩,⟨⟨Z354,Z4784,Z354,Z354⟩,⟨(R u108 Z1846 108),(R Z5463 u127 127),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2612 113),(R Z6448 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3564,Z7746,Z3564,Z3564⟩⟩,⟨⟨Z941,Z4894,Z941,Z941⟩,⟨Z2042,Z5589,Z2042,Z2042⟩,⟨Z2781,(R Z6688 u64 64),Z2781,Z2781⟩,Z3877⟩,⟨⟨(R (R Z1199 u88 88) u95 95),(R Z5257 u127 127),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5736,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z2988,(R (R (R Z6905 u24 24) u74 74) u88 88),Z2988,Z2988⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4584,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5372 u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),Z6062,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3315 u127 127),(R (R Z7587 u64 64) u92 92),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u14 Z465 14),Z4810,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1934,Z5496,Z1934,Z1934⟩,⟨Z2661,(R (R Z6484 u24 24) u88 88),Z2661,Z2661⟩,⟨Z3644,(R Z7807 u64 64),Z3644,Z3644⟩⟩,⟨⟨Z989,Z5199,Z989,Z989⟩,⟨(R u103 Z2059 103),Z5620,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2840,(R (R (R (R Z6767 u24 24) u68 68) u75 75) u88 88),Z2840,Z2840⟩,Z4008⟩,⟨⟨Z1342,(R Z5276 u127 127),Z1342,Z1342⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z5760 u127 127),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3012,Z6996,Z3012,Z3012⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4454,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1417,Z5305,Z1417,Z1417⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5813 u127 127),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3074 u64 64),(R (R (R Z7230 u24 24) u74 74) u88 88),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z285,Z4696,Z285,Z285⟩,⟨Z1761,Z5410,Z1761,Z1761⟩,⟨(R u49 Z2529 49),(R (R Z6232 u64 64) u74 74),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3375,(R (R Z7661 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4839,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1972,Z5533,Z1972,Z1972⟩,⟨(R u113 Z2714 113),Z6548,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3759⟩,⟨⟨(R u93 Z1077 93),Z5223,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2146,Z5675,Z2146,Z2146⟩,⟨(R Z2889 u88 88),(R (R (R (R Z6828 u24 24) u64 64) u68 68) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩,Z4220⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4514,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1495 93),Z5327,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),Z5866,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7374 u75 75),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u103 Z333 103),Z4771,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1821,Z5449,Z1821,Z1821⟩,⟨(R u49 Z2577 49),Z6392,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3491,(R Z7706 u92 92),Z3491,Z3491⟩⟩,⟨⟨Z921,Z4864,Z921,Z921⟩,⟨(R u103 Z2019 103),Z5568,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2769,Z6620,Z2769,Z2769⟩,Z3830⟩,⟨⟨(R Z1144 u88 88),Z5242,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u108 Z2218 108),Z5710,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2962,(R (R Z6855 u64 64) u68 68),Z2962,Z2962⟩,Z4276⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4543,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u31 (R u29 Z1565 29) 31),Z5350,(R u31 (R u29 Z1565 29) 31),(R u31 (R u29 Z1565 29) 31)⟩,⟨(R u108 Z2472 108),(R Z6000 u68 68),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3209,(R Z7516 u92 92),Z3209,Z3209⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4789,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u108 Z1855 108),(R Z5472 u127 127),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2616 113),(R (R Z6456 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3613,(R Z7765 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z967,Z4898,Z967,Z967⟩,⟨Z2046,Z5599,Z2046,Z2046⟩,⟨Z2785,(R Z6708 u64 64),Z2785,Z2785⟩,Z3881⟩,⟨⟨(R u93 Z1287 93),Z5262,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z5742 u127 127),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z2992,(R Z6958 u64 64),Z2992,Z2992⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4602,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5378,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),Z6080,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3319,(R (R (R Z7634 u24 24) u88 88) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R Z534 u12 12),Z4816,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1943,Z5501,Z1943,Z1943⟩,⟨Z2666,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2666,Z2666⟩,⟨Z3651,(R Z7841 u64 64),Z3651,Z3651⟩⟩,⟨⟨Z997,Z5206,Z997,Z997⟩,⟨(R u103 Z2064 103),Z5644,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2852,(R (R Z6773 u68 68) u75 75),Z2852,Z2852⟩,Z4032⟩,⟨⟨(R (R Z1357 u74 74) u92 92),Z5281,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u109 Z2316 109),(R Z5782 u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3034,(R Z7015 u64 64),Z3034,Z3034⟩,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4468 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1424,(R Z5309 u127 127),Z1424,Z1424⟩,⟨(R u45 Z2337 45),Z5845,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3079,(R (R Z7271 u64 64) u74 74),Z3079,Z3079⟩⟩,⟨⟨(R Z295 u78 78),Z4704,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1787 u39 39),Z5419,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2550 113),(R (R Z6252 u75 75) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3399,(R (R Z7665 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨Z830,Z4846,Z830,Z830⟩,⟨Z1976,Z5538,Z1976,Z1976⟩,⟨Z2734,Z6564,Z2734,Z2734⟩,Z3763⟩,⟨⟨Z1095,Z5228,Z1095,Z1095⟩,⟨(R u108 Z2164 108),Z5693,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2893,(R (R Z6834 u68 68) u92 92),Z2893,Z2893⟩,Z4236⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4526,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u93 Z1499 93) u95 95),Z5335,(R (R u93 Z1499 93) u95 95),(R (R u93 Z1499 93) u95 95)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5968 u68 68) u75 75),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R (R (R Z3181 u30 30) u61 61) u64 64),Z7496,(R (R (R Z3181 u30 30) u61 61) u64 64),(R (R (R Z3181 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R u103 Z341 103),Z4775,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1828,(R Z5453 u127 127),Z1828,Z1828⟩,⟨(R u49 Z2588 49),(R Z6408 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3500,(R (R Z7732 u64 64) u92 92),Z3500,Z3500⟩⟩,⟨⟨Z926,Z4872,Z926,Z926⟩,⟨(R u103 Z2024 103),Z5577,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2773,Z6656,Z2773,Z2773⟩,Z3859⟩,⟨⟨Z1148,(R Z5246 u127 127),Z1148,Z1148⟩,⟨(R Z2241 u75 75),Z5715,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2976,(R (R Z6862 u64 64) u68 68),Z2976,Z2976⟩,Z4288⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4550 u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u31 (R u29 Z1569 29) 31),Z5354,(R u31 (R u29 Z1569 29) 31),(R u31 (R u29 Z1569 29) 31)⟩,⟨(R u108 (R u80 Z2480 80) 108),(R Z6020 u68 68),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3304,(R Z7556 u64 64),Z3304,Z3304⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4796,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1867 u68 68),Z5478,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2646,(R (R Z6464 u24 24) u88 88),Z2646,Z2646⟩,⟨Z3620,Z7773,Z3620,Z3620⟩⟩,⟨⟨Z971,(R Z4902 u127 127),Z971,Z971⟩,⟨Z2050,Z5605,Z2050,Z2050⟩,⟨(R u103 Z2816 103),(R (R Z6720 u68 68) u92 92),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3984⟩,⟨⟨Z1304,Z5266,Z1304,Z1304⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z5746 u127 127),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z2996,(R (R Z6974 u24 24) u88 88),Z2996,Z2996⟩,Z4330⟩⟩,⟨⟨⟨Z244,Z4616,Z244,Z244⟩,⟨Z1735,Z5383,Z1735,Z1735⟩,⟨(R u113 Z2516 113),(R Z6100 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3328,(R (R (R Z7639 u24 24) u88 88) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4821,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1951,(R Z5508 u127 127),Z1951,Z1951⟩,⟨Z2671,(R Z6510 u92 92),Z2671,Z2671⟩,Z3689⟩,⟨⟨Z1004,Z5210,Z1004,Z1004⟩,⟨Z2070,(R Z5651 u127 127),Z2070,Z2070⟩,⟨Z2867,(R (R Z6805 u64 64) u68 68),Z2867,Z2867⟩,Z4041⟩,⟨⟨Z1368,Z5293,Z1368,Z1368⟩,⟨(R u109 Z2320 109),(R Z5788 u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3046 u127 127),(R (R Z7083 u24 24) u88 88),(R Z3046 u127 127),(R Z3046 u127 127)⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4492,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1434 u12 12),Z5313,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2358 109),Z5853,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u108 Z3084 108),(R (R (R (R Z7332 u24 24) u75 75) u88 88) u92 92),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨(R Z299 u78 78),Z4712,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u103 Z1796 103),(R Z5430 u127 127),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2554 113),(R Z6280 u75 75),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3428,(R (R Z7676 u24 24) u88 88),Z3428,Z3428⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4850,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z2008 103),Z5542,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2750,Z6578,Z2750,Z2750⟩,Z3793⟩,⟨⟨(R (R Z1121 u24 24) u30 30),Z5232,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨(R u108 Z2174 108),Z5699,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u113 Z2928 113),(R Z6842 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4531,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1531 93),Z5340,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R (R Z5984 u24 24) u68 68) u88 88),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3196,(R (R Z7503 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u103 Z345 103),Z4780,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1837,Z5459,Z1837,Z1837⟩,⟨(R u113 Z2602 113),Z6428,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3506,Z7739,Z3506,Z3506⟩⟩,⟨⟨Z931,Z4886,Z931,Z931⟩,⟨(R u103 Z2028 103),(R Z5585 u127 127),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2777,Z6668,Z2777,Z2777⟩,Z3868⟩,⟨⟨Z1193,Z5253,Z1193,Z1193⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5721,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z2983,(R (R Z6873 u64 64) u68 68),Z2983,Z2983⟩,Z4298⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4564,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u95 95),Z5360,(R (R (R Z1654 u88 88) u92 92) u95 95),(R (R (R Z1654 u88 88) u92 92) u95 95)⟩,⟨(R u49 Z2496 49),Z6046,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3310,(R (R Z7575 u24 24) u88 88),Z3310,Z3310⟩⟩,⟨⟨(R u80 Z394 80),Z4801,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u109 Z1906 109),Z5489,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2652,(R (R Z6476 u24 24) u88 88),Z2652,Z2652⟩,⟨Z3637,Z7785,Z3637,Z3637⟩⟩,⟨⟨Z984,Z5195,Z984,Z984⟩,⟨(R Z2055 u39 39),Z5613,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u103 Z2823 103),(R (R Z6730 u64 64) u68 68),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3996⟩,⟨⟨Z1323,Z5272,Z1323,Z1323⟩,⟨(R u45 Z2297 45),(R Z5752 u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3004,(R (R Z6980 u24 24) u88 88),Z3004,Z3004⟩,Z4344⟩⟩,⟨⟨⟨(R u14 Z256 14),Z4660,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1750,Z5388,Z1750,Z1750⟩,⟨(R u113 Z2521 113),Z6148,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3337,(R (R Z7643 u24 24) u88 88),Z3337,Z3337⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),Z4828,(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨Z1963,Z5521,Z1963,Z1963⟩,⟨Z2675,(R Z6528 u92 92),Z2675,Z2675⟩,Z3715⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z5215,(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨(R u45 Z2084 45),Z5656,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2872,(R (R Z6817 u64 64) u68 68),Z2872,Z2872⟩,(R Z4048 u127 127)⟩,⟨⟨Z1401,(R Z5297 u127 127),Z1401,Z1401⟩,⟨(R u109 Z2324 109),Z5802,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3050 u127 127),(R (R Z7115 u24 24) u88 88),(R Z3050 u127 127),(R Z3050 u127 127)⟩,Z4426⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4444,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1412 u75 75) u95 95),(R Z5302 u127 127),(R (R Z1412 u75 75) u95 95),(R (R Z1412 u75 75) u95 95)⟩,⟨(R u45 Z2330 45),Z5809,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3061,(R Z7151 u64 64),Z3061,Z3061⟩⟩,⟨⟨Z270,Z4684,Z270,Z270⟩,⟨Z1757,(R Z5407 u127 127),Z1757,Z1757⟩,⟨(R u49 Z2526 49),(R Z6196 u74 74),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3355,(R (R Z7652 u24 24) u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4836,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1968,Z5529,Z1968,Z1968⟩,⟨Z2680,Z6538,Z2680,Z2680⟩,Z3737⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z5220,(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨(R u109 Z2122 109),(R Z5662 u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2883,(R (R (R Z6823 u24 24) u68 68) u88 88),Z2883,Z2883⟩,Z4200⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4506,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1488 93),Z5322,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2382,Z5863,Z2382,Z2382⟩,⟨(R u108 Z3095 108),(R Z7354 u75 75),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z329,Z4768,Z329,Z329⟩,⟨Z1815,(R Z5442 u127 127),Z1815,Z1815⟩,⟨Z2574,(R (R Z6356 u24 24) u88 88),Z2574,Z2574⟩,⟨Z3458,(R Z7689 u92 92),Z3458,Z3458⟩⟩,⟨⟨Z906,(R Z4858 u127 127),Z906,Z906⟩,⟨(R u103 Z2013 103),Z5556,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2763,(R Z6600 u64 64),Z2763,Z2763⟩,Z3823⟩,⟨⟨Z1140,Z5237,Z1140,Z1140⟩,⟨Z2209,(R Z5706 u127 127),Z2209,Z2209⟩,⟨Z2946,(R Z6850 u68 68),Z2946,Z2946⟩,Z4270⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4538,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u31 (R u29 Z1556 29) 31),Z5347,(R u31 (R u29 Z1556 29) 31),(R u31 (R u29 Z1556 29) 31)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5994 u68 68),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3206,(R (R Z7509 u24 24) u88 88),Z3206,Z3206⟩⟩,⟨⟨Z357,Z4785,Z357,Z357⟩,⟨Z1847,Z5464,Z1847,Z1847⟩,⟨(R u113 Z2613 113),(R (R (R Z6450 u24 24) u88 88) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3566,(R Z7747 u64 64),Z3566,Z3566⟩⟩,⟨⟨Z957,Z4895,Z957,Z957⟩,⟨Z2043,Z5593,Z2043,Z2043⟩,⟨Z2782,Z6696,Z2782,Z2782⟩,Z3878⟩,⟨⟨(R Z1200 u95 95),Z5258,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5737 u127 127),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z2989,(R Z6914 u74 74),Z2989,Z2989⟩,(R Z4312 u127 127)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4588 u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5373,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2509 113),Z6064,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3316,(R Z7611 u64 64),Z3316,Z3316⟩⟩,⟨⟨(R u14 Z476 14),(R Z4812 u127 127),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1936,(R Z5498 u127 127),Z1936,Z1936⟩,⟨Z2662,(R (R Z6486 u24 24) u88 88),Z2662,Z2662⟩,⟨Z3645,Z7815,Z3645,Z3645⟩⟩,⟨⟨Z991,Z5201,Z991,Z991⟩,⟨(R u103 Z2060 103),(R Z5624 u127 127),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2841,(R (R Z6769 u68 68) u75 75),Z2841,Z2841⟩,Z4012⟩,⟨⟨(R (R Z1354 u74 74) u92 92),Z5278,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u109 Z2313 109),(R Z5773 u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3018,Z6999,Z3018,Z3018⟩,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4456,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1418,(R Z5306 u127 127),Z1418,Z1418⟩,⟨(R u45 Z2334 45),(R Z5815 u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R (R Z7233 u24 24) u74 74) u88 88),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z289,Z4697,Z289,Z289⟩,⟨Z1762,(R Z5411 u127 127),Z1762,Z1762⟩,⟨(R u49 Z2530 49),(R Z6244 u75 75),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3385,(R (R Z7662 u24 24) u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4840,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1973,Z5535,Z1973,Z1973⟩,⟨(R u113 Z2719 113),Z6552,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3760⟩,⟨⟨(R u93 Z1082 93),Z5224,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2156,(R Z5679 u127 127),Z2156,Z2156⟩,⟨(R Z2890 u88 88),(R (R Z6829 u68 68) u92 92),(R Z2890 u88 88),(R Z2890 u88 88)⟩,Z4228⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4516,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1496 93),Z5329,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2394 45),(R Z5867 u127 127),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3158,(R (R Z7376 u64 64) u75 75),Z3158,Z3158⟩⟩,⟨⟨(R u103 Z335 103),Z4772,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1822,Z5450,Z1822,Z1822⟩,⟨(R u49 Z2578 49),(R (R Z6402 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3495,(R (R Z7711 u64 64) u92 92),Z3495,Z3495⟩⟩,⟨⟨Z922,Z4866,Z922,Z922⟩,⟨(R u103 Z2021 103),(R Z5571 u127 127),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2770,Z6622,Z2770,Z2770⟩,Z3847⟩,⟨⟨(R Z1145 u88 88),Z5243,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u108 Z2220 108),Z5712,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2965,(R Z6857 u68 68),Z2965,Z2965⟩,Z4277⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4544,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u31 (R u29 Z1566 29) 31),(R Z5351 u127 127),(R u31 (R u29 Z1566 29) 31),(R u31 (R u29 Z1566 29) 31)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z6006 u68 68),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7517 u92 92),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z375 u16 16),Z4790,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1856,Z5474,Z1856,Z1856⟩,⟨(R u113 Z2617 113),(R (R Z6458 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3615,(R Z7767 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z968,Z4899,Z968,Z968⟩,⟨Z2047,Z5601,Z2047,Z2047⟩,⟨Z2786,(R Z6710 u64 64),Z2786,Z2786⟩,Z3882⟩,⟨⟨(R u93 Z1292 93),Z5263,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2282 108),Z5743,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2993,(R (R Z6959 u24 24) u88 88),Z2993,Z2993⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4604,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1712,Z5379,Z1712,Z1712⟩,⟨(R u113 Z2513 113),Z6084,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3320,(R (R (R Z7635 u24 24) u88 88) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R Z536 u12 12),Z4817,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1945,(R Z5502 u127 127),Z1945,Z1945⟩,⟨Z2667,(R Z6494 u92 92),Z2667,Z2667⟩,⟨Z3656,(R Z7842 u64 64),Z3656,Z3656⟩⟩,⟨⟨Z998,(R Z5207 u127 127),Z998,Z998⟩,⟨(R u103 Z2066 103),Z5645,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R Z2861 u64 64),(R (R (R Z6794 u24 24) u68 68) u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z4036⟩,⟨⟨(R Z1358 u74 74),Z5282,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u109 Z2317 109),Z5783,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3035,(R Z7035 u64 64),Z3035,Z3035⟩,Z4384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4470,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1426,Z5310,Z1426,Z1426⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5846 u127 127),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3080,(R (R (R Z7308 u24 24) u75 75) u88 88),Z3080,Z3080⟩⟩,⟨⟨Z296,(R Z4706 u127 127),Z296,Z296⟩,⟨(R Z1788 u39 39),Z5420,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2551 113),(R Z6256 u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3412,(R (R (R Z7666 u24 24) u64 64) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4847,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z2004 103),Z5539,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2736,(R Z6566 u64 64),Z2736,Z2736⟩,Z3764⟩,⟨⟨Z1114,Z5229,Z1114,Z1114⟩,⟨(R u108 Z2165 108),Z5694,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u49 Z2895 49),(R (R (R Z6838 u64 64) u68 68) u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4240⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4527,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1527 93),Z5337,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2421 109),(R Z5978 u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R (R Z3182 u30 30) u61 61) u64 64),(R Z7500 u64 64),(R (R (R Z3182 u30 30) u61 61) u64 64),(R (R (R Z3182 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R u103 Z342 103),Z4777,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1830,Z5454,Z1830,Z1830⟩,⟨(R u49 Z2589 49),Z6412,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3501,Z7733,Z3501,Z3501⟩⟩,⟨⟨Z927,Z4873,Z927,Z927⟩,⟨(R u103 Z2025 103),Z5579,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2774,Z6660,Z2774,Z2774⟩,Z3860⟩,⟨⟨Z1167,Z5247,Z1167,Z1167⟩,⟨(R u108 Z2269 108),(R Z5716 u127 127),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2978,(R Z6869 u68 68),Z2978,Z2978⟩,Z4292⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R Z4551 u127 127),(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1606,Z5356,Z1606,Z1606⟩,⟨(R u80 Z2481 80),(R Z6022 u68 68),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3305,(R (R (R Z7567 u24 24) u88 88) u92 92),Z3305,Z3305⟩⟩,⟨⟨(R u80 Z381 80),Z4797,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1871,Z5479,Z1871,Z1871⟩,⟨Z2647,(R (R Z6470 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3632,Z7774,Z3632,Z3632⟩⟩,⟨⟨Z979,(R Z4903 u127 127),Z979,Z979⟩,⟨(R Z2051 u39 39),Z5606,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2817,(R Z6721 u68 68),Z2817,Z2817⟩,Z3986⟩,⟨⟨Z1307,(R Z5267 u127 127),Z1307,Z1307⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5749 u127 127),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z2998,(R (R Z6976 u24 24) u88 88),Z2998,Z2998⟩,Z4332⟩⟩,⟨⟨⟨Z247,(R Z4620 u127 127),Z247,Z247⟩,⟨Z1736,Z5385,Z1736,Z1736⟩,⟨(R u113 Z2517 113),Z6118,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3331,(R (R (R Z7640 u24 24) u88 88) u92 92),Z3331,Z3331⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4822,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1956,Z5510,Z1956,Z1956⟩,⟨Z2672,(R Z6512 u92 92),Z2672,Z2672⟩,Z3690⟩,⟨⟨Z1005,Z5211,Z1005,Z1005⟩,⟨Z2072,(R Z5652 u127 127),Z2072,Z2072⟩,⟨Z2868,(R (R (R Z6806 u24 24) u68 68) u88 88),Z2868,Z2868⟩,Z4042⟩,⟨⟨Z1369,Z5294,Z1369,Z1369⟩,⟨(R u109 Z2321 109),Z5797,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3047 u127 127),(R (R (R Z7107 u24 24) u88 88) u92 92),(R Z3047 u127 127),(R Z3047 u127 127)⟩,(R Z4419 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4496,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1437 u12 12),Z5314,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2360 109),Z5854,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u108 Z3086 108),(R (R (R Z7334 u24 24) u75 75) u88 88),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z300,(R Z4720 u127 127),Z300,Z300⟩,⟨(R u103 Z1797 103),Z5432,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2555 113),(R Z6288 u75 75),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3452,(R (R Z7678 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4852,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z2009 103),Z5548,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2754,Z6580,Z2754,Z2754⟩,Z3794⟩,⟨⟨Z1127,Z5233,Z1127,Z1127⟩,⟨(R u108 Z2176 108),Z5700,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u113 Z2933 113),(R Z6845 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4532,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u93 Z1533 93),Z5341,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z5986 u68 68) u92 92),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3198,(R (R Z7504 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u103 Z346 103),Z4781,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1839 u44 44),Z5460,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2603 113),Z6436,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3528,(R Z7740 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z932,Z4887,Z932,Z932⟩,⟨(R u103 Z2029 103),(R Z5586 u127 127),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2778,(R Z6670 u64 64),Z2778,Z2778⟩,Z3874⟩,⟨⟨(R (R Z1195 u88 88) u95 95),Z5254,(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,⟨(R u108 Z2274 108),(R Z5724 u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2984,(R (R Z6883 u64 64) u68 68),Z2984,Z2984⟩,Z4304⟩⟩,⟨⟨⟨Z164,Z4568,Z164,Z164⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5361,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2505 49),(R (R Z6054 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3311 u127 127),(R (R Z7576 u24 24) u88 88),(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4802,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5493 u127 127),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2653,(R (R Z6478 u24 24) u88 88),Z2653,Z2653⟩,⟨Z3639,(R Z7786 u64 64),Z3639,Z3639⟩⟩,⟨⟨Z985,Z5196,Z985,Z985⟩,⟨Z2056,Z5614,Z2056,Z2056⟩,⟨(R u103 Z2829 103),(R (R (R Z6736 u24 24) u68 68) u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3998⟩,⟨⟨Z1327,Z5273,Z1327,Z1327⟩,⟨(R u45 Z2302 45),Z5757,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3005,(R (R (R Z6981 u24 24) u64 64) u88 88),Z3005,Z3005⟩,Z4350⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4662,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1751,(R Z5389 u127 127),Z1751,Z1751⟩,⟨Z2522,(R Z6180 u74 74),Z2522,Z2522⟩,⟨Z3339,(R (R Z7644 u24 24) u88 88),Z3339,Z3339⟩⟩,⟨⟨Z724,Z4829,Z724,Z724⟩,⟨Z1964,Z5522,Z1964,Z1964⟩,⟨Z2676,(R (R Z6530 u64 64) u92 92),Z2676,Z2676⟩,Z3718⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z5216,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 Z2110 109),Z5658,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2874,(R (R (R (R Z6818 u24 24) u68 68) u88 88) u92 92),Z2874,Z2874⟩,Z4190⟩,⟨⟨(R (R (R Z1407 u75 75) u92 92) u95 95),Z5298,(R (R (R Z1407 u75 75) u92 92) u95 95),(R (R (R Z1407 u75 75) u92 92) u95 95)⟩,⟨(R u109 Z2325 109),Z5803,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3051 u127 127),(R (R Z7116 u24 24) u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩,Z4428⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31423 ok31423)
