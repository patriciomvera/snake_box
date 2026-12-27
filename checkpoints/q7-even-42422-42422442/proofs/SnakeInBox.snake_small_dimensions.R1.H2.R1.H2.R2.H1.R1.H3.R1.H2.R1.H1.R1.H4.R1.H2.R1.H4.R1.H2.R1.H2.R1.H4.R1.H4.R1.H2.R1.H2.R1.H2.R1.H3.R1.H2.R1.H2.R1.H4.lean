import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s32938 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 57349) (lf 57349)) (node (lf 1286173) (lf 13423370312) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 7527091332868290822190) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 9445624753240890982408) (lf 1876163) (lf 1876163))) (node (node (lf 1122313) (lf 3440987) (lf 1122313) (lf 1122313)) (node (lf 15637880997) (lf 8855220860888101011472) (lf 15637880997) (lf 15637880997)) (node (lf 15772262603) (lf 8855355999663247949896) (lf 15772262603) (lf 15772262603)) (node (lf 16175145189) (lf 8560181044298291658772) (lf 16175145189) (lf 16175145189))) (node (node (lf 87420906365067) (lf 10939924496) (lf 87420906365067) (lf 87420906365067)) (node (lf 8929043885775664726162) (lf 112160387203096) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16174948553) (lf 10403086356) (lf 16174948553) (lf 16174948553)) (node (lf 8657969233) (lf 140750642741316) (lf 8657969233) (lf 8657969233))) (node (node (lf 117110136316053) (lf 900814494413422636) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515673) (lf 7895990176750040891422) (lf 1515673) (lf 1515673)) (node (lf 15101239497) (lf 1062957274601717828) (lf 15101239497) (lf 15101239497)) (node (lf 17248985273) (lf 8707908152260916215888) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1335435) (lf 3244337) (lf 1335435) (lf 1335435)) (node (lf 10551960982613777399822) (lf 14362001475) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670170696942895236) (lf 117659421818926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 140746884644876) (lf 7047258149) (lf 7047258149))) (node (node (lf 10268844169) (lf 3195245) (lf 10268844169) (lf 10268844169)) (node (lf 8633859947400709554314) (lf 7527172381168909221904) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713566560397) (lf 698134917183275016) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429734148748914294828) (lf 6125057705276382412822) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 6420178585566483398790) (lf 918841536568459288) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857885867424645268) (lf 6715389547731715719196) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309199059) (lf 891797948437413910) (lf 16309199059) (lf 16309199059)) (node (lf 16577896691) (lf 135255500439656) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830836371463) (lf 900815587818102830) (lf 47830836371463) (lf 47830836371463)) (node (lf 1400987) (lf 8855301933377975222302) (lf 1400987) (lf 1400987)) (node (lf 680011) (lf 1062977065811017832) (lf 680011) (lf 680011)) (lf 70926084087873))) (node (node (node (lf 9463472261) (lf 3375425) (lf 9463472261) (lf 9463472261)) (node (lf 10773348927598900822020) (lf 8855121781696298680336) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 40136939708425) (lf 8265096207105371308084) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 6125057700878335901710) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42334217707533) (lf 3252619) (lf 42334217707533) (lf 42334217707533)) (node (lf 3154436111) (lf 8264843990133075312664) (lf 3154436111) (lf 3154436111)) (node (lf 8707854109071898083468) (lf 1153006725885853704) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503521126143666995246) (lf 8560226081394077073430) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 79724123619464) (lf 918841536836894748) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651925158) (lf 7084369465202851627036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832803989) (lf 15838699628) (lf 14832803989) (lf 14832803989)) (node (lf 16443547829) (lf 8707908129171172032550) (lf 16443547829) (lf 16443547829))) (node (node (lf 118209782210711) (lf 954862087988478004) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592311) (lf 95669054717996) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 8559955857719852957704) (lf 15101305045) (lf 15101305045)) (lf 3350935))) (node (node (node (lf 2617368583) (lf 3342663) (lf 2617368583) (lf 2617368583)) (node (lf 10847144912192639614982) (lf 7084261372214724771856) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15638012103) (lf 117659958689846) (lf 15638012103) (lf 15638012103)) (node (lf 16040911047) (lf 108861583835156) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049477) (lf 774708755769425936) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583834159) (lf 7084360455804573614104) (lf 7583834159) (lf 7583834159)) (node (lf 1712209) (lf 1107970729880502284) (lf 1712209) (lf 1712209)) (node (lf 1958063) (lf 130853024677926) (lf 1958063) (lf 1958063))) (node (node (lf 29139004497941) (lf 963877533244899358) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107974297) (lf 8855392004271011168284) (lf 101717107974297) (lf 101717107974297)) (node (lf 14430134423) (lf 936839992360697894) (lf 14430134423) (lf 14430134423)) (node (lf 2023607) (lf 9002902928456405270596) (lf 2023607) (lf 2023607))) (node (node (lf 1261038683667202056) (lf 13087719478) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1581121) (lf 8855337969871575646252) (lf 1581121) (lf 1581121)) (node (lf 1585337444088905808) (lf 135249057988616) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 3293455)))) (node (node (node (node (lf 548871) (lf 3260709) (lf 548871) (lf 548871)) (node (lf 103914386137229) (lf 1008918479804039244) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926681079912863791333380) (lf 7527136368864564609070) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 9445777875628221857800) (lf 1892547) (lf 1892547))) (node (node (lf 9740205138888510980100) (lf 3440993) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127555698213028) (lf 7527082309176361648144) (lf 127555698213028) (lf 127555698213028)) (node (lf 1679437) (lf 123158724870216) (lf 1679437) (lf 1679437)) (node (lf 16175145161) (lf 8707908119275567382548) (lf 16175145161) (lf 16175145161))) (node (node (lf 96216999387271) (lf 878287699444989976) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325255864341) (lf 123155503644696) (lf 64325255864341) (lf 64325255864341)) (node (lf 16174948497) (lf 882790749048438804) (lf 16174948497) (lf 16174948497)) (node (lf 132507192074449) (lf 134153707094086) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6641530511650192507012) (lf 954857684640038947) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516123) (lf 7527082316872943042590) (lf 516123) (lf 516123)) (node (lf 14295834777) (lf 1153029267149291588) (lf 14295834777) (lf 14295834777)) (node (lf 2105577) (lf 9003074071839315427408) (lf 2105577) (lf 2105577)))) (node (node (node (lf 7158066364012550996100) (lf 3408183) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 104464276209806) (lf 15033983072) (lf 104464276209806) (lf 104464276209806)) (node (lf 12027736550504451858498) (lf 7527091336166825705524) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7852564517) (lf 8560226075896518934540) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379382255801213173892) (lf 3244399) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7315234829) (lf 7822338300747308433424) (lf 7315234829) (lf 7315234829)) (node (lf 114912724033677) (lf 10402988040) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057823949) (lf 8781388851895389683734) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 44531361898509) (lf 1080971123154092056) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424767508503) (lf 8855211860285916020764) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309182611) (lf 1153003976569872406) (lf 16309182611) (lf 16309182611)) (node (lf 16309182643) (lf 135255903092846) (lf 16309182643) (lf 16309182643))) (node (node (lf 84023517546408279848181766) (lf 918841538044854318) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4362575901) (lf 7896125284738862252062) (lf 4362575901) (lf 4362575901)) (node (lf 1810587) (lf 1071986464089030764) (lf 1810587) (lf 1810587)) (lf 2105537))) (node (node (node (lf 10000375941) (lf 3522881) (lf 10000375941) (lf 10000375941)) (node (lf 15369347237) (lf 6420169578360718196752) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874309) (lf 131953475846196) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 8560027918612425900046) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321394720907) (lf 3449251) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026049777679) (lf 8855148807692109463576) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040730823) (lf 10403020812) (lf 16040730823) (lf 16040730823)) (node (lf 16175194347) (lf 91270471270436) (lf 16175194347) (lf 16175194347))) (node (node (lf 114358941237384) (lf 1080971123422527516) (lf 114358941237384) (lf 114358941237384)) (node (lf 9076653868811560468630) (lf 7527136358968959959068) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330671253) (lf 747687708499165220) (lf 121510330671253) (lf 121510330671253)) (node (lf 65428660084791) (lf 8707746009480191049784) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 7896026205551489900690) (lf 12080144436) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4228309023) (lf 8855247897879028072492) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 7305586267904576503816) (lf 14832803997) (lf 14832803997)) (lf 3178761))) (node (node (node (lf 4765048839) (lf 3178833) (lf 4765048839) (lf 4765048839)) (node (lf 12282290311) (lf 86871082516496) (lf 12282290311) (lf 12282290311)) (node (lf 128107132035269) (lf 7822320312737077985344) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 134150351650836) (lf 15503777959) (lf 15503777959))) (node (node (lf 6346382602072256233604) (lf 810737552788455440) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7583670289) (lf 8855247886883911794712) (lf 7583670289) (lf 7583670289)) (node (lf 62128917192781) (lf 738675560569667598) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084202601) (lf 108863999754296) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 46731190509573) (lf 10603749406) (lf 46731190509573) (lf 46731190509573)) (node (lf 12416639129) (lf 131951865233436) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164759) (lf 1098969578946330662) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577650871) (lf 9002947964452679057476) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416393367) (lf 963877535526600768) (lf 12416393367) (lf 12416393367)) (node (lf 1153027620231151800) (lf 112161729380396) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589652176) (lf 7231952413996934955016) (lf 140752589652176) (lf 140752589652176)) (lf 3326231)))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 1204357) (lf 1204357)) (node (lf 990878240020267148) (lf 13691805772) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 112713432342661) (lf 7527172397661583638574) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 81373255860236) (lf 1925283) (lf 1925283))) (node (node (lf 9731907719) (lf 3162467) (lf 9731907719) (lf 9731907719)) (node (lf 127555698196616) (lf 7527091316375616405520) (lf 127555698196616) (lf 127555698196616)) (node (lf 59928820162629) (lf 131955086458956) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 107762206408726) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745239183) (lf 810737553325326360) (lf 11745239183) (lf 11745239183)) (node (lf 101716973625493) (lf 7084261378811794538524) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178579089) (lf 1062934734143586324) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419314385) (lf 129756331606096) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7822230220957683957892) (lf 11543273516) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548467) (lf 7527091324072197799966) (lf 1548467) (lf 1548467)) (node (lf 1843353) (lf 1071965573368102982) (lf 1843353) (lf 1843353)) (lf 1153056760913526968))) (node (node (node (lf 2483101701) (lf 3178809) (lf 2483101701) (lf 2483101701)) (node (lf 1351843) (lf 5756068777307456864272) (lf 1351843) (lf 1351843)) (node (lf 12027736550504384708614) (lf 7822284277342989189172) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241477) (lf 6051198666989325418510) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 846771849111306380) (lf 116557896908816) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793800333) (lf 882790748243132424) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994218402152652) (lf 7674674279463350894614) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1140957193) (lf 878288799225069596) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855638) (lf 8855220867485170778140) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509879364) (lf 12349300792) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1675403390463279156) (lf 7305658340891777351716) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 100615985504407) (lf 11677319203) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953559221) (lf 117658348077086) (lf 12953559221) (lf 12953559221)) (node (lf 120960373571738) (lf 1153052356893474926) (lf 120960373571738) (lf 120960373571738)) (lf 17248952545))) (node (node (node (lf 13221666949) (lf 3227973) (lf 13221666949) (lf 13221666949)) (node (lf 99517413499013) (lf 7379400270195359711248) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101424440460528091144) (lf 105565330604086) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7449927719) (lf 8707800029585975410702) (lf 7449927719) (lf 7449927719))) (node (node (lf 112710479093899) (lf 3383707) (lf 112710479093899) (lf 112710479093899)) (node (lf 1071961176664260774) (lf 6715389545532692463640) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 13624729743) (lf 828747552983023628) (lf 13624729743) (lf 13624729743)) (node (lf 1974511) (lf 114360215797796) (lf 1974511) (lf 1974511))) (node (node (lf 14161191059) (lf 878297595452440606) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 7527172387765978988572) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426781003799) (lf 1044925283906158628) (lf 65426781003799) (lf 65426781003799)) (node (lf 1684411689229533238) (lf 8560181064089500958776) (lf 1684411689229533238) (lf 1684411689229533238))) (node (node (lf 1253401) (lf 878307492667850806) (lf 1253401) (lf 1253401)) (node (lf 12953575583) (lf 100067101294636) (lf 12953575583) (lf 12953575583)) (node (lf 6510338079) (lf 91268592222216) (lf 6510338079) (lf 6510338079)) (lf 3293449))) (node (node (node (lf 13355786375) (lf 3359063) (lf 13355786375) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 7379472327789397770256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595131529) (lf 7896125303430559924288) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621357445551800420) (lf 7305739396888977145876) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 7527046286980775231620) (lf 900809545336029200) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466419) (lf 7527136356769936703512) (lf 1466419) (lf 1466419)) (node (lf 62127843385361) (lf 891797947900542990) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584211025) (lf 135252279214136) (lf 7584211025) (lf 7584211025))) (node (node (lf 99516071190675) (lf 783720897659125804) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288703129) (lf 7527046288075924013086) (lf 106115288703129) (lf 106115288703129)) (node (lf 1761493) (lf 891813891691561016) (lf 1761493) (lf 1761493)) (node (lf 16577896633) (lf 9445777908613570691140) (lf 16577896633) (lf 16577896633))) (node (node (lf 828746454143238280) (lf 12885450816) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140750441906360) (lf 123156845821996) (lf 140750441906360) (lf 140750441906360)) (node (lf 876647) (lf 8707691939896383438856) (lf 876647) (lf 876647)) (lf 3375389)))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 1204359) (lf 1204359)) (node (lf 1302559) (lf 14228676692) (lf 1302559) (lf 1302559)) (node (lf 125907840311429) (lf 8855355985369596788782) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 107761535320076) (lf 1876069) (lf 1876069))) (node (node (lf 9731907717) (lf 3260777) (lf 9731907717) (lf 9731907717)) (node (lf 11611234443) (lf 7527136352371890192400) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947140) (lf 123159664394326) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 129752439291926) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911367) (lf 864780748853870616) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759972) (lf 8855148809891132719132) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 10067337238) (lf 1728595) (lf 1728595)) (node (lf 1153054011731804368) (lf 140751448047696) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 30238650343447) (lf 864786796906020910) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564843) (lf 7379562407478526738462) (lf 1564843) (lf 1564843)) (node (lf 761939) (lf 1044949473161969744) (lf 761939) (lf 761939)) (lf 17181884606))) (node (node (node (lf 4630618117) (lf 3326265) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 6715299469142098378768) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 8855337974269622157364) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 114358739402766) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740957888523) (lf 3342709) (lf 24740957888523) (lf 24740957888523)) (node (lf 8707709974640019669132) (lf 131951059927056) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 1062934733338279944) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1067481769849749676) (lf 8560172038198548529174) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 79724190736521) (lf 878297595318222876) (lf 79724190736521) (lf 79724190736521)) (node (lf 100617327796375) (lf 7527082315773431414812) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295916693) (lf 13288562758) (lf 14295916693) (lf 14295916693)) (node (lf 1675403389523623988) (lf 8560181053094384680996) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 100615985488019) (lf 819754099167117364) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058205) (lf 7084333445201925619756) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 5534689829625983565832) (lf 6510321693) (lf 6510321693)) (lf 3187075))) (node (node (node (lf 1543577607) (lf 3211591) (lf 1543577607) (lf 1543577607)) (node (lf 1368103) (lf 85771570872336) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 112162400469046) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 90169885884436) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787525) (lf 734170311808974864) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362461229) (lf 94568200896536) (lf 4362461229) (lf 4362461229)) (node (lf 114362766901390) (lf 1044920335097200652) (lf 114362766901390) (lf 114362766901390)) (node (lf 16040943791) (lf 134151425392676) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220629) (lf 878307491057238046) (lf 1220629) (lf 1220629)) (node (lf 1405158271937331224) (lf 7822338307344378200092) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 12618104422856248672278) (lf 1107975678689460260) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880279) (lf 9445669815625443835960) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759285257) (lf 1080963973643788342) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564855) (lf 8855301941074556616748) (lf 1564855) (lf 1564855)) (node (lf 1585320401457348688) (lf 114358336749576) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3244301))) (node (node (node (lf 11208417415) (lf 3490135) (lf 11208417415) (lf 11208417415)) (node (lf 12416508041) (lf 94567664025616) (lf 12416508041) (lf 12416508041)) (node (lf 8560226109437932765320) (lf 116561118134336) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621357445551784008) (lf 8560172037099036901396) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 81604190059559036492267526) (lf 963877532305375248) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16308936883) (lf 7822320290746845429784) (lf 16308936883) (lf 16308936883)) (node (lf 14027432137) (lf 1071941932995690510) (lf 14027432137) (lf 14027432137)) (node (lf 8657969261) (lf 127556503011396) (lf 8657969261) (lf 8657969261))) (node (node (lf 86321931657349) (lf 810742495423397932) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416622745) (lf 94568603549726) (lf 12416622745) (lf 12416622745)) (node (lf 15101255833) (lf 1153022670079524920) (lf 15101255833) (lf 15101255833)) (node (lf 16577798329) (lf 9445669823322025230406) (lf 16577798329) (lf 16577798329))) (node (node (lf 1286299) (lf 954873085252239432) (lf 1286299) (lf 1286299)) (node (lf 680003) (lf 7822230230848925761582) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 8707745983091911983112) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359007))))) (node (node (node (node (node (lf 90117) (lf 3178789) (lf 90117) (lf 90117)) (node (lf 10478164980977407000588) (lf 954875276826345539) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 8855256906177794457646) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 8560226073697495678984) (lf 1876131) (lf 1876131))) (node (node (lf 40133852274697) (lf 3318163) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637717129) (lf 95667175669776) (lf 15637717129) (lf 15637717129)) (node (lf 13758980235) (lf 112163608428616) (lf 13758980235) (lf 13758980235)) (node (lf 1908965) (lf 8560226080294565445652) (lf 1908965) (lf 1908965))) (node (node (lf 96216999387275) (lf 9664225296) (lf 96216999387275) (lf 96216999387275)) (node (lf 1482805) (lf 8265096191712208519192) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 9933119508) (lf 14027399313) (lf 14027399313)) (node (lf 132507192107241) (lf 114362497499206) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516339626117) (lf 900827139401121836) (lf 99516339626117) (lf 99516339626117)) (node (lf 499739) (lf 8855220868584682405918) (lf 499739) (lf 499739)) (node (lf 1843413) (lf 1071964473856475204) (lf 1843413) (lf 1843413)) (node (lf 2007273) (lf 8781695128555888640080) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1597579) (lf 3309873) (lf 1597579) (lf 1597579)) (node (lf 855771350710796430) (lf 14362894422) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8412670172895966150788) (lf 123156980039726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 7674584201973245181964) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187435657) (lf 3244397) (lf 110511187435657) (lf 110511187435657)) (node (lf 1417261) (lf 7896107262643771342864) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 698136016694919176) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873101) (lf 6789140491931134230550) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1187857) (lf 954852741401444376) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 7084324429206577840156) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 936833944711200790) (lf 14295916691) (lf 14295916691)) (node (lf 16443662547) (lf 140753058660456) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447049751) (lf 900827139535339566) (lf 47832447049751) (lf 47832447049751)) (node (lf 855787295240175770) (lf 105563719991326) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 104576584825608356753915930) (lf 1071984265065775208) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 211114890494048))) (node (node (node (lf 10000343173) (lf 3408193) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 83572547584016) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874311) (lf 8855392017465150701620) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 6789140487533087719438) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 3277175) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 85772107743256) (lf 7449468967) (lf 7449468967)) (node (lf 14027415751) (lf 698136016963354636) (lf 14027415751) (lf 14027415751)) (node (lf 1648379043718709294) (lf 8707800033984021921814) (lf 1648379043718709294) (lf 1648379043718709294))) (node (node (lf 936828446616682632) (lf 954852741669879836) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651925142) (lf 7527091322972686172188) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443416773) (lf 15973179502) (lf 16443416773) (lf 16443416773)) (node (lf 16443416757) (lf 7305793459875714990136) (lf 16443416757) (lf 16443416757))) (node (node (lf 118209782145159) (lf 963877534721294388) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592303) (lf 7084360466799689891884) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 8707529810309797806088) (lf 15101305037) (lf 15101305037)) (lf 3449251))) (node (node (node (lf 4764852231) (lf 3457353) (lf 4764852231) (lf 4764852231)) (node (lf 12282355879) (lf 7379409277394614468624) (lf 12282355879) (lf 12282355879)) (node (lf 13490512009) (lf 123157516910646) (lf 13490512009) (lf 13490512009)) (node (lf 16040911015) (lf 114359142055956) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479093893) (lf 774698305241579536) (lf 112710479093893) (lf 112710479093893)) (node (lf 7583686673) (lf 7379508360984463310872) (lf 7583686673) (lf 7583686673)) (node (lf 53331750395977) (lf 698139315632504846) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 135251071254566) (lf 1974385) (lf 1974385))) (node (node (lf 46731190542357) (lf 1080950779504255006) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639157) (lf 116558702215196) (lf 12416639157) (lf 12416639157)) (node (lf 16577650887) (lf 1044926383417786406) (lf 16577650887) (lf 16577650887)) (node (lf 16577781943) (lf 9445624786226239815748) (lf 16577781943) (lf 16577781943))) (node (node (lf 84122774184073) (lf 900827140743299136) (lf 84122774184073) (lf 84122774184073)) (node (lf 8657575993) (lf 109962706092076) (lf 8657575993) (lf 8657575993)) (node (lf 15101305041) (lf 140746616209416) (lf 15101305041) (lf 15101305041)) (lf 3277077)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 121506572181645) (lf 1080976073842098252) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681115941660810297348) (lf 7822284274044454305838) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 8781713103371979554824) (lf 1892515) (lf 1892515))) (node (node (lf 9740205143286557491204) (lf 3490145) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 127554490237064) (lf 8855247882485865283600) (lf 127554490237064) (lf 127554490237064)) (node (lf 44535388921925) (lf 131954818023496) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908937) (lf 90170020102166) (lf 1908937) (lf 1908937))) (node (node (lf 9731956871) (lf 878288798956634136) (lf 9731956871) (lf 9731956871)) (node (lf 64324987297813) (lf 131951596797976) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912724066449) (lf 891797948303196180) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303419347177) (lf 135253218738246) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7822122132367603810436) (lf 1080958479508570156) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1007679) (lf 8855247890182446678046) (lf 1007679) (lf 1007679)) (node (lf 1745049) (lf 936857584546742342) (lf 1745049) (lf 1745049)) (node (lf 17248886969) (lf 8781713156148537688168) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1089541) (lf 3424567) (lf 1089541) (lf 1089541)) (node (lf 303139) (lf 16107462768) (lf 303139) (lf 303139)) (node (lf 12027664485213765386246) (lf 8855256909476329340980) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6778560549) (lf 9002947933666353479692) (lf 6778560549) (lf 6778560549))) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 59926403915789) (lf 8855355968876922372112) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301325) (lf 738675560167014408) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507057823917) (lf 9002749780780306956310) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1140973577) (lf 10939990040) (lf 1140973577) (lf 1140973577)) (node (lf 65424633159703) (lf 94568469331996) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929188018558074372242) (lf 11007123492) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1108019665060905138) (lf 135256305746036) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 87421443301523) (lf 963877534318641198) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094074925) (lf 112160789856286) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 1099008061853302892) (lf 1728715) (lf 1728715)) (lf 17248952545))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 12148056197) (lf 6641530507245635469328) (lf 12148056197) (lf 12148056197)) (node (lf 44535120437257) (lf 7379562420672666271798) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 8781388847497343172622) (lf 7047274535) (lf 7047274535))) (node (node (lf 95117487743115) (lf 3187075) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384971407) (lf 86871619387416) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027382927) (lf 9396248588) (lf 14027382927) (lf 14027382927)) (node (lf 16175194347) (lf 101166076067876) (lf 16175194347) (lf 16175194347))) (node (node (lf 114358941221000) (lf 10940022812) (lf 114358941221000) (lf 114358941221000)) (node (lf 1515577) (lf 7822284264148849655836) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 828752501791981604) (lf 134704470204565) (lf 134704470204565)) (node (lf 65427854778423) (lf 9076680890955053170744) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 7896026202252887867526) (lf 13087703092) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228243487) (lf 98967589650476) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 7674521149379438624776) (lf 14832738461) (lf 14832738461)) (lf 3211529))) (node (node (node (lf 9597689991) (lf 3244369) (lf 9597689991) (lf 9597689991)) (node (lf 15503515783) (lf 6420241635954756255760) (lf 15503515783) (lf 15503515783)) (node (lf 114912455598217) (lf 8855337980866691924032) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 135249863294996) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7526974222789667537028) (lf 878301992559493136) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7583834129) (lf 98966247473176) (lf 7583834129) (lf 7583834129)) (node (lf 53331750395921) (lf 747682759824424974) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856913489) (lf 114361557975096) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46732801187861) (lf 13087522846) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515703) (lf 6420241643651337650206) (lf 1515703) (lf 1515703)) (node (lf 135804116066455) (lf 1107976778201088038) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249001717) (lf 9445669822222513602628) (lf 17249001717) (lf 17249001717))) (node (node (lf 10268876937) (lf 1080969474624847936) (lf 10268876937) (lf 10268876937)) (node (lf 1153027620231151800) (lf 8855392013067104190508) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 7305739390291907379208) (lf 843877) (lf 843877)) (lf 3408153)))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 1335429) (lf 1335429)) (node (lf 990895282651873428) (lf 1080980471888609364) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 117111478853765) (lf 8855337970971087274030) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 7674512144379207122956) (lf 1990851) (lf 1990851))) (node (node (lf 110510650499207) (lf 3178857) (lf 110510650499207) (lf 110510650499207)) (node (lf 3154485291) (lf 8855256889685120040976) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 117661971955796) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 108861718052886) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938911371) (lf 878300893584719896) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025317) (lf 7526983236581629083676) (lf 134702591025317) (lf 134702591025317)) (node (lf 132505178546321) (lf 1071941933398343700) (lf 132505178546321) (lf 132505178546321)) (node (lf 9445818464107210014928) (lf 130855843250256) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7822230220957885309060) (lf 13087637548) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1548459) (lf 7822239229252087496734) (lf 1548459) (lf 1548459)) (node (lf 1646745) (lf 1098987171132375110) (lf 1646745) (lf 1646745)) (lf 17248936127))) (node (node (node (lf 4630585349) (lf 3211577) (lf 4630585349) (lf 4630585349)) (node (lf 1368227) (lf 5829855753602429288464) (lf 1368227) (lf 1368227)) (node (lf 14430052551) (lf 105565196386356) (lf 14430052551) (lf 14430052551)) (node (lf 15638241445) (lf 6051207674188580175886) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 3178869) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763674276) (lf 8855401004873196158992) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886822541) (lf 891797947497889800) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994218402152620) (lf 9445561710542689075222) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 44531361882121) (lf 774708756574732316) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104703966975552176150) (lf 95667980976156) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12544200348022960848916) (lf 13154607172) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1675403390463148084) (lf 8560036937906308562980) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 118208171548823) (lf 11678277678) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953559213) (lf 123155906297886) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 76974940848136) (lf 1810525) (lf 1810525)) (lf 17248952513))) (node (node (node (lf 13221798021) (lf 3293509) (lf 13221798021) (lf 13221798021)) (node (lf 125906229502117) (lf 7526974222785304559632) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614661) (lf 8855337975369133785142) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798663) (lf 8707908115977032499214) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552835723) (lf 3178881) (lf 112711552835723) (lf 112711552835723)) (node (lf 1071952929991475342) (lf 7084324427007554584600) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16040681615) (lf 882790748511567884) (lf 16040681615) (lf 16040681615)) (node (lf 16175194287) (lf 127554355527716) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013723795) (lf 878300893987373086) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542169) (lf 7822320292945868685340) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426780905495) (lf 1062939682415673380) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798700558169410289718) (lf 8560226100085774745656) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 13745439023113) (lf 900819991971561526) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581247) (lf 7379562415175108132908) (lf 1581247) (lf 1581247)) (node (lf 6376054815) (lf 101164197019656) (lf 6376054815) (lf 6376054815)) (lf 3326217))) (node (node (node (lf 10134610055) (lf 3408215) (lf 10134610055) (lf 10134610055)) (node (lf 12416508069) (lf 7527046280379342618640) (lf 12416508069) (lf 12416508069)) (node (lf 15638077641) (lf 8855355995265201438784) (lf 15638077641) (lf 15638077641)) (node (lf 13282160193960349040712) (lf 7674674278363839266836) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7527046286980976582788) (lf 900827137522073616) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3691421747) (lf 7822284261949826400280) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192721) (lf 936833944174329870) (lf 62128917192721) (lf 62128917192721)) (node (lf 70926084186217) (lf 140749837434936) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 117108257235091) (lf 878297596391964716) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953526453) (lf 7822194193255813709854) (lf 12953526453) (lf 12953526453)) (node (lf 14430150809) (lf 936849887965347896) (lf 14430150809) (lf 14430150809)) (node (lf 2105591) (lf 8560226107782356140102) (lf 2105591) (lf 2105591))) (node (node (lf 1269787) (lf 13087801408) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 131952938975276) (lf 565315) (lf 565315)) (node (lf 942183) (lf 7305793433487435923464) (lf 942183) (lf 942183)) (lf 3391773)))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 1335431) (lf 1335431)) (node (lf 10551816850382935736334) (lf 1080981565829988419) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8412670172896167502018) (lf 112161863598126) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 114358605185036) (lf 7315726437) (lf 7315726437))) (node (node (lf 10268778629) (lf 3309929) (lf 10268778629) (lf 10268778629)) (node (lf 15772000427) (lf 7822284257551779889168) (lf 15772000427) (lf 15772000427)) (node (lf 100344237589254090412032012) (lf 131955757547606) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722466349) (lf 134150485868566) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671480967) (lf 878307490654584856) (lf 10671480967) (lf 10671480967)) (node (lf 9002857885867424759956) (lf 86871887822876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 738675561106538518) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011597586640) (lf 129757942218856) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 47830836387863) (lf 878307492130979886) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564827) (lf 7527136360068471586846) (lf 1564827) (lf 1564827)) (node (lf 761931) (lf 1062963871671484496) (lf 761931) (lf 761931)) (lf 17181819070))) (node (node (node (lf 2483200005) (lf 3359035) (lf 2483200005) (lf 2483200005)) (node (lf 10773132750418740527108) (lf 7084234350616960499728) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1646665) (lf 7822338320538517733428) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 130851414065166) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143932939) (lf 3162487) (lf 42333143932939) (lf 42333143932939)) (node (lf 1062952877763625100) (lf 7084252369413516525592) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707800064226900869260) (lf 1071941932593037320) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080994217999302828) (lf 8707745990788493377558) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 114908697059469) (lf 810737553593761820) (lf 114908697059469) (lf 114908697059469)) (node (lf 135801968418967) (lf 8264952078723155656732) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704470319301) (lf 13959913552) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662549) (lf 8707908128071660404772) (lf 16443662549) (lf 16443662549))) (node (node (lf 118208171532435) (lf 864790095440904244) (lf 118208171532435) (lf 118208171532435)) (node (lf 12684992669) (lf 7379481350381815316524) (lf 12684992669) (lf 12684992669)) (node (lf 6241820749) (lf 81372987424776) (lf 6241820749) (lf 6241820749)) (lf 3195139))) (node (node (node (lf 2617319431) (lf 3227975) (lf 2617319431) (lf 2617319431)) (node (lf 10846928735012479320070) (lf 6346391609265000529936) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027399367) (lf 7896161326730020814902) (lf 14027399367) (lf 14027399367)) (node (lf 16577798375) (lf 91269397528596) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293082253) (lf 878285499884830736) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154485265) (lf 7084333434206809341976) (lf 3154485265) (lf 3154485265)) (node (lf 130855844003982) (lf 1062934733606715404) (lf 130855844003982) (lf 130855844003982)) (node (lf 16040943791) (lf 135250937036836) (lf 16040943791) (lf 16040943791))) (node (node (lf 15944596496403) (lf 900809546275553310) (lf 15944596496403) (lf 15944596496403)) (node (lf 1405158271937314840) (lf 7896125283639350624284) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 12618104422856248573974) (lf 1153011674963247140) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880247) (lf 7674737355146901635140) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330428896601853558792) (lf 1080971125167358006) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819226783) (lf 105564659515436) (lf 12819226783) (lf 12819226783)) (node (lf 1585337444088922204) (lf 127552476479496) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3293453))) (node (node (node (lf 13355901063) (lf 3539287) (lf 13355901063) (lf 13355901063)) (node (lf 15637880999) (lf 7084333429808762830864) (lf 15637880999) (lf 15637880999)) (node (lf 7181279307) (lf 117660629778496) (lf 7181279307) (lf 7181279307)) (node (lf 16175145191) (lf 9076680871163843870740) (lf 16175145191) (lf 16175145191))) (node (node (lf 9961376916589078724614) (lf 1080953530431176720) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12282388627) (lf 8855337958876459368472) (lf 12282388627) (lf 12282388627)) (node (lf 15101206733) (lf 1098963530759962638) (lf 15101206733) (lf 15101206733)) (node (lf 7584194641) (lf 129755526299716) (lf 7584194641) (lf 7584194641))) (node (node (lf 99516339658901) (lf 819749701120606252) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526425) (lf 6715398556030482104350) (lf 12953526425) (lf 12953526425)) (node (lf 1761481) (lf 891820488761327684) (lf 1761481) (lf 1761481)) (node (lf 2023609) (lf 8707908146763358076998) (lf 2023609) (lf 2023609))) (node (node (lf 1302683) (lf 1080973874818842696) (lf 1302683) (lf 1302683)) (node (lf 1614019) (lf 98967723868206) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 9445615746041636225032) (lf 1892581) (lf 1892581)) (lf 3408159))))) (node (node (node (node (node (lf 90119) (lf 3195173) (lf 90119) (lf 90119)) (node (lf 10478164998020038606868) (lf 954875284275494988) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 46734412161093) (lf 100067235512366) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 8707800026287440527368) (lf 1925351) (lf 1925351))) (node (node (lf 9739988966106397196292) (lf 3375457) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637880969) (lf 7084360451406527102992) (lf 15637880969) (lf 15637880969)) (node (lf 1925323) (lf 116561655005256) (lf 1925323) (lf 1925323)) (node (lf 16175145161) (lf 8707800032884510294036) (lf 16175145161) (lf 16175145161))) (node (node (lf 9731956875) (lf 13087408144) (lf 9731956875) (lf 9731956875)) (node (lf 31339638464533) (lf 116558433779736) (lf 31339638464533) (lf 31339638464533)) (node (lf 16175079633) (lf 738675560972320788) (lf 16175079633) (lf 16175079633)) (node (lf 141303419363565) (lf 127556637229126) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 117108525670533) (lf 918828892922937388) (lf 117108525670533) (lf 117108525670533)) (node (lf 1007677) (lf 95668115193886) (lf 1007677) (lf 1007677)) (node (lf 15101239449) (lf 1098986071620747332) (lf 15101239449) (lf 15101239449)) (node (lf 16443580601) (lf 9003056057440805912656) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1335443) (lf 3391797) (lf 1335443) (lf 1335443)) (node (lf 87421510402190) (lf 15033720928) (lf 87421510402190) (lf 87421510402190)) (node (lf 1630279) (lf 131953073193006) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 7674674273965792755724) (lf 7315693605) (lf 7315693605))) (node (node (lf 13490069641) (lf 3309933) (lf 13490069641) (lf 13490069641)) (node (lf 3020201997) (lf 8855337954478412857360) (lf 3020201997) (lf 3020201997)) (node (lf 121510062301381) (lf 698139315229851656) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057873069) (lf 7231862349700968775702) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9346855575561) (lf 963877532842246168) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772698647) (lf 7379472334386467536924) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 1044920335768289302) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 135255768875116) (lf 16577880275) (lf 16577880275))) (node (node (lf 84023517546408279848181778) (lf 918829986595848227) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 4362575925) (lf 109961766567966) (lf 4362575925) (lf 4362575925)) (node (lf 1810643) (lf 1099005862830047336) (lf 1810643) (lf 1810643)) (lf 2105585))) (node (node (node (lf 11074084997) (lf 3440961) (lf 11074084997) (lf 11074084997)) (node (lf 12148121765) (lf 5829873768000938803216) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453641) (lf 117659824472116) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449944167) (lf 7231862345302922264590) (lf 7449944167) (lf 7449944167))) (node (node (lf 80999653353768227677749252) (lf 3309943) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468943) (lf 6641539518842936737816) (lf 7449468943) (lf 7449468943)) (node (lf 16040730827) (lf 698139315498287116) (lf 16040730827) (lf 16040730827)) (node (lf 1648379043718676526) (lf 9445669796933746163734) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 936828446616682632) (lf 954870333855924252) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076626847213796245654) (lf 7896026204447548293148) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295802005) (lf 16510050422) (lf 14295802005) (lf 14295802005)) (node (lf 1103514964915290292) (lf 7674728341350577111096) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 6715326495144419672198) (lf 1080971125033140276) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362592287) (lf 7527082324569524437036) (lf 4362592287) (lf 4362592287)) (node (lf 15101304989) (lf 82472499068936) (lf 15101304989) (lf 15101304989)) (lf 3547567))) (node (node (node (lf 2617434119) (lf 3391821) (lf 2617434119) (lf 2617434119)) (node (lf 11745419399) (lf 7526983229984559317008) (lf 11745419399) (lf 11745419399)) (node (lf 128106595147913) (lf 131953610063926) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781959) (lf 127553281785876) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552835717) (lf 878296495001272336) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362444817) (lf 7896017195049270280216) (lf 4362444817) (lf 4362444817)) (node (lf 62127843418185) (lf 698140415144149006) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946281) (lf 140748629475366) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46732801155093) (lf 1080971123556745246) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526455) (lf 117658213859356) (lf 12953526455) (lf 12953526455)) (node (lf 14430036119) (lf 1062940781927301158) (lf 14430036119) (lf 14430036119)) (node (lf 16577880279) (lf 8560226106682844512324) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268893333) (lf 954870336271843392) (lf 10268893333) (lf 10268893333)) (node (lf 11806492703664705601592) (lf 7822338316140471222316) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 17248821469) (lf 8707601867903835865096) (lf 17248821469) (lf 17248821469)) (lf 3162391)))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 1106053) (lf 1106053)) (node (lf 121508719730829) (lf 13691543628) (lf 121508719730829) (lf 121508719730829)) (node (lf 97926681115943859833552900) (lf 8855301942174068244526) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 9003074032256896827400) (lf 1990891) (lf 1990891))) (node (node (lf 9740205143287027277830) (lf 3514795) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1044936279761125512) (lf 98965710602256) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535388921869) (lf 116561923440716) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925227) (lf 91269531746326) (lf 1925227) (lf 1925227))) (node (node (lf 96217938927759) (lf 774708756306296856) (lf 96217938927759) (lf 96217938927759)) (node (lf 93089501971846011145191444) (lf 6346391615862070296604) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132506252353741) (lf 936833944576983060) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856721) (lf 140750776959046) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7822230220957885309074) (lf 1080971124496269356) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 94905178124558540946620442) (lf 98966650126366) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843401) (lf 1044943975603830854) (lf 1843401) (lf 1843401)) (node (lf 2105529) (lf 9003074085033454960744) (lf 2105529) (lf 2105529)))) (node (node (node (lf 872488965) (lf 3506487) (lf 872488965) (lf 872488965)) (node (lf 319523) (lf 16107044931) (lf 319523) (lf 319523)) (node (lf 12027736542807803314182) (lf 100067638165556) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906709733) (lf 9445669791436188024844) (lf 15906709733) (lf 15906709733))) (node (node (lf 1006739467) (lf 3309935) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 112159850332176) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 747682759421771784) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057627309) (lf 9076536757075279380502) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 44531361898505) (lf 10201096216) (lf 44531361898505) (lf 44531361898505)) (node (lf 93694038668630720082395158) (lf 7084333436405832597532) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 11006861348) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 140753863966836) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834835) (lf 1080959579020197934) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094074909) (lf 116558836432926) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 1099009161364930670) (lf 1728667) (lf 1728667)) (lf 17248952513))) (node (node (node (lf 13221601413) (lf 3178821) (lf 13221601413) (lf 13221601413)) (node (lf 15369412773) (lf 6715317483540607893520) (lf 15369412773) (lf 15369412773)) (node (lf 57729259970569) (lf 7527136373262611120182) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986864231) (lf 9002749776382260445198) (lf 7986864231) (lf 7986864231))) (node (node (lf 112709673787531) (lf 3219847) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403384938639) (lf 6420241640352802766872) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730767) (lf 738675560435449868) (lf 16040730767) (lf 16040730767)) (node (lf 16175194343) (lf 107763145932836) (lf 16175194343) (lf 16175194343))) (node (node (lf 1543675923) (lf 10469531676) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558581) (lf 8855301932278463594524) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002017000365523092) (lf 882795697320525860) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1684411689229664342) (lf 9445615772429915291704) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 7896026205551489900678) (lf 864791194952532022) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953575607) (lf 7084369473998944649260) (lf 12953575607) (lf 12953575607)) (node (lf 1008927826794610844) (lf 8559964864919107715080) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3227913))) (node (node (node (lf 10134560903) (lf 3391829) (lf 10134560903) (lf 10134560903)) (node (lf 100617059360903) (lf 6641602564839673528336) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638012101) (lf 109964048269376) (lf 15638012101) (lf 15638012101)) (node (lf 1908841) (lf 140747421515796) (lf 1908841) (lf 1908841))) (node (node (lf 7527046280383705464964) (lf 864780748316999696) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1369155862459154448) (lf 7084369463003828371480) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 62128917192777) (lf 828747553117241358) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211049) (lf 127555697705016) (lf 7584211049) (lf 7584211049))) (node (node (lf 83417800140907063963435012) (lf 783720896249823267) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416639129) (lf 6641602572536254922782) (lf 12416639129) (lf 12416639129)) (node (lf 1108003719927611542) (lf 1153012774474874918) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577896681) (lf 8707908145663846449220) (lf 16577896681) (lf 16577896681))) (node (node (lf 12416393365) (lf 1080971125838446656) (lf 12416393365) (lf 12416393365)) (node (lf 140750441922748) (lf 116559775957036) (lf 140750441922748) (lf 140750441922748)) (node (lf 876645) (lf 7674674271766769500168) (lf 876645) (lf 876645)) (lf 3424537)))) (node (node (node (node (lf 1597573) (lf 3260711) (lf 1597573) (lf 1597573)) (node (lf 990895282651873420) (lf 14228414548) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 125908377247941) (lf 109962840309806) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 82472767504396) (lf 1990819) (lf 1990819))) (node (node (lf 110511187370119) (lf 3211625) (lf 110511187370119) (lf 110511187370119)) (node (lf 90068884478223274941366282) (lf 100065222246416) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162573) (lf 123159530176596) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 114359276273686) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480971) (lf 819744752580083736) (lf 10671480971) (lf 10671480971)) (node (lf 134702322458773) (lf 7822131141761518780444) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353681) (lf 1098963531162615828) (lf 132506252353681) (lf 132506252353681)) (node (lf 1153054011731837160) (lf 134154378182736) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1237015) (lf 878300895061114926) (lf 1237015) (lf 1237015)) (node (lf 1548443) (lf 8855256897381701435422) (lf 1548443) (lf 1548443)) (node (lf 1008923978503880856) (lf 1107994370387132486) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 17181884654))) (node (node (node (lf 1409392645) (lf 3277113) (lf 1409392645) (lf 1409392645)) (node (lf 1400995) (lf 6346364587667236257808) (lf 1400995) (lf 1400995)) (node (lf 15503909063) (lf 7527172400960118521908) (lf 15503909063) (lf 15503909063)) (node (lf 16443613413) (lf 90169483231246) (lf 16443613413) (lf 16443613413))) (node (node (lf 7453250302387237781643) (lf 3195253) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062944631225090188) (lf 117657408552976) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629901) (lf 936833943771676680) (lf 130306960629901) (lf 130306960629901)) (node (lf 8855504637150434525356) (lf 7305793441184017317910) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5435957261) (lf 878296495806578716) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407757334) (lf 7084360458003596869660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544308438262509879316) (lf 13154345028) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13724904574675183108148) (lf 7305739405685070168100) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 100615582834823) (lf 11677491246) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953559197) (lf 131951999451166) (lf 12953559197) (lf 12953559197)) (node (lf 6510321749) (lf 78074452492296) (lf 6510321749) (lf 6510321749)) (lf 17248821441))) (node (node (node (lf 1105927) (lf 3342661) (lf 1105927) (lf 1105927)) (node (lf 125905692565637) (lf 7822122127965194256400) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512069) (lf 109963377180726) (lf 13490512069) (lf 13490512069)) (node (lf 7986798631) (lf 82473304375316) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321394720901) (lf 3211649) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664260750) (lf 7527046284777389129752) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16040648847) (lf 891797947766325260) (lf 16040648847) (lf 16040648847)) (node (lf 16175194287) (lf 129753378816036) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161207443) (lf 878301993499017246) (lf 14161207443) (lf 14161207443)) (node (lf 11511056563710617616408) (lf 8855337961075482624028) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 12618104422856248672326) (lf 1071946881670430756) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1684411688424226870) (lf 8707800052675719594040) (lf 1684411688424226870) (lf 1684411688424226870))) (node (node (lf 31337759301653) (lf 954870335600754742) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819292335) (lf 7527136367765052981292) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 107761266884616) (lf 1843297) (lf 1843297)) (lf 3178765))) (node (node (node (lf 11208351879) (lf 3424599) (lf 11208351879) (lf 11208351879)) (node (lf 11208532105) (lf 7822194185559232315408) (lf 11208532105) (lf 11208532105)) (node (lf 14027399305) (lf 112163071557696) (lf 14027399305) (lf 14027399305)) (node (lf 1621353597059760200) (lf 7305793440084505690132) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1171471) (lf 918813493921341456) (lf 1171471) (lf 1171471)) (node (lf 12282405043) (lf 8855301930079440338968) (lf 12282405043) (lf 12282405043)) (node (lf 12396716465226405969936) (lf 1044920335231418382) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7584194665) (lf 108864805060676) (lf 7584194665) (lf 7584194665))) (node (node (lf 99516339626131) (lf 810742494416699427) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416622745) (lf 7895981169550786134046) (lf 12416622745) (lf 12416622745)) (node (lf 15101255881) (lf 1071957876786708536) (lf 15101255881) (lf 15101255881)) (node (lf 17249001657) (lf 8707800060372300988486) (lf 17249001657) (lf 17249001657))) (node (node (lf 237595) (lf 918844280247222307) (lf 237595) (lf 237595)) (node (lf 581699) (lf 6715425586424339398702) (lf 581699) (lf 581699)) (node (lf 843843) (lf 7674728314962298044424) (lf 843843) (lf 843843)) (lf 3440925)))) (node (node (node (node (lf 1597575) (lf 3178801) (lf 1597575) (lf 1597575)) (node (lf 10551960965571011592206) (lf 1080981571400237142) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7822338331541218279556) (lf 8855392014166615818286) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 129751768203276) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187370117) (lf 3342697) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745452171) (lf 8855301925681393827856) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 131956428636256) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429734148749317144620) (lf 135249997512726) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11745222791) (lf 900809545872900120) (lf 11745222791) (lf 11745222791)) (node (lf 9002839869819446395028) (lf 6420241642551826022428) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7718232147) (lf 747682760361295894) (lf 7718232147) (lf 7718232147)) (node (lf 1990771) (lf 130857453863016) (lf 1990771) (lf 1990771))) (node (node (lf 47832447000599) (lf 900815587817930787) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466539) (lf 7822284265248361283614) (lf 1466539) (lf 1466539)) (node (lf 778315) (lf 1071971070926241872) (lf 778315) (lf 778315)) (lf 16510730430))) (node (node (node (lf 4630683653) (lf 3506491) (lf 4630683653) (lf 4630683653)) (node (lf 10773348927599370608674) (lf 7526956208386795044880) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 44535120453701) (lf 8855355988668131672116) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 135249460641806) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957921293) (lf 3211639) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 7379400274593406222360) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 1098963530357309448) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 7674737329858134196246) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059465) (lf 878301993364799516) (lf 114908697059465) (lf 114908697059465)) (node (lf 135801968320663) (lf 8855247889082935050268) (lf 135801968320663) (lf 135801968320663)) (node (lf 117112149942421) (lf 15570526312) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662517) (lf 7231952430489609371686) (lf 16443662517) (lf 16443662517))) (node (node (lf 118209782145171) (lf 878307492533633076) (lf 118209782145171) (lf 118209782145171)) (node (lf 864795044384964764) (lf 7527055302971760164908) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6241820701) (lf 7305577260705321746440) (lf 6241820701) (lf 6241820701)) (lf 3219847))) (node (node (node (lf 4764803079) (lf 3260743) (lf 4764803079) (lf 4764803079)) (node (lf 10847144912193109418018) (lf 6420178585559972954128) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 128107132035271) (lf 116560447045686) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 101165002326036) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479126669) (lf 734172510832263184) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583686701) (lf 95667712540696) (lf 7583686701) (lf 7583686701)) (node (lf 130855843971214) (lf 1071941932861472780) (lf 130855843971214) (lf 130855843971214)) (node (lf 1958119) (lf 140748495257636) (lf 1958119) (lf 1958119))) (node (node (lf 29139004465171) (lf 900827138461597726) (lf 29139004465171) (lf 29139004465171)) (node (lf 106115288719541) (lf 112160655638556) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038389123694614) (lf 882796796832153638) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023655) (lf 8560181070686570725444) (lf 2023655) (lf 2023655))) (node (node (lf 1261038683667218452) (lf 12215148598) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1564847) (lf 7527172396562072010796) (lf 1564847) (lf 1564847)) (node (lf 12987084341976450695248) (lf 129751499767816) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3162383))) (node (node (node (lf 13356032135) (lf 3359067) (lf 13356032135) (lf 13356032135)) (node (lf 15637733513) (lf 7379481334988652527632) (lf 15637733513) (lf 15637733513)) (node (lf 5167996939) (lf 123158187999296) (lf 5167996939) (lf 5167996939)) (node (lf 1908967) (lf 9445615752638705991700) (lf 1908967) (lf 1908967))) (node (node (lf 9961448974183116652550) (lf 1080971122617221136) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16308953267) (lf 109961363914776) (lf 16308953267) (lf 16308953267)) (node (lf 16174948557) (lf 1107970730014720014) (lf 16174948557) (lf 16174948557)) (node (lf 8657969257) (lf 134153572876356) (lf 8657969257) (lf 8657969257))) (node (node (lf 117108525703317) (lf 864785697394393132) (lf 117108525703317) (lf 117108525703317)) (node (lf 1581241) (lf 7084333437505344225310) (lf 1581241) (lf 1581241)) (node (lf 14430052505) (lf 936856485035114564) (lf 14430052505) (lf 14430052505)) (node (lf 17248985321) (lf 9003056051943247773766) (lf 17248985321) (lf 17248985321))) (node (node (lf 1269907) (lf 13423108168) (lf 1269907) (lf 1269907)) (node (lf 1630403) (lf 7084369475098456277038) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 7674737322161552801800) (lf 1925349) (lf 1925349)) (lf 3440927))))) (node (node (node (node (node (lf 155655) (lf 3227941) (lf 155655) (lf 155655)) (node (lf 10478164998020038606860) (lf 1008918477656555596) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 97926090784102505085681668) (lf 7379562416274619760686) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990887) (lf 9445669789237164769288) (lf 1990887) (lf 1990887))) (node (node (lf 79791760533807327459983364) (lf 3408225) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101166211170440) (lf 7379508356586416799760) (lf 101166211170440) (lf 101166211170440)) (node (lf 1663115) (lf 117661166649416) (lf 1663115) (lf 1663115)) (node (lf 1974505) (lf 9002947938064399990804) (lf 1974505) (lf 1974505))) (node (node (lf 87420906365063) (lf 734172511369134104) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864357) (lf 117657945423896) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206673) (lf 747682760227078164) (lf 15101206673) (lf 15101206673)) (node (lf 132507192107217) (lf 129755660517446) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117110136348821) (lf 918841537910636588) (lf 117110136348821) (lf 117110136348821)) (node (lf 516147) (lf 7084360459103108497438) (lf 516147) (lf 516147)) (node (lf 1745097) (lf 1107993270875504708) (lf 1745097) (lf 1745097)) (node (lf 2007225) (lf 8781713142954398154832) (lf 2007225) (lf 2007225)))) (node (node (node (lf 1597587) (lf 3359031) (lf 1597587) (lf 1597587)) (node (lf 104464276209814) (lf 15033172035) (lf 104464276209814) (lf 104464276209814)) (node (lf 47833655336967) (lf 7084369478396991160372) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852564549) (lf 9445561705045130936332) (lf 7852564549) (lf 7852564549))) (node (node (lf 13490135177) (lf 3162479) (lf 13490135177) (lf 13490135177)) (node (lf 7315234853) (lf 109960827043856) (lf 7315234853) (lf 7315234853)) (node (lf 130306155323589) (lf 698140414741495816) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307900154029) (lf 8560027923010472411158) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1140973581) (lf 1080947480969371672) (lf 1140973581) (lf 1140973581)) (node (lf 65424767508519) (lf 7527046286976412385308) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134419) (lf 1071941933532561430) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 140753327095916) (lf 16577880243) (lf 16577880243))) (node (node (lf 84023517546404981246148614) (lf 918829986596020270) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362575917) (lf 7822338308443889827870) (lf 4362575917) (lf 4362575917)) (node (lf 1810635) (lf 1108013062084804712) (lf 1810635) (lf 1810635)) (lf 2105569))) (node (node (node (lf 13221568645) (lf 3506497) (lf 13221568645) (lf 13221568645)) (node (lf 11611185285) (lf 6346382602065745772560) (lf 11611185285) (lf 11611185285)) (node (lf 57729259986953) (lf 123157382692916) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 7305649321597894688782) (lf 7986815079) (lf 7986815079))) (node (node (lf 81000834017446539126980612) (lf 3342711) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 25841409253391) (lf 7084261376612771282968) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027415695) (lf 698140415009931276) (lf 14027415695) (lf 14027415695)) (node (lf 1648378493627318318) (lf 8707908120375079010326) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 114358941237388) (lf 963877533110681628) (lf 114358941237388) (lf 114358941237388)) (node (lf 9076653869361651826838) (lf 100066027552796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206597) (lf 17181139072) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 8560172056890246201400) (lf 2023543) (lf 2023543))) (node (node (lf 7895918115861830975622) (lf 12080930868) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228309039) (lf 7822230229749414133804) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 7231799291609604079624) (lf 14832804045) (lf 14832804045)) (lf 3383707))) (node (node (node (lf 4764917767) (lf 3539277) (lf 4764917767) (lf 4764917767)) (node (lf 15503581351) (lf 8855148803294062952464) (lf 15503581351) (lf 15503581351)) (node (lf 14027399365) (lf 7527172407557188288576) (lf 14027399365) (lf 14027399365)) (node (lf 16577781927) (lf 129752305074196) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552966797) (lf 783715955024183312) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583834157) (lf 8264952076524132401176) (lf 7583834157) (lf 7583834157)) (node (lf 44535388905489) (lf 10403037198) (lf 44535388905489) (lf 44535388905489)) (node (lf 7584211053) (lf 107764488110136) (lf 7584211053) (lf 7584211053))) (node (node (lf 29139004465157) (lf 10940039198) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953526455) (lf 123155772080156) (lf 12953526455) (lf 12953526455)) (node (lf 16577650839) (lf 1071947981182058534) (lf 16577650839) (lf 16577650839)) (node (lf 16577880247) (lf 8707800059272789360708) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893321) (lf 963875879145463872) (lf 10268893321) (lf 10268893321)) (node (lf 106115624304824) (lf 8855355984270085161004) (lf 106115624304824) (lf 106115624304824)) (node (lf 17248821457) (lf 8707610875103090622472) (lf 17248821457) (lf 17248821457)) (lf 3277079)))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 1138821) (lf 1138821)) (node (lf 846763051944411276) (lf 13690830915) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 117111747322053) (lf 105564793733166) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 78074720927756) (lf 1925315) (lf 1925315))) (node (node (lf 9740205143287027277828) (lf 3539297) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 127555698213000) (lf 7379517363785671557136) (lf 127555698213000) (lf 127555698213000)) (node (lf 42336231399437) (lf 117661435084876) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976939) (lf 101165136543766) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671497359) (lf 878297595049787416) (lf 10671497359) (lf 10671497359)) (node (lf 93091568025198314593337364) (lf 6715326497336932417564) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556881) (lf 1044920335634071572) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419347153) (lf 127557308317776) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7822230218758660702340) (lf 11544059948) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564861) (lf 7084369466302363254814) (lf 1564861) (lf 1564861)) (node (lf 15101141145) (lf 1062958374113345606) (lf 15101141145) (lf 15101141145)) (lf 1908921))) (node (node (node (lf 1409359877) (lf 3522871) (lf 1409359877) (lf 1409359877)) (node (lf 352291) (lf 16107724912) (lf 352291) (lf 352291)) (node (lf 98531217821732469624815622) (lf 7527136372163099492404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 81373390077966) (lf 16443580645) (lf 16443580645))) (node (node (lf 9597722763) (lf 3342703) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884109) (lf 8855391997673941401616) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629957) (lf 828747552714588168) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 7305739397988488773654) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5435957263) (lf 13087473688) (lf 5435957263) (lf 5435957263)) (node (lf 93696104730989123407855654) (lf 7822203199355556839452) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 11141341222) (lf 64327135043605) (lf 64327135043605)) (node (lf 1675403390463279188) (lf 140753998184566) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 87421443301511) (lf 1080971124630487086) (lf 87421443301511) (lf 87421443301511)) (node (lf 4094009373) (lf 8855401012569777553438) (lf 4094009373) (lf 4094009373)) (node (lf 1663131) (lf 1108016360619688046) (lf 1663131) (lf 1663131)) (lf 17248821441))) (node (node (node (lf 11074183301) (lf 3195205) (lf 11074183301) (lf 11074183301)) (node (lf 15369281669) (lf 7084252365015470014480) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874249) (lf 7822284278442500816950) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927751) (lf 9076536752677232869390) (lf 7449927751) (lf 7449927751))) (node (node (lf 95118293049483) (lf 3416479) (lf 95118293049483) (lf 95118293049483)) (node (lf 855780147877691534) (lf 6641602569237720039448) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16040681671) (lf 747682759690207244) (lf 16040681671) (lf 16040681671)) (node (lf 16175194343) (lf 108862657576996) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 13087506460) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813337) (lf 105563585773596) (lf 31339772813337) (lf 31339772813337)) (node (lf 1761367) (lf 891802896575283236) (lf 1761367) (lf 1761367)) (node (lf 1684411689229664310) (lf 7674737348549831868472) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 7896026205551422750854) (lf 864791188510081078) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575599) (lf 7896026213243641315372) (lf 12953575599) (lf 12953575599)) (node (lf 6510338135) (lf 90169080578056) (lf 6510338135) (lf 6510338135)) (lf 3260681))) (node (node (node (lf 11208302727) (lf 3424597) (lf 11208302727) (lf 11208302727)) (node (lf 127005875364007) (lf 7084324422609508073488) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490495625) (lf 7822338327135587500096) (lf 13490495625) (lf 13490495625)) (node (lf 13282160193960349040712) (lf 7231952420594004721684) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7527046286980976582794) (lf 878307490117713936) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1369155863667130384) (lf 100065759117336) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 53331750363153) (lf 882790748645785614) (lf 53331750363153) (lf 53331750363153)) (node (lf 8657969263) (lf 129754720993336) (lf 8657969263) (lf 8657969263))) (node (node (lf 86321931657363) (lf 783720904101576748) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526453) (lf 7084324430306089467934) (lf 12953526453) (lf 12953526453)) (node (lf 15101255893) (lf 882806692436803640) (lf 15101255893) (lf 15101255893)) (node (lf 2023669) (lf 9003056050843736145988) (lf 2023669) (lf 2023669))) (node (node (lf 12416393353) (lf 12886237248) (lf 12416393353) (lf 12416393353)) (node (lf 140750441922744) (lf 117659287601196) (lf 140750441922744) (lf 140750441922744)) (node (lf 942181) (lf 8560117987306438590472) (lf 942181) (lf 942181)) (lf 3522841)))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 1138823) (lf 1138823)) (node (lf 8117414155484147122316) (lf 14227767363) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 117111747289221) (lf 7822338317239982850094) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 90169349013516) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13490004103) (lf 3228009) (lf 13490004103) (lf 13490004103)) (node (lf 11745468587) (lf 7379562399781945344016) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 131955623329876) (lf 59928551661581) (lf 59928551661581)) (node (lf 1071986469458493610) (lf 127553416003606) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 11745222795) (lf 878301993096364056) (lf 11745222795) (lf 11745222795)) (node (lf 6936804533563976614036) (lf 7895918118056491204636) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8855446076609772716176) (lf 10403102742) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085498367919587536) (lf 135253889826896) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 17044108140563) (lf 878301994572759086) (lf 17044108140563) (lf 17044108140563)) (node (lf 1564851) (lf 100066161770526) (lf 1564851) (lf 1564851)) (node (lf 778333) (lf 1153030366660919366) (lf 778333) (lf 778333)) (lf 140753999085758))) (node (node (node (lf 2483134469) (lf 3309881) (lf 2483134469) (lf 2483134469)) (node (lf 1466531) (lf 6641512492847125954576) (lf 1466531) (lf 1466531)) (node (lf 14430036103) (lf 7822320306140008218676) (lf 14430036103) (lf 14430036103)) (node (lf 15906676933) (lf 91268994875406) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 3277173) (lf 1155085) (lf 1155085)) (node (lf 1062952877763674252) (lf 123154966773776) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854109071898132676) (lf 1044920334828765192) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080994218401956012) (lf 7674728322658879438870) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 5435957257) (lf 783715955829489692) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 7379508363183486566428) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916741) (lf 13288824902) (lf 14295916741) (lf 14295916741)) (node (lf 13724904574675183108148) (lf 8560118002699601379364) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118209782161559) (lf 13087653934) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058221) (lf 6641611587432091074604) (lf 12685058221) (lf 12685058221)) (node (lf 6510321741) (lf 8707502788712033533960) (lf 6510321741) (lf 6510321741)) (lf 3162371))) (node (node (node (lf 1006706695) (lf 3162439) (lf 1006706695) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 8855139796094808195088) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595147973) (lf 7896125297933001785398) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 7674521155976508391444) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743109) (lf 107214463729699) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176664227982) (lf 8855211858086892765208) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130855844004038) (lf 936833944040112140) (lf 130855844004038) (lf 130855844004038)) (node (lf 1958123) (lf 130852890460196) (lf 1958123) (lf 1958123))) (node (node (lf 7748434236364146507923) (lf 864777994370547742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405154423445291032) (lf 109961632350236) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 12617996332616565440534) (lf 1098968479434702884) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2023667) (lf 9002947957855609290808) (lf 2023667) (lf 2023667))) (node (node (lf 31337759301641) (lf 963877534855512118) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819292319) (lf 7822284272944942678060) (lf 12819292319) (lf 12819292319)) (node (lf 70925010329681) (lf 108860778528776) (lf 70925010329681) (lf 70925010329681)) (lf 3195149))) (node (node (node (lf 13355835527) (lf 3473751) (lf 13355835527) (lf 13355835527)) (node (lf 15637733541) (lf 8855211853688846254096) (lf 15637733541) (lf 15637733541)) (node (lf 128107132035209) (lf 8855392024062220468288) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621357445551800392) (lf 7674728321559367811092) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 25840603766799) (lf 918841536031588368) (lf 25840603766799) (lf 25840603766799)) (node (lf 12148170899) (lf 105563317338136) (lf 12148170899) (lf 12148170899)) (node (lf 12396716473473078722576) (lf 1062934733740933134) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 70926084186193) (lf 114362363281476) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 117108525670547) (lf 810742501865848876) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515701) (lf 8855211861385427648542) (lf 1515701) (lf 1515701)) (node (lf 1843415) (lf 1098979474550980664) (lf 1843415) (lf 1843415)) (node (lf 2023657) (lf 9002947965552190685254) (lf 2023657) (lf 2023657))) (node (node (lf 253979) (lf 918844288233209928) (lf 253979) (lf 253979)) (node (lf 614467) (lf 7527082325669036064814) (lf 614467) (lf 614467)) (node (lf 942187) (lf 8560172030501967134728) (lf 942187) (lf 942187)) (lf 3522845)))) (node (node (node (node (lf 1204363) (lf 3211569) (lf 1204363) (lf 1204363)) (node (lf 10551960982613777399830) (lf 14362632278) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412634141899923931268) (lf 116559910174766) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 135249326424076) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490004101) (lf 3178861) (lf 13490004101) (lf 13490004101)) (node (lf 15772016811) (lf 105562780467216) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082885) (lf 85221547401228) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016382146554406048989228) (lf 140747555733526) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745353871) (lf 900827138058944536) (lf 11745353871) (lf 11745353871)) (node (lf 9002857884217955877012) (lf 6641602571436743295004) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150867) (lf 882790749182656534) (lf 14430150867) (lf 14430150867)) (node (lf 7986913395) (lf 134155988795496) (lf 7986913395) (lf 7986913395))) (node (node (lf 30238650327059) (lf 900815593925050414) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466523) (lf 7896071241543333707806) (lf 1466523) (lf 1466523)) (node (lf 1007711) (lf 1098992668690514000) (lf 1007711) (lf 1007711)) (lf 2105473))) (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 7895891089861657165840) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259987013) (lf 112162266251316) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 140747018862606) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143965709) (lf 3228023) (lf 42333143965709) (lf 42333143965709)) (node (lf 3154468879) (lf 7895909108658213191704) (lf 3154468879) (lf 3154468879)) (node (lf 8707854107422429315212) (lf 1107970729612066824) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1648379043718709350) (lf 8560181045397803286550) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 114908697043081) (lf 900827138327379996) (lf 114908697043081) (lf 114908697043081)) (node (lf 7010591510958326464662) (lf 98966515908636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832804037) (lf 15838961772) (lf 14832804037) (lf 14832804037)) (node (lf 16443547861) (lf 8707800042780114944038) (lf 16443547861) (lf 16443547861))) (node (node (lf 118208171532423) (lf 900827139937992756) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564735) (lf 8855220876281263800364) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 7674512142180183867400) (lf 6241755165) (lf 6241755165)) (lf 3227907))) (node (node (node (lf 1543626759) (lf 3293511) (lf 1543626759) (lf 1543626759)) (node (lf 10847144907794593103878) (lf 6641539514444890226704) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455614601) (lf 8855401025763917086774) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 107762072190996) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552868493) (lf 878287698908119056) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362461201) (lf 6715425574329711493144) (lf 4362461201) (lf 4362461201)) (node (lf 130855441318030) (lf 1098963530625744908) (lf 130855441318030) (lf 130855441318030)) (node (lf 16040911023) (lf 114360350015526) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190509587) (lf 918841536971112478) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416639157) (lf 8265096193911231774748) (lf 12416639157) (lf 12416639157)) (node (lf 14430134471) (lf 891803996086911014) (lf 14430134471) (lf 14430134471)) (node (lf 2023639) (lf 8707755023276515573828) (lf 2023639) (lf 2023639))) (node (node (lf 1261038683667218440) (lf 12214362166) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1564831) (lf 7822320301741961707564) (lf 1564831) (lf 1564831)) (node (lf 1585337444088922192) (lf 134149546344456) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3244303))) (node (node (node (lf 7305658333200028598407) (lf 3391835) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416491657) (lf 7527055287578597376016) (lf 12416491657) (lf 12416491657)) (node (lf 1679563) (lf 131954281152576) (lf 1679563) (lf 1679563)) (node (lf 16175145189) (lf 7674737328758622568468) (lf 16175145189) (lf 16175145189))) (node (node (lf 9961448981879765196806) (lf 9663963152) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 16308920467) (lf 8855355973274968883224) (lf 16308920467) (lf 16308920467)) (node (lf 14027432081) (lf 698140415546802196) (lf 14027432081) (lf 14027432081)) (node (lf 7584161873) (lf 135253084520516) (lf 7584161873) (lf 7584161873))) (node (node (lf 99516071190661) (lf 878307491996762156) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526425) (lf 7822203200455068467230) (lf 12953526425) (lf 12953526425)) (node (lf 1761433) (lf 1044942876092203076) (lf 1761433) (lf 1761433)) (node (lf 2105589) (lf 9445777909713082318918) (lf 2105589) (lf 2105589))) (node (node (lf 1269899) (lf 13422362691) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 7379517380278345973806) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 8560181037701221892104) (lf 1990885) (lf 1990885)) (lf 3490079))))))
set_option maxRecDepth 524288 in
private def p32938 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8b483950f58d1e1a7a805c14d034d118632e83fd08c2402a304c6090c1600a2867c3f5065610bc87090cf10bd43ce1fe862d009a115c878c4b3083d12c625884a10b61401e1fe865b08c2401a877c64f0d8143b6327842ca1d7017421650e98eae185a873c5eb209d22ee46588baa1cb216483750738caa41ca047c6910d6902360468001011d43761fd90dca1c7195c827505b8fe61fea3aac29f07451d4682d884e841308240c845f38eaa17cc3a850dd80a24372870c22d0cae098286fc6f907c60bba86ec46d0841419611681d7064a419404650db8582097a86cc83f10c241ba86bc049204943561ef8226913b227440c4831864a0c2441890aca1a7003400e863b0a861082868c5450315433e4418816a193217c864866ea19b15842d850cba18e19d2864c8831135431e81c8892a18b0b0c12f504387fa116482150c38e4218ec30b50c18c76150c8224fa787f63e9a85fc32b2159227641f889d0ce1388e018802d1c4510be3298553085d42f604587d191061f421a3c66500e210e21a2c345072e0d1a85dc04102723ee2814c22b205142b611690aca173072c0e48011021e02a285bc22d064e098482a8676a16b204c3efc8c10fbd42ce3098607201542c6008800d038942be00681c6a15b192c0328260902b069c40a87e791561f9a190c75f0ec2072218ec32107220c72855c5050bd142a636887949fbb0f747ee41cd874a0e9c5e541c9839a00640e450098ec24022853cf2d1dba0c2c73646bb9b76377c1858dce8d6f11fc26c40d1803e03447d645fd8d7617f435b50a58422053c7d650a38c9219d2850c63f04ad14f629e85b0a13f02bc074509d822a00a284dc6bd09ad42661ea833ea12f18540145095829e071a849c83f11393f1631b8fc4a123192c034908f8cea42363dc8892847f08ac01b82ab047d422e0a7818ea113061c18d5087815e04827dcc0af01d9199e0fd8fb90b6109c6119866704e142162d384d6a1070df41f7482b919220aa840c5c91f2508a61ed8228842b07e410a507f86fa0f9a83ec0af01d541ee0ff81f901d541e6290872aa0ef225445ac8cd116941d611a82990051413e02e904ea0e70c9c13048578f921ee63dc8857085941c600d8616a0df195c216c3f5085941b61fa8069085d1cde39b88b7901222ac45b506b85ea0e8a834c39507420ac2833c2330cc6185a832c26120c722443e4506182aa1584295505f8a6e411282ec089100b201482dc8cd0f95225e44b88219182208282cc67320af097c82ac8911125414e465881ca0a340e4434504f87ea10b4826c0892097215c46587c8a09301ac26c486f919221ba823c6e102421362822c3fb08de410e0238420a083185c39285b0848708ac7e48242a07f0ea41f2440987e6102281ec3f5085140ee40190399196215a81bc5a90b5e12e281ac005018d40ce115823ea06301b40544a3f80d601c426c4a39947e28e40d18a32a05f0fcc30f8449081140b63ec8806a05711fc25c47238e4616c2814c3050c4200ec120483186ae203c4658830a04f409c09a81271c71409e707812f1c3540960a7818a81e70f7c3cd40ef81de003c0794fa987ae3ea2811c5c7081e12e2810c7690f31407e0fb83c90332087a80ec88b111a211a113c1fb044d406e3d7901987a61e6a80bc55907e31f0c3fe4193890a1b5c3cd83990d2d06360c6801103250fbe1f8838f07dd1ef6028841c8f77002c3de87baa02b1d5c3cc47ed91921fb2809c3dd0f394046318841aa01f1bb43228676a01b188411f480d87fa2032805c565087140261ec8796a00f158c21c50058a76151c2d850038b8e12f2800c2f506813ffe028818e90673fbc4194835915620d27fec3fb0462014c014451f8a3e16c2257c637095e106a7fdc5c70b613fe67f986749fef224c453c8cb114d3fd667c85b09fe73fbc44a4ff18c7e014c20f48539106214a7f7c8cd100920362b2845b08711f063e0880c816b07fc05a4fed817e03045944feb8b8611fc27d84b89fd3091c0144fdf8996132416a47c5900217743e2888e8ff33f7c3fc4fe784e2198c333879c9fcb08cc1384fe3829e07127f0c29705a93f7e468888482ef06140bb802884271724109422983f6047c1144fcb83f23f2a7eec6e10f353f6e119866904e13f661da83ec9faf1e9c3d48c7c9fab21443ecc8c10fb11f8e45587e2914723044514fd3919a213a004c0090002188c34f8409114623044284fd1910a21c646888709f9f1fcc4434879911a21e23e1c7c310e93f3643c888d10593f2e2e583b504293f26429888310153e562e58f949f8f213c46688949f8b1a443594fc3852e0b427e0c37b07cd3e661b88f989f7f08d411b83a28f8f1f1c41383309f570f047d54fbd90861fce46787f29f7709141db82b09f7305541134825919e20927dbc3ff080216c2478c8f311e200a27dac51b0ab13ece17a8fb1852e0edc1d14faf877205ec7c94fad842a08441dc818e9f570bcc1984fa983f606c41134fa78c7610827d2c8031123232c40748498f8a21222fcc7b9112217e27d1c14f00513e860fd82289f3f21047cec8d10ff11ffe44687fe9f370dbc7ccc3b107cd3e5e1db82b29f2b07e407383bb0429084e0fc817d04253e4e0fc82128bc307d42dc83a90409177e0fb85d1078a087a2cbc5e10b2e177a7c8c697074216c27c7c48509ad) (ReplayFast.packedGroup 6 0x4304768905101420c745438ecb1cb20c2476c4679912619de33c85eb0ced45c631b9132a2df152c7d3515380e24032890d153008e18c489051539da2454c0389148a2cf120c05a51659a9e16c28a9ced1229241648a3c1ef051144862c58420a1bf124c204505580da4292722ce47087a3912828ce350252385a07fc06d01fe004404d90a49e6f3f1c8b64f35a0aa45b2434d16d0c3e00f444a8fd3081503fe07f90df050a3b2a07fd0df00da3b440f380a9214a048c00f814f02aa45940a3915301fe09e47218f37219e3cd207fced10512459c2ea80ff1c92391c72086ff20a241ba07fc0ff09ee21a4448903922423ce48378f32a243430c79891472189430e0309120a173192c12f40ffa1861bfc799865701fe42e486c516d8c3e19ca8b5c6610871459603681e7214a05540a7801f0152437c768814722a6459413c8f3708863cd28b2d139051245948b351699c92110c7235167a27216541b58787039215347d090f10d6e0e3c1cc82b31f2603c28a9d0a502aa053c21c90590bf61984144915309b6169c8b2c78d0bd1458e72484491c89454e2ca878709b6169c23f9152a0a3414427b50b580c2232a07fc0610582097c85a80fea2c309f48af5157892640ba86fc06d21be455c13e900d22bf38d47678ec922bb018c88150f5a1ea41ba8abd0df1da2455c8ac515b8c6e107a8acce351da63b3c867c06318a7192437f90ce95f7314c57d834f1871455e03684390ad641643308fad9c6a3b4c7648edb1f5a3b5a8a6c14f2149437e036914d04fa079c86f80a8a2ab1a0c3bb87830e56185a8a9c41f0a9945462d584d8a29f0f541a050dfa01a048c7688e351d92051c76780630cae0b0421e825f1d9a204c3c490f110423b7486f8ed4a29b3b44036834b0512452e82c91499da6110c7675145819200a2897c5c50421444e07e90b504bd440e8378657058243d6430881904bd433e2169039112619da861c6ff1e712ba637d830915d142e610c8323039142de1ef8fa09f5b01843758faca14b071c0e583d71f4141663348438a01b197421c45499f6e152229dc4590a751b1e03086c69fcf01cc85c4fad8c9642da7d5c1f9214923460fc8fac919f192c82c48cd8c36444a465c64b20ad230e325912e902b01a440a48c184663f9a458c3fb228922ae02b9120911b1b9c87a488b80b6436a441c3fb2185220603490ce885f0fd4217487f80d2440a43ec22b201908160fa8204843707dc10d422183ee088211ec22b047908ee115823a848308ac120420783ea081a101c1f50405101e1f98406881b0fcc206484b869a3eaa10fc1f7043d08760fb821c84b708b412d425f845a097a12ec22d04b910c61fa8430905f212c4174801909620023fbc84b0fed1fbe42587ee907f22344454839907e20e23e9c83f0fa5217e441885e8fc3220c3f047db91061f6a431c8b110c51efe46787be90cb233c432481b91a2206a413c8d1104d21ae45588c2907b230443547d7919a1f5a3dbc8cb0f6d168e44085a2903721f42d147bf90fe168a1c6c83d07190a5640d829480171efc00547b78f6e002a829c1f920a543b603190eca16701ec85950e180d243821a3c3fd068d428611890a0847f189411f506188024182837c06920dd1ef61fd87bc895f0fec257501187f64042406c07b1019055e0fe8156854308d4150420f83f2083a108c1f90421085e0fc821684af08c412b441d87f61072211c3fb084510e61fe8438860308dc180452b880214aa112c1fb0449088e0fd8222883f0fec20f441b87f6106a2b5c6650ad540861ec90209fb701f47ed4ff187f63fc28a3c06300d239028a2c4a9083d432e1ce8399068110a632483f5219610a28a1c1ab005144b60808028857717b436042618c9608b48968260856b0ad41c982ba8a8f169c26d453b808e0ff431d9043083e151c29d9110a2831b0489fc5ed0ce144f60888146a277118c1fe8563068d44e62d384d8a1e318dc8784fb387aa3eca89bc303031d44d644385d8903320fc40c5057845a403c1619056a26711fc25e5059845a0b0c3769058a2634154339512fa0e644b682a8674a11f187c324908ea25716ac2b640d18b960342894c531224f221c436c8cf10d9152639185b102aa14aa29ec5490a79449611682c904bd102e1f9840aa24708b413050f9845a192c87c4125824a0222862c6490859045e08b8028919308b486248758aaa168c43a88c91101448632590daa23f187c32286ed0ce544760988088a2373f1c85151198d221ac2849c7d3212619ca88bd0930fa544563709012a2271bd433948afa0c60212230c07b08c114e629c85b08ad70ff403d856b08711b1e116865105921a3c13088af0d8d0d661f1835891432334450511188fe16c2887c6270a5e1cd23eec8cb0fb922a646088a8a1eb0aa4311849721e9443640782ec902b0cac2a9881521c1442e36088af903220fc45750dd8c624372884c7ab0bd1441e1548497018d43762a290dc9077234441d838ca1b708b486d47e9907e1fa2882c62d0d221c0c35a442b87ea10aa881c32521c144060f58043015143fe34580a8a1fb0f4c7cd50d980d2436487050fb861228da86cd0d9103110861fd8420a1cb03f43ef885aa0a71724108484f909e233403490e4901f414c40747e591961f9287cc32504c143c61fd804d21e143de23f84daa0e7)) (q (ReplayFast.packedGroup 6 0x3f367e68330a42b037c0a5521390561ff2908c6d307ba0b4403a82d4a41f1b54168520d8a46055a905c245063147de1d991f6a4131ecc8fa52078a0e17a2902c1590635480e03a80288c1b17fc306520187a641fa1b3c3cd06ce0faa8ffc161040947f61ce82b2a3f70f4c3d783ec8b3b167424e51f9830e3e4a8fbc3cf07d947d61bd83eea3e70f4c7ec51f181b608528f7c7f30fd547b6158829b0d6147ae028915a8c1b183435851e984c60b3a8f3c62b229547960f19094a2a711948a948338d8a0c1c41951e380ae04ac04251e183b24524402808c9f4701cc7d151df826e02328eec65704bd476e8a5813120b947662f5825ea3af095c073818ca3ab01d482851d3806204c482e91aea3a304c404651cf8c96188437f8672919714bc46551cd8c7e119c45851cb8fa2226c8e4c64b0ce90826024820903223efc8a251c7815a096c8e2c0f92387067c3dd51c18f92224445551bf899212f28dec44f0ced46ee182823aa33318fc8cc51b98c520c2c042880504813cde3158f36a36f052407751b587c60d6a104c049041121d62e7851b10e946ce026841c902b115440a51b18256413a8d7c621229546b631f8053084546ae04491138fa2444a8d4c649088e00c48d3c621232d4696016904e8d2b1a5415051a38066022a8d0c6e30ced467e2d881510a55467631086450dda3b5c8a54125805a015c092519b8aca115482c519980a610828cbd093011146562af85b0a3270b2485c519188a622c28c7c5450f79392e3228e4aa31b18ac204903309120a8c7dc518b8c6211a4458516f80a245ba458c04d1161462615282eca30f18a48a551858c6245d28c1c4d10b61232632888c8a2fb194444546c5860e45f2361c6c30be21b128c0c48922ff18ac204517d8c52090286fc62b21bd04ce327802d0266413a8bdc4810d2d45e617a8342906720cc1ab51778ca2097a8bac457083d45ce02b90ed2096021a8b4c6ff088619ca8b1c83d09e9458618481d515bd457e0f39030a2b33aac204515780c244828a5c037054a40ca8a4c03d226f0c14120512d80ca0c948915121815a049c3ef511b90de168a44bc2ed112e19da76bcfef1dad444e44d8676a1f7171c89950f990aa1f0412050e59c86200a0cbc1970f6d3fe681486211ff1433e1dc85cb1f25432601f86210ce622547e98fef081240cc24482a3217538ce3258e329e6f00fc20582410a5a44da723c64b1c8d130619b8f371fb512ee25d85a7098142d632b8069058643d2856c61f22362ba2828c2cd1fab198c7f24fc7829e44b484a4f3784c6047c0e44e359e6e2ba22a0c3d7068514e62a0853881ff03fc71a4fad89121ac279cc5db0f7e221a79ac06321da0b148724f33829e3ffa346c68d0d813cc617e90789db30a7c30b4ed7912a19ba769d0c9085939062d784d898a718b488c454b8a96108a07fce4101fe09f476943478c0a1ac207fced1068e018c07f843b18a53b3637f8676868f0d1c7674ec989161efa428cae909262142755cfc70cdd3aa6722916c9d4f188c05680390552031c7ea84089d4b0f447d04ea1892240ba428c85109e9393e1ec83a29c9b1fcc2f04e4980ca43e2720c0ff0d1603fc720843b1c923ccc8ae84631e71390607f8e411da1391e86186ff1e69390621d84631c9a390472386ff1c8a19da726c679219e3cc233cd0c30dfe224433c4e4b885a1bac8644e459126390e81c906e9c67187c33a4e318b8612da441c69111050d1e23180ff81fe09f41a380ff00de41648ac8ed095d300e48ab48cb8c4e102a07fc0ff068e454c8b040ff81fe38d242ec891224520562a2842081ff03fc1a3915e8d8f187c46740ff81fe0d1c038916b11950d1e76886c7068e3904037905904fa45a21a3c0ff0d8e38cc768834722a6391486e8e31029a391c1428e4303aa205442e4347a2d239248b18071068e45ac32590c11c9e392c726832b0dd6187444e90ac8d8f1b1c13e86c700de452c768400b801603f2461c0470fcf18c420f46c791860a147658ed101fe1b1c46182850fce04bc75081471d1645d486090dd21e21a1c76c831d1cb23b540ea8ae89d433a2c14291752182437418e8ecb1cb23b640ea90fa91873b4436391488fbf0b0488946c79da203fc0388347201a45ac21c864311863b2476887df0fce011c054814721e23b5c76d8ed506561b1a461cea51d4e3a8475490c100c21bac1648eab0c3a227412f47e78fce38d242ec7771c9d1f9e7d69051118603fc76681ef03d6074413e8ecf00c63a2c72c8ecb1d920534192906f10ba1f9c0d385530eee3b6a766c0411d9e018c7688ed30c9204bc37f842d10b640e441e889309ea45b43398489216a3b3286cc3b51f2542d630c841e95470c9486c4a8f951e068c5514fada0a201c48b59059201a0d1c76883811f59232e85a805f1da63b244658ed6a16b3a9c75090b51d514146768912122e645d47684a87846600a2461ce171da22a1c82880ff03de45dc4618ecd09263b448289139205602845504ea38bd61022461c071068e403482c8345118638cc7218ea31c81230e1a288c31d963a8c7645177a2e645d6767843d1d9945ce038900d0fbf3b342248ed280171f7c0054ea59d4e11247524ead8b5612e2428c83d10a13a8e19280a1151d230e7538ea31d4a3ab4750861f00c2230a7d6cfad1d952a1e89081eb03de) (ReplayFast.packedGroup 6 0xadc0fe839b03fe46fc8818a8705a208cc4c98028950f440c4c281fd03fe07ec4b99271131a36a46a982c3058a00dc6b28cf7046604840148123251126364b989850b5e07f40ff8495092e4a044c68d9d09ae0b0c1fe8a871ac14a062d781fd03fe3444119802907fa137a4c6c1fd03fe07ec09085090a06263401486031316107c940498d87f62634940c6e71b0549c64b981fd03fe07ec66d8cdd0dce0b0c1628ccf198608cc090802907f626342848d9aa207440c9408cdaa37f1ee41ca83a1056e16bc0fe839b0b5207fc25e84bf07f600a411982d1126a34444b9910324e2336a881c2a50552354a688cd11058a0b046b34d118b5e16a42d68ceb05863fd249ac1ff03f613fc09047b9872a0e8415b85af03fa0e6c2d481ff126a34443dc82cf237e08c47fe8029097e0ff49498ccf1986334c66a8061220610fc2208cd905063282949c2a9252625ca8dfc39b072a0e8415b89350f720b3c68885af03fa16a40ff9271055246fc4b9802907f612fc949c985092e4a466ae82c119dd49c66678cc3199a0b041538972a37f0e6c1ca83a1056e24d43dc82cf1a220aa44b991bf24e24a4427f84fd11c20b8c4c5529183f20aa44998603130a125c05f88e10a06142420f898b0dea35fa938c2a912e6180c384898b0df20b8c17088e112fa13fc2818985083e125c3d48d88a37f0e541d082b71a221ee449a86030b5e16a425e84d9130a46fc6cd47b99a220e541d082b7126a16bc2d484cd097a135426681fd03fe49c415489851b3612541fd8ffd1ac2362c0148ed10cae01a4301823f083e200c21d87b8a4e313340fe81ff03f6335c37d9291199a0a9c4c28d9b07f600a430a86030c1618444c5841f0daa49c40528120a523135466a84cd19ae07f40ff81fb04623ff40148cd31b3610f450589f70daa1a2409080a508f14a2e8318088930f0f141f2498583fa07fc4c289870051366e6cd84950922334a6cdccd7092e35f2688c39507420adc49a81fd03fe359468880290462180c6cd8d81237e363c32b8cdb0462354c15281f9126600dc301928b130a107c05f843b11c2413c0528cb8a517336c1188d53054a16bc2d484bd09fe1334470812719ed46fe2d785a9251646fc20f528b88b2115c1454d9b872a0e8415b8d650462354c66d82a50b5e16a420191e7097e200c4c288910926366c94584c91b1d4a2e32b8069251534461ca83a1056e24d46b28cdb0b5e16a41fd83fd097e36046c780390cae01a46888d53054a18ac4c390330926200c6cd88912517436c2668cf69a2335941fe8d8f0cae0fec6c080390c02095c6888da1050632e40988441209d34466b283fd1b1e01a432b83fb1b0210fc30f8d112516217c216528b80d2195c0ff81fb102e226c861825f22d233dc15e8d9b1b5704f40904d1187f636041fe8d8f087e19b46b28069007232e4147813106220c4c0448d111b561f2c7e988ca926b16bc0fe85a903fe08cc01483fb07fa12fc9458cdb1b02363c01c89351aa609d413b8cb91b4204c4226928f8c92413a49ac3fb1b0200e40fc82a5130e24d405f9289a51e36841fd8d810c5600e41fe8d8f04fa32e42209288a51f23941fe8d8f07f6360421f887d1306202c05287d119720174044528b8b5216bc1fd84bf25164a12946ced710f94a2e1538992a51301748ed52879fde2254338528587fa0fec0fc92850552261c49a8497092a02fc6be8d4d1af6239413a8277196235fc22386f51306144c4c6528583fa07e46698cd5199a188c139827504ee33446508cd90066113402e86f50c9219cc44a889b1fa61f44205808b0a5a07440ec818b19894a0e66e8cdb0c360e541d082b703fa0e6c0ff8ccf05a20b0c4b982a7199a08c47fe802919a60ff466a8069087e233a4b9c1fd03fe25cc4b78028a5030a9c666527f83fe07f47fe8cd30c8a08cc93e802907fa335421f827521d6328293ec1ff03fa3ff4669802b008a013c6508cc5089a19cc44d87d124f607641398cd0a4f7022c8f1805d198649e62658cd4a4ef066c10e52758186081a939c26306d20a3a938c689051608c4014824f0c2d1aa635186a90c2d21164158844a4df16e48ff41bb837606fc0145253862a494a25bc3fb07fe12da936c3d70382089a935c5b91ec906ce0d98226a4d316e47b28fcf0bb5499e2dc8f651f9e1772932c0e3042d498e11092618ff2176a895d12b09bd497e27e90f69ecb0ebc05e82069c073d9470184411ee5023e383808ea4bb10f42258deaa4b7098c16945358a3614d2913c0a1244d49663b083d90f31495e050814aa4ab13fc81552538c7a095a928c5a1091614ca927c6e105a549361ee82d78ebe1e62169c2d707320b4a829c17d20a548fe1dc923ea4971e943af90a8a4931d7c88a52478f56490e3699242a48b098c86582d0a4870f743cd524181ba08421b8c3d30f5e0dc27e0c3cf1f810fae1bf922c86e30ec41b883eaa47f05ec107523d879e3e6291dc7250a5548e61d883eaa46f1714903523586e60faa919c7610f3148c628685c3221148be3d48fdca45b0ed41f54fcb81ba3f2a912c5c5244948ae23f84b6a4531e943699008a44f0e043438290a437121c90d46a58d561a9430b52258f6242aa911c111059d48861b283e6a43b035c90e521f852e044437083dd05a948760658028a437041405a521985ea0c6a90bc6370841))) (q (q (ReplayFast.packedGroup 6 0x227c02e8441010a22b46c280511a2a1e3c0ec8d76915b1c24456878f072a08e41cf8319150e33de1838bca950f1e246bc489f872a0aa41d082b707361e243c78d9707d2227c6b8497999e613546c548ad8df22fca44fc6f9112f0f8c5ec41b785521a241ca83a1056e07f40ff81b710463ff4027824b05021e0c446c5a90b5e12fc5f484971ade361468483091795208e04087b98f1e0a1a1acc40906af1d4404441b78f72002432c8689002600541ca83a1056e0e7c2d68277036e0d5c8aa41b7826247540db87cd099a135441e8ed11a9e1bec24a844509e90d5e3dc80090cb21a241ca83a1056e33a405683570db63f921abc131055200ac19181b70f961f3c3eb8835018e125c6a680511a0a1a741ab83590612356c3be8d568f7309dc13d8d4a8d1f125c75345f98a5e0c2c5e34009874217e415e868900560e5415b80090f72223441182a70c4a40cc4018807114e228c3478cbb008e360a347c8230c4a0a9c15e83a107361a3c37386c10d3e193c44b80471b363f7c6bd489787420e6c6508cb3026a3f7c65a488d872a0e8415b82bd0f720e6c16a85af0b52100c25f8897115a1a3c3738979194204d44468cb5113e3f7c45390ef196525e60228d2a915b32ec0228d54912f188c01581f9054e40cc40188071016229c4518853112e337465d849700862c9c543840c912f188c201868f0dce1b04446869f0c9e49e46cd47b980561ee437388971942011c0228cd32206333431182ed206622867f7881e912f1b9c15482ed103e22847f7888d047e208e4118053008e32aa411ccb1008a35323dcc5af0b52337465d82a9008e12fc6c184970e3b0264539400987420e6c2fc82d105aa0af4344802b0012440c38e86252066200c40388a710421ee417686f50dce1be46d187891b611ee61d0839b057a04dc0988cd719ba3f7c34786e70d82193c66a400987420e6c2fc82d105aa0af434481fd03fe3ff400481370262335c66e89791fbe1a3c3738cd50c9e0174360842d10be22b2004c04f03fe07f47fe82bd005607ec00487b90dce225c4bc82a905da207c41188a10fa222340428d0903a2074c0ec8d1f1ade2ef619b90b092f3334c2208978912f1b9c0ff81fd1ffa02243e587c90f9a3f4c81c882105da0aa46698cc50c46232c2048cdf1b3649fc3c18cd88f730af466e8d83055209dc6d186f5089a225a004c1ff03fa3ff400287b9177a02343e587cd1fa61f5c410800919ba441c6c1400980b20174373800905da0aa46698cd50c4619a4204880d1b352ef602c805d03fe07f47fe81fb03a22ef400481c7038a33dc19b8d0b03b235c267bc0590aca0026373868f198e347c154849700112ef668981d904e635d23dcc05d000a25e43dc8d831b22112c56ac4cb1b3925e66698cd50896132c66b47b98dce0aa4176881f11421f5c44680c71af6132c6cd471d805616bc2d485ad220633346aa81310dce0bb440f882311421f5c3e8888d1a9a0144682869d010a001402e80c722ca12542658ed08d3b07f40fd81d103b2074c6a58d1b066e07122fcc7b90bf234aa340c5d124c506de098802b0b5e16a42d681b70112017402c916508c2346a0dbc131220600ac2d785a90b5a10ec34091e3010a33a402e805922ca346c2659059036e12f4768849515a91a060ec81d71a0a346c02884611a9a11046a7465fa22e02222fcc5f90f72350c34791030dce189411f880711461a722fccbbd072a0e8415b86890f72350c88185a90b5e16b47c8802b199a32843129033100622442fc8ccf0c5f016c46445f98d1e1b9c6668625005640cc7f7889510061f941158013002a0e541cf8cf719b2197c13d8fe519a225e466983f31aa617e438e86170c5e1a0466f8319060e2f226a9c64d0c9e33848038cd492f33344666822b002600541ca839f00a218c466283170c2e0c1438e89790bf219343b38ce099ef1914339843b089a111c6698cd500a2466c82c8fdb198a331c2a7832300b2074c8054bbd977a332266dc1ff03f636aa5dec5a90b5e1a2402384bf072a0e8415b87b91a861b9c347910303fe07ec5de8625047e201c4518821111a1a7c6cd8cb91b5633ba65cc2c5024e0bb25dec04703fe07ec6a68497177a0b1404c812119d12a1e04d8d13114b058c56a47b99a8616a42d781ff03fa3ff425f8689072a0e8415b86e7009e01140ff81fd1ffa00ac12587b9055222946588d0902622a1c6ae82c30ca2016c176880f04bd2a1e0ff81fd1ffa09cc13b8d6f1afe0764322898d119a445c8e8498d87360e7c21d8447089e35ec6be8fdb20b219a440685630685229615481f9092e188c4468bbd164e2f1445282c310a61024206816b1a0e329413b844d1a1d1ee6373868f008a07fc0fe8ffd0056334c65086230f72333c13b8cd9089a191493e88cd19ae22547e98ea08f730b0c328805b2216097a344c39507420adc2d781fd073616a40ff87b9150e08c411c8ffd005212fc1fe898d19720aa49428cdd19a63354667928305a21b9c1618cd9135e0a0c3448ca10882268a65cc3fd0b5216bc25f83a103f20e6c66d8da91b02363c65c82d11aca0b0c4d480c3127132e6327803904ea09dc65c8da10262110402e80890dda445c8b6498d9a7e0e541d082b70b5216bc0ff81fd150e3ff425f8985046200a411c87b907364a14168898d24e12a1e3dc83950742) (ReplayFast.packedGroup 6 0x192402e8ed28497132466e83650c8a048c33991171b3507ce8078ca9000a07cc881824b193e335c37f910b24e2109466686210062366c3e587cd0fa23f4c41e889b0ce619143238cdd1b3e158c8b5845509aa334c27b84f5028a102c2da848b10ea2aca125cca9212e214412586ff1a7521462d785a903fe07f484b8ffd0972001431c900f223232a4881909710a21bfc68d51a19aa6347a428c1ff03fa3ff46ce8d7d0dda214284bcca9220646a4828927d1a55403e65480050dc6425c88191a1005a403c1259283a51e4142940c2cd1a91414633685af0b5216b48b291d3233a016c02b80591b22357c6788d2120a249fe19b8290a4f735ec8838d4c849700b4881866d0b5e07f42d481ff1ffa12e423c824b251e35ea125c02d0496362c324805d0cbd092e11881fd03f207fc57484931c6a21544fb8b510c921f4c014824b23a2013c61a81611a15403e0028ca9212e468493e8d2b212e001465491a124f61b8c8818d1ba4fa0ff40fe81ff04623ff4014804f10a2360c684900f005a225444d8fd30fa247440db81d11aa6346a428c3fd005a214444a889b1fa61f4493f8ae923a206dc0e88d531a45214688f88511b3949ee3719103222649ea93fc1fd03fe08c47fe8029009e34345748d089a3707f40ff8d1b1a463ff45748d1ea4f700b48e881250112074402c8d5324f549f68d791d3233a202c02b80590fa247440e88d531a4e49ee26a8ce4a343440c371910b24e233340188d9b0fa2226c8d04d9b9b3602240e8805924f149c688583fd03fa07fc11886391ffa00a4669802b009e33149388d9b036e074493ccd53198d49c63e587d11fa6226c465911f22da337c66e86470c961a446708ccf0e42419a885c1fd03fe3354885864900ba3ff466980330cbf197c8b65103826e04c466b50979952425c88191bf82623322881c0050e0e1b8c2d785a90b5a440c88591a922ca46746c851a9805a4a3a885cccd19aa441e02e91a8a207001438381fd03fe3ff48818cd319ba3354019911f00ba197a881c1ff03fa3ff437191071b0636443249102a20f00b40ff81fd1ffa1b8c3229103209e35ea881c02d22da226c3e890ef8112017469b509799520014383850906cb132c22d83a1072a0e6c1cf82d5212629f468886691fca41644068563068609cc1b282b1152e0b645385093825604c46614f918b5e135a753c069119d36c605681271e6936ae2648d7a9b53129c0474da19fe634526cdd27b1b35367e6708d5923a6467402e80571b5e365426a8cfc9b3702348e8813719ad363e0fe81f9009e062a6c0c69120cd35e66ca8d970ed6364a6bbc23104660a226b2c637150d354e0fe81fb0aca071a68ac6470ce92f9e12882b08c2707f40ff8613212d2f9631b8467150f129c20f49798e1a1aca304c1fd03fe1822452c7032231227e009801503d30e7c2d6869122a9073e0fe839b073e07ec0e381cf03d20d02446c70d094e17f2372c6e50ce11c7640280848d1304d42498a72800b001469f41b780b2074c042415b872a07e41cf8b2717ca05ac0ad8bc506ea0c5a0adc8a5164d00260568127018d00161ca83a1056e1a2400480051952056c0238d330b5216bc02384bf008601141548497036e223468681350e39223624b85a90b5e12fc1ca839f08ea13245ee8d0b087e343c3c1831f0f1e22320dbc5f908ea13245ee81b70c4734dc21f8d3c8bf3026453981351a7506de023804500861e0c0fc8b27072a16a41cf85ad063e15345e2816b17c9056e0158ca1008e01140218cd3220633340ad8cd90f0633146668cd3072a16a41cf85ad19be0c7c2a685f882b7188c37a887d10163fbc42988951d42335c2648cd5087e19243394005800a332205dc137099a335a002c0090d1200ac1ca83a1056e04c400280bb036e056c34784cd19e91a3e02e86f50c36111c324919682b701741fa8131055200ac056889f0d1e35fc02980511aa2343c115823f1006201c40587b70fb21f44062815b01091a3e09884410d1d227e37a861b088e19248498124836f00ac26481310552363437a81b70f96204440f82ed057a227c0288d0b099a33c486191e31abe074c0ec86631fca3484456c3371ae1227e2d785a9097e35ec24b844d14e62f9c2898bdc836f186c2d781fd0b5216b40ff8fd31fde08fc8b28ffd1af6125c22684088177001409882a901020024344802b072a0e8415b85af0b5212f405d81b7092a366c6cc8d8b00a63b4411591af1006202c3e884d5028a33cc02b88ad23c506de2d785a9097a04c41548081072a0e8415b81b68d43113c26a8d8c817716bc2d484bd000a04c415480810d120e541d082b7017606de0a58a728177017409884951b36366402986f523523b42002c13105520024344802b072a0e8415b85af03f216a41cf81b7047208ac312914b1006202c3e88783113e12f400283f500ba476c0428441088a35f46cf8051063e34341858b1f178a02ec0ad87b6800b16bc2d484bd0c4a452c40587d1100e1f644518803045604c4154808100560e541d082b7000a0214456814509aa362c37d84950d4122b601581f914e6291c47184951b3602ec02887b702b63432002c00500ae031c24a8978913f06dc312914b10161f4400486890056132444f91db024a01742668cf0913f1c241ca87830c4a452c40587d102620aa401583a1056e)) (q (ReplayFast.packedGroup 6 0x224420485eb111622b25dbc05b026200b40fe81ff0de20b0c4648813102e20843e882ed01120a942258d511ffa35fa598c4cb19e924d60fe81f9009e0c440f68188818b02ec0628d3c911b35fc7fe828a818b24d41d080c5072a22341588b31176d2d566678d671abe36c46754b31846207f40ff83fd1fd124d60ff81fd072a0e8444682b104620014386862d018a0e6c13b82d1126a091c014860f0d61225e016803319a52236002888d112e46fc0628005111a225c59884f907420e6c5aa82d105aa09dc26588e304f62eec3c48bf711ae34ac6648d47054a0f8c5e94bf79a66110469b4bbb872a0e6c1f34b5596aa0e541cd907e976f16bc26f4b55966224d4002870d0282269e4d38a8114de0b7454e4a8185b20b8453b49a794d6269c5404b31800a2ace38685fc934f0b9c53d49a59776304c1738c06931b364c6d690ed19f525c6327904e91af33446b88d6f1a96017431591da912f031465d8ca1000a1c341d0839b0bfa225c65682d10ca224d48ab8ca28fbf01843ef4897818a0014316870d194217f435981ff03fa1844307802911ae32ec13d8ca104ee32ac152877d112d25b681680c691af235c13d8277195e32f41ca839f19560c641528cf691af32c465e862719760e841ca839b0b520e7c2d68cad05a20b0c49a8ca300c225b40278281194a153418d88d7195d25b66568cab22963e9446448d78a5e0c245fc4897995e0e541cd8cc107d21bbc44b40c5800a1a4438380c511ae18b435948e3806200b466648d7817634f22b1c4410ac522b626a8cf4818b02ec0628d3c8ac713246c640c581760014348839507420ac406281ff03fa08c412380290d162802062c1ff03fa3ff4118839507360e7c2d684c9032e32dc32c827705021e243bb9155195a32bc1a083e91982031465f419784620e541cd839f0b5a065c2208d8d0cb209dc14087890eee45546af8d7106820fa46cb80c51b29065e118839507360e7c2d68d7f0cb209dc14087890eee45546ae8d6f06820fa46c48d87018b0c9c1f189d0817700141d081fd072a07fc05d80c5032e07cc7fe82b109ed07ce26481f3089a111c6d541f3996610fc6584197800a031434880bb074207f41ca81ff091618dc7fe82b1032e32846558cb5054a00dc8d78443100e32cc3ec84d51946002424486b8832f0e541d081ff03fa02ec2458ffd0562031421d81fb089e111c8818cd71c463b446c5822b054a46bc26a916b1006202c0a28cf30aca1f444718a5b015a015c691819723c5031605d81fd03fe03140f98ffd0917122c226844f1af9122e65a8449196107ce06280bb03fe07ec0f98ca1197632ac65a86ed054a46bc09a8807104232e41768ca3057a092e0a5812083e707f40ff844d089e111c8818d7d19ae388c6ce8ed11b160fec37682a5235e201c40588210fa20bb41618d610466466c0148d2300a206dc68640c5817610ec00283a1072a092c158848b089a111c0628ccd19a633540188637094e47ac20d84cb198a150c8498cc319be015c8dc81d103a649e2062c3651a86132c06286ed1a9a07cc67740c58dda132c1ca839f0c6e2f9425380510836150c18f80c51a0a338c0f9c2a5235e228465c40c58dda0e841cd84cb05aa04c401681f9018a0a9467480ad00ae0b1443a80c317ee158c0b081f290eb29242848b308ac7030c0ae89a5134e1eea062c6ed026200b42b187d71fde46bc67480ad00ae0b14062896d12e22edc0ae87ba8ac704c401687cb103e06dc65c82ed19ca466c68843658b5e16a42d6916506ca3642245c24b194232ec65583658dda19143109287235d092e05d83a103fa0e6c0ff8ffd0496328465d8cb10dda10fc65984cb19460b5409382c503fe07f411883fd005207e41b28a811662091c5df80c309fe30621b2c1ff03fa08c41fe802903f2142427e8a4914fe091c0618a6a849707fc0fe8ffd07420e6c226844719a6360c6bd81310c8a132c16a8cef015a015c3ef8d5d04e626320f9c7cb010902ee65481f306ca02ec01681310496158c947848a8ac7092c65481f306ca02ec0ff81fd1ffa08c480783fd0052013c09883a10736132c7ef85630f921f4444887e51136116c43a8cf900ae22ac6b3866920b220342a7885090eb1bb488f8c13058a33ba428ccf91a26349c455814d03a6359c0d383231fc9186602b8059101a33922b1c02d23a2049404481d100b2354c672448b826200b40ff81fd1ffa07ec6c88d7b223e187c44a889b1fa61f4420591d1011214b40e8805b00b2363c6af8d211a1607140ec88ac849732a40f98365017604c401681ff03fa3ff400286390462403c0fc8691049636ac1f9861f099a132467880ad00ae04943e58fd30fae102c204852d09121ad41518247048a031401481911a16057c0b588d70f75092e65481f306ca02ec09891a8817707fc0fe8ffd19a6092c05d8cdc849707fc0fe8ffd19a600cc30f86ed0c8a447c125889319aa40e487540bb806602ea1b2c1f319520d94376848b199a337401880bb8992335405d928e89ef18dc6d440bb8176424a245c3650dda07cc654802d02624a0c2648d4286cb07cc8078ca9000a122c016813109ee41441ca83a1056207e4264845b06ca2d545f080c309fe320227bc64900ba441c04487d1113619cc8b686190c3a35346ab8467094e150c20d448b999a1884018824b19aa) (q (ReplayFast.packedGroup 6 0x1c762d7842509b21c74212839507421d441588d3b010e00142d785a9130a3e444fa89f709722604221843d1afd260609a81f913022d4604f809914a32a8452880c314e1260609a81fd03fe260401449f7826a07f40ff8047005227dc4c0c98116a20a9405288e096a304d40ff81fb1aa21bfc05281210daa23ea4c0c981164b0a9469549f7872a0e7c21d8443242e35442a18545054a3694687831f061625da4fac0050d220e541d08751056218b44564985884a16bc6678ccd130a33640af84d6930b110c47bce45239d1eee30886b88e3b0e541d08751056234ec00285af0b520fec300860f09721ad4371871d19a6333c21e8657216a33748828ea919b11c763dd860f072a0e843a882b1000a18042d785a907f612e435a8d3b010e0e6c907871c903f0a946a6471d87f607fc0fd81211a66124c21e871c8f7716bc21284d88ea334ec0ff81fd1ffa16bc2d484b90462021c0228029082633240ff81fd046201140148ffd1a6604d4249843d11ee1c7605289f688270ff469b424b84620114014419787420e6c0ff81fb02421354168415b85621ad2062c4251f2102ee38e91ba810f03140ad8cb50496362c02e87512206335c05d80870b5e135c0cb90e31ac209dc40f8ed0832f0314125815b1b1632d405d8087000a0e840fe839503fe11040af8d7d1ffa0ac20adc0050176031412580870b5e0e840fe839503fe056c244841322061d4426b8691220a0ac47fe819704ee1eec2498d7b111b438c6ae47bb99aa438c667475183fa07fc4718ffd112d104e0ad8489017603141258087000a16bc1d081fd072a07fc650849319623ff415887ba82b7001405d80c50496021c31685af03fa16a40ff815b082632ac7fe84b9114a3e42209c24b018a16bc26b8395074208e4158800501760314125808702bf18b44fa415b800a02ec062824b010e18b41d081fd072a07fc0ad8445089635ec7fe82b102be27d46c8415f8b5e426a0adc0c5220602ec125808702b6335402e81fd03fe057c6668ffd112e334c15dc0890f963f4c873840882bf0174002862d07420e5411c8031056202243e6883d080e27d466e415b817603141258087000a16bc1d083950b5200b43a8823905760ac40ad84b91af644140998d8282b703140af8751072a0e8411c82b12206092c592898517ba0144209815b111a342a592c3fb072a0e8411c82b1018a440c0fe81ff164a00a40a588e0964b0e541d08239056200b40629103049607e40288411082e2c945ef888d1a16058c0b5808d100a08ea446c02d00ba207a3a8c0c50176092c04380050b5e0e841ca85a90b5a1d4415891650c5a04cc5a84751805a031488180bb0496021c0fe81ff1ffa1d446bd82770502357c6b8805b01121f2c3e487cd1fa6224441e840920e6189c6bc870109e91d46062802d22060174826805d018a07fc0fe8ffd005a440c05d824b010e02243e58fd304ee41bc2168ea31ab9101e37884f482bf057c3e48891054a0a8c06280050176092c043862d080e1d44099888d16a335544fac691115b1c0c359488d854616bc0fe85a903fe3ff425c87bba20a135a3a8c2a5054616bc0fe85a903fe353c7fe84b9220a364446482771abd101e06280bb0496101c043415f854a031405d824b010e057c203c05d00b6357c13b8d4e82bf00b406291030111021e2d781fd03f216a40ff8cd9196e36646c6802d220611141fa805d111a021c1528d5104623ff425c84791afe2d444fa89f7017200a40278d0f02be1f2c044415f9fa61eec0af8406810f336465b8d991b1a440c446805d088a00b42d781fd03f216a40ff88ad1aa208c47fe84b908f235fc5a88bdd13ee00a402782511a1e30d40b0816b010e1d4420348ad80ba1114016881e911b0174222802d03fa07fc2498d7f1ffa354440fd0e723b5092e05d824b1a790aee22588ac8497092c00283a1072a18b415d86910e0609dc15886b2903b0e6c3cd4785856217f215dc39b200e1e72125c0c5074207f41cd81ff111a092c6508cb5195a04d43c282d119760b0c32886f1176e3ff46558037054a0bb440f881d1fde229c15d9032976f32b465a8ca10b5e0e6c2d4839f097232c4249900708c232fc1a48ca7065630023c2c24b1942031465a8135111a0ff45db8bf9206d1af6316839f0b5a1a4430b87850ef21caa125c0c522062234002862d0b5e16a41258ccf00b61af45e984b9112e02243e488911192229466e4bd38d7a092c667805b018a440c0fe81ff1ffa2fe44718cdd10bb022483188c88d7b092c66780c519ae440c44681fd03fe112c6698ffd17f2437423088e319ba331466381d3115d092e0629103111a0ff40fe81ff005a2f4c7fe824b1a9243742308d071a3a01640e991b90f0635a2125c0c522060ff44468bd317f200b402d824b0d7a401c23080851b5e349c3e48655065621725fcc395074207fc0fe8ffd05622234062800507361c0c26a8145059e0a1c1be89a68d7b43742308d1303a6349a125c3a103fe03142d7839b03f61af41254bd3818a16bc1d0839b0b5207fc0fd84b9176e092e168824b09b52eee6be8d4d0de24622457c05b115e23225dbc0050c5a0e840fe839503fe1a4438186b50562091c1188028915b479c7e490de911b031405d81fd03fe336465b8d991ac622345db8da300b604c40168493089602243e587c91fa6) (ReplayFast.packedGroup 6 0x7fc12540f9845a1f74448825f04b603e42fa819f0f6d207e1608a7e8d431114350465f8916197c6be480f9b3a23246b047859f3e0f92387c1fd03f24342309c5af09b5123e8d7826191420bb205cd1171199027e38684d681330b0c88688c8811f123c40d4087910a176201cc0051992049c0988ce700d632a2002c005010e02643448039087611dc22f808f013e09d46648d331a7a34dc69781270c3e3a9c67384cd1a85027e0478087013200e423b843b1992203c09384cd19cd023e0438039014a027c1d081fd072a07fc047802904620ac44c288e0811f0264043803908be001434480a7014a11dc21d83a1072a07e446d88df199234cc69e8d370c3e023c158870f01862392047c395073609d413f8d2f07ce34c403488ef06a2098201cc005010e026434483a1072a0e6c04780390562092412382450d4e08c4141827f0c12184c30b83fd01720f9c2fc81fd03fe23c44df89e31a6202841a9891e8173001404380990d120e541d080390562091c30482490462184c04786a70c2e0ff413f82830d5a0e6c1f385f913f60bac4f14039811e001404380990d1207f41cd81ff007208c431c804504ea0a0c12b802907fa02e47cd85f913c60b944c140b987fa1a240fe81ff017217e447840b987420e6c09e851119ce0b3c7cd85f91a5e0b044d24039800a021c04c86891a66021c04c80050d12023c664878509120e841cd80391a560a948f388070fb2002405c478589121c3e6958d330c4700fc3158bd323cd02e66738cdb099a132c168827d0c45023e04c8005072a0e8404380b9008a0ac4387808f0d120e6c6648d430f0a0b5416884cb04fa17e44074785808a34ac1528cdb19ce049c1628a6a8e1f0014043809901720114316870f0e0e1e14407cd3d199234ac8ce8d428f0b0264002870f0e0e0e5404380b9008a18b41d082b10d120e6c2fc84cb1fbe33246958d4319ce0a9409382c510a51c3e00283950742021c05c80450f0902e60fe81ff0172056e3008603005102e6002808701320e840fe839503fe24dc014860f01721c34141815a817333240ff81fd126e00a430783fd000a021c04c8689072a0e6c05c808f0d6a1c3c407827904ea0fa449c881f13020a946a88d4b1ab610fc1f189e292731c744bf480f874207e41cd82d119b6344449c8973018626a205cccc903fe07f449b802907fa001404380990d1216bc1d0839507360a8c158827504fe268c4078d7b1aba192403480b90d123574266912119dd268e1fe8d631b1a195c03489a3099a448467a49a387fa16bc1d0839b0171203e1fe83a1073627d41688cdb1a22268c21f8d5f19e2364486186ed101e32e24fac3fd07420e6c38384cd059e27d421f8d5f19e2192c8ab49f5872a0e6c4fd89a305c20f9c4f14937800a02641d08395073608c430882b10d6a023c387879a8d1318dc023846b150d17e63118d3281730b4466d84de8133021c05c8689013209f46cc4099810e02e411989f70d1235f430f8cd7000a27d434885af0b5212e41d081fd072a07fc13c8275056224dc768914b1fde225404c802907fa18046c586b5087e1924371916c81333b446b9839503f20e7c02180991a1a0c5c2fc8305163e02fc53646898b5e16a404380b9046627dc25c83a103fa0e540fc839f03fe332409a827d04f209d41588bbb07fa00a40218099013e026c18b8a510d12112440f8d09148e28d40b08a6c8d1335fc6a882a50d112eee5dd8d7f1aa236342498039054a18ac819843d17a73f242044bbb8b5e16a42d686ff164a2eec5748e3510aa19243e091af22c92eee6bd8d4d0c922ede8d786211dad2c9622184491af527d604380b9046627dc0fe81f913ea09e413a8bbb164a333466c8cdd19a6334401f86210892447c44a8fd31fde102c12090290a5a0c0c662804303212c9604380b9046627dc4fa827517760e541d082b10b5e16a425c84d7026a09d411989f70b5e07f40fc81ff03f60ff40148099013e294426d8121057a2edc344844916492eee66b8d7d1b3a366476891e70c8a1bb430f9286976f35fc6a68d83177622848d74b5187fa135a592c2a51aa127d6043827d017124de66b82a51da1207e40f8cd28ea3058c680471d9a8e0f8c69840b9810e0e841ca839b03fe07ec3a882b1017224dc38e82d10242048c4298985964a3322429ca6b12e51c7605c871d10a526062d785a90b5a33541529164926f02e438e88531a5e0b0c6a1485389aa34da05cc39507421d441588d3b010e00144c080b91a22057c20982a5115a46bc4058853126e2ba49484937931e27da456ccf50582358a209cd49058233a205ccd3b130204d41cd83a1059e0e543a882b1000a16bc0fc84130c0618444b78937054a02e46a48ce900c2136c07e87e1102e22b46a490c31aa1104e69d8981026a0e6c1d082cf0e3a0e543a882b1010e00142d781fd0b5207fc4fb84b913ea104c014898514d60a946a684491aa129ae04c8a6a930b16bc4c249f783fa07fc1fd8047005127d669d8981026a0e8438e83950ea20ac404385af03fa07e42d481ff0972104c5a88028930b441426d498187421c741ca8751056234ec04380050b5e07f42d481ff19aa333c66183fd09b6261401480470972334c4c091051c8e33624c2cd3b07360e841678ccf198604bc160814711cd26062d785a90972334c882844919b1))))) (q (q (q (ReplayFast.packedGroup 6 0x35c947842c885f12242178312885b34fc0fc81ff1b1612b44c2813b01e233c415182ad00ae353c044880510f9049606b8137024a1f2c8774125826e34fc2d781f90b5216b40ff8fd31fde0494699902f091203c415182ad10fa4a3c8b24125826e34fc2d781f90b5216b40ff86370966108c078854305460ab443e91651aae0174324861d0112445c8b440d79a7e1a44006804d0096035c092848901b210b47e9842f1af60c4c6a686a1826e1bfc88340d78096003415180d7085a3fbc43e8d2a885b10b442c90c51a6d10b60ff81fb00ba016c02b8d5f19e20b3409041258096012402681f903f603bc09181250f960224046805d00b601640e88d7b1a16353c6af8d210c3e47845de8d70824b34fc7f781251a1249ec6a686e30c42090435a830b0c6a3612092cfd30c3e4a3c6858d4f23c2232c6b887871b2503e63e0887c800701fc00181231a7e07e409b80f900ba19240928d9d095a2614077802b00960a8c6aa887d207610b2092c6491a7e07e43768125062641ec077802b009a012c1518d4d0c424a32092c64900ba423488f40f99a7e07e46c88d8b095a261447280ef0056012c6bd82a31a9e447c7f9887c800701fc0fe81f903f603e41198003251e364432286ed024a447c30f889511363f4c3e8840b01120234296805500b2074469081c5066e35c40ec90d71a15049669f81fd03fe35ec1fd804d0052049402a91a689ef0a8c0784365855a3b42189c4ad096635f2001c2331a7e07f40fc81ff000200ac0018033006200bc13586ed024a3cd4099807500520fec93d8d09055a494c0788d85095a18747258d7c824b16bc0fc85a90b5a07fc8b281251af509ae0fc81ff1b0604946aa413383f207fc6778ce9024b12cc07dc2ad01e103e607c8d430c96016c82b40f980fe020469f81f903fe357c6b3805d0dda441c6a48639055a012c147825701e20c4c2568d691ac21874725407f9a7e001401c800d00aa03e403f807501f604941358ccf1abe359c0168133011235843e8889b17ca24da135c00500fe01d407d8d3f01f204941b2807300aa00e432584f7005a3354663826b19ba3a9c832861d19a21dc466f44f7800a015401c80890f92224485c82c30c9600e48278d9086cb001402a803919b2358c6d1802d10b90496002800d06ca049427b8d8c824b111c42b40fb80fe1334002807f00ea03e401c86a101f6363466c8d63005a438a07dc0f900fe04943508d3f0d22001402a803901f61924827842d112e00b442d863719ae20f437f8fad09e903ee07c800500aa00e46c586ff01f51a863508d99088e362a135ccd9198e333c670844711010496092802d1991049601c800500aa03e403f80750dc634fc38380fb001a220c27b90e31ac503ee6c68cd51b1600b422791aa80ff03e40028055003a00e469f85af04d618e403f8d8d19e233540568857024a1f2444887dd2186357c03c8d2101f603f41628d910d22419c13487670d2201542d785ad09b21d94358856d09fe13e45474857889e362c21d844d134635ea03fc00500aa00e403f84470c92469432484471986215c4d248838c92111c01c904e885f187c204407f800a015400680391a7e336467a802d09ee02243e4889100fe349403c8d630cae222a03fcd3f19ea3364002800d09ee36c46d186910072015401680890f921f7481c80ad04d618e407c801d010216bc0ca842f00fe369c83387650ecf1c1c26c47658d2216bc35884d909f21d9c3b284ff151e03ea135c0f9000a015401c8d3f11c60d9404487cb1fde09ac6c6898110fa353a135c03911c634fc07c8365251e0014040828b04d601e401c805511c634fc07c836501121f2481c87cb1fde006c6a88cd919ea34948f391db1b6210bc6bf86291b46369c4418da486cb41a4002800d06ca111c27bc935088a36621b2cd8d19aa113c2268d8b1af613dc1b24935888e11045f28d7e915b33a48768d5481f30014040807d01f20a2a363c4531ac903e6002807700fa01ec02a8039010234fc14780f9099224d445689a919f233d467586c719dd26a64d287c90fa2224444d8937115645f46d149379ac6359c88f8d5c926b114c4d148ad9a7e10ec4d18897126e22b42268d5d1a3e24d44558d09102e1f440db48ad926e225c66c8d251ac622b44d4493799ea113467740f98102001403e828f00ee01ec02a800d007224dc07c8cf5089e33ca07cc43b010234fc4df844f0916348c66b8d61242e00b405682c10a8a03e468687c9036d26fe66c8d251ac622b401689a9815a03e43e48935036e343a49bc07700f601f402a89a919b2349467a8d63115a24da4d4c05500fa01ec03b88f10b5e26a426d48f199e6348c66b8d61134a00b405682c111e126a600d8d3f0d2218e400e86610c2e01dc03d807d00aa1bfc4d48ceb19ca330c325802d01121f243e88891113642fc3398cfd0c3a1c8467d49a980fa26943e48891218634ba4d2c1251991268e2538ff08e1f01443874985895a41ea4c1c1390009056e0fe81ff02b525fe0fe81ff0c1e1844014497380d6390249cc5af147e001249bc02d024a02b4478c0f90f91096e16081d7064a478c831825a91df29b40618a8891cb0134254907a91bf1104216484f909e45fa466c1fd03fe08cc03e8028914318ac01f8853a0ba40ca2fac1d70119092e02d8088845b112471a419f83fa) (ReplayFast.packedGroup 6 0x41c227bc0ad2389122e00280031a7e11cc0628d3f00060014239805d007202243e48891005610b424584f700ba02243e4903904ee22b43e58fef084a09ec46b86c50f06263227bc42516aa34448ee448b80ba00e404487c91122001403a8d43119234ba239c01b003a18b4348865908b7185c1cd839f0b5a1d5c3cc877d0e5510be2048fc9206510b62348d64867b1e3c156828683e7122427b407f857a0d92015c00d000a012c024804d0056000c03f833d03e610b4217827b08b60174245856303b2186404584730f9240e445646199b0633bc09591728ac7003400280490056344c30c8970891735d4676864f236111ce07c81d9217a202a22dcd7b1a16353c6788d710c5604ac8f0442f9a7e000c03f833d03e610b40068005009601242d784d7072a0e7c0ff81fb0e1a12b409d84730f06145c090878f0f120c7c2c882631a8e34c46a186ef15f510b60068005009a2fda0f9cd3f000600340f98004867b0cf400143658cae43d219ec00d000a012c411426b84d611042258d8a84d735ec2228d7c83e718b434887030d620394359407f800601fc69f41338c56478207cc62b2291035e06b8a3702c6292a06bc16b02ca28c203fc65d001a0e6c803889f0f39000e0408d3f074207e41cd807f000610ec87880d7088e113c226848b062635ec07c800d0056012402581f31a1235346c184cb05aa18843768cef00ae04ac16288750266021445787cb0f9235747f787e50cd241647ed8241101a153c191815d034e347a099c1d103a6468207cc3fd1a7e07e40ff88cd130a03c46ae813b05460ab43258cef1a9a222c0188fa510f9035e001807f1a7e10ec878808103f207fc6bf8441089636346cc83fd095a035c466826a81af112c6cc84411b1a00cc21d83a10736003402480d70ac6343c6d184cb19ea0b5402b80f9010a22bc3e48d630fca19a482c8fdb101a153c191900b1a4903e60e881d31aa6349206bc13702562cc46cc40039a7a01fc0408d3f03f207fc00183fd01f204cc0158033006200bc466831301ae03c433c8364826703e4001807f02660cf438383fd084a23340268dab1af90cf603f800301f204cc1fe833d119a0134024804b1afa360c37686350256132c677433d80fe000c07c8133067a34fc0fe81ff085a3ff433c8ed11b3a3584310842e885b3574216805b19de04ac22d80888cf318dc8c8445b9a22116a19ecd3f0626003402a807d00ee41ec33c81230d8e02246ae91c119dd04ce07c800300fe34fc0fc81ff08060cf4099800d00aa01dc33c84ad09922614078812305460ab404488a10826116a33cc6791ac104ce19e80f9000604cc383c4c91ac2016c26484d50cf333cc095928b115504ce19e861f080603e4001807f085a3444099805708b6197e095808888b71f243e88891113642e449b413399d604cc217c05b119d10b604080f5032e04cc091813b0c8a1bb46b0805b0cbd0cf607c800307fa01fc466804908b604ac19e8d0d0996338a19ec70702460ff4466804b0cd201f430f8d3f03f204ac099842d0c8a1bb444a889b10d23f4c7f787d10cf210bc04580ef067a0a8c265887d1da11c1e26a84c90d3b04ac67946198256338a22dc00307fa233403f80490096187c34e80f9010234fc0fc86190f961f247e98fef11221f94217845b09aa1324768887d054646da22dc3fd119a012c024808107420e6c38382d51fb60a4419b8669067a01f488f8d9d10a2116c2a790588e0f03d4216461987fa2334024804b0c3e1a74334808900ae0cf426a842da23e04ca19ec0570c3233ca099c5af0b5216b456a8ff481f3000c03f80f902660134024804b085a04dc37f833d09aa18d430f86770d3b003444a889b1fa63fbc3e8840b0112023402c81d10cf2354c67f46798e0e1a7231ac1fb1a9a34243108d830c8a19cc44a889b1fde1f44814808d036e35bc0e88bbd1a3d0cf637f804d026e012c02483fd1a7e0cf46a68d0919de188402b80890f961f447f7889b048219cc18586470c8a36146c386351b050cf637f81370096012427083fd010234fc0fc833d205e12240a480ef05461c843e587d11fde226c43e911f22da341432388cb0cf11c86044805719cd0cf60fd88551fa61f4c44a8089011a45b402b805903a2191c6728cfd067a42c2383c165048119e66aa8d591aae18d634887210c6a419a216c1370266003407c8003085a0224046805b00b207446a98d1c885b01fc099804b0092013400980f900061f4444d842d0cf21f4444d87cb1fa60ff469f8d5d126e341c37f86910cc2232c8b68d690c8e18d46b587210c2d19e63e8889b239d10b66a68d490c3e1bfc3258672826703e400183fd00fe34fc0fe81ff119a10b424484b3026e19e438380890f961f247e98891205e35346ae8231115600a403b81328e0f07f40ff805500b600a41188d488cf3000c1fe88cd010208e4145442d80060ff4466807f010234fc0fc81ff04d703c4156828a81f3000c1fe807f010234fc0fc81ff000200ac0198031005e233409b86ff01ae12cc07882a3055a352404c826b0cf2135409940d79a9a342431c82ad04ae0c44147400380fe34fc00180d7005600cc018802f01f204962598d3281f307e40ff80f1055a353468286370a8a108a06bcd3f03f207fc06b8125085a048c075898501d210bc15182ad10aa03e4768442d824a)) (q (ReplayFast.packedGroup 6 0x152a0f9d15308ca18c4821819f118507a601f862b0815073e318845722ea01f4210900d033f171c23f851e832f01b40a781e3039503ee03d856b01f50496185824081f715940e7409fa262097a04bc4f90d6d01fe0358982800b18ac01f809e8007000c07d81e900e2118c3048439000a15fc054400581f6000c038846307fa07a446681ff03fa00a40cf80051a7e43c409286090872159489d839f07360d2403f897f02b616bc09c84db1a7a1c0c0af809381be1ac203fc1e90cda00e46998d3b03f60284224895b13a624740cc8d168073451c0544003800632a4049807f1a7e07a401c8097000a43c416681f3000a34fc2d784d709b2044436a82bb032d0b360fd85af03fe13644c1812083e72c946c5843f1af9025e4b9803983d201fc0f98d3f07420e6c344812500720014037806b059e025c0358ce6812f01bc2fc8d2f0582024453e409383e634f203fc1f30b5e10ec04b80fb08de11d40f480931b1a0b3403f8d6309b216bc4c1864f09ad01fe16681ff03f601a48ae8cf5130601fc09042cd80de01ac6b1915d19e907a600680410009024e0f4809306250aee0fc81ff0599024e04982bb00090c4e69f81f903fe24e4166c2ad01d107a649c843b0b5e0aec824819783f207fc075848901d20a8c2d781fd0b5216b40fd8325005207a430f831322ca3b4432491690dfe224c47e8197210e390c94084d683d316bc0fd8d7b1afa353432486ff0c4219cc47e889303d2390c8438d5d059a135a192c1fb0466390484382bd067a18841898d7b064a357219ec5af0b5216b48b28d49064b01a41b24313807e10ba15dc5af04d5027e465830b21f1025e0018ca908ea027c04b8004813f34fc2d78041013e09ae09c84d883e70e6c3bb87890f3107a66be812f19dd065e768812f19d1049609f898481f7000c65440c5807e18ac819409f83f207fc074802b8d5a03aa001cd3f0b5e000c06280fb03d2027c69f802b018a03ec001812503d218b42d7819700ea137a0cbc43b000a25fc0cb41e9887618b4348870308e600140cbc6b121e212b413541259a7e000c040812508e6057c19e8004824b03ec7c88d3f0056031407d8003085a2fda01cc123130a00e207dc00307fa00ac46680fb000a01dc69f839b07420b3c0f48d11007202041ca839b0f121e3c1f481410e3a29ea07dc3fd00562334001808103fa07fc07d8077005208c43dc40fb9a7e000c1cd80fb03d21e24803879881f716bc26d8d3f07fa00ac4668003010207e40ff84ad067a03c2062c02b1a7e000c1d081fd03f20e6c0ff81250e1a10b407d80c507fa233422e84cb059e1324688899f182600a402a807b032e12b44c280f102460a8c1568618832f0e6c1d082cf1a2226744d0839f007202243e587c911221f740cb88c90dde333c6758d1d1ada13dc3c5833f17fd065e2d785a90b5a33746b38ff5238e349a092c125018b031469b4125824a00ac0018d3f07fa233487983570576065c09183131a660ff446681ff03fa00a411881f3006602243e488911192135419241f383e63572189c05b1a5d0aee1fe802b119a0aec02d805719d50aee1cd83fd005623341d082cf0c6a07fc0fe8357005208c44bf8125000634fc87982bb0e060c4c6778d5d05821a2c4cf43138462000c69f90f307fa00ac466803301121f2c3e48fd3112207cc189848922fe102420991d88627000c69f862d0d6107ce0fc81ff1a920c4c0f988a086af04940018d3f21e60ff401588cd03f207fc02a807b00ee18d40f48d1105760ab414080f10912101c01980890f961f247e98891114e102440783570bd61df412f8d6d1ace17b438086c0880f347c6ae8d831ade19448324357806610242f5862704be35a20f4c01b0cba0ff40f442bb8c6a0c9415d8d7d101e00cc945432583f207fc6aa8d830062228404482a30f9603c47e99180857707e40ff86f105760a8c0788489062623248b18812862735246ae803106ae45fa15dc0991a9222846ae4125862600ac062800500720aec09280551a7e000c3168cd5005a02243e488911c8201d46af88c9114a3642189c02b018a001401c82bb024a015400e8d3f000618b404083a107361974466807b00ee45d41678145112e02243e5845b0626333c6638cc304b63342189c39f07360cfc0fd83131aba347467583f3092602b447a8a6523862a42189c4070626347c1928ce488b7001400d801d1a7e1af430944079ade33b4192c493103d0c4e1cd839f06960c9412d833f19de124c54842bb80aa00746c588cd00f601dc47841258912001400d801d007200ac69f80030c5a02041d0839b0576049432e88cd00ee0b3c0a28a7d1a221a4422d4125800a015401c80c5000634fc66a8473005a02243e6883d02490aee81b846d000504962038d90818b000c062802d005e049444b90dd1989049606280311a5634fc01580c5006607e40ff82ad024a03c207dc031006607e40ff842d112e353425680fa818b017401580031a7e07e40ff848b0576031421684ad130a04ec078812305460ab404487c9207222b44508cef21da360a062c0c50577122c2128d3f000618b434887030d621acc24484ad09660a8c15680df05761adc3278679026e358442783128cf30174450888c8c9f07fc0fd82cd00ea048231ac1370d390aee02e8ed11a9a04dc15d46199a6622846954563803a) (ReplayFast.packedGroup 6 0x1d1c4254d6f8ed244526b6c19b03b933061ec8cc09ad71e7c84147678c120e743b34d6987b21d846b3c7a90f3134be69787f49acb2fc46b082e518f9358e3d28cd085970bec3b340b1859602c26b0c7a92105357e13682ce9abb0bf46adc73b20f135661d685bd02d608126abc3c107c923c61e488f09aab1fcc1024d538346174c1989213043d0fa61e783e88e7f1cfc30b47398042004c075404b8096012418b47338e7217bc3994d51801a062a6a7c017001a03b26a6d0b120611c7608f871d08fe1b8488a8d4b89b633b427c856a99f7047c67d4981846a08cc16846db85ea1d0439e826e8d2b1b6c4c040b181621a525a8c5cb07722d426a4c5270b61350e3fe8d2f8fda0772504c72d02b214d2503ca07141200a256ac74315a918f618b863d0635060e1dc8183063a012c10747ff8ffe0e32693c289052201bc7f2497f8f3e25fa692c4fd21f5348e03981c48cb70f4c32d4d218f52334268fc5a10ab134761e98f989a37421c006909e9a2b124443a4d1387a61eb41f44d118d0e1c6a32dc7ad1949196632c865a9a1f3ef41f24d0d8a2e3c62685c51b0c6b174c31a41e1a3de0782682c5bd1a0934260d782249a0f16f41d48d0582c6081267fc015004e062a67ec0cf016933ee36a82d28eb314943ac873d151d1a5e35286970c2d33e621f8dfc99ef0bd419f4cf582c606746dc402b80560ac2679c22700e63e82678c3b7030603841074cef8236088a676c47f09bd196e32d879c99d70e741584ce9808202a2672c4d51e19338e00781208f3714ac2d8442d891610b43cd4ce1904e1fc2659c22719663e8266fc2f50ec20d0266ec06d0395336e12984f699b30f3c7cd427185220a24037827099af01bc7ea4cd585d63272669c8c105191b661ee86d899a31d842f64ccf880614ca666c19906611406368850094cb039c53249838b92260a664c6d117b932fe1ec8769197d331e2e59132998b1e946524cc387820d441f248c187be2302660c7690f3932fe368879c997b475426b4cbb81020a4265bc743063906063a18181063932d605b8a65848a0ad236cc6df0db22992659c1ab023532c616f8c22995f1d04126831c995b1ab415a433d81e61b2419e4cab848a0c7248ec47f097e24748cc4ca78e8e42a2652c6d10f35328e07a925e99431b441c34c9f9fba1dcc88a4c35846e29f2609c6d301e52a1e3708a86980f16cc7d74c01876e094c3a0831897ff06bc8a14bf98f3e48ca528c0e714a12f7e129874106392f763d2900897a71a1c3894bbd8356483208dc11b21392eee3d290a896ab1a1c1228288823b0f2c1104117823a045a08cc1fd05ee3ec2089c11902250946128817f06392d460c19264926f03dc1e589369663421c0068fb8964b17247db4afb82ea060c0144a6b87b20bd434287a5202a40243b08a6b20421b2436685ed06820d0c2c9856320ce009c0e341b183621c7256ac3b92111230646080751f412a461ce83930631044e08980288ccf089c33381ca951f0be43954a8787ba047c7f04a818ebe404a34bc4850d2d29f617b802894d71d043c84a65876e3ec47df82f90c2d29462e58216947f14642ac49f59f2627d410a4a319f7e3b641d1432584b20c924fac04901d9274e10a8f9300923ee24dfc7a50b5d0c7e17c83a285730ae418f49a987fe2d424d2c785203d26860268422933f007c0e5499d80d608924c6c79f1fb926161ef879c9307061c10b49818dbe185a3b8c5c90ee125fe3b090a892e71e947ee495b853645ea49cc761222924de2e98220926b13e4811491d89f244ca47ac6d30e2921561dc885491e3068c2e9821e8ec70d44779426f8c2e1b3c137834085730e7415c46cf8eb61d8c30b46cb8d961b3c30b454185ea1502280c5010e312396122829091c701248eb48df807646e212dc05b04b5166e2cd925091af110c85648cd8c9245a2465c4491c8d230e21f908e915f016c83240d1801e0342383c47f0e0d0fb61e883ec909f173c7da41cf909e073a456c61d1a290496314812491570b7c54048a580ba237a44fc5d324ed06de01781b6912f0eb48ff488d876e482a441c03b2375220602d9192852b018486d422f845e0a52418c1d510611ee61d787b888e7170c2394875807e45fa434c06923b9217603d8d5290b701b48f24857877647c242ac5c923f12056028881490a301ec8cd43358c720cd215dc63b0575213e1fe88cc904711c4461481f80fa4162407c053214120361ee86df04ce3f0a3f2c5b709d217723dcc5bf24e91dc67c98215015e05da0c2c185042d1d9e13190988ecb11fc27d84da8e4316f47b244078b7e101a38ec3db023e088a383d17109711b1e06d923e8d8322142ed46bd81ba414a34ec1990bbd1a2e3b083428cf3173c2dc85da8c9f1b4c3d280f28c6b405c10f46198ba6066c10f4613821e3e82304c3d523d117b61ef87988b5f1b4407945ad85a20b54057920289ef0edc27b454b876e0ddc12284f7a3fa482a245c6dd0eba1e52239c47f09f612f2232c75f0f290e1e1c384da88b7014429e9216885f172c10a442d8dae185a209c3d318d9102e27e9132880f02fc1034387a10e01dc26b43658d0e1c521abc3dd0da61e5a1a4c75d21d10cf61ef80f30f321b34874433580960ab412b433388fe16c425284da864b0cd41c383328627016c85c42cd9fa63fbc79b42bb80a2))) (q (q (ReplayFast.packedGroup 6 0x45fe1fd8f011a6645ca8bec3fd07f645f477a84431df145f621e84491e0945ee1fe83fb1e0210f47864cf9889a33e24a8c99712a21ea447882d713550dce1d88372a143428469d91731e3145d66998fb6a2e717947db516d87fa0ffc8b651718fea21bc299516d821e136224ac4951df545a636884d6a143179c6a385e31f6d369e76890a10d8900f601e862b1b4e1032755cae908923aaa8b2c057025a113c044515780b2455a429c05d0062214a8b1c6210ce5455e01881d70115188e24986228f6718943d951558c422332457c657088a04dc457510b8c9604dc37f910aa2930b0c189514780c643128a1c3230a9e065a898c893207244c28a0cfd10bb144c632488a4a24f017401781d90115448644e90c2a23b01640eb9102a227444c04644f5826e13d288cc4911921443644a8676a21719cc88b824a9b330ff46cc5103889a468a87fc54523311b9630d86e4a1f718743384fe788c615940f38fe6a1f3195c14a8fa501891ece1539032813f0184160809e87d3178c8ca43738f660dcc1f450f58c3e10fc85150f380ce154c2184ead8b8e3ab42a6409f8c96027a877c1631a5e3412876c0a10291359e1e98d66a1d7066480f834f1a853fee23f8ffa848718ac121416d83aa053401e816c867f0e7c1cd833ea1d30a5400487d9102540d681a8084a1cf01ac05450df805a447286dc0310111435e02c808aa0db195c8364f579da23d5c640c30b1ce52aae40f833e954b320455284e31555320627784eb1901090e121840c954313b42798aa09aa300646a848b7916e1cca868cfcf0bb1432e89385d8a17b06641e48ee0a173225c82d8618a15b0f743cb4cdf86c6337a535c36314d52d561bb8b5481a307e4068508f8752423a165c36905952ef60b98bbc824b00ec0924529875a49ba17fc2ff0a510e861d080030d320e5415b50a180623b424c0c03f231916b64c085ac9f8f01cc7e3509d8c8a4502687c3a91a1d426e0878148a12f159483d5093875e081a847c3af17b542362c9857f087106061bc81809a1f343c1034e2381ee388a844c3c50c3140fe1e2903ea0ff03dc08e507b80f610e283ccf350bb93e462e887f10fe63e744438221025e17726dacf911b6a04c470749a189662682804d0091b6a04dc71c4ff79fee19c2838c74120e10ae615c841ca0e3094c32046978c2e0a6c34b50698bf610e2833c3af040941961cb838f0631125e24b8e1aa0bb05440c550418462410282cc5b914b1415e2dc8b5693070ee44c1505181ca0ae425d504d95f63e4a824c3a9040d410611a82b29feb16dc2da8c6e9fbf01744614b2d9fea3f7a591c69900052c765968b2305be2c72596c2e505b62cb281dcff108361ef431d831ca06318c4210502f8b6a31e2816c3a716f1405e7ed828c8f3716e42db85b516b10ae602982b885ef0bdc17c879aa0270ee461a831b063208c457d500f832a3b827d8c2311f612c3605f8b0ca017239c476899905b625f2473d00b11ce0b64470500b85ca0b7c4b740d981b200a23ddc6030f7508762e8926104394026095812f1bb1401e2dc85b716b93ff62db8aac801f003c00681209feb138c2778aac9fd313ac6334fdf954e13ac6414fd7930a0f7c2b582269fab16e42da8b629f930e3c3ce4fbd98a223c463d4fb184660a1a7d6c7f30f713e6631b841a934318dc4d04f918256049c6d94f3787520e9c5954129825204b46d94f358ff2087a770c5d124c2087a727c0c1017a2c4a5b5c2f51c9d0ae61db804d00a20ae252dca5b16d53b6676c8e1b0262376276cc135026e36ca67bc07300ea33da76bc5b717553b4e2db8c749d530ee40fc8a7d9f7e29f41d14ea3858a0b047704b6b96de2df416d8a6094bb0e5c3ce442f81ba10ba52dca5d16d60b7c52d4a5d85b20b9452e4e4b8ba20f14723c5dd1c6b1fe41104e2387961a02702c5b70b6a32326fec50901b6052a6dcc5d1078a498a228c08309de1142566c2df05ca2b326d8c5cf0aa9267e00b899e9b5f172442b473f9ab2416c47842c7879607dc163473b8e761cfa6d6c47f01be13fc8014dab821e42da41dc3d10c250b1e7ce88271076086c163832c9b5306d413683449b2f0f246cb4da79f9203e2180cd8b0602185a671c06b19c602a26d2c36b04c6432c3044da3876a48020a9c1530745348e2b18d22995f0ddc6574d9f81c236760bc820e86770f7c66882d70395054e19d81528e4f1bcc7024563803e006409043018ac6008c090415382a61c9c1804d9b8136093c1464d5385e60f246a942118b9605e410842cb835a0b2a1b7c36f247129461dd8a50830b17241dd80e103090d9e1d9836696bf05845af430f874a0c3a108c0e30421342608d8d090051366633290409b2f1ff44158ccd85e60d3c6664cd588ea4402658c57b0a2d0fb61da83ec908b32c43d28cd51fad0cbe17983c11aae21141974cb19fba32c26cacf9f1aad364e1b583409b23079c1134d6587021a1c1474cb1996235926c6c6d1130935966b28c7c9b17008400d81209b130f646bf86d70f39361e3b0879c97f30f645fc4d85869e0cc26b2cd651b070ecc9004d7f8c2e1b3c36e879c9afb1e7c8fb4d7b85fa0d02395c45f015114a6294872a9af31dcc3bf872a835343fc14341a5879a4882003c1a9000e06925afc16516bd35d61a98d0f112d091e123809b052135ce17d83429ae3) (ReplayFast.packedGroup 6 0x3edc0e28ce68ec7183c30083fd002a0ffc1fd84d90ec645b48f285c320fa215c505476387fe0ff426c83fb1ee617e43b18a0b0c1e18041fd88578d62125e77b84971e211d8e09c91ef0b1a27ea2fcc0df1fd516a62c68a008a07056405b820288030ff41fd8bf687cf0ed41f34257810e28a20e2c9af11f9021e013801d10ae021c1ef81c50f5247aa0e2c9f3010e36ac6c840f7821a42da043c85709be009c00e808711d6140c12b81c511e616a42e88401125227b44ed89c501ee0d441d28f9d1082243c6ab44018b5217e448d87a1080117e62d485d107fa0ffc07b8f9d1082221446d84d902221d8c2fc89d105c2265a3b1c9bd05c226522fcc34f13e61e841d28d568b53137c4b2890b12aa254c4ac8961069e0e943d085cf1aae210c42387f3107e14a43f28931239e257a200c917122624941a683a51b2a23c212bc25724b10ce62dc91d0854342247cf898684af25ac42b8257054224bc0cd8a2285431744475893910ae009c00e8257038e1d841ec82a11f3a22143cf878d0bb60d0c2d9839f1f6d0a862e885df043e0f2c4cd425788020ff43b0856d0a06215c2b887890f1a15ec3cf88eb010e235c2d485b3032a0f6449c825709fe1d8a12bc5d5002a009c0c785a9032a18048ee87630b9a0a841078daf067204fc12b82868b530ff41fd8fb70bf22802150c60f004616a42e683a31b5e0a8246bc40107fa15b40ca83ff072a43342d9876309c2165c4428f9d12d6177c4f9476387fa0ffc26c876301ea08744ae4763a2fa0ff41fd8ef71e0610fc787450390ae021c2ea8027003a00541ff8763071e0e541dc85030ec20d8c3459001038e40842b8857b219a1e243bf818b0b9a280418e917d04ea13fc8f7450390ae23ac49784df004e00740e288f30a0627cc8c6890f1d3d1d8e42b876311ae140c49748d78c1e009c00e802307b21d841b1868b20020bd40e385710efe0c6c18c8d8f234a2daa281c857010e0ff4013801d07f60714479918d0f12140c5008e931d2210fc74b450387fa0ffc1fd850308f2136409c8e151d263a4474b88d71d291d8e1bb876291f30ea487748f387fa100447c476390ae23ac47983d9125e1d8c4f948f98ebe15b23b1c01d10ae009c0e284df121e23e43b18954921f1e8451748f993c206641a88eb291e70b5c00e8857004e071c34588eb09be24bc8c688f3232228ba479c027003a071c74f40f7a03e03dc1e289d091d725ac3d48fdd1ad2215c49788eb07924762475c5d11ace1d1c3d483d305ae03dc3fe882b0f860dbc475819b0ab2213c2cc89cb2172333449e89d503f22c92475c9d7199a270a46dc4e109fe47742ec40f7a03e18644eb408790ae25ac2e890471ee643441e987a9203235a46b382d7099a1d1c47983cb01ee236c47588f9203e066431a8f9d0b32021a479d0d11ace1d1c3d48fdd07a60b5c6b4904712d6174442b88f3121e26ac4cb8f9d03360f2444285d90b3218d207bd0470ba203dc1e582211f3a22146738fb70b661762868cd9113e5411e2708f729b23364426f8a2e9b230bac4824951a1a23562479c3d324b23f744a848578afe137c1fe83fb0b16164c4798dab10ae36441f591dd12d6288c4f98a2f140246243d083c51dea3c0477085530ee63bfa6c8c8570b26162c2ea8d909c6b068c6854d9187f628645008a110b9a10148ba43eb87a60faa4dbc7a923e9215e26f88f310ae36ac4db8593140213b451749b78b16411c479857f07fa0ffc27f84d709b21b8407a89b70b9e17644428f9d12d623c411083cb078a265c6b4899a936f25844d585d1079638d42ec48f38b26162c2bf84df0baa23cc6c88f730a2e473c8238a230b9e26dc2ec50478b7216d44a249b7910a3e744b588f1136e24127b9c3fd003a0ffc011904709ad26de4428f9d136e24dc4b549b7936e1dcc3b08fdd132d26de88a89b69b23164c85b8aa5099a47c426f88f307be36447b98a00954b03cc3b9898491e723cc47e84ef13f523ce27984ed11e52a8655284e915413dce1fe83fb1ee6380c21f91f9888e37d28f8c7890eee17b21f5c7a907d547be1fe83fb1e063bdc2208dd889bf1e9426f4f7387fa0fec7ad8cf91ee547ae19d822683c334140b181e0a3d31fe484451c38da6496a8b4c3dd2385137e92183fd003a0ffc01184dea03b40741f24fad9f5a221a26fc6d109be45a42d78120a3cb07ec7db4bf797ee32a28f0c3df05ad45a62849168a3bb16dc50851d98796265a8ebc16521d547462ec8fcf0a511fe63fc85d8a39f07e42e58fb6a38f0f2c85c516987fa0ffc8b451c5880a397a6d7c027002a0eec06d8daf031e083a42bc60f0c020ffc1fd85cb01ba12fc42b86b2930703744c151c38da60b528e0c5cb01ba085a8dbc3b1236d06ce1ef81b2a37f172c920468b85ea0f6434551bb9dd2374c2238eeca37311046ed51b785ea0d7418d51b187a248d28d5c377195528167e78596924328140b18920a35324244a3819b1261469e27985dca34b091413182a099bf0f6466f51a3832a177a8d0c1f90b8a3eda4d7c96501ee26ba8cdc3e31dcd464e15380c48dcb191437250f38ca643ca8c8c7a113e546364f08199033a2582121c03f0485462650c8405142141e62e883c920f146060cd8e5495472a8c77844b78b8612da8bfc1f90b1a24fa8bdc3fd22fe45ec69b843d214145ee8b9917b2141)) (q (ReplayFast.packedGroup 6 0xb3a591c44922b1244611a82370766410459183a2920f241c48849e98b8627a2483c16b120d00ae1d98013046a08c4010802b2081300e4fe8a158f6a420a4a1c161128527f66018901142a160c01285910026062451489c71256252c0b08e5d180624044fe878d12d528562c88013004a160c0c791bf13fb28344e385911256180c0098423142a059472f858d080a27f2601c58d0c06004c2c88583084200940c786150e8a048c00d80a913fa300c041892a980708c46ea8dbb0d76377c29789c097ff18443018f9507761ac48204bf785ca0bac4c54b25846608dc8a74afb87022b960508fb0835308cc009801b046206a46bb493b82c6059449d4adf8ba6066c4e24ac58d0e35da53ec2a5126526ee1d68d74923326ec1a7834d123126ee4888351137528c60098025046e08c418c83170e86062a473c8e705822662499c977121a05844994a2f85520a9476a4a299256271c1a989ee94470bcc6c24a1d869a354a50cc6d30f39284e1319000942301cc03d9138925f24bc6e58eb103b2395a497c92f1b7e075c739492f83aa074c6f642d585aa24bc1674a0b802e003407540978866025a3c2c785043d28162e8833886c30bd41b0831a940313fc89949fb89de165a4fcc19b1dc127ce087822493db0f6c08682228ebb1d7436f90ac93d313ec2f44015820200523b8cfa119e61dc24f2c5cf0821007e00f801912b9278e66e801122bd27862e8907e93b70d4c4e249d788fe352a4eac7af07a61e624e8cf9d0bbd272e7ee8c02938b0f144e1cd43043d26f60cd8d0a8daf1b7436b861691af1b1438f880311761d4a04ec30511ad025604e8095005126be324861f087e19ba4d5c61f00b6472c88143598066112c02d8358818f0aa406349a9815e012400a499b9f420e3c10a426f8c0a0d8c17a86070bf609ba159c2971f860e3c15946918d221ae232fc0570cbd0b360e982cc932f430c83191e2932b1a443308616825b3c5c71e812d1bc110462da85da81c7104407184b89327146c2e7855692d7170c28785e892cb174479a85d8915b022c88b88ac827704ec7dc4961888a477a00ac0151f45257e00a904c92bb00548094697802a1a5a4acc0151869255600a8a7c92a70054754494f802a2bea39dc0150e75252600a8d08928f00545ff4945802a35fa4a0c0151b111b6e00a86da8d2b005434a46cb802a1b2a216c015085924fe00a8cee927b00546594117802a045a08dc0150235044e00a81128db3005436c4931802a28c219ec01506791dc600a87708b5b00542d64349802a0d22497c0151b011a9600a86a484df005413746cf802a1b3a0ddc01503751aa600a86a882ef00540bb4209802a0822494c0152439249600a8fc69243005483a4617802a185a014c0150051247e2258d149237011c03884590872410c0cf841e922f04b4827491386c64002487c6ff026e444a485c64721f524262a281e51e652416023841c859b00c486b41e3829e078c02182cc91fb04bc07e48f39fe640a2475c34d1aad236e61f8bcb0d363122385c62d0e161aca46bc1d515be2b140d18ae4913f016c86d48538c92458a3a8c44510a5180609f8ce88b53049c1fe44bd808601b40f180a8891f0f141d485b91f22081a150c3530541080e0b1820288b712f422d902a809700541ea829705ea3ecc08c81ff0742012c0148cf71abd10061ce8393062d0ff6152848e81b3005406680d8879b005406a914484af3a3c6e981d31cb9021e00890ae804f35645b94015802a095a011c0f51b7100562c8825700460ff41e680870f3e16a47db85e903f200542c184010b1a009c4fc917f0ea2247a043c08714524284011860090af13cc2cb46f99c9a221a307c3a506a60f922d4c2570b5245ec3cf92070046178c4d445a9810e16a4514460189c226a21e6c5e3210900761e6801c85933b8c79482c91c7916061d98fc08a27036c158435d8a26160200ec35d22f1005600e801508ea02a22cdc11105a5160634287188aeb1bbc78c44df8886113c6f9440188023eda013c027002a16442c1818a896f0f5c11343ff8a36058c2cd881a87f72814294433b9bf6215c700402389be008c12b41c58926124470e4023804613841fe8027003a0ffc1fd91a1067607143008949128224c427281f7127e13642c785810aea03d448489452352071c4a3889f0b76346474885d30a363b243fd41c5838a12da300c58d00460cec300859123420ff41fd8a0109ca160c4908cff1cbe10f47304601941618044fd85830b2224a48d083fb142633fc0b191c48c0325948d08027003a163c2c0857519fe24a450981c7143a058c8c0433b804e00740fd83df044e45cc19d45f98f4e17a20e2c60f0c021a6435885c300063eda011c6f9038a00541ff83fb0046095c8d085f901d203c42878e308df3071437c4857887e382237cc60f0c021aca2fcc60f0c021acc37c85c30bc617e478846f98c1e180435983ff07f63edc25f85f91a7d0cee2c8833a8bf328bc4c9869b142107160e291a104ad071612b8857038a141c1fd85f90c1e180435890a10df23c4242bc2570ec6253c013801d002a42843cf890510ae49642c8858d0b0615dc4e881cb123633fc05489e313ca27a40418cf490af1e7c1d492590b2216342c189e1125e280450c808306a207823b1c3b323f5071612b86e10ec613342f1850723ca) (q (ReplayFast.packedGroup 6 0xe45058d4f236617241dd85451f25284e01886210f92200c449808920660ba43394a0d8c42424247bd0c31c7911c623888f71e41208e72288cc88e3457471e88231c3e01047218139100621344c08eff08e243c479282850c4a1ecc1538ef1007608f4735830722de3caa411d0b51e52188c77f84711046439401b87b3230e3c9479587030efa0a141f748238cae208c79087011e5e1df47218f2b1006461a411c6ff176d078e32b813f027a387c71e82a5006e0a5487490f91022122477f8fef104621f4790400583c639ac00288598f063caa0f1c65700d2078c40888592246450c8364a079e160a145518e9c93fb432479082851de2118474e912d10223f4c7f78980913f04dc44f49a18062082c71e80af1a8a08cc03a802902ee05444d08eff089625c48c18f0a913f227c831862e89831bb43228137089e25c48cb86731e16016444d8e9d0fa202340e885650981277673581e311290fbe7788f2f07de0f8c63549cd8eb60bf41a145218a423fea252c41f0842129424f89b38a6e16c24bbc5451341072e008800d0395069e0a6832903aa069a4afc1fd12520e824adc5291f9e19e2304c2970c110cbe1d2832e8db70d8c36d40e38b96038a150c3a50541080e2de820287630ec48d84945889233e249dc05b21bd24ce3b0897692570f7450c401f8022007a345c3630d1524662219146921b1e9c92c49018d4e256a333ccf30ccd0cbe1a6832e8db70f5436d42b99f320ae247dc3b912bd1a5e365869685ef0e7c17b48d987b2251239cc03723b51c161e48ccc867b1e9419e45bf89fe067c72081ff03fa10dc06c8029082e40da206c47f09fe136a1e7c17d14a10b461e987a905ad00561138015216d0abe3a38d66835340742ed409381be32b2015c38f0c25000e49981a9055e0ecc820823504620ac401580db01ce184430186b1136608cc00183d11b16024c3828ea31231024e77282c11c7d00ae4d98093005624041718a2a81270ecc67a8092855f06a4499823504620abc82082b51f2e0eec4f780b7129610344d982df0786240406f873906962b9451442af835224cc4f782af071e0efc1e7823504620ac405b86ad05a208d41188513141a252c4e6890c855f08d411883cf0d5a0b442898a0d129616fc4d982350462144c4a583a904660f0c00183b7055e271c6ba892b0142495c386828a879f26cc1708a2a85a326cc16f890080071a640018fbe835306a44f783cf126506a649981a911f6080446c8013046a08c401082d1071e410415880eb0d5a1e02168c8d9046608d416886d50f0123ee308860312960eec820823504620ac407389dc91b308d41188513129608c411a8513075223ec49d8987108e20fc46c85b913d717442ed493b9276259a47dc34b046208d4289893b07c208cc00d8025046e23ec48a8b252132159c0e348fb86960edc51841a9835224ca1d1c3dd074506a657d81a88e73004c00d80250042343c48685b9140d06a64f58781046608c439c86ad03511ce611882350e720ac41c788fa93d708d411883bb0562039c82086110c06277646e86b0939b0d2c56245138776144a499cd61126527060d18e9e937310344f740938c22180c11a82310562024c820497d945627bc3d08377180628924b6c377180524ce01e897c924700dc4b69032923338ec1618e36922301944648f29217e3c72486c5bf1a1d0c3e1a682f3061d2376119823511b90f3e1e78910920f1fcc44387e4880f0eb420348e9875216fc10248dd87ba483a46cca25081b15dc206478b8f4e3292206c3e113fa287c4a58233081a0edc48c89670f1623643f88f9d11e2337c4ee48d9941a16fc1d482350462081c05b82b08f1710341db823504621e2c06f82b08f1748c43c0ca2b05d624023b6c35f142510364c782e705b228ac92389b28567145488441a98daa0aca074c381158900f66b0803d07022b946bb868711c100f611980130036009411880210eda00f40d480e906ee062420687810eea1e2c14580a9087623647348e651cb239ac70886291b42461a46cc93305ca2364474816111b910360128013031208c476e8e6d14fa388201ec76d0466004c01282310042048c486818912463b747728e6d1266241c01d82a5054e14b47108f2701e212b425984891e323c043158359007a10346f18ef3109a0a1409c88911e46430c71f49238f1a1e246bb47818efa1e046bb48b7861622dc092490d8eda0ddc6bb868714620e3c6b08233046a488c4b747bb945e262c70e476d9ac2004c00d82310042248c1bb83b91aee06a44ae842f0d0e1df43b687bb12de2c947798edd1e4e0a9c486492392462404172898e924735844fe89231452263c4958a250e160dac4ee8d5710823e7434e896712760b644d9470b84623b2c15386111aee3bcc3858eee93170aa44c549ad8462339c06e898b854e385a4bdcf270f163bba4bbc233046e0f646c949438ba2407a48cc1fb123124ee119823507b630d2491c3a5074e25da48cc3df1f7d241e48c89071245246649d8943138123ee1198235241d238648c8bf711c20b9c47d491991da27ac174897c922b246448a490d92fa24341a8897a922b26e44e68353122925be4c5896f13320b9c4d6498b99ee25f4170898a99ef0b6416e89ea99eb0df45624cef931e339e515869b141933763d483ee996705844954c35821a) (ReplayFast.packedGroup 6 0x3c9205dc6490c4243c479286f5250e1eca04cc0551e4239ac31f8099006a00bc70f8de104ea3b8c16090c31026205c44888a910be224c05d8f0b12323c5c23588b0813302646f082750132378431f80551e423b8c16090c31022204c40b88910fae22a442f889301763c2c48c8f1708d61a247f888b11e4a122470f8127015a031a05dc0551e4218fc6a2891b0cc23ca4376909c813318fc02980551e4239ac6a2812b00e6076477882731dc6430c40b87d122ca092c78b843b094901ce039843b01323c2c229890f1e2d0266039843b23c61f2481c8057218901ce8f187c92072265c771812b1a8a46647f880731e161a3c48c8f25094e3c5a039c19f103d01567358d4500aa38f40398f0b03e6378401780991dc6001476d823b00f63a7412d82811de102666a281f31bc200bc03e81cf0476013476d8e1f054a09ec7788099110620148f1407380aa38f473580731e2e462c2348e1f006a0aa4771823f1fe202ec76d423f85523b8c8c58e1f015a049c24484a71e4a031c3ed880b04ee08fc76d42a9a316387c2348657000a3b6c4d18ff11e4a122415490e880e701cc0afc27d1dc6021600282831db501ce73580551c7a04bc6f0802f088a438c771878f1de2449c03987cb0bd63fbc13d82771de244dc76d4073888a245a02ace6b02be01cc035807700ea3a746f08f0b1dc6015423690d31e560c4c0178309115e021478b415f9cd635140af8edb04ee3b8c11d8f0b00d211b48cc85431e560a0c1408de11de200bc04c8309010a3c5c1ac8960810b02648c58e1f026202141acc7cf106a1e248da8f2e8477014c22b900d230a067c8cc415f9cd60014771815f1e2e462c2658e1f1e1602ee152803b04fa3784098805d04f63bc404c80ba82bf39ac0028ee3007618c40af846d04fa378409b827b1de2026418283590a86106c2108489009a387c152823b100e202c3ec87d120690d667358ef1060a378411c8f2b063a237c51b805d03e2097e2308f0a82bf048c270846d04fa37840a5804d21e2073c7928f0b0c4a0a9c3a8409983b243747354039a0be460a002cd45000a3c2c12f8de101323bfc0f98f2102be3c5c37f83591c7a135479482c30072048c09c83fd1c3d00e604c8eff04be37840028f0b1a8a07cc023845900e208e412c803886b3097c6f080051e16351404c8eff03e63c840af8f170dfe116416090c30b5204bc4098e1f104243c417682a71e49057e12f8de1000a3c2c6a280991dfe07cc790864b0c42132479486ed06b2448471e40998132121478b409982be38f40028f0b0d1a057c71e825f1bc2001478586510de202643118e1f008204e44fe40998de2128c0af8e3d000a3c2c12f8de11a8a10ec2248f210cba454c84b855f1d3a460c032809905460a9c1528f251c3e12d485d44a382be38f4315803f04be37840028f0b1a8a048c2428f17026a387c02084db0f66031479282a305d23ee424484b509461f74794865116463c848ca91528fbb057c71e80050d6b135478544db82be38f40028f0b1006224426d868d89aa3ca226dc15f1c7a097c6f080051e16194416188c904ba01941918fe71d3912160af8e3d06b300142658f0a82bf00fc0028f0b04be3784038823904b20b0403083591c3e01040af8123025e3c5c22f84c91e521944464881110263fbc45487b3018a3c9415182e9095a00e4316870d0d1a1ad20afc25f1bc20d6470f804100c20b0401f80051e1601c43ef8f1711963c84242815f018a200c40387dd104223f417680ab0df61c047928f2f000618b43be899505fe00a20afc2a3054e057c79244859e2e018407a8f2909b643dc378848501320a8c1538f250c5a1ae23efc25f1bc20d6470f804100c2001478584c9027e3ca432888c910223fbc3d980c51e4a0a8c25680ed01561f7a1acc0610c56001478582a523ce049c05688031246224424988c90e11097e0028f0b102a3bfc1ac844b1e2e132c12f8e3c86b3213479088151dfe18ac02d80051e16097c71e84cb1e2e04dc44f835911423ca4244849105464414792484d902a3bfc315803100b60014785844d119e442c384c7091e51205602d80051e162054790864b109a23248618f2909aa38f2426c031102222447f78a13235e1ecc21d8e1f21e23c9240ac0051e16115c318865d00b6213471e84cb09aa3c5c79481371192205c40a90970fa239ac0db8e9c909b001478584570cba00c484b8e9d04b60c4e3c78ef084bf0b04189825f1e410c4e02d864b089a0c4c4488a1284bf020411c825e8e13132478b447189923ca2002c2391416001412fc78f04b20a1a002c0051416195c034825f1dfe00fc21e8f17050a3bc4238881108ef3fbc362885888e3232414a8f29099a38f212fc0050876282c0238631084214b486090dd1e5622dc73541e3899a3ca2002ca0b0cae01a411c884d1bc211c478b81e308ee001477f868923163c9415a8e1f131608fc53888031122232412f8f2905c61c245f04005941621346f08425000a281a426c03114323c5c4268e1f0262438a50cc031141b04dc871484d8062282c8c58eff0c56390c401884d0f6640cc43a8f25054612245594a0b9e42283479086570472096421d8447088610fc6f08f171dfe078c5058047007246bc03588031c7a224414a4a0b9e4208e412c8e1f141a10ec223843f1bc23bfc0f180410952)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38f40eb91e308ee1f2a018c0b91cd600b477f82771db618ac13e8de1006609ec778823300623c2c02e87391c3e02ec3e58fd31fde21d43d980c50092122479282a300e644144b88f28817700b477f80330cbe455c0984049805a3bfc13b8edb0c5609f46f080311e16017439c8e1f00661ecc0628f25054612b45594031805a3bfc13e8de1006609ec77882771db602ec3e587cd1fa63fbc41088750f66031436284891e4a0a8c795877d220a3cbc79486ef07c6012422e803107dd012613b8edb005a3bfc8f38e1f017239ac13e8de11e2e01cc02482c505dd02ee05c8e6b005a3bfc13e8de1006609ec77882771db608cc32f91571c7a3a7426589a91e2e188c70f40b9805a3bfc13e8de1006609ec77882771db6076407c880b0fa2478c71e80851e16132c78b8073089604ca042c441224d01ce78b81371bc101562978242809300b477f80330c5640cc151844b0812122448f8f25220a3ca40248e3d130202bc09189a101e100c60168eff0e1a464c792402d805a37840188f2100aa09f4771405580623c8401680851bc100c6018802d08de378201cc2751dc500b601c802d21ba3c82016c02d1dc6034478580310876020402a8f1700e63b6c05d827300ea01e47788e3d025a3a7448c904b0be901ce06886a11e1501562338030805b00c4233803100aa122401687cd107a10ec78b86ff09e9015601687d1113600c421d803905763cac30e91c8805b01540168031087600e431f83111276387c039840f0952238c78b81d123bd01ce01c8545235900b6778866d010202e470f828f005a00c421d80d11e1601748e98edb017601d403c8e3d1d3a075c03940b98276034405c413b8cda020414741319d3a26a471e40b99e163bc409880bb00f202e2098c66d197502ee0688f0b0c9208cc018843b04e63bc405d8e1f005a04c482740bb9e1602ec05cce9d03ae1924018843b0072119c4bb8f171e4a02e44b040bb807201440a780290a8a079405d91ac81a3115401840c784ea3b6a018c03922de3cac018861d00a215143de9199242e122476d8f250dea0a9c183823d100e3fbc45188950d3e17c43384055800a3b6a018c039006243fc76d40319de200e48b78f2b0c3a014402a80051dc609e46f080310a8a1ef490b84891e4a1ecc37a82a7100e3fbc45188950d3e17c433940bb81a2409202ac0550133001477140558072351413c8de1088e113c7858f170a8a207c2af84cb09920ccc3de40538a6e3fea01cc0391e16031c05d8edb00a6026471e80551e4239ac23790c11e56073c78b86ff088604ea0e7c13d04fe09d48af8ef11dc620c474e413b80aa3c8406390c11e56187401c8f0b0c9219cc44980c701763b6c01c813b1e1506de8378ee2827709d47218ee28073031c05d8edb013238f431f8d45208611647f885c70071031e05d8edb013238f402a8e6b1a8a378401780c702763c2c0db843b233214fc29b9182836f132c6f08ee300b63c8478b813701121f2444891490d1904ee6f080c71dc601547908e6b005e111c09d8a0d1e2d04ee02a8f211cd600bc05d8edb02763c943478131036d04ee0298be4818f01547908e6b005e02ec76d813b1e4a031c785868f026e04c478b81b7a39a387a063c0551e4206dc794864502763c9437a861b01763b6c04c8e3d1cd6073c26586731e2e226c3e880c6836f04ec79280551e4202ec76d80991c7a39ac1398ef10d6a111c32480b9224d04ee05d8edb013238f402a8f211cd604ec79482731de207642668f17089e243a09dc0551e4202ec76d86ed02761f4444d81b7237a3c5a0dbc9a3087619da09dc0551e4202ec76d80531cd6031c5f28f16818f113c09b808d03b209cc77840bb813238f402a8f211cd600ec00286211dc602ec6f081f31e4a18dc06388951fde46bc43e90291c3e0a8c778804d096604ec3488f1709823ca2063cde11e42031c7859155036e3c5c37681e2818f378479081cf09aa031a0f9cde1000a3b8c790803b04721bd43d9880b1fde1f4444a81b71e16073c8b182cd0c8a3a74794927f23a9073e22784cb1e2d06de223885281773c8405d8fef112a06dc79286f5039e07cc78541cf9e4a3c8426a81ce836f001477186211a8a18dc3448f17119a3c2c334891a817746bc43e87b31c3e0a8c79284b32175026602a8f2101323b6c31080bb036e378422c846b1e163c5c48c90c7119906de05d843b01323b6c02a8f211cd600ec02b812b0cbe474c0db87cb0fa2387c7928fef113618dc259887d05461a44063cf290c8a1bb48b140bb81323b6c0028ee300aa3c84735803b01760af41628f29018e3c9437a87b31fde225411d8de1025606da11dce6b007601547908d4504f2335c778832303e63c2c428853b1d3a3cac0ea883283e718843248670836f015479080991db639ac01d87b310161f4437a80051dc606dc8838e9d10a23c2a063c0991db6001477180551e4239ac01d80bb058a3ca433182bd0c4218dc8788e1f024e02b48d782a51246202c24487d1083e00340238fe51bc20a440db83371d3902ee05d8de100ae04ac0638f2521e2387c2d491d30dfe1bb42238f171e5204be2648f0a818f1bd43d982a704c102ee02380c71c3e43c405d8f251e161bd43d982a7100e3fbc410889505da04bc78b84c9039f1b9479440c78c42049c05685a9054a248c37a848922b6) (ReplayFast.packedGroup 6 0x28bc09c89ad1c3900863d286d10e31004e045802501120264142802d0f3e000c3cf82350462144c6b08013003600843be870b1266257448a402d9ac200b411a82310112144c30886030d0e1acc01f80728133022c0128235046202242898233050e052c06e808d8d0e0d2c6b086110c061acc4be8cef12f500b611a82310112144c6b08013003600842e282b312de0f7401640899ac2022447088dd20150226044879f0466004c00d823117fe1a1c14585010151022604482a3000502266b0808d11ba362c3d28088811b3584470408b804a358457d80e917fe2382044c2331dca239c71f407384623c9c76e82a7000500966b0894b004a27bc01ec003054600f2012c9b9007e1e7c0398013004a2b141bb8189138e32cc11882330d0e0a2c46e86e30c22182c30186151cb2396c73286210c9619c444a88931fde22448d782951c2238bc09c85af060101ce1c08ac513de2bec3c0406f8b82481a032c79f12ce16bc01f405d838a386201fc03f1449016e27f80dd198d015e24b81c5092900fe4f787a1145500e6368925e80630edc5b5402d92a6300a005d0610b61001602f80ad001500060188f21005a3bfc00084491e2e10fc78584c91e5201bc30f86ed113a00c4790802d1dfe00042268de108923c5c21f8f0b000a3b6c264803f0aca3a744888038807f00c4790802d1dfe00042248f17087e3c2c21d881f1dc6132c47b400580ae3bc4000843b005a3bfc0188f2108923c5c21f8f0b00de11346f083f31a8a08ac01f805b03ce07ac74e8e6b029a40a41828803101222443f1912d02da3b8c100881f0996130c71e9195000a017c70f87b7008204fc25580ab01d5016e000843b005a3bfc0188f2108923c5c21f8f0b089a378403886011c3e00160188f21005a3bfc00084491e2e10fc78584c91e52187c376800480af00c4790802d1dfe00042268de108923c5c21f8f0b09923ca4038843b0c3e07bc3008e1f0dda09fc76d8005a2960a94403882119720262000c02d1dfe00046f0803300623c8402d8893113640e43e8865f1c7a001426684cb1e523c2c32288a4800b00046f0802d1dfe00cc02d889b0fa2197c71e88951fa60014771823300ae00c4790861f1e2e11e409b8ae909aa02240468e1f1e5201642608e9d1de226a402e405b806201947904005805a3bfc0008de1006600c4790861f00b6442c4678f171e5204bc722803100e63c82000c0570172000479280bb1dc6001476d8045046200c4790864b005a3bfc37f822d0116232c70f8f0b1c7a04e40578335055a01c485d909f096a23ea000c0311e4202ec771864b00ae00b477f861f0dea19cc04f8895112638f47e98e431e16117c78b8ea10002233c34640bb80623c8402b80bb0c92118c78540bb80623c8406286ff01763c5a062c0c500ae00b477f80311e42187c33991591126122481c80bb1e2e12441168f251c3e118c78589191c7a432485d82ad1db503160168eff007e031a05dc47500ad02e623a8f1680af00c4790805700cb19dc05d86ff1e2d015e0628f0b00ae00b477f80651bc200cc0188f210c3e226c3e880b91e2e459471e84d51e52442c2608ee28173226c3e880c51e1600b405c8efe818b00b477f80651bc200c47ef8f2080af01946f080311e4200b477f8057018a3f7c785405780ae3c5c0188f210fa2226c76640c580ae3c5c778802d1dfe01946f0803300623c8430f9165223a38f474e84d51e5219143758eab1c3e01946f080311e4200b477f8565212e207c3058ee3135226ac02ec1d91cd5015e778802d1dfe01946f080311e4202ec449889b2262224478587d1223a3a7426484cb1c7a015c02e8565103d02ee0168eff00623c8430f90a30cea01bc78540b980ca3784019865f0133132c71e406f80623c84322847080cb00c4790806f1e1619240328ee3005a3bfc13a82791db63bc404c90f51ff2277204cce9d00ce00c4790802d11863bfa037c0651dc6207c0188f211a8a09d413c8edb1de2026470f806f1e2e1bfc05c8f29099e4654886802d1dfe00fc0188f210c3e3f4c7f781e9205209042968e6b060607ac105818c817300c479086ff005a3bfc322911f2192224c71e88a7058a1b0a037c0651dc609d476d80991c3e09e4778806f00623c840168eff099204fc7949101223e23cc735409980623c840168eff233a188c384406580ca3c2c04c915d1c7902660188f21005a3bfc30f80651e163a9c794808b099a3c5a045c0311e4200b477f861f1045019604580651c79022e0168eff00623c8430f88cb00c23c5c467847080cb00c4790864b005a3bfc30f84d51e52233c88f82c300ca224c74e889104ba0c8c7f34073805a38cc77f404983ce278a018c03102be3782018c31300623b8c02d802d1dfe00cc04c8049102e1f4442f808b03ae3a742308072813300b477f803300623b8c220844b1e163c5c23084cb1d3a096c71e404980623b8c0168eff0066026471e804904b63a72024c04904bd02660248f0b00623b8c26a862f1e5101260248edb046200c4771805b005a3bfc019887f10d2438474e82bd0646026443087d3010a022c0448e6b03a2048c027814f0172046c69140b9825638f204cc031036d01ce8378f0a80bb3b8c79482c922ed012604c8031805a3bfc13e827704f6378476d8ef1006600c4220844b1e163c5c23084cb1d3a)) (q (ReplayFast.packedGroup 6 0x16c4082810b0a4e004a115c3d104563a92138c3bb04c3036c10b425f834623c41f8855c84bb0fcc1fc85b50a6508de2bf8a20845704cc113417d87a61eb47ec4015802a05f40f7421387f20fdc0fb85d11e7107be51082d113e105f6510924b145a1d7c88a822c82f305648e0402b833e04dc0ff81fd1a66042c11b40298f42215a00ac94d0052005401581ef07e60fe44818a0f144e13ac2e785b702f205640be8a17219614ca0bcc1ef144e16dc2e784eb07e60fdc0bc85d9110e219424d80c113220eec107417983de289c2db85cf09d60fcc1fb822a805700a4015817d0426414c1c8838f01aa03240bc81ef144e25a42e7823113be0db40f68223814207c20f6c1ad036a04aa0bccbbd04de03a4111402b805207b4015817902de25a413790b6805725a401580d501920972015c02b041d097607489f283db00a41f580150052092c13085d303ee0fcc1fa825f13220eec06d820f142e05640bc81ed04b909862da85b71405097e00a824b0ba6097c44289f10462176c4ef83d904c1097e2e981f707f20fdc40d825f07e60fd469a8d39199646b422a8d2d1f320aac6a0425f87e60fd406a81ed9a6a34e422a841c802b00a40f785cb04be1af406e8faf042a46fc1088391071e289c0f6801484df041c0808012802b00544b441ed8b9e05642a783f307ea07dc50b825d1a6a34e41188455121207b455589de84bf097c01442618f3e1e846528a2c84bf162c12f896912063e544c8826105ca27c2130c21107a2029212fc24b0b9e285c481823104be277a118c3f907ea08c212fc7610b6a173c1ec825f110a3e744f091151369097e2ed879f0f3109761f983f907ee16d41194029805224b20d2c3b50349073e1fc83f70bb6073c44283850706206a014c0290336065486a896884031e9451641eb84023fea0e7c3f907ee06a41c4838b1e7100a6125802903d625340e7896904b71e7c1f641eb805207ac125894d039e1e7c1fa83f90b9e155c43d882f13e2285c4b4885524b217b44e48d7113bd00a612583f507f2173c2ab87c31112165c27085db0b6e07ac4a681f9039e21dc43183f3142e25a450780291206114427989ff145a1b4423f8ffb21ee038c100c523013100a601490b6839f0fd41fc85cf0aae21ec3f7880103ee080410f838b039e16cc4a6821f077e27c486c815903ba0d2c1f34029820e00a2125c1ef144d090e0389069208509064b4883b120508ae05b849b10ca44d20f5c1eb045508ee1fc83f51b623f444f2422b83de0fe41fa8a2712d2173c1158411110a21c42ab819521a908ae0f78a270b6a0fcc1fc83f50f3e17b43a38db110e621b4299815902ca27241d889f10f4228b4657808a83d707bc1fc83f703ee174c0cd81eb10f61f0c400821f0716168c2da8a2683df08ec11589d507a607bc3bd922c83df25342bb8a210486174c12085bd04560fcc1fc83f513aa1d1c2aa887310da07bc496853306e205ac4e4424392d208ac752858d203608e4266824307ea3c0a121c22b0f6a16344ff84e10bd2170c50784e50456196c51642418b06285a11fc19b0c6908f6240801a84771ed4115c22b13e1073e1fc83f5039d08e685b84d51fad00a60808029237d08de20b80128463068c47883f10aad08ae2c8822b0f4e48942e285770462286c92c8591124e08044b18aa507be082c2628666846b107420d800d20d108ce88d853284631e9c7ee822d85c226d2100c5d3040108ae2c1894d142e24b41f983f9041b16f40b191711a0d073e0e788730aad082e2e285e8840342243fe87c303d507ce0b1853283df174c0f5887b100207dc0e7838b0c3107ae1fc83f50336155a0f4c1e91ee211047bf41e9889a111c7b141e79f9e101a0f2c24504e1078e44b8ce11445073e1fb83f90f7d07161ea924483771b7483d405d80ee403202bc05700b906de27d86b683133e5428b4177877608520b6c7a70f29057e2799266827f04fc0af8abd02d62be20afc16102ca2d4a09fcb3715c6058c61b413d86161cdc120413b8c3a1cd2001c00312bd04de00185be802b000c00a4133800626a204ac003012904c600186d6825f000c137412d80061dc2025c003009504ae00183cc81b3000c06c411b80061a5a08bc003129d044e001873a81e3000c6cc40eb80062522074c003128d034600188d8818f000c4a040c580061b6a05dc0030d2902e600186ca815f000c21640ab800624fa052c0031279027e00181168133000c08d408d8006044a045c00306790226001834880e7000c352406580061b3a01fc00313ed00f600181ba805b000c3544029800605da012c0031251008600189248037000c30b40138052000e0018dab0025000e009801b1ac208642ea80650466000c15188e1004223b416d8cfb133100866b082190baa019401e401b804a289411982370462300c4b683b906321e0c1444013846a0094118808b0112144c6b081f90c22180c00985cb0d72263c010820d1f7e0f744b7801b0d0e1c5c3c9871a803708cc118802d027e0a2a009c08b004a0224009801b005b08d411885130c22180c4c78979046a08c428982330042037409f808d050d006e6b082350462144c119801b05160294300813d042a0e3c167850912dd008611887ba8027022c0128d61046a08c404485130c22180c11980131aee0a2c01086b312de25f41ee8003059e) (ReplayFast.packedGroup 6 0x42c420e856522be0e2a067cd3b216e261486a84d32199016614b83a2806f3b841e283cb14f500762b8801c80670914693401da49600747ca85d50a9e1d7c92480010af606245508e951e321dfc3c4878d1e2a3c3c775871f0c8e0ca43a688c7118a206442f8e4921e63b7c78184371fb60f644e68343018e0bec124811b1da2386c01b88d6803b15ec00e924b249201640ca85d5097a15940198f950a2e2a843de8f031bb23bdc2cb8441110a2a5c4e88a6280b315ec2ea805914a20eec28b8a110aca083c89c80cf210d00762b8801c80b30eec7c9401d8afe0072027c5d11c8d007600e857b2492492c1dd85d50aca013c5288517041e033c7c98a11210e44e2027c01d0af6492c2ea84bd009e039c09985172011013e0a785650af6492492585d5009e3e540bb8517142244e47f1800f07ea063a027c4bd0067053c92491e107be47c40df81c10f1a013c669401da492492c3af83bb0baa15ec0c48033041e038402c801d086e421c054900880b30c442b640338ebe15ec92585d503120fe455087bd07fa000474a83491bb23bdc3bf87890f1a00cc02c8f151e1e3bac226837087fb440421b806b22a215b21fcc1f90b96039c23f845a87eb0d8c1fa41bf837e02aa1fbc2eb05be2e0a1fac3d90ed20eec0fc8cf116d645e414c81c3037a004a1f9c0010ace3a7a1f8c2451f2d0fbe27984eb18e50fb608d817687cf1abc353801a87630ec400943db8b6a2ac218dc77f0f1a0c6a1e6c76b0eea0c6a1d9c39706ee30021c5ce03128a47e47ad40cf819e0e2a19dc255056907a60f4833a876324848b3438b81c200f21c4c5251af10e0e2778fe886f7169c05a437183ae22b2166c3a511d5046e06782cc80e701cc08d867f20e10d66038872a869332c478c433d8152457c4ce43378af631b2189c5b50b6e2e9a188c5a51f250a063698a80837f02640df803d12420a02180c5d10f8a2782177c019001a063a176c26306d235ea167c01908710b360708012859305940ee41558e4a05542954015956a005416482cd17de0ba49048c9a859b00541648ab50b0230841718c9b07660dec68942c998f62ad416f8c2105ca2fbc1758c9b058b203436983dd0d0e1e9447a87970eae01ca123c6870702091a161c6870f4a122c85486d10eae01cc38a408d87b60b04161808d1f410b0e0d58226814b0f7c05282c18776367a071cffb0a4614841ef80e28577416c93542ad86fe0f447d480af8f52230405780a50d06366a155c1511ffd005609a8ab5002a31ec17582df1936491c6104015826a1ebc7ee81350f5e0f4c55a8c2105c6329464d4005802a0012154c0150f6d0a9e1e283c317010a9623992171fd5015e02b8496852b0f643c5428ba3661ef4897412d877604b2142c3c714450a062438cfc84e702dc201849a826b09cc55a813518f626fc1404135826a326213ac351134904d61398ab504ea2ec463d813505030bac64d4135878a1744583898d05ca2fbc14b916901ea08847ce8841110a183c09a8c4507ca0edc1a583510096318213dc69d18c109e6270822d8f4a08b213acab518f60b7c610413587520e945b28c451f2a21546478e0509d61762093c48f024e04d47254273a45e2ad432d8c2105c6326a125c19912c909063d483ec8477365c80f4237802214aa057c7990eae02ba118c685201908be3d58505045b42a43688757091601cc08d867f0e25084e3d38fdc84033eb43f240fd81fa1f8411741cf8256367200ec2311309005600e80150ebe073c8f0401584021d1c00a82410496288411d8a16840300742f681cf930a1e941168a2c802b09d4109801d039e27c400a89df0ec22614116820119a108b60e789f10dc208b200ac015075209046614213842624b442187f3002a092c11b85e102b2211c41f801d048216e433c889714421d7c4c289c90eb232bc0984237839e27c2109c847107e084a118c4d50449084e1208015049619e411b41ef848a489a00ec01d12d1073e00e896907a63e8412083f50f523394079401d8482005412585b90ba2084c2ed838b110a221c7708f9d0fe606540e789f103de24b40cd8897203e28844e489df0ed200720f7c58b03dd073e00a824b0b72090410981ef070a17442ed88870fe608141c58ee1039e075413a41ef802a092c2dc824104260e142e885db110e1fcc10380b707161a0407a8a171a0a24b40f78127120608c44c887b905ce283c516851104bb02840a24231802a092c2dc824104260e142e885db110e1fcc1028159142e09744e4886d07f20fcc298872d03de073c1a58caa83df005412585b90482084c2e885db110e1fcc1c28a1710da0fe41f985310e5a09744e4820502b227c48db89df046207ba12fc63b083506061228180848309cc0f7879f04e6097c120827912d208c492c89de848327c42f68747043209e412581ef04f613cc120427b802a092c2dc83f907ea45046d842798496173c0f7425f945a09e4139879f137e492c32d90a913ce255c3a3824b0b9e0fe41fa825e84f31e7c92c82788227044c3c8867f1aba006a13cc273139e196c4ec427384961e84139879f04961e845168a210b9e49644ef8231137e25a212ec24b002a35640b587f510de097213ac58b125909ce9258a2c84df09bc7d041eb88fe24d2071c415082e04c40f580ab13ae261204bc5cb0a1607e423f809701c6))) (q (q (ReplayFast.packedGroup 6 0x22147ce869d043e06541f9868b05c231221f9c2e118c90ece92583b185c22c2a1d1c03d170a0d5401e924b06e10e6616c8b7886e30b845da4355981e3b4c01e835517460c0454f43559da600f41aa8cbf17460f2c2e885dd110a3e7410f8c7506e20e2663f82dd17b50dc60ca857b0ba21774443886d10ca2bdc63685710d160f643b49021186631e45028165080a2d3c29983bb01b6168424c878d0d320d0c1ce82b686ab0dc41aa437b95e2407c62643719da617442ee88851f3a2bdc80f8c5086ab00f45d1425384a63e5a1a4c2d915ad0d1e1d48d568473058c618403da4da47846d5803c843b15c470241bd837a30341748bb8837b0b8c16d8bd8822b3e841cc837b1335034e17588ab05ca2efa01ec57b047206f492580070baa145c55089a7043a001c2fe811521aa00f42a7878901a506f692590b70472001c2ea8517134e45448048d4d037908e61a384cb086e10cc7ed800704721e341aa4239934e08e410ecb3104390d1e21b84331fb617541a485170e221e341a343558d0e0d1a1a4c4370866001c92589a7201233a4813434785120a3c02280a886673b2c4078ee681a73c3c7888f0301a6186c2144307860e3202191c4011f750c462798c9085fb075c6dd42b98bf60d1a158c2a91f021bb47c342a98dce1bd47c142a3a3da0ad212ac24515223eea10ecce31db107a62db8b008387485c81541c1856e18e415841bf8b6e306a0dec7730ad9001e1688006831716e44a8401d8ae231e2003d24b000e0074070ca9f0f422ae200ec0070f3e03840c591e105ae0e6c7ca857b033e3f5400e81bc81c315c4070818b1fea0fbc0dec0070f3e3f746078ba3034f27842e887f88317001c3d0879f1fba062616f8c2481c3001c039c79f23c101a660689e1174100de6278c4d080a312a00ec4f309de31aa00dc9e1181d001e924801d000e006c01b84fd0d5a344201bc6ad0efe152a00ec00700361b8c3ac85710af606f403986430cf610d43d28f011e463c3430f843f0cde431c01b401b800e006c3ac875f0f2a1e641d981308037001c3c6875f0eb2069c0c48069000e1e243c6877f0ebe15fc2b88759003a006c2b1800f0315006e2bd857f0ae21d640e081bf003644ac2b680e1026241745ef401b886a1324480879d0036094c83241bf8afe15c43ac8565037e33b45ef813083831adc87b843701c204c40548253202d06260c48069800e0c0c2a785d50ae215ec0348517154206f43b9877f0f1a1e2478a8ef700023bac787871f0c8e070445988b51176225487a87531e060ca42b28e948383189c39841a785ea069a0dfd0b12049069e60080c68317062c0d341bd883618ec15c41a7876e0ddc1228caf062e04c452e4189800e1d643af90b7130a045426686dd02620f9c3a090d520a200f20bbc2a90fa9049e2dc812682af16e45a7413f8b7216d45a541338f4a478208dc47f09fa135a06bc4eb0601001e925800681a73c0c787843f088e3bdc0238dd880d3175403440078ae2001a04cca4f1ab22a12034caa11a19001e2bf800680cf019c034843f237101a6782844d1bad019e77a8ef9088e3752031c09900d101560fe8d48806f153c81e842b0ca6019c1f940078af6007402a876900020f649368cc1204235bc191818d0a9e17cc7ea88c510be1e243bf878d000e035c0678a69006e065487989cd0686398407082fb086e1354034400780aa408400e878d0efe1e243b480010a9e0c8c2f988c710721fa47ea8cc10dba0f649368d6f031a018c4e6834506860bec00383e701c2034c26a84cd00ea15b484385a52265034e1348068800f175455085171cc63a5478a8eeb03aa0c240d3800706aa017c6dc4063a0421e343bf87890ed200042a783230be6231442f88bd1fde3f5466086dd24da06542b28561038606f4031811b07ce03848af801300d2034c07a84cd043a12ec8cc8ba509de46ec78a8da71bb1046e17e8d7881c31b7409883e70832095432040638baa2a8428b85cd1a763c3c78185b10c8e134c21880631c7101a61d880d3002501562bd801d031a153c3af92490002015482c80cf1cda1e243bf878d1cca39a472e86470e3e1d3446388c51032217c0348e5521e639247308fdb1cb501a62a781950aca00dc7308a69086223040348e5a81af06342ea8aa10a2e398c067c0d715610156924875f003a06340678fd502360384099815702ee015407a8ce3099a11943ce878d077e013c5658b8d172e0d3c12b4055831a055c0bb875f0ada14942449249054644ac36e813107ce04fc3c487830c6618c47368f011dba429c02a8f2c827f0624254813f19ae09243208787051104fe0c682490c821dfc0f4813f1cd906262d2891d056905de23f86b7197a05da0abc47f24921d7c7ed8435086e157c0bb84cb099211943ce89010f121dfc1cb839b02ae0e248ca833307ce006c255864104aa0ec20bbcf191cc63b7c74a87890efe1e347878f1510623baa099c01d031a033c08d80e108fe492469190b10aca15848af84d9026616c46a38d011a6e32a43c4813f088e34f2099d0b122be348c2558db481c31d7c0009249216e478446089850efe1e34070411b89de13cc64540e1899a3b7c7318f151dd60c241938bf518560b8461340cf8baa1d7c000818d1542145c78c8e63027e173406787890efe1e340708f151dd63a54194916081c3) (ReplayFast.packedGroup 6 0x196c01e80150a26023c3cf85b7194a42a41df8747086e2594685841309d6161c54d42738e8609ca29dd0a90a121b447c780890cfe1c62298c08f0f3e1b4428490a90eee1c62289c19d03362e3a089c76117ba29ac1b186c90d9a044c2ca449d84da42521ffc16518b907d643781f507fd117e68f849c83c705648d541bf833a078a047c5b7007a06fc047853108be211c41f84db002a36ac423883f0b6e136c289445f993e117c0df808f007a14c46d583e101a5117e01e81bf011e14c42db853b09b622147ce908908be24e4293453b99360b9c5f74531937e1e946528973077e16dc27a89f90a4f2de4285c2d9170913d65f782a785b23082047c1bf011e26fc10c8dab150e0a9c4df8dab030d0a9e23282eb1505061e17082df1571023e04781bf0b6e00f40c382a70b9e176c4428f9d211213d41fbcc9f07ee29a227ac5b70b9e176c4428f9d2112487c27a8b84854f16dc0c38015243e0a9c423883f0a250a9e153860f0a16144e64d87e50ba22ec2285cbb1110a3e7434e85df032a31143458c60830f1e94162822d194a496428483bf039200544fc8e9f030e06745bd44f58b6e173c2ed88851f3a42241b841878b9e176c4428f9d2112223c42487a50786061c0e48e9f033a2e5a26dc5cf0bb5061e2e785db110e21b43078187171909ee7ce827b1761034e06989a680430eec06d8020830f0eec1af8186899b0d7c90c438989d2136c100408f811e06fc2db803d1e6e0e245b285cf0bb622144478f9d1092422458d8cc3168e33443b087a5130a1b84251cb3307f70b641708b288713023c0df8f370b6e00f41c48679110e223c3f988490f7223a46838cc302b20fec4df845309462f0449c8bd08947330c1708c6517d61d843a18f31195e031a1fdc3890cf2221c3f987b9083e2de21c4cf370546308449c83891086330c63043898fe6128a151c2d917dd023e0df85b7007a0e2428585cf0bb622144438f9d0fe621b484483fb0546023c54384f4811f173c2db8b33011e17841bb8245183e056465b4465976a2a1c61242a38b6e173c17083b70bb6221c3f98b69209217841bb8245016e05645ef82a287f716dc2ed88870fe6133423284e912720fea285c0151936487c1708c20871316dc1c485cf0bb622144478f9d109242244df8cc516360f641d48cc3172d0e264df83888a07142411644f5852e2c6c82480b71f750fee1fd84ad85c22cca1fdc2e107f512ae0fd803106c609145484465911e21242328b47059a2cfa232c88f1092221c3f983a9112e330c61644518e8646aa1c4cbb1083e2d920dfc1bf09ea11444df82290712303a228c4f5037e12b401e87a90246090407784eb0b6e175400a85cf0bb2221444387f310da26fc2fe84510956119404785170b0e2fb2228c4eb24ce114227acd83095a06fc54389bf181e0b8c63f4285833a0a1212ac3bf1989061e12282f504aa0c5c0c38bac89b31dec6b344b589d22ed2259ca550f7229d2256cd61096606fe2db84b51ac212b449c81be896b358425a424f8222136205dc24f0175136e34d859c89b3098c9274021a1aa42dc0e58021041d13561ee8119052e0edc8b492110206000c0128be712a91336624852916d1130624b8ba2896b00f463d44b39b562a7a256c5b71746125c607408f83ea146c682820302c6023a1c2cb65112e3112139c5c9042e09cc2a6425585ea0d7c122831714122232126c37704a904b61eb812c811f14cc1c2808e80cb093403244ab88a22caa12ac24504aa140c18e44a790aa31e2251c7b917dd126680f8c60892f0f2c4fc449589da165a23bc35308ed12461e083c51721123e76990bd1899107e1d485b90ba20f142ed81a9083e3b82243c897185d12162768c6688ef0d446144475878a11c61d3827488db294c44b8a8888d730a42948b4288d32c4c44b8b88886310c459342c9869e0b22228c0c108a23872232ce2d017e2caa01ed2490079118e1ea906a88bf2e5c1a8902d1aad117658d87b916f111661738b2080970d8c0254457963e0b9c59e443b82c610ea22ac5d123ad114e44b87b9179500f6168803c886710cc3dc44518d362da221dc199138510de271896488671fcc27191348863225c5e2442d81822c3219ac3350e2d0fee56e83fb17f50246048814888571a6c5e843f99fda0fe2214d0bd18c90fe652b87b914ed087627484eb148106f61d38be8807b00f410e81bd249615ec1fc8c90883f075437c43f58f4232420e7c011039d06f624483f481a706f409180d285531bec15440e383f6038a176c3d505d91066003801484871164121441187aa1db2097c3d5025d103e1e2878480970edc02544098ba647a2200c5b90bb10ff632686be87f313b41708c1087eb00f42bd924b07e713a42718c8a87470f0c1e28b8286ab0d4462c434786a20d1a10ecc75007a15ec2718c6c837f2e8c85e8c50807b06fc01e821d0f42492c612403d837e00f410e83c30f421e7c1aa83a3249640846488c650b6e092a1d1d24b17690d569258b0a843b3b4c01e81bf15ee2e8c3cf82d7077e40841258c50837f0d541d185d1078a08740df85dd110a223c7ce8849043e065456e869d0c1e0ece602868b17f508761d1835507662c0410e83c50ba21774442888f1f3a212410f869d0c1e065462c868b187d0ece1aa83a30766492c2e885b70bba223c42483c50c1e)) (q (ReplayFast.packedGroup 6 0x45e1a7808e81ef00bc62c80d197f200c2047c555112d00c60178021018e00c45568c7505d626fc64840318baa00f40108135005e00c40638c59033a07241268e9f06a21e347474021811e00c4017803d018e03441dc80f707720f7c01090d519e642dc4cf81cb12b2254c08b80b101e60f344c240f7991e173c126849118b20d445d590bd04ea2b7c2d981bd02b20982068c0d1200e031c01784db111e212407b8b5d068e31d207bc02f00623162068c0c7005e00f45ad8dab0275031e87e808f807a096c018802f011e03dc61f80150b9e31640ce834f18ea0e941e082cd03522104423859910e220fc2ac81a50e8e3632047c08f048200f412d8015006200bc0e48273187e1ea462c834f09b23aca047c0c7005e096c01e85d5026a401c26d8887111e1fcc424846d0536023c85b89bf023e034214dd00709b6221c3f985cf05362ce49348d8308610a6e4ad8b5c84b736ac07b413d8c5204f207bc031007a07240178c8f187e09cc07b824d092211dc12d4273833a066c5c8425b8b9e0a841d28ed7035109362478b9a81ef1ea474f40c7806200bc01e9007191e136c44387f308d242f42354031818e00c40178d6318ea093407b8c9105c2306a126cc9105d62ab2068cc3f0c1e0f0c53f82eb1831031e690803181a20bd401883b9007a1d843458cdf06c601e40e39095003e18f439e80c6834b136c2cb83111ff90346018802f007a069464780d11dae3b4c1508c3e83bb077459c816516b107760b08163187504ee638841f175100c60178b5d005e35a40ee813b18ea1d840188411037d04ee803803d005e323c26d88870fe604ea0eed00701a300f40178d69191e136c4428f9d01a1044e3d2811281a32eac8448c7480630d8c17a81fb095600c414d8c010e7a03420dfcbe905b2306a09dc897187d023e2438b48805f00f42db808f0f3e04ec1f087a1049a06fc01785ed0e8e326c66885cf18ca0d440ce825b0bb222144438889104e21c443287ed10963ed42ac81dd1892325c2d0851902b20ee4139402f811e04ec126803d037e1e7c3d08c9b07c216dc5da83c5211210240cd87fd09c613ac3f687c301c23f7492c8c2518ca0d4456f81df05b205640178bf30776036c10b85c9192e26f44c9874b209d06fe047813b049a1e843cf8331072e06fc3cf8cd10b9e1e842db8b6918ca0ea41a8819d21de325c1e885d909c6161c64543d187520d448778c970e86221c3f988e90f7205648d58bf2837f17b43a385b719a22da46248c65078206fa1cbc08f007a04ec12683678f42326a198c03d011e04ec12687a1193616dc5b48bb5211210243fd84e30fe6322c683854c849b023c3cf85af049a023c09d879f007a0cc413c836716f23f742854367807a023c3cf813b049a0cc413c83670bae1384844819b0ffa1f0c059cca50da242a41c787470ab6109429d84d709ba421405989f486cf2fbc7ee82a6866316dc2ea82c306ce173c20485d916f222144138871072e0b645c286d306ae2f743a38b97078206745118fb506622e345d682f106ee2b521cbc35306a22e340898b9686cf16dc00a8bb117de0f1415386d317ba0d746308c87033210da126c08f02761e7c01e85af0f3e16dc1268367072e2c6c20484e316ae1a1428043978b6e32948548fdd072e0e3c29390890ff61fcc3b7877b11d2481422943678b6e0d9c58d827908110d9e13c85cf0b6e10242ec8339110e2e343f988e91a0e05642288bac849b16dc5d88b65078a09342708fdd045a13d2126c5d10baa0ce44b28c450332044c630413b807a023c298813b18f61e7c1b38cd118a20674126825b0bda1d1c2e780f303f616dc2ec888510e23ed42ac8c790a3217242d884d3216d096e2758dab01c108ce249848d0465093609d85310b6e00f463d85cf169e09345ed87b90fe6221c2ec84e918fd0936047879f06ce04ec2f68747007a31ec2e78cd10b6e096c27485d9169e314444288870672067443887f318663ed463c87430499096e09d853118fd07d63f881f50fe904ee1b3808f04b60d9c1e8808f0f3e16dc01e85ed0e8e04ec2748d8307f2173c2ec8885110e21c44328cd11076117452c8b47165603040ce869b08bd11762db85cf0bb2221c3f9856087f300545f780f705ba308209dc3670a62023c3cf803d1b06117409d84eb10762ae209dccd10b9e17b43a380f303f616dc2ea85d9110a221c43887f310ca31940ce855b0ab2213c2d085190a3a20ec07783f909360df409d8517098a16c42c385cc827738948f8876f069e38a471589af20ee04ea22ec83b00290d9e1b3808f0f3e16dc01e84b518f62e8c0cd845d0a620d9c63f84b5811e0e163cf91f286cf14c41b38ba3007a023c298836718f61e7c2db819b070a117627489650792496462843858a6231fc1b3cd83007a023c1b385cf0b6e0e1425a845c870b0d9c3cf855d21fa13a4271819b0b9e49646b383850e8e1ff43e18c65109e08ec6218587187115760cd85cf07a61e7c2db85d912ca221c1e587f30aba15861b784528abb3f7459944b58fe6221c25a85d8870b407c30c83cb13950d9e1e98bb106ce0e142db8b6517de030c84943858f3e1fc47ce925909310d9e5d8879f0b6e0d9c1b7849920b60e1224cc5d1093115560b08d2e8a9b161c64b4531811e1e7c2d785308a7f1dec8544531811e196c4bf8ba30a62) (q (ReplayFast.packedGroup 6 0x16e42da8b14804707b41bd8023028e326c234879f20420b5c1cd83bf033e2ed463f8c6507662da42bf8c970ba22c2c1a8843a876715fc19bc5d116160d440cc89c302b22944125c2d917e5051e3d08c7b08d21e843cf902105ae2e8c628839b077e067c8178147049613b419b41478afe2bda011c023028e326a11ec031160d051e01181ed05c231ea011c46906f607b41d98c7f176a08f41fd84190ae23f5427f83fb01be008c0a343fb8afe0fec20f822e847b07b41d98c7f047a001c45543b383da0b841d9446b89da320a22fc5b517590ece1bd81ed174615fc2b883cb205e2bdc77090bd032a1a2c628423d877208f2180c4f30601088e2748484842f085c17082d916ed085e5d082dd16dd07b65fd8179a1fa05e20c0c4f3091d05e60bc821703da303c0c081ef08bd06060bc837b170a060460f86c7166616e42e889b10246176c0bbc5b9078a174444288871f3a1fcc111400982ee0022111c5df0442088c2f041ed82f2162c0bc837b170a303c60f83c503da1e7c22f857f1842124413cd259180907b61bd81ed170a303c235849302f2126c2bf8c208447001482441ed842e05e41bd8b85181e307c1e2857f1842088c3cf845f03da12446024223842e05e41bd8b85181e0f14246817b06f2088c770421782f2162c253837b042e11ac5c284b5181e09e41d944b5970a303c5418b3308be049a253c1790b160dec5c285d1042e11ac2538c0f15062f0460f8b33078a1c843f883b31f3a13ac11086d11946306a255c1271665085e1bd8b8502f20ee40bd84a71506303c24683b309c213ac60d85cb08fe328410b43b3878a25942558195076512ae1e289650346492c61044a7981e2a0c1758c2484470654111449b878a3b840d18cc9180912460d18471994e342a235c5b90b6a2cba0bcc17917f5025e04b8a5083bf16e43604179a1fa0dec2388add08be17540898c0f170a30140cc835112861fec3fe87f30fda05e459985b90752081423585710b0e30840e48c1508123a3c0ef844f0f1e3a5a0bccb85181e17540898c0506a206642e880b307723e545e082e5138a05e4541445f88be303a238cadd06f6124424d85d500622e140898f95181e0f142e88bc108e23012089c7a52042044a248c37b0922126e5c28c0f083e2cca249cc0f184a0b9c5e0449180620dec2488983091a2e142e890bd0bb622147ce8c0f23460eca248c0311f2a034a247c1a320f112362da8c1e876b154c000437b876a2fec87e837a877b3f3c935437b876a0dec60743b5876a20ec1de4487817e02f45e243b5876a360c1dec3bd06f630ca1dac3bd151a0ef44df82e305b62f2208ac3b502290ef66d590fd06f626fc63f82e3153d08ae4df80d2842b00c457b41cf8b2631b20d7c5b5094d04ae28d8cce822b172c86c822b0429043e63684ef0bb102c61de80b081d7043c30989f3071e06ac0d7812b039e045407544778a22037c92b446d987e00bc575446b95ba058c60f44698afe00f222fc7a118490dee6d5837a88bb1e84585445b85b20b845f944538a2243b221bc5b9167d10c665a9048882f13cc2758afe881b154c78643e185d60f821fcc58b1fa90fd633c801487a306cc2e7801486f70dec1e883e185c22a0a1e8c2eb06f50f36356854a872f1ab4532437b86f626fc55c437b937e06221bac79f19a102c60fd83df01e617b485b80b121a90dbe6d6852107cd0da623f85c720063f14815428787b21d841b681ad1ae5050e27f921b050e050a0f5ca0120561c1c0f584031f8a1acc26b802b21ee18141a3c10b087108f62e5834682a712ec8018415047902c6058815286ab1e9438987790f290d260da81ad00490bee36a859a82e70bec0b9920c868f025c8e04169882e12e2002c14d02d2001217cc11105f1025e06e81f908fe13fc04b845a85f31b8420642d5873a0be416a433181421a1c939432381423592124c0a104910bb606d83bb041e05bc16080a10597050413a82878216004a124c9f3021e06ac0d78025028105fe3418249052104364f6810d035606bc012817e838b0f646c340bb86da1d846d480a11b4a098c165828705da071408180bb002507b691f81ed0d1505fe050814082e305c40bf801286230da43b34299848a0dd419142758532486a117c22f06922bd2117c2e105ba2b4a048c10b012104ee117865b027508be584813b045e09d2164c8f115dd09d6584813b248e09d214dcf9920221c6a13acaf704c32b6416c8adc84b70b9c1758a34849b2aec579816b15c106fe7a68e2709263d6209dcb0902762c2c3d7876315b20b747ee8adc82772bdc585813b034b0b9c56c413b96162bdc09d82e115b904ee57b921f05d6290a03cc0790519034605980f7006200bc0de80d118b204ec87e8c3e827706f41208bab0ba20abc11d40b380621e7c2d780d1007a00bc018865b191e173c07b879f175609cc0d287fd1f3a1f0c442813b187e215470285d909c208b4059413b805e00c432d8bab01a2316401e8c8f0b9e06943fe882b0fda09cc07b879f05921c14875874702b20d5c09d83bb2102323209dc1bf18e903de018802f01ee04ec0dec3f518e904ee018879f0b5e03dc664803d039200c40178c8f04e604ea0d2d08906f504ee09d8e8f06aa31d209dc79f0a7d04d61e48d0a81ef0f4c018879f06de00f40178c8f200e03dc0ce8b5d187e) (ReplayFast.packedGroup 6 0x3e6c5a74113824608a458d8065022649a42e7812b8afe0052089c22916f1042e9248014821310b47278b70820b068c207410387923142072c39d07260c6a066c4b3155102d62da89e50a3644a2032c0650606024c90f804b809601640328303012635f4162845c8097019418180930096019405a8303058a024a05ac0650832173c02c810b016a04ac0f485dd110a3e741648aca816b0c0c049806519b2106402c810b1f2a041405a80cd15da28ec0c08af481a313cc83c40cd9486049c56140b595922b1c1758a3280b301941818093016a1e7c068805924b20194068810b000e0724032830301260a5c06680b50f3e0194089810b08320c0c049839b07ba40540cd8d1707ba046414b810901ca16b436f81030db1044e05a879f00ca0c0c8fb8092816b019418180930062016400383b7021602d417a8fb31a8e1a2c66f849d063502d6181809300ca00c402c8f95022501661ee8119076e037c05a83a100b1044e0858065000e072420c8303012633641ee811900620edc14b8109016e03942d686df0226066c68b8e9f063e1b643bf878d07ce336a089c2d709b6221c3f98ba320922c6a084c2971f7502d61db829701be02d408982b703820424009410387ce094a066c6ad07e10196181809312e60192062c02d06c90196032839701a2069458540658606024c4c682fd072e21541af80c505aa2c142da90cf02ea2d441dc81f9160e019406640c585aa0bf41cb90cf02ea21541af8b51077207e40328399020610a2032c30301260f5417a83630eaa03142318319053a004c13680651225040e1cc90bd18a2040c62e43998ba216d48178bed08ea31721afc10b06be2ed21cbc30319b2024a17ec3030126263417e8b0b05fa43f41cb8b69083e31fa1cbc10b17690bf617e90fd034b069457b42fd86be43f417e8b4f05ce2caa17ec303012643f42dc841f217a0bf4628435fa1fa0d7a1c3c5cf05f200521afc10b16f20cde1738ba285fb1d8420842d58606492404942678ae2325a081c3c50b6a27e41738bce819b0e1c1e283c915d902d614e81030906033405a410982120b52125cb6511e22d1a122c3bd080108be6aa8886843b099c33e828e842f1cf449842078f060c72102c1d505f9078e32c866a82d30ebc2dc820482a70d7c3b3412b843a105c51e4113852e0edc5f3410b860608a404941058b722b0a06cc5c708fe042c08280d902d2004a049d0fd004607b41bd85d50256024c0a983c3040e1e7c565811315de23c40d187fb0fe6085c3a182d915b2215456181e30bc1085e2388b04840f04ac1bd80230126081c2ea81130f4a153c0e489c115dd081e049837b159506be6648aee82a72bdc049c12b004607b41bd80b3012606bc1038743079a0dec0f680230256024c0d7820710aa1e7c10b802303da0f0c30c87fb0fe6066c05987430a5a1b8c2a7837b0baa044c0e4822f1d3616e42f090490e6610240ac80b7116a13847568895082a14dc0a986a301120004547802d0cf6242c74b42178baa153c08981c9172e06741a883771d1d081e1e182170c321fec3f982071faa1024270822d045e341c201422f85b22caa103c3c3042e02cc3cf90cf02b22b7c1a885d5045e16d4103422f82263172103c6190ffa1fb43fd886d040d085e05985d5175a044c5cb819d06a2085c47c8b1a842f3e541cc41af81662e8c0d7885502ae08bc10b4153a00612042d5874301121e5454786cd02a508be356858718da0fec6d68a9e842f02cc42a83cb0c321fec3f9854f17b62d3c9358231153d06be5d181af0125081e4de87470a9e17546b6853506961cb43c886850b2906be1e58c79137a1d1c3cf90a8812702cc0d78207083e0b6410b88550766091404982df14b1085e24b840b072e3f52103c1af0166085c42a82d709b6221c3f982070d5a10c458d4217835e02cc22f84db110e1fcc1038f95175a341c58d4207873206be5d18497035e055a095c02303da0dec103812b07622bda095c0d1042e0e6c1e586190ff61fcc09587a1045e2da42f08d0702b2114464b422f8f420e6c1e58bf9066d04ae1cd86190ff6066c068812b02ae25943808c7e825721b41cd885501ce172c528902f02b204ac4b2421781a208bc10b8371092e107c8448fd51f3a2da44428597005213842768a5908fe415c06f9022845f085c0ab84c0842f3e540684207804607b41bd822f08d2085c1cd83cb033618643fd87f3040e1e84125420787361e7c0688b4f02ae423c102820712ca34140ac80b709c231e43a18ead06d22074029445b98da13b463f4217842e116c0ab4217892e085a234c469045d117622e8af688d3085c1e583b901a221542058bf908d21e8419bc33718c911a606880d303360f2c81789650c321fec43685cb238203740ac812b89c240bc63c812b2055102e1e586191f3a221424b89e5205e100e16c8bec87372ed43d08ba2870f3b840d18c6515da0b9c5684023a1fa008a09bc4ed16ad015623f84fd02360e1c21a802d081500ae27f847f0b8e00ac09b819f00aa100c08580d9206d008e0f6802308d20e6c00a8c7b090a12340f782a2891b00bc583448588d20e6c647446980460e6c00a82318f4a144423f80390da242a4245810b09ae1d5c118843b805a1c4a0e1c5cb00b603740e143fb89de069a1d9cad9083e2caa1cdd24b00450b5e2dc8b1a828f))))) (q (q (q (ReplayFast.packedGroup 6 0x57c63f40c3819a030a084cb4f019b00140b380cd02f205a40938099021203bc3d28e2082d3033404c816902cd05e60b380cd007202640b4c029024e0bac5bb4029824e16e47b287f3110e00a2066c1670b7200140b485d1036202140bc8a6d019a29cc2ee84e303e105e60bc8005010a2a3416c8a831256493c3a3825904c60cbc54a41b1807205e60028a79000a05e406982e7249e445412c874704c60cbc5494179810a2a320b4c099000a29a20b3cb2b05ca001452c40cd824e221c3f98d590b1603320aec09914d1051e3f88d59156104fe17987ff11e104165ec87b918e500162c58004818702645d140af96de2e8416e8b7c80bf2dbc5d08b9b01860e2201ac34d020900261e18b84800b026404280090f36001401a805f0ba2176c44387f3004d017e5c381e70fe6221c2bf8679173d00d60028b4e804f009c5eb8d591785009e3dc816918de05ac617400580121e6c00280270ba2176c443888f0fe6212401a82cd00be35640578bed05b21ee460b40af8da60b4c1318c5c80bf017c59982d919922c8202fd229168d00d63cd85d1010a00d402f80ad810a2f2a02fc5db110e1fcc3dc8c3e806b021459f4027800a0264115814d004e19e404c8973170a0b6414b4027910e0a043f98026800b00243cd80350ba20f146dc85db1dc2221c3f98005036635641298bec800b1e6c2ed88870fe6048c0428217015e17848248bc712ea2f241708004806b002404c8035029a09b40bc8596806b02145c582e716d90026004813f01322e8c2e885db110e1fcc01a8227036100d65a78009806a051c01c83c50ba2122414e85b91b72176c770888700be1fcc2f090491ab2059c0ae80ad04a62624004429d9faa06ca0a3c14700690a06443888f0fe621246ac82cd05b22e4c8e18b7e828f02640a3814d04da19e42ed8281052f15fc5ba428185b215fc1c38b8084db221c44787f3109235641668b9316e60b6405d8b7e829b026458d403584da114c1e285d10912021410b85b91b72176c770888700be1fcc2f09049029a00d4056828112ea0022140c2e7189109b604c822b810a2e32113cd5918f108769138687066906ce1e285d1074a3b840d48195069a06ca10bc08508ad079e5888d59173906ce251831108b231920d8c085186503ae0f385dc81ab162463640998b160262057c2e70f7230f204cc099015e0904114822a815f03ac04ccdab07a2026411480d507be06c45eb8fa906fe02ba0d8cdab013203540d8926901322d8a0d8c9b7153503560d98229013236ac00a80d514ea0bac4df8bea81ab173c06a81b102be0b644df8c1c836326fc1758b6081ab26fc06a8aae813306cc1ef8dab013206c400a85cf13ca221444388710fe6356410b828083630f7c6d581b1044e00540ca821d13c906c65a78099813236ac00a85cf13ca221c3f981b11ab249a41bd80850c9e0bac5e441b1813206c416f8b32836336ac00a89e5111e212413682cd03622d1a136c099010a0b9458f409987be36ac0428ab513ca221444388710fe609b404c8217844e065410b426d9b562ad44f288870fe60a5c1bd8d5904d90a5e6d58ab513ca221c3f9808514b2356453682e70c9e2a2a140c085150a49a45e1426d948e0b64524426584520ab2125cb6909e6296210ec88510e2085e157884e82f32ed42748baa80430084565415381b243da081c1fd0a464442042d0fd060602140bc815302060dec16c8ba282a7040c181808506f62de2081c06502a6301c081415380ca0fe4081c21702a60c0c04281790796008c2e7854f1dc2176c0ca868b05b2040a10bcd1d00c9054e181808502f20f2c0a941f18b2629c20e0cc071fa9060615d8936805300a45da4103820604be63d81a318a1040e2e888851f3a177c081821e810b01942c58973045202140978b7902f70b9c5da417582ea2de20bbc3c1172d05d617282e714cd04be114808519b22e8a089d00f03e102164b98065022602140c0812f1f5e16cc0ba82e70192326a0bacbef17a201947d785b3078a03960d18ee081ab0bac55840c9878a3b840d18174810b0194089817b077207e40bb923f237e15fc06480d507ba0de405080850f120394147826512a902161bc8ef31cda074418180a1195e164c1ad81f11bc60874211907b106e3c0478687d1010905de0328113180e0fac2bf8015025e17442ed88851f3a23c4628412f87ba0de40bd83b903f20bd409783610c7a085a0bac2e718c9044e114811316f2044c032923d17b60f147ea81538ba201942ed8ee1110a06547ce868b17a223c42bf8bee822725cc089822900ca2ed491e833682273f540e081130ba2176c4428f9d00ca48f45a78db90bbe03d40ca81530502092a089cfd50ba2176c44387f320ce05640e0806502260de40ba8db901ea1e948b48357073a0e4c14f863d011105d62e885db110e1fcc3dc817482273f542e885db0382044c15e8ab111fe0dcc0bb8a9e838301940e08b69247a0b9c5a741c19faa044c0e08ab905ce336454f425385ce325a0e0c5d10bb6221c3f987b9110a3e74032857f02ea177c173819519361a2c0d2c8f118c905d6032923d05f231d2089c1131faa05d42e885db110a3e740919249002a23c449c8b4682eb044c09381750ba23f542ed88851f3a048c924801511e248bc49c8bcc830315fc032417587ba044c2e882e524d2) (ReplayFast.packedGroup 6 0x2dc72580f50a12097205cc159192e05ac14c8c48814f221c3f985e103da05ac60f409181be13fc2e38dad015e1c1c35380d9011243dc36e813106de0e7c6ad408b817a00141248ba3000a092402a8371170901562818004804b3f6c1914003800a015400180a11bf9004e04590b721aa041c08086ab035603a4012833a8007015400285d50a12025405081ef0646091c1c0817f0122485487680a70006004c2c580b923aa134c2e6875b0e460bfa02ac9b701762d3c5b484ad000a015406480d5018e401a06ac4ad000a035427084e9022204dc051814501be2d7206ac5d11c96177407a888f10920b343048b46819300141248b1a80ab2cfc02a80bd0046001404a80cb07f20322065c68b036a0d240b8829881930f140728b46818f037c27f913c817b487c0024055800a015458d40bb800a0b0406d83bb041e05bc05082cb000902d63d2853a8167141c84d40af8b8e040a056c1d1018d026e0e880b2813307a409d405983a20162049c3030125008e181802280630744018402f891200ba04ac0cb04e901de0e880f680bf119c252403b807604f202ac10d06f5013e1688014805311fc2e384ff03d5006e2e8822f0bb500164db857f000a00a400d85b7000a02640428ba3186631ec4f288851f3a23c4628836d009e10140e7404f93ca221c436851b010a02d4299830906160cca01cc5cf0ba22e7a014c58b18f1006e002801b18e9001601c812b000a00a400d8be90b6e17442ed8085039a00a42e880050072006c5f480ad006a0f14442888f1f3a21242ef8221130e065407a834b17a216dc53c80d70ece2f0201cc57f0b2600145f78005005200e4056812317c602140e685d1006a16dc1e281f709c6392c2ee8ee1035220fc0ca81a106962f443b083d900020d141a185530aa2207c1788d391e720e3423d847d057e03f201cc00500362fa2014c09916f200162bf8004804f025454640058b16009c0148005054e0b9c4b98c9a800b16dc1738005010a00e402783c50ba20e9c0fc8db91dc206a407a82e505b2068c1a5805f184a3014050832307b20a1c089814104d20822027c085007216dc172805f12e602ec064403980720b640f640398b6e0b9c1e28ee11892068c9148c2c8053009c00d8c8f003638141e285d1074e36e477081a901ea0b640ca81a30696306c3b38c58804f006c04c8bab1762006c04c8313010a009c1728a68804f009c27185931749009e2e785dd111e2e3442482d9059a05ec0778b848037009c00285cb03f2026402a804f000a015400d8029004e026401c8589153e27ec2098cc48073172c0fc80392221015600281f900aa067c04c80270052015454f801b0afa40bc03b85d1021d01de5d084951731015600d8029004e00542e789e5153e27ec06a902f234e31da027d1110da214944b98054803722147ce8029013201dc027924900362e8a03bc8851f3a00a40138099002a173c0278ba320fe23c4607893918a1013e0148027153d00a62c58029004e001404c80770b9607e402782eb17e501de014802714f100a61728029010a009c03b8a8c812b00d454a40778b16017e1e285d1074e0f6c0d48ee11b720b641a5834d032a03d454187671529013e888924b007325cc01c87a50ac648ec854402985ca0574013c005001f10bc1c991bf02de084406e86bd09fe486c0a180950385001600280f50052026c027800f023a162c2e88085004e1fc47ce82550441003e027809b0052001404c847f09fa02bc00785c70ae61b4408d807700be346c0908d250e0e07fc35180f11775017e368811b00ee445433285890871003e04287a512e6003c2b18d1b1866064402f40af8186013a02fce211cda05ac05e404f813600a400280f50132042402f8111015e174409483cb04421fec3f98105000a0264014809b0212017c08880af0ba203d409483cb0b72013c2748c74825330245dc8201181904260148c7f005204245ed82e9153d042604c80050052026c08485c70206036208ec09900522e8a084c08517462f6c07a82e90212044454f41098ba230cc63c8d590fe2303c7ce811c81b313fc06c40bd953602f45eb40eb83da356460540cd8b6e035a04dcb4f0053026c06680290ba2001407a83c504423e743fd87f3110a049c075808514da356453a857307e9026e01480eb019a16e42e8800501ea0f141108f9d108240fc1a587fb0fe617840ac8113024e021416c8a8d028e0b3404d8a951506042404f402981d6026452d809916f225cc04c80eb019a00a453440eb819a16e400280f51b7202645bc809901d6142a084c1ad02e503be1988b9681d7044400240cd800a03d404280cd029a17441e282211f3a210407580ef148e2c7c1668b2124522c72077c3a705ca0b644c38a4b14920d349148a4c81d703ac52382eb165103ae17282e714ad0336002811116560b6459940c3a49608c2053c21d24ad001604c8085000a033408485b90186029c5b78a6f17aa2f0c2e884eb01d5029e04c8005019a042406180ef1746174454f80bd24ce383c1c180a70251017e042805f16de29bc5ea8bc317b21744483840680bf017c2e8815f07de499a0afca9904022a7202fc5b900be298443387f71ec9030e01c81090b72033404c8005010a030c5b78a6f17862f642e884f30bba221c3f98d590b162f5a061c109019a001406185d1153e)) (q (ReplayFast.packedGroup 6 0x4c61f409980261e7c04d8025003a004c61f85b7034d009600e8013004a0b140f682df1ad6004c619402580261e7c01281ed06ae1b4c3ae87570189009600e801305b62f2a00ec0990026003c3cf804b0b1615fc00a80c9004a03540f6835724521d1c09a801c81ab003c04c804b0afe00542c5802501921e7c1e58470819306540d1868b003902de4428f9d034902c607986e106f5026e7ee81ec8133004c0078a8c80ef004c3cf8c1306f500960078ab0804713cc2c585b90161004e3cf8fdd0026008c00780e1004a1e841718c0e804b004c011800f01c2062463f40139b061e7c7ee80c90f3e02642f6874719a209040fd82d10046003c00a85cf002602dc27980d500ee026c5a38b3305e60f1c0ce834f144600944168b6310f228fc7fd40d595ba0b6c56c4013801e296452180131529032613280999b46360c3cf8fdd013102de5b48b0b0026319204cc00f01320b4400a80c901ca13cc5fc81c9016e2b0c58d8b4703360d3c1be8e8e816f02dc04d8add03022b6204cc79f1fba032407484f3001e0b4400a85cf17f2026458d824516f10266279858b1faa359c3a380d516660f2c04c40d581aa307c0c08bec81d31e7c7ee80e5801e0b4400a80c900462fcc5da8b6903023092017cf95155a00bc52140c98f3e3f7406483eb001e1e7c06d40df80da071a06dc2d1156a29a45418a430796066c30c87fd24b220ac6b38a950e8e288a064c79f1fba032206ac5cf12a1032600790590f3e0b4455a8a6914b22a0c8e38a4324b2162c54a873f156102e60fb813e8137173c19c40238cb626fc05c80230f3e4964854924b0e8e00e4063800f24960054011879f21520c843ab848b24b21b4405c8acb171e026c289834f005a13f41aa8e8e818f2bdc11d8c508173008c3cf86d11fba42a424587570d0e0b0c05c809b04c1008e3cf8fdd004502e627e843a80471e7c2bf85af001e1e7c00a8023194a49648548593077e1d1c20980c7170a2ff453d80b9034613bc4b240c7801e00545d180b907f62a7a05cc599025e18d2011c00f002a1e7c92c90a90e8e02e416f80228173003c00e8a1d14d1008e5c28a1d1809007654a800f9ad602e4007879f018e493400e802300e731243d08c32803b02e400780c700e60e6c3cf9021019200743d080d508ba1154133401d8172003c063807307361e7c81080c901aa117422a801c81ab02e4007857f018f0d9c63d40b98f3e3f7400780b92496308428182a28173003c9258c7a816f2b2c0098b968163254463c40259f9a213a007c98d001d004e2dc80b0801f35ac009800f018e16e4012809308ba02e43d08c25189202c48e380b718c902e62dc8c0f186602c48e38c51016f0dd41cd402597f2004c6d5839b019223c43fd87f303460f24012800f018e16e44b280d50f42178482480b70b1602e206ac01301a900965fc800f00261e7c012839b018e16e406481a30792032c4b280d50f420b6461240d58b26116a065cbdb0f422fca064cc650f423142063cb4f0f422da2009cd6b002502f61268239017705840b28b4a8027030c00980bd0f3e003c06383c500ee401c05d40c7818601dc57b40bd8186003c009879f00ee16bc56540b1833a045a014c665068d004e0618012804b00941bd40138b16140c009800f00520f142c9879f17f2401c8548747013202c462c8e35191902c62e780b103462f442198c548163259468584e3190902665b18e35168d00a6009800f0b261e7c5fc9007194a42a41df87470052313471a8c6e8053153c09789651a16138c63440138f3e3f74281879f001e004c2938ba280270dec0098025860602c2007c025013203740078091005102d61b480af02a5003e007802501323f2c22e898d0126173c2a7879f016a0e6c0cd80bd0f4231e46198bf908aa314205ecc971892059463f89db189102d686a8cd1237e072c8454099804a003c1c281bd005e1172007c00f07d6164c01281bd0b6e26346d5839b01321e841d18c8b09c625945fc81a318c90266012898d01320bb45ed4099981e0b7463f402581861e7c0128dab01362b2c04c80b5078a02ee58080bb15fa1b441ae40bb89c625940d18bf915dd02d6012817d01362bda012c98d17f2009405a40a7911e212430783c31665028e59f841f1719022e06180219ac201540188af700aa01940188aeb004217441d28055011600d40188aef1272028c02a803115ba00c41d840a380aa00f40188b0700aa01940188aeb00aa00c401085d1074a00d40d7409580aa2bda010cdab00aa0082045c03d047901564db8003817a000c0458055012a028c00280a709fe037c2dc8c0f07961a0407a8144812b0014053858b00aa022c0018477012a17442dc8c0f18f2116c1e5818b186625942bf80cb025d029e2c980550116174400180050b1602ec2a780230a06029c63c818b186502ee02a80050176140c05340bb8006022c2e880550b16077c7ce85b90bba221c3f980eb0796087c097858b000a025402a808b0ba2000c63c818b019630ca053c22318e6138c6354055817a164c05d800300aa0b8405384951829015605d800500aa11dc06f808b00060ea42dc80050172006a05dc0050122015604580bb00aa164c1f9846b192102ee00280030ba216e42ee88870fe641242f080b70176162c05382e1017102ee00185d10b72177444387f32092) (ReplayFast.packedGroup 6 0x3f540078b1b014e27aa013c00f05422c6a011cdab003b000c00e8353004643540ca80270b72023a013c0230452001c013801c80470074001800f0046107c4ad841902e9008e001802f003a001c011810a805f00f400e4023801e0a84056401d803a08a40098003001e00844ad841901a500860038013169d0076001800f003a00844ad810a8043001c009800f000600740ab8b11169a293c2e884f30bba22147ce894312722d02001c021137e000c11480208007000c01a800300262bda001c021137e0084011800f000a004c0018219005e061c232402f800e003c0098003000a10642e78a87004e162c01784f3007100be170818b183d009e2568b688047001c009800f000a000c20c85cf169e31fc0118a9e8043003c013808b0041009e01080070026003c161800500950086007802700aa008417c802f006b0ec456e4027805e001c009800f0096001420c83a5000e0c0c00785cf007a24e401383f7006a049c5a3403d807a0fda025c073158500f6003800f00720b7c2554039830e2a0a017c00f005e022c017802d12e6004c06a858b007900be0178013001e0254009800f08320322017c013001e02542a780070026003c00e91150ec2055c54f8ba318fe314409780d0803b001c0098157153e031463f4007801e007401080c3001e007401080dd007200746d5802f0096003c00e80210b96037402a800703f20c0c17c805b013649540048a511f8a183c03d81c510821d7c13d404b800e00bc1a9801d074a003c2e782a108be06a4004824f013100be007801d0042037401c800f003a008402a8007005e0be4130402f801e007401085cb01ba01540fc8303013609c200ec01d137e00bc00e804b001e00c438e801301a5012e017801d00d202c4003402f803a26fc00e802f00d2001c7ca800f00620bac585402f803a01a4017401d803a492c00980b7003b007400387a5001e25cc8549259058600141908e9f0096003c0028031159a28e200ec0150b9e001c1d28303001e007449c802705d62ed401a8c64804f009c534401d87c2062455c4007803a15c400780070042030c00e875f001e001c01080550606018c03dc5cb01ba07e402d809b24aa47047e28fc880c7007400780070042172c04b401d800e36ac00780070042037400e803989fe024406180b4803b004c003800f00aa40bc01c80210606176c4428f9d0b9603740fc80c300b6026c92a8a511f8a0714065400780c6001c00e8133002649240694063803a26fc052801300d2036438e80d301c61c740fc8521015e11fc2e483df01ce04b40c284bf1182018c05586af0d4e0f9c03d80890262078a052c013003a01a42ea8303137e036438e80d30b9607e48888a5101ce05447ff902b09f21652034c00f014a001200ec0690ae2004c01c8069018e162c06b911512e624e43a38af5003a2e8206bc01301aa00b463f40d5801e00c47698af1158e28ec06b8ada818f004c01c80d501b23e5406d911512721d1c0638ba281b71b8c06940d9801e085206ac58b00d3004c034924b016f492400380d280d300f4009902f001e005401c8a9f0bb622147ce80d500d225cc49c80b7176901a60098069005b13f43d2802c81ab004c64f902f018b003c06240c9800a2bda01ec013205e00f401c80c9007a005400789e50bba2a6c2758c6e8193004c01e88851f3a2a7c0648cc901950326009902f019224e4065cfbd174503260078069018b2e8c1808c0e817305440c740b184b629041728ad6815b29141758b18813749541559110807b003c01e8007000902661e2817680130f1400440779da640bc1e7815680e7003c57b8a43024e2b2a027c2f90041004e9178012804b003c002808515d5007611d8c648027004c0e88093003a00941bd81ed001e02b47e5843705a2003c5c6849718890096012800f002602b400e8fcb009e0b445b2404f8a521fc47ce87a905a220ec92c849917610096007801312b602b400e8fcb166620ec2e7800f16360f2c24b819b0c3216647ea87fd09fe02bc3e180d90aae109435b401d809e003c00980ad003a04541bd865b12b62ccc12587a919a2359c2cb8b470e8e2214179834f078e06743e3401d80260744049865b003a07b45468b8d001e27847ce888510ae312200ecd8300260b4400a87a907a6003c00e802509e6165c4428f9d104e01cc5c292590f322e5c3a3828480e727844a18278804b1ea400981d101b5007632d8bf3184a0b6c55c40139b06003c00280130cb62c2c56c82e91076290a009c7a924b20b4400e800f000a02140098aea803b003c0028adc8027003c0028acb001e00140e483cb15b22c1c57782930756068c69480b8801f003c00e8d6b00261e7c058839a801f1e7c7ee800f004a007403b8a6900260b7c0f6404b89fa00b2012c077003a35ac5d1401d801e009400e8d6b002601cc025809909de13cc2c98c8a804b0264012801d1ad61e7c0de85b71fba031204cc01d1ad6003c0704025803a35ac009800f0f3e038401282df013500960078d6b003a0384009879f01323e5401280ca8133003c6b5801d01c2004c0ab81a7131a07b2012c2db013500763cf8fdd003a026400780250096164c59640c58026069c0f64099803a13843cf802d8da242a42458bd30eae00b200ec01303da007400780250096162c0e081a6804b007404c84eb004a))) (q (q (ReplayFast.packedGroup 6 0x29c77a40e99dd23b9c0518eec81cf3d4c7a280a31e9d0396391879081c73c0c77b80a31e1d038670380a51ef1036e28785c30b06036692a8707208a052a06bc3051d0d035678780091ded032e06580d480cf0a3c148881f00cd03566ea8ddb0146375a068cefd1e12028c78f40698082011403440c9a2760322066cdc50aa6375a065c0cb1df2029478240cb815e002477a40c9903e0d12063c57f0469031600d8bac8187029c0518f6880df0ae40374009889a0022060c4e7001102f627880088177112c00440b188920022057c447001102ae2228008814f110c00440a588820022051c43f0011028621e8008812b109c004408f889e002201cc0390499018603080b0811b1c0c629408b8ad20552041c5c5225e010c468407d8aee4924168805b80b60016371800480cf4664018405b811e008a02cc5830bc6467a017c083001100ae015802e80ab15d47894035806a0022027c4e50011012e02b8c9100963c4437f8f1a80971bd477c8f0f0df6446201ec637208900e60e880ae806b02ac92e8de9088a3d0a018c479012a002200dc4050013002450a801a801331b401882e1001100c60188c14801300c460a800900623054645808d05b208b45f140318426006a017ca4b014e2ce2015c48711dd008612b82050109000e0018031007205ac0274003800600d4015400985be2a9a002ccc9004600240178021241200144b980a48043003c004802f0046489c34383230142162c010807d0cd24232010c59300364664033401380c2224405840098012028c0104009817a420c05e8023001200a40098973004a00f416c801c807b0ddc3438b5511ca079466b8794802700240148013074a0154179819906a20f0405e8023007a022c02c860f081e02ec420859f058e009201ec35102b205840b2805b009617249258271007a00746a982d90e8e0d5c012408b91a6224446a88b500260bcc0cc83510782022c3f587fb1052076c10d8705065a1954445408b80260e941798351104a0c3c18686290116492c01e408b86a2022c6a987490e5d02f63d28022817702ec1d283a70026135400e40bb83320d441e083e5108224ac4138747064a0bea05bce9303a6398204cc09904e6315a05ac5c3222102c63289124815f02f405d8b34812331240b08090815b170428f40ab9e8a3d3c2208dec806b058c01a40a7817e030459540a38146029c01182eb000a3a9408f82e30049029e053865b0009029e0518229014b0b7c01240a39b56003a04ac0950716251426f409f9d3237740e98e6681373a5c0e98e64813309cc0cc8ba8812f0c2c624409587160254225843d1bfd02566fb84451eb9024e2d385e8812331240b28b60811f00141708024811b141c00d408b86a6059456f40898b8648aa042c2571b8a076472a407b833606745ca40779a0232a40e98d1680e73bbc6ee81d91ccd01be15482b10de21bfc7c54069872233aa032c64d00ca1d3c2fb85ef1fee0ff2032c64d117e21ac4548899227e0ff2001c00316bd018e001813a80b7000c5b3405980061e8a02ac00318c5013e0018b028097000c64a403d8006326201cc00315cd00d60018c408063000c560402f80062c22015c003167500a60018c7d005215dc63d4029805236ac5d14029805600bc62883c90a9e04bc0188c7f0ba600a457b86190ffa1f0c01a84250da2046a015c003005e31441e48c7d006231fc28a8c7500521eac57b86190ff621b4037802a805f000c0188c7f052a31f2015c02f18da31e4015851b080a16ec0f98b4e8063000c63e8591000600c43d38c7c8063000c57b802f18da31f4283806f13d248dc63c8c75169e00c427284050f7a3bda01ac00318fa155c28d858318f100c60b18e631a0600b2017c0030b1a31f2016c1630b7a146c2e981f703ea08cc101402b800631f42e285f88053000c2a78c7d0a2a0acc3d5858f0da242a42a380292109009e0388438804b000c611402380063272010c003176500760018bf08037000c64440138006311a007c003156d00260018ab7000f000c422400598fa000e0078003010a0b0c00240038006001c1bd864f0009001e00780050116001c4b98004800f001400181ed001200b4003400980062a32003cb8d001e033461f4005800a0194003800f010a0f7408c8fdd222a1b841bc876b04a2027c7f0400580063124003800f009e000c0098009000e006c002871d001e028c012401b8012001c00d8003150e0bac52f401b8006004c004800f151a049c59f4013800e003c02781f90012001c0018013000a172c00d871d1719006e0018009000a001c1e280252492445488880150e8e146411f4013800e000c0098f95171a0234236401388323e542e780070006003c61f87e5110a3e7449c88f1185900160078031000a2b3c1728a368013000c0098c32800f003c00380550126000c0048c48800f000c0f6800705be2ae4004c00303da0b84003c0030026003c0038055012630ca003c0030026001c02c8c32800f000c1bd8013004a00240038ba2801301dc57b4007800607b40078e2300262a7a001c007001e000c0168030800f003c001801d00620be40038003001e16e400d89bb003a36ac004401b803a36ac0038003002605841d685b9001e006c5d140078046003c0018031003a0be400380030042009c00e800f006200bc0158b64805f) (ReplayFast.packedGroup 6 0x1c09e8159083901e6003813d01d6048c0b0403f807e04843878007027a466403e81fb03920e541cf83171a2e3404695809d1a6101d605c80151a2e0ed469b403f83fa07ec003813d233201f4090803f010e037c0e3903100f100fe090870f01f6001c09e833f00ea00fc03b806280eb003403a815f083903ee03e813d000e207c121919901f6403414640fb800e04f48cc807d0486207c00690310519033e05880a11d7d02f604880bd019d03c672f8e61014a36ea05dc171003902ae07880bb125e074c0ec80ab1d5d02ee07880bb125e07546e680a71b9103c608680f11d0202ac741400380c640ec001810a81ef056402f40f5809a1284210815b0bfe002a02fc063001e017c6ec408b8b621524045879081e304340bf808f1cfd039e42890b3046a03ec0a990610246460a06ac185029101963748064801305bc0818009011e3ada063c02f011e041205dcded1bd6029c6f7409f81ce027c05080b11ea102b6141831c80cf02e4033409f9e8e029c7a14073a2d61c6202fce6303b23baa002c0051bba01cc04f40538252463c02885450952127c02f85b10bfe014c0a8813b0a55027e78380af1e3501ce039800501e901ce86e81210f1e01cc03140618c6204c420d405380a20544468905c800b00140298ddd00123c6a029c061025a014a030c05300c213242618d3f02ca064c34180f080c304a4029cddd000a02ec78840138f120092002cd3f002604c4002847f0246014c8ca813e802703dc69f801309863bec0aa8d3f026e3fc426584c9103e08d408c809f00c1004e056801301ee3db42308ebb0242018c0eb878f01a902b600980f71a7e04940a080ad0f7a404408380c6828334fc0be8234824b3fc407b84d1099e050440f82350232150c8c780619e76394c7c58f411f1a3a240308fa50249050600980f7086a425c0a0918f018e404474481d31d8d03de07b8013802637e209bc25f0986401204fc4c30a79004e0098565026e463c04f80c6826f004c2af8d3f0169004e69f8189103e379c69f8ff1231e08d46f28dc3026e150c29b91831c1a16c46db8125099e200c0098e0a81ef34fc0478efb0316063c40f81911fe2463c11a81370a8614dc0ca8e8503a603da0cac4c30b6103de04784251a7e3cfc7688f8901ee460c09286611ca2200c7c388911101064669f8188831f062c0478565031e04c4788418fa31e027a0c5cd3f018e062c2af80b4831734fc063818980a604fe07e80b5009a10842ff85fb059e14aa063c063027e031a0c3c46f120901fe038807e830b061405380b11ce9061674080a11cf104360868dbe8303006c08b417f815e029c6df417b957e05ec5a2417d826e26ca051ce651cc2028c72f41779d2a05dc749417b833a066458b417980362e420bbc0a11d2105d642d819700860f5c0dc826e8187030c0ba80b101423df20bacf61014e3dba0b9ceeb1dda02c4773414982923a0a0b8c0a71d7105be6e58dc701623732061cf8501863dda0b6c3590c02004404141499cfe028c73b403b8a5e00ea02ed15300ba052206bcc910036325a044c30701ad001604480048107020c002405980b200120b5ce31000902b60568004816b02d4002409381260012059c0b3000905a6145800482cf0a94002416582da00120b1d237000905862fc800482bf06dc002415d921a00120acc9e90009055e4b5800482ab0fa400241538eca00120a6d2070009051e8978004828b42ac00241439fd600120a0c56f000904fe2c28004827b160c002413b8af2001209bc5c1000904d63d8800482671434002413189f60012097c7a7000904b62f380048257179400241298bc60012093c5c50009048e2e1800482431644002411d864e00da06cc07f00e2036203fc00500fe3fac06c813922d61d9206dc0db0009036600285c324aa04e40db407f800a143c2e1811d036e04e403f805301b104760388243007e014a07ec4730009012e25d804a8183141400240b98a0e001202dc5b10a7202e2012c5e90009008e1058004803b3adc75e80a31d81003e06080fd1559001e2c68005800e327c012800500460b7400e4007800e003c6c1921f00b5046e3ad8d7a80670ddc0194119a01a00343f341178a36083207ec04f01822ae206ec0fd01b904566a8910082271e3c6e941119d2e028c74840e181c204447bd80a11f01044605880a31ee903867b68f5f014e3d9a060c0bd0182324206ec0e11ed5036e06e80da821f37540588dda821b37040538dbc8217398c732808f1b7504260858109017602c46f7410b9e8a37b40048f52821337a40478f46820f3c3c04d80ab0aca3c12082c0bb1df1040e76080bb1d7104063c7820681fb03f405080ab1bf503f670080bb1ec5035606a8f5481eb377477d80a51e0d03566f880bb1e9102fe0578dd8805f03546ec4003a366241405f800303a200bc0a580ce800703d40ee81d1000603f402787b1012103f648280bf1bb103d60ee8f99120a106c2fd80bf01ea03f414d809081fb013c07e87271c0d03f60e980af01ee1bcc76290971ef103de7ba90971d8503d605f901103ba0a6c048804f1e1d02fe0e880030a0e106c31d81d101ea24148d9863f03ba06340678db30d7602fc59f40f583a2000c0178507019d03ce1c7900081df3c0478c80a11e1903ae8d989050295038e07180eb1df2028478240eb8162)) (q (ReplayFast.packedGroup 6 0x4f40098031003e002400b801a803f217485990610169006e09080628027004c038800b00d6057a009c1210016000c003807d0026036467440138016048c001902a802301c403f8ce90285002e0018cdd000e01f4090813d00c6002c40f801f0022004c094812b0046005c89d8071004e03243c8916b0c0e17ec3a2802102e6075400d8e5e80430c54144401b80020ca401b801b01623c640328f1280370f8c79140178212075c0878dd88027007c008800b0242018c66e800700fa04f400980210052005c00d402180c602e400a819d033601c4064816d099608945d680990a260604587401b8026007c008800b0242018c010801b005334c40eb8ca88027004c3b98024802700a4009801f0022001c03e800b103e04840318003027a00ac01980b3000e007c001812100c6004408481d7001e3762019c10903ae0d1404c803300ce013c00a8df503360312015c00700fa002c40f801f068a00a400980110242018c09e802b006601c48b5806f004d00ce03d8c5f03322eba015c0270c0e07ec11289f3230608dc8734029826a051200fc007001615ac03e81bb02c90046005812100c6001c03e813d0022454c8068023003e07e46a880848047001c03e800b201a454c090813d024e04a46a8805d0d0e017a00fc0110f12009400bc00b000e01f4806801722a61e0c0908063027a02e401084c3032a354417780590e520ee490589f48023002c09080630006001c00880090042345c00dc129025a01f409e84c3032a01640a8923b01c90046003800b00fa01c48b5913b02c9002e0038003001600440bb80290f121ddc3c18011001604840318003000e01f409e802b0046006c00f8039006a020401f834502f600cc0c6828320ca1e62019c3a90066010c0ea83e31cf9010e79e81e10656316a01fc00700061e2413e8034807304f40cd8bad022e2c6a00fc01b004600a43bb800b0242018c001813d007200fc00f8541031900e603e8038803701f40218007027a324c00d8c8e808704840318007027a066c0ce8043003e05e45d6401f8052001c00180110f1200ac00f8035806a0f8c06e401f80520484031819d00461e0c008800b000e04f4141868713e6045400780ad1da2007c61640438242018c0cd800b096e001c09e8bad00362eaa011c02900221e24011403f8066154c7a181d51ce900ce7a581d51cf500ae005807d005600cc01cc9f3002900ce090800b00563374031819d096e3142015c12100c63374015819b174500ae66e807d18f500a60088003003b001c0714019803a033c05d8eb4802302e4096812100c6000c003813d002200a406580e903aa028c66a81150086005c00c82ef010603b40ae848b193e00ca014c07d01720054090806300220674060800b027a1e0c3bb80750002154c77481d503ae39846eb802b04fa3354783834505de01ac1128c650506026427b842a802304b4005800319ba001c09e8e911d263a3c74f80a5022237143bb800104fa3a341a283e30239002e00180070052002c0658777002213140b24011805203040088003000e002c0658783029e04a405c812119ba01f409e803f03f216c402c8729008a0bbc85281c707da00e2022c88d03060ee44e98fab1a9e453201fc0290182004400180070016032c3c1814f025202e466e807d024204f46a8818d214a071c17b888d0073047c069402b80fa18b430686b10d260162008c0110242001c00180630052002c065878300fa02e400a80f103b2377c6eb8dd5012a1ddc000871f0612443c45c87c111662244090806303b203e48398dcf04ee3742008c007000600a400580cb1dce3ba40528112801702e4003807d0242457c008808720aa07ec00584c7025204b403e813d0115002e03e8121000e02e48af808703f6004482a804907ae04a409e827d0236131c00540298242018c001800700fa00a4036803922be012425e8ce9008a021c1eb8147007e038c3c187770d0e014413e800f06823b4402a8069011200ac70940558242018c003813d03ba038c02b87890d0e023402a8090807f001c0908003027a027c03c868700a202f47754039805201f40ba80290242018c0018cdd000e04f401f809f0f120a0c02d8101028e01e401c81dd1dd206fc8cd80a11dd501e67398e6f014239c201fc02900f2000c66e8007024204f40718e630f120a0c02d80ef0202051c01f40798052000c66e8007024204f407187890506016c0778101028e0f8c01c8e610142397a02dc789012609aa014c007000600c43c480dd006a337401486870242001c03e813d00be05740e58023204900a61f1802880a31ddc3c18101099a09dc079403f87c600e200fc0891ead000e01f800700fa048409e800300a6007c028813100b501862068e9e80b7018c482802080a304a40438421083a01362ff849f0015007e0018007027a01840908007000602e400f80470679007e003813d23320a42001c007027a000c0b480db027a001c001804d084217fc0b4803f00fa048402880190152059c07d8007027a01348188fa7024201f401f8169084217fc028801f0032049c25080f500b602ac0314051809a049c468852b096101360268051028d000e03c868700f204d40908007027a0274023805102b2000a04ec079026a027203cc12f00f1037e873815e80f3048403c8007013a011c02880f6813b) (q (ReplayFast.packedGroup 4 0x2400087870f1e01f409e90e701fe03f448280e1003e236a00bc00f00061e3c0038005000204f4020801702460084001878d02990086003812101bd007e061830b01a9005e48280e2801f000400280030f1e00c4003813d002e46cc0a5800f1e0602fc7874005803e006c00080030f1a1e3c003807d024204f40118005046a008409f870f00ed00160028093005e05ac37b800f192202cc0b180d71936325c5b48bb51a6a00b2011c24300e2012c8b5802519d204e42a340218376039a00fc00100061e343c7800700fa04f400f8f191e4602c40478f010486378a00fc00100061e343c780071e323c8c0538f0c802f048c009c1610003000c3bd800109920592000c0b900061e3c003812100020024065870f00a500260018007024204f41bb80088003000c3bd800101721e343c3878f000e01f409e8013002e0ddc13f801500c2007c099890501a2028c38f80210aa60442010cecf00763bd200fc0210aa63c147308f09003e3b3a010ce971caa3a6c745801f8dfa025a00bc01300061dec00080b90f1e001c03e8121002a033403180b7015e026a009c0b900061e3c003807d024204f400580cb02ba04a40e581c9084210740fd804c8017000c003807d06d60122001c00b0262002c001878902b1002617791008007002c00180070242) (ReplayFast.packedGroup 3 0x2807d000e002400080030f1e1e34005801100e201ca005c0030f1e002c004c0050002000c3c6878f0e3604f400384af0025001600080030f1e001c03e8121027a0014004800d242e003c008c02f018e043a007c02700220ae2006c00700fa000c3c6800d0872056415c4009800a0004001878d0f1e001c09e8009006212bc0124009800a0004001878f000e04f401e80e2800b006c001878d027a00140078017001200540ab8186802b000c3c780050017000400e40098006001c000878f00fa04f400a800b00120ddc1b5827f056a007c02380e10032035425d88db033a0ffa00fc003000e048413f82b506ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32938 : (runProg 6 (evenMask 217) (s32938,get4 s32938 0) p32938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h24 h62 h80 h84 h103 h108 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s32938 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z671,(R (R Z4584 u62 62) u126 126),Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5523,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),Z6855,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z141,Z3737,Z141,Z141⟩,⟨(R u84 Z1030 84),Z4822,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u109 Z1905 109),Z5757,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u84 Z2667 84),Z7259,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z328,(R (R Z4042 u62 62) u126 126),Z328,Z328⟩,⟨Z1304,(R (R Z5027 u62 62) u126 126),Z1304,Z1304⟩,⟨(R u103 Z2062 103),(R (R Z6174 u16 16) u80 80),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u24 Z2860 24),(R (R Z7452 u16 16) u80 80),(R u24 Z2860 24),(R u24 Z2860 24)⟩⟩,⟨⟨Z501,Z4330,Z501,Z501⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5229,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u108 Z2279 108),Z6550,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u124 Z3091 124),Z7803,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z748 u16 16),(R (R Z4687 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1762,(R (R Z5575 u62 62) u126 126),Z1762,Z1762⟩,⟨(R u49 Z2526 49),(R (R Z6945 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3811,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1091,Z4859,Z1091,Z1091⟩,⟨Z1957,Z5954,Z1957,Z1957⟩,⟨(R Z2760 u62 62),Z7307,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z347,Z4088,Z347,Z347⟩,⟨Z1359,Z5090,Z1359,Z1359⟩,⟨(R u109 Z2115 109),Z6258,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2921 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z530,Z4383,Z530,Z530⟩,⟨(R u93 Z1496 93),Z5264,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2306 45),Z6654,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z907 u20 20),Z4747,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1822,Z5633,Z1822,Z1822⟩,⟨Z2574,Z7082,Z2574,Z2574⟩⟩,⟨⟨Z263,Z3854,Z263,Z263⟩,⟨(R u24 Z1154 24),Z4916,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1976,Z6026,Z1976,Z1976⟩,⟨(R Z2810 u39 39),Z7371,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4156,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1408,Z5127,Z1408,Z1408⟩,⟨(R u108 Z2175 108),(R (R Z6331 u16 16) u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 Z2987 124),Z7618,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z557,Z4442,Z557,Z557⟩,⟨(R u29 Z1554 29),(R (R Z5429 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2356 109),Z6758,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3651,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z960 u20 20),Z4773,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u108 Z1852 108),(R (R Z5696 u62 62) u126 126),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2613 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z290,Z3990,Z290,Z290⟩,⟨(R u24 Z1210 24),Z4980,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2030,Z6094,Z2030,Z2030⟩,⟨(R u127 (R u103 Z2833 103) 127),(R (R Z7419 u16 16) u80 80),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z471,Z4232,Z471,Z471⟩,⟨Z1442,Z5174,Z1442,Z1442⟩,⟨(R u108 Z2219 108),Z6418,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 (R u124 Z3032 124) 127),Z7738,(R u127 (R u124 Z3032 124) 127),(R u127 (R u124 Z3032 124) 127)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z4508 u62 62) u126 126),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1606,Z5469,Z1606,Z1606⟩,⟨(R (R Z2461 u16 16) u44 44),(R (R Z6791 u16 16) u80 80),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3493,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z714,Z4604,Z714,Z714⟩,⟨Z1735,Z5533,Z1735,Z1735⟩,⟨(R u113 Z2513 113),Z6873,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3760,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4829,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1924,(R (R Z5781 u62 62) u126 126),Z1924,Z1924⟩,⟨(R u84 Z2673 84),Z7278,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z332,Z4052,Z332,Z332⟩,⟨Z1323,(R (R Z5049 u62 62) u126 126),Z1323,Z1323⟩,⟨(R u103 Z2066 103),Z6194,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2872,(R (R Z7458 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨Z506,Z4341,Z506,Z506⟩,⟨(R u29 Z1475 29),Z5238,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u108 Z2283 108),Z6566,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7809,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3574,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z774 u80 80) u111 111),(R (R Z4704 u62 62) u126 126),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1786 u39 39),Z5589,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2531 49),Z7010,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z189,Z3821,Z189,Z189⟩,⟨(R u24 Z1111 24),Z4869,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1963,(R (R Z5970 u16 16) u80 80),Z1963,Z1963⟩,⟨Z2772,Z7316,Z2772,Z2772⟩⟩,⟨⟨Z357,Z4108,Z357,Z357⟩,⟨Z1370,Z5098,Z1370,Z1370⟩,⟨(R u109 Z2128 109),Z6291,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2939 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z537,Z4388,Z537,Z537⟩,⟨(R u29 Z1503 29),Z5279,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2317 109),Z6674,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z922 84),Z4754,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1830,(R (R Z5648 u62 62) u126 126),Z1830,Z1830⟩,⟨(R u49 Z2578 49),Z7089,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z275,Z3861,Z275,Z275⟩,⟨Z1167,Z4933,Z1167,Z1167⟩,⟨(R u103 Z2009 103),(R (R Z6042 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u127 Z2815 127),(R (R Z7398 u16 16) u80 80),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4176,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1412,Z5139,Z1412,Z1412⟩,⟨Z2180,Z6350,Z2180,Z2180⟩,⟨Z3015,Z7692,Z3015,Z3015⟩⟩,⟨⟨Z561,(R (R Z4463 u62 62) u126 126),Z561,Z561⟩,⟨(R u29 Z1565 29),Z5439,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2362 109),Z6770,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3689,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z970 84),(R (R Z4782 u62 62) u126 126),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1856,Z5710,Z1856,Z1856⟩,⟨(R u113 Z2617 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z294,Z3998,Z294,Z294⟩,⟨(R u24 Z1217 24),Z4987,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2044,Z6114,Z2044,Z2044⟩,⟨Z2845,(R (R Z7435 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨Z477,(R (R Z4247 u62 62) u126 126),Z477,Z477⟩,⟨(R u84 Z1447 84),(R (R Z5188 u62 62) u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2231,Z6438,Z2231,Z2231⟩,⟨(R u127 Z3044 127),Z7745,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4532,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1654 u88 88),(R (R Z5479 u62 62) u126 126),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2485 u80 80) u111 111),Z6829,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z719 u80 80),(R (R Z4616 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1751,Z5542,Z1751,Z1751⟩,⟨(R u113 Z2517 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3765,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4840,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1936,(R (R Z5812 u62 62) u126 126),Z1936,Z1936⟩,⟨(R u113 Z2708 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4070,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1347,Z5062,Z1347,Z1347⟩,⟨Z2072,Z6214,Z2072,Z2072⟩,⟨Z2883,(R (R Z7463 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨Z510,(R (R Z4363 u62 62) u126 126),Z510,Z510⟩,⟨(R u93 Z1485 93),Z5249,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6586,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,(R u124 Z3100 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3581,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4733,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1791 u39 39),Z5601,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2551 113),Z7039,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1142 u88 88),(R (R Z4887 u62 62) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1968,Z5990,Z1968,Z1968⟩,⟨(R Z2781 u126 126),Z7345,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u24 Z365 24),Z4124,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1383,Z5111,Z1383,Z1383⟩,⟨(R Z2157 u44 44),(R (R Z6306 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z2968 u60 60) u62 62),Z7492,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z544,(R (R Z4413 u62 62) u126 126),Z544,Z544⟩,⟨(R u93 Z1527 93),(R (R Z5301 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6698,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z926,Z4758,Z926,Z926⟩,⟨(R Z1840 u44 44),(R (R Z5661 u62 62) u126 126),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2588 49),Z7147,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z282,Z3881,Z282,Z282⟩,⟨(R Z1196 u88 88),Z4954,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2016 103),Z6058,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u127 (R u103 Z2821 103) 127),(R (R Z7403 u16 16) u80 80),(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4200,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1419,Z5148,Z1419,Z1419⟩,⟨Z2205,Z6378,Z2205,Z2205⟩,⟨(R (R Z3022 u60 60) u63 63),Z7699,(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩,⟨⟨Z565,Z4472,Z565,Z565⟩,⟨(R u93 Z1582 93),(R (R Z5452 u62 62) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2386 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z988,Z4803,Z988,Z988⟩,⟨Z1860,Z5719,Z1860,Z1860⟩,⟨(R (R Z2650 u20 20) u60 60),Z7239,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z298,Z4010,Z298,Z298⟩,⟨Z1254,Z5003,Z1254,Z1254⟩,⟨Z2049,Z6134,Z2049,Z2049⟩,⟨(R u24 Z2850 24),(R (R Z7442 u16 16) u80 80),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z488,Z4315,Z488,Z488⟩,⟨Z1451,Z5213,Z1451,Z1451⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6498,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 Z3082 124),Z7758,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4547 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5501 u62 62) u126 126),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2495 49),Z6834,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z724,(R (R Z4668 u62 62) u126 126),Z724,Z724⟩,⟨Z1757,Z5555,Z1757,Z1757⟩,⟨Z2522,(R (R Z6936 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u84 Z179 84),Z3797,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u93 Z1076 93),Z4850,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1945,(R (R Z5855 u62 62) u126 126),Z1945,Z1945⟩,⟨Z2734,(R (R Z7302 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z343,Z4078,Z343,Z343⟩,⟨Z1355,Z5069,Z1355,Z1355⟩,⟨Z2083,(R (R Z6235 u16 16) u80 80),Z2083,Z2083⟩,⟨(R Z2891 u88 88),(R (R Z7467 u16 16) u80 80),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z518,Z4378,Z518,Z518⟩,⟨(R u93 Z1490 93),Z5258,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2298 45),Z6606,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3587,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z883,Z4739,Z883,Z883⟩,⟨Z1815,Z5613,Z1815,Z1815⟩,⟨(R u113 Z2555 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z255,Z3849,Z255,Z255⟩,⟨Z1146,(R (R Z4899 u62 62) u126 126),Z1146,Z1146⟩,⟨Z1972,Z6010,Z1972,Z1972⟩,⟨(R Z2785 u126 126),Z7356,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z380,Z4136,Z380,Z380⟩,⟨Z1400,Z5118,Z1400,Z1400⟩,⟨(R u108 Z2166 108),(R (R Z6315 u16 16) u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z2972 u60 60) u62 62),Z7533,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z550,Z4422,Z550,Z550⟩,⟨(R u93 Z1532 93),Z5420,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),Z6748,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z936,(R (R Z4766 u62 62) u126 126),Z936,Z936⟩,⟨Z1848,(R (R Z5678 u62 62) u126 126),Z1848,Z1848⟩,⟨(R u113 Z2602 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z286,Z3974,Z286,Z286⟩,⟨(R u24 Z1203 24),(R (R Z4964 u62 62) u126 126),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R u103 Z2025 103) u111 111),Z6078,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u127 Z2828 127),(R (R Z7408 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z459,Z4212,Z459,Z459⟩,⟨(R (R Z1438 u20 20) u60 60),Z5158,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2212 u44 44),Z6394,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3028 124),Z7711,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z579,Z4499,Z579,Z579⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5460,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6785 u16 16) u80 80),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1023 84),(R (R Z4811 u62 62) u126 126),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1867,(R (R Z5736 u62 62) u126 126),Z1867,Z1867⟩,⟨(R (R Z2654 u20 20) u60 60),Z7251,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z321,Z4028,Z321,Z321⟩,⟨(R u93 Z1287 93),Z5014,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2057 103),Z6154,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u24 Z2855 24),(R (R Z7447 u16 16) u80 80),(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨Z496,Z4319,Z496,Z496⟩,⟨(R u124 Z1455 124),(R (R Z5220 u62 62) u126 126),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u108 Z2275 108),Z6530,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u124 Z3087 124),Z7775,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4564,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5514,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),Z6843,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z693 u16 16),Z4595,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1712,Z5528,Z1712,Z1712⟩,⟨(R u113 Z2510 113),Z6857,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z159,Z3756,Z159,Z159⟩,⟨(R u84 Z1031 84),(R (R Z4824 u62 62) u126 126),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 Z1906 109),(R (R Z5759 u62 62) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7266,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z329,(R (R Z4043 u62 62) u126 126),Z329,Z329⟩,⟨Z1307,Z5037,Z1307,Z1307⟩,⟨(R u103 Z2063 103),(R (R Z6175 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2867,(R (R Z7453 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z502,Z4332,Z502,Z502⟩,⟨(R u29 Z1471 29),Z5231,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6554,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7804,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z771 u80 80),(R (R Z4688 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1763,(R (R Z5579 u62 62) u126 126),Z1763,Z1763⟩,⟨(R u49 Z2528 49),Z6951,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z185,Z3813,Z185,Z185⟩,⟨Z1095,Z4862,Z1095,Z1095⟩,⟨Z1960,Z5958,Z1960,Z1960⟩,⟨Z2763,Z7309,Z2763,Z2763⟩⟩,⟨⟨Z353,Z4094,Z353,Z353⟩,⟨Z1360,Z5091,Z1360,Z1360⟩,⟨(R u109 Z2116 109),Z6262,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2927 113),(R (R Z7478 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z531,Z4384,Z531,Z531⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5266 u62 62) u126 126),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2312 45),Z6658,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R (R Z3285 u60 60) u62 62) u63 63)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,(R (R Z4749 u62 62) u126 126),Z908,Z908⟩,⟨Z1824,Z5634,Z1824,Z1824⟩,⟨Z2575,Z7084,Z2575,Z2575⟩⟩,⟨⟨Z267,Z3855,Z267,Z267⟩,⟨(R u24 Z1155 24),(R (R Z4919 u62 62) u126 126),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 Z2004 103),Z6030,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R (R Z2811 u39 39) u63 63),Z7372,(R (R Z2811 u39 39) u63 63),(R (R Z2811 u39 39) u63 63)⟩⟩,⟨⟨(R Z401 u80 80),Z4162,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1409,Z5129,Z1409,Z1409⟩,⟨(R u108 Z2176 108),(R (R Z6334 u16 16) u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 Z2988 124),Z7688,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z558,Z4448,Z558,Z558⟩,⟨(R u29 Z1555 29),Z5432,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),Z6759,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3656,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z967 84),Z4774,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u108 Z1853 108),(R (R Z5700 u62 62) u126 126),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2614 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z291,Z3991,Z291,Z291⟩,⟨(R u24 Z1211 24),Z4981,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2041,Z6102,Z2041,Z2041⟩,⟨Z2840,(R (R Z7421 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z472,Z4239,Z472,Z472⟩,⟨(R u124 Z1443 124),(R (R Z5176 u62 62) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2223 108),Z6426,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 Z3034 124),Z7740,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z593,Z4516,Z593,Z593⟩,⟨(R u24 Z1624 24),(R (R Z5471 u62 62) u126 126),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u108 Z2472 108),(R (R Z6792 u16 16) u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z715,Z4608,Z715,Z715⟩,⟨Z1736,Z5535,Z1736,Z1736⟩,⟨(R u113 Z2514 113),Z6874,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3762,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4834,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1925,(R (R Z5784 u62 62) u126 126),Z1925,Z1925⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z7293 u16 16) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u103 Z333 103),Z4056,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1327,(R (R Z5052 u62 62) u126 126),Z1327,Z1327⟩,⟨Z2069,Z6198,Z2069,Z2069⟩,⟨Z2877,(R (R Z7459 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z507,Z4354,Z507,Z507⟩,⟨(R u29 Z1476 29),Z5243,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6570,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u124 Z3096 124),Z7833,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨Z35,Z3575,Z35,Z35⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4714 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1787 u39 39),Z5594,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2532 49),Z7013,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z194,Z3823,Z194,Z194⟩,⟨Z1114,Z4872,Z1114,Z1114⟩,⟨Z1965,Z5974,Z1965,Z1965⟩,⟨Z2773,Z7317,Z2773,Z2773⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4114 u62 62) u126 126),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1380,(R (R Z5100 u62 62) u126 126),Z1380,Z1380⟩,⟨Z2133,(R (R Z6294 u16 16) u80 80),Z2133,Z2133⟩,⟨(R Z2942 u125 125),(R (R Z7486 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z539,Z4400,Z539,Z539⟩,⟨(R u29 Z1505 29),(R (R Z5283 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),Z6678,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u127 Z3298 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z923 84),Z4755,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1831,Z5653,Z1831,Z1831⟩,⟨(R u49 Z2579 49),Z7091,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z276,Z3866,Z276,Z276⟩,⟨Z1190,(R (R Z4935 u62 62) u126 126),Z1190,Z1190⟩,⟨(R u103 Z2010 103),(R (R Z6043 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2816 103),(R (R Z7400 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4182 u62 62) u126 126),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1413,Z5141,Z1413,Z1413⟩,⟨Z2182,Z6358,Z2182,Z2182⟩,⟨Z3019,Z7695,Z3019,Z3019⟩⟩,⟨⟨Z562,(R (R Z4464 u62 62) u126 126),Z562,Z562⟩,⟨(R u29 Z1567 29),(R (R Z5441 u62 62) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2364 109),Z6771,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3691,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z972 84),Z4799,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1857,Z5713,Z1857,Z1857⟩,⟨Z2626,(R (R Z7200 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z295,Z4004,Z295,Z295⟩,⟨(R u24 Z1221 24),(R (R Z4989 u62 62) u126 126),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2045,Z6118,Z2045,Z2045⟩,⟨Z2846,(R (R Z7436 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z478,(R (R Z4248 u62 62) u126 126),Z478,Z478⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5208,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2235,Z6442,Z2235,Z2235⟩,⟨(R u124 Z3079 124),Z7747,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u108 Z606 108),Z4538,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1655 u80 80),Z5490,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2490 49),Z6830,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z720 u80 80),Z4660,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1753,Z5547,Z1753,Z1753⟩,⟨(R u113 Z2518 113),Z6909,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z174,Z3793,Z174,Z174⟩,⟨(R u29 Z1044 29),Z4845,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1937,(R (R Z5841 u62 62) u126 126),Z1937,Z1937⟩,⟨(R u113 Z2713 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z340,Z4072,Z340,Z340⟩,⟨Z1348,Z5064,Z1348,Z1348⟩,⟨Z2075,Z6218,Z2075,Z2075⟩,⟨Z2887,(R (R Z7464 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨Z511,(R (R Z4364 u62 62) u126 126),Z511,Z511⟩,⟨(R u93 Z1486 93),Z5251,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6590,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3582,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4734,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1796 103),(R (R Z5606 u62 62) u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2552 113),Z7054,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3842,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1143 u88 88),Z4890,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1969,Z5994,Z1969,Z1969⟩,⟨(R Z2782 u126 126),Z7352,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z366,Z4130,Z366,Z366⟩,⟨Z1384,(R (R Z5113 u62 62) u126 126),Z1384,Z1384⟩,⟨(R Z2158 u44 44),(R (R Z6310 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z2969 u60 60) u62 62),Z7495,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z545,(R (R Z4414 u62 62) u126 126),Z545,Z545⟩,⟨(R u93 Z1528 93),(R (R Z5305 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2329,(R (R Z6716 u16 16) u80 80),Z2329,Z2329⟩,(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z927,Z4759,Z927,Z927⟩,⟨Z1845,Z5668,Z1845,Z1845⟩,⟨(R u49 Z2589 49),Z7158,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z283,Z3887,Z283,Z283⟩,⟨(R Z1197 u88 88),Z4955,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2019 103),Z6062,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u127 Z2822 127),(R (R Z7405 u16 16) u80 80),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4204,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1425,Z5150,Z1425,Z1425⟩,⟨Z2209,Z6382,Z2209,Z2209⟩,⟨(R Z3023 u60 60),Z7706,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z567,Z4474,Z567,Z567⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5454,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2395 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3718,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1017 84),Z4804,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u108 Z1861 108),Z5721,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2651 u20 20),Z7240,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z299,Z4012,Z299,Z299⟩,⟨(R u29 Z1255 29),Z5005,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2050,Z6138,Z2050,Z2050⟩,⟨Z2851,(R (R Z7443 u16 16) u80 80),Z2851,Z2851⟩⟩,⟨⟨Z489,Z4316,Z489,Z489⟩,⟨(R u124 Z1452 124),Z5215,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u108 Z2272 108),Z6502,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z7770,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z618,(R (R Z4548 u62 62) u126 126),Z618,Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5504 u62 62) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2496 49),Z6839,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z745 u16 16),Z4679,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1759,(R (R Z5557 u62 62) u126 126),Z1759,Z1759⟩,⟨(R u49 Z2523 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3799,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1077 93),Z4852,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1946,(R (R Z5858 u62 62) u126 126),Z1946,Z1946⟩,⟨Z2750,(R (R Z7304 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R u103 Z344 103),Z4080,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1356,(R (R Z5071 u62 62) u126 126),Z1356,Z1356⟩,⟨(R u45 Z2084 45),Z6238,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2892 u88 88),(R (R Z7474 u16 16) u80 80),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z519,Z4380,Z519,Z519⟩,⟨(R u93 Z1491 93),Z5259,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2299 45),Z6610,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z904 u20 20),Z4740,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1818,Z5618,Z1818,Z1818⟩,⟨(R u113 Z2556 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z256,Z3850,Z256,Z256⟩,⟨(R Z1147 u88 88),Z4910,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1973,Z6014,Z1973,Z1973⟩,⟨(R Z2786 u126 126),Z7357,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z383,Z4138,Z383,Z383⟩,⟨Z1402,Z5122,Z1402,Z1402⟩,⟨Z2170,(R (R Z6318 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u124 Z2975 124),Z7552,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z551,Z4426,Z551,Z551⟩,⟨(R u93 Z1534 93),Z5421,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2334 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z957 u20 20),Z4769,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u108 Z1849 108),Z5687,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2603 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z287,Z3976,Z287,Z287⟩,⟨(R u24 Z1204 24),Z4968,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R (R u103 Z2027 103) u111 111),Z6082,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u103 Z2829 103),(R (R Z7409 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z460,Z4214,Z460,Z460⟩,⟨(R (R Z1439 u20 20) u60 60),Z5159,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2214 u44 44),Z6398,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u124 Z3029 124),Z7733,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4500,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z5462 u62 62) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z6787 u16 16) u80 80),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3724,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1024 84),Z4815,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u45 Z1879 45),(R (R Z5741 u62 62) u126 126),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u124 Z2659 124),Z7255,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z322 u39 39),Z4034,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1292 93),Z5017,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2058 103),Z6158,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u24 Z2856 24),(R (R Z7448 u16 16) u80 80),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z497,Z4322,Z497,Z497⟩,⟨(R u84 Z1456 84),Z5223,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6534,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7782,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4576,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5519 u62 62) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),Z6847,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3489,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z694 u16 16),Z4596,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1723,(R (R Z5530 u62 62) u126 126),Z1723,Z1723⟩,⟨(R u113 Z2511 113),Z6858,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3758,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1035 84),Z4827,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5772 u62 62) u126 126),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z2671 124),Z7267,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4044 u62 62) u126 126),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1321,(R (R Z5040 u62 62) u126 126),Z1321,Z1321⟩,⟨(R u103 Z2064 103),Z6178,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2868,(R (R Z7455 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z503,Z4334,Z503,Z503⟩,⟨(R u29 Z1472 29),(R (R Z5233 u62 62) u126 126),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u108 Z2281 108),Z6558,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u124 Z3093 124),Z7805,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z772 u80 80) u111 111),(R (R Z4702 u62 62) u126 126),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1765,(R (R Z5582 u62 62) u126 126),Z1765,Z1765⟩,⟨(R u49 Z2529 49),Z6984,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3816,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u24 Z1107 24),Z4864,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1961,Z5962,Z1961,Z1961⟩,⟨Z2764,Z7310,Z2764,Z2764⟩⟩,⟨⟨Z354,Z4100,Z354,Z354⟩,⟨Z1368,Z5092,Z1368,Z1368⟩,⟨(R u109 Z2121 109),Z6270,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2933 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z535,Z4385,Z535,Z535⟩,⟨(R u29 Z1501 29),(R (R Z5275 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2314 109),Z6662,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3616,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z920 84),Z4751,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1825,(R (R Z5641 u62 62) u126 126),Z1825,Z1825⟩,⟨(R u49 Z2576 49),Z7085,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z268,Z3856,Z268,Z268⟩,⟨(R u24 Z1158 24),Z4924,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2006 103),Z6034,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R (R Z2812 u39 39) u63 63),Z7376,(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩,⟨⟨(R Z402 u88 88),Z4164,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1410,Z5132,Z1410,Z1410⟩,⟨(R u108 Z2177 108),(R (R Z6342 u16 16) u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z2997 u126 126),Z7689,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z559,Z4456,Z559,Z559⟩,⟨(R u29 Z1556 29),Z5434,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2359 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3672,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z968 84),Z4775,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1854,(R (R Z5703 u62 62) u126 126),Z1854,Z1854⟩,⟨(R u113 Z2615 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z292,Z3992,Z292,Z292⟩,⟨(R u24 Z1215 24),Z4985,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2042,Z6106,Z2042,Z2042⟩,⟨Z2841,(R (R Z7422 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z475,Z4240,Z475,Z475⟩,⟨(R u84 Z1444 84),(R (R Z5181 u62 62) u126 126),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u108 Z2224 108),Z6430,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3037 127),Z7742,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4528,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1629 u16 16),Z5474,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u108 Z2473 108),Z6801,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z717,(R (R Z4614 u62 62) u126 126),Z717,Z717⟩,⟨Z1737,Z5538,Z1737,Z1737⟩,⟨(R u113 Z2515 113),Z6875,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3763,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1039 84),(R (R Z4836 u62 62) u126 126),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1928,(R (R Z5800 u62 62) u126 126),Z1928,Z1928⟩,⟨Z2681,(R (R Z7294 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z334,Z4062,Z334,Z334⟩,⟨Z1328,Z5058,Z1328,Z1328⟩,⟨Z2070,Z6202,Z2070,Z2070⟩,⟨Z2878,(R (R Z7460 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z508,Z4356,Z508,Z508⟩,⟨(R u29 Z1483 29),(R (R Z5245 u62 62) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6578,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7834,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3578,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4715 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1788 u39 39),(R (R Z5596 u62 62) u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2549 113),Z7015,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3824,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1140,(R (R Z4874 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1966,Z5978,Z1966,Z1966⟩,⟨Z2776,Z7318,Z2776,Z2776⟩⟩,⟨⟨Z360,(R (R Z4115 u62 62) u126 126),Z360,Z360⟩,⟨Z1381,Z5104,Z1381,Z1381⟩,⟨Z2136,(R (R Z6295 u16 16) u80 80),Z2136,Z2136⟩,⟨Z2946,(R (R Z7487 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z541,Z4406,Z541,Z541⟩,⟨(R u29 Z1506 29),(R (R Z5296 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2324 109),Z6690,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u127 Z3299 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z924 84),Z4756,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1834,Z5654,Z1834,Z1834⟩,⟨(R u49 Z2586 49),Z7092,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z277,Z3868,Z277,Z277⟩,⟨Z1193,Z4952,Z1193,Z1193⟩,⟨(R u103 Z2013 103),Z6046,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u127 Z2818 127),(R (R Z7401 u16 16) u80 80),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4183 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1414,Z5144,Z1414,Z1414⟩,⟨Z2187,Z6362,Z2187,Z2187⟩,⟨(R (R Z3020 u60 60) u63 63),Z7696,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨Z563,Z4470,Z563,Z563⟩,⟨(R u93 Z1580 93),Z5443,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2381 u126 126),Z6773,(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z979,Z4800,Z979,Z979⟩,⟨(R u108 Z1858 108),(R (R Z5715 u62 62) u126 126),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2628,(R (R Z7201 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z296,Z4006,Z296,Z296⟩,⟨(R u24 (R Z1224 u20 20) 24),Z4991,(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨Z2047,Z6126,Z2047,Z2047⟩,⟨(R u24 Z2847 24),(R (R Z7438 u16 16) u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z480,Z4313,Z480,Z480⟩,⟨(R u124 Z1449 124),Z5209,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2241 u111 111),Z6446,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 Z3080 124),Z7754,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u108 Z607 108),Z4540,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5492 u62 62) u126 126),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2491 49),Z6831,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3503,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z721 u80 80),(R (R Z4666 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1755,(R (R Z5549 u62 62) u126 126),Z1755,Z1755⟩,⟨(R u113 Z2519 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z176,Z3794,Z176,Z176⟩,⟨Z1065,(R (R Z4847 u62 62) u126 126),Z1065,Z1065⟩,⟨Z1940,(R (R Z5845 u62 62) u126 126),Z1940,Z1940⟩,⟨(R u113 Z2720 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4074,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1353,Z5066,Z1353,Z1353⟩,⟨Z2076,Z6222,Z2076,Z2076⟩,⟨(R Z2888 u88 88),(R (R Z7465 u16 16) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z512,Z4372,Z512,Z512⟩,⟨(R u93 Z1487 93),Z5254,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2290 108),Z6594,(R u108 Z2290 108),(R u108 Z2290 108)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3585,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4736,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1808 103),Z5608,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2553 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z244,Z3843,Z244,Z244⟩,⟨(R Z1144 u88 88),(R (R Z4892 u62 62) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1970,Z5998,Z1970,Z1970⟩,⟨Z2783,Z7353,Z2783,Z2783⟩⟩,⟨⟨(R u24 Z369 24),Z4132,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1385,Z5116,Z1385,Z1385⟩,⟨(R Z2159 u44 44),(R (R Z6311 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2970 u60 60),Z7513,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z546,(R (R Z4415 u62 62) u126 126),Z546,Z546⟩,⟨(R u93 Z1529 93),(R (R Z5308 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2330 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u124 Z3309 124)⟩⟩,⟨⟨⟨Z88,Z3641,Z88,Z88⟩,⟨Z928,Z4761,Z928,Z928⟩,⟨(R u108 Z1846 108),(R (R Z5670 u62 62) u126 126),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2590 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z284,Z3888,Z284,Z284⟩,⟨(R Z1198 u88 88),Z4957,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2022 103),Z6066,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2823 103),(R (R Z7406 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4208,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1436 u60 60),Z5153,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R Z2210 u44 44),Z6386,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3024 u60 60) u63 63),Z7707,(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩,⟨⟨Z568,Z4488,Z568,Z568⟩,⟨(R u93 Z1590 93),Z5455,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2435,(R (R Z6783 u16 16) u80 80),Z2435,Z2435⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1018 84),Z4806,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u108 Z1862 108),(R (R Z5723 u62 62) u126 126),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7248,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z300,Z4013,Z300,Z300⟩,⟨(R u93 Z1281 93),Z5008,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2053 u39 39),Z6146,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u24 Z2853 24),(R (R Z7444 u16 16) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z491,Z4317,Z491,Z491⟩,⟨(R u84 Z1453 84),Z5216,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u108 Z2273 108),Z6518,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u124 Z3085 124),Z7771,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4553,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5509,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2497 49),Z6840,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3545,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z746 u16 16),Z4680,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1760,Z5568,Z1760,Z1760⟩,⟨(R u49 Z2524 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z182,Z3800,Z182,Z182⟩,⟨(R u93 Z1082 93),Z4855,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1948,(R (R Z5864 u62 62) u126 126),Z1948,Z1948⟩,⟨(R Z2756 u62 62),(R (R Z7305 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u103 Z345 103),Z4082,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1357,Z5088,Z1357,Z1357⟩,⟨(R u45 Z2095 45),Z6242,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2893,(R (R Z7475 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z522,Z4381,Z522,Z522⟩,⟨(R u93 Z1493 93),Z5261,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2303 45),Z6614,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z905 u20 20),Z4742,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1819,Z5621,Z1819,Z1819⟩,⟨(R u113 Z2557 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z261,Z3852,Z261,Z261⟩,⟨Z1148,Z4911,Z1148,Z1148⟩,⟨Z1974,Z6018,Z1974,Z1974⟩,⟨Z2787,Z7362,Z2787,Z2787⟩⟩,⟨⟨Z386,Z4144,Z386,Z386⟩,⟨Z1406,Z5123,Z1406,Z1406⟩,⟨Z2171,(R (R Z6326 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u124 Z2976 124),Z7578,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z554,Z4428,Z554,Z554⟩,⟨(R Z1552 u126 126),Z5422,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2336 45),Z6755,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3647,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z958 u20 20),Z4770,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1850,(R (R Z5691 u62 62) u126 126),Z1850,Z1850⟩,⟨(R u113 Z2604 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z288,Z3978,Z288,Z288⟩,⟨(R u24 Z1205 24),(R (R Z4977 u62 62) u126 126),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R u103 Z2028 103) u111 111),Z6086,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R Z7410 u16 16) u80 80),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z465,Z4216,Z465,Z465⟩,⟨Z1440,(R (R Z5163 u62 62) u126 126),Z1440,Z1440⟩,⟨Z2215,Z6410,Z2215,Z2215⟩,⟨(R u127 (R u124 Z3030 124) 127),Z7735,(R u127 (R u124 Z3030 124) 127),(R u127 (R u124 Z3030 124) 127)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4506 u62 62) u126 126),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5464,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R Z2459 u16 16),(R (R Z6788 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1025 84),Z4816,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u45 Z1880 45),(R (R Z5745 u62 62) u126 126),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7256,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R Z323 u39 39),Z4036,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1293 93),(R (R Z5019 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2059 103),Z6162,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u24 Z2858 24),(R (R Z7450 u16 16) u80 80),(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨Z498,Z4326,Z498,Z498⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5224,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u108 Z2277 108),Z6538,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u124 Z3089 124),Z7784,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4582 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5521,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),Z6848,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z695 u16 16),Z4602,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1734,Z5532,Z1734,Z1734⟩,⟨(R u113 Z2512 113),Z6862,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z163,Z3759,Z163,Z163⟩,⟨(R (R u84 Z1036 84) u88 88),Z4828,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5777 u62 62) u126 126),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z7269,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z331,Z4050,Z331,Z331⟩,⟨Z1322,(R (R Z5045 u62 62) u126 126),Z1322,Z1322⟩,⟨(R u103 Z2065 103),Z6182,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2869,(R (R Z7456 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨Z504,Z4336,Z504,Z504⟩,⟨(R u29 Z1473 29),Z5236,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6562,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7808,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z773 u80 80) u111 111),(R (R Z4703 u62 62) u126 126),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1774,Z5587,Z1774,Z1774⟩,⟨(R u49 Z2530 49),Z6991,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3818,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u24 Z1108 24),(R (R Z4866 u62 62) u126 126),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1962,Z5966,Z1962,Z1962⟩,⟨Z2770,Z7314,Z2770,Z2770⟩⟩,⟨⟨(R u24 Z356 24),Z4107,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1369,Z5093,Z1369,Z1369⟩,⟨(R u109 Z2122 109),Z6278,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2934 113),(R (R Z7482 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z536,Z4387,Z536,Z536⟩,⟨(R u29 Z1502 29),Z5278,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2315 109),Z6666,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z921 84),Z4753,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1828,(R (R Z5645 u62 62) u126 126),Z1828,Z1828⟩,⟨(R u49 Z2577 49),Z7086,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z270,Z3857,Z270,Z270⟩,⟨Z1160,Z4926,Z1160,Z1160⟩,⟨(R u103 Z2007 103),Z6038,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R Z2813 u39 39) u63 63),Z7383,(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4168,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1411,(R (R Z5136 u62 62) u126 126),Z1411,Z1411⟩,⟨Z2179,(R (R Z6346 u16 16) u80 80),Z2179,Z2179⟩,⟨Z2999,Z7691,Z2999,Z2999⟩⟩,⟨⟨Z560,(R (R Z4462 u62 62) u126 126),Z560,Z560⟩,⟨(R u29 Z1564 29),Z5436,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),Z6769,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3679,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z969 84),Z4780,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u108 Z1855 108),Z5708,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2616 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z293,Z3994,Z293,Z293⟩,⟨(R u24 Z1216 24),Z4986,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2043,(R (R Z6110 u16 16) u80 80),Z2043,Z2043⟩,⟨(R u24 Z2844 24),(R (R Z7434 u16 16) u80 80),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z476,(R (R Z4246 u62 62) u126 126),Z476,Z476⟩,⟨(R u124 Z1446 124),(R (R Z5185 u62 62) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u108 Z2225 108),Z6434,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3038 127),Z7743,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4531,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5477,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u108 Z2478 108),Z6813,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z718 u80 80),(R (R Z4615 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1749,(R (R Z5540 u62 62) u126 126),Z1749,Z1749⟩,⟨(R u113 Z2516 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3764,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4839,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1931,(R (R Z5805 u62 62) u126 126),Z1931,Z1931⟩,⟨(R u49 Z2682 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z335 103),Z4068,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1330,Z5061,Z1330,Z1330⟩,⟨Z2071,Z6210,Z2071,Z2071⟩,⟨Z2880,(R (R Z7462 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨Z509,(R (R Z4362 u62 62) u126 126),Z509,Z509⟩,⟨(R u93 Z1484 93),Z5247,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2286 108),Z6582,(R u108 Z2286 108),(R u108 Z2286 108)⟩,(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3579,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4716 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1789,Z5599,Z1789,Z1789⟩,⟨(R u113 Z2550 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3825,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1141,Z4885,Z1141,Z1141⟩,⟨Z1967,Z5986,Z1967,Z1967⟩,⟨Z2779,Z7344,Z2779,Z2779⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4116 u62 62) u126 126),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1382,Z5108,Z1382,Z1382⟩,⟨Z2156,(R (R Z6298 u16 16) u80 80),Z2156,Z2156⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z7488 u16 16) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z543,Z4408,Z543,Z543⟩,⟨(R u29 Z1508 29),Z5299,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2326 109),Z6694,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z925 84),Z4757,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1837,Z5656,Z1837,Z1837⟩,⟨(R u49 Z2587 49),Z7093,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z281,Z3875,Z281,Z281⟩,⟨(R Z1195 u88 88),Z4953,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2015 103),Z6050,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2819 103),(R (R Z7402 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4184 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1416,(R (R Z5146 u62 62) u126 126),Z1416,Z1416⟩,⟨Z2189,Z6366,Z2189,Z2189⟩,⟨(R (R Z3021 u60 60) u63 63),Z7697,(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨Z564,Z4471,Z564,Z564⟩,⟨(R u93 Z1581 93),Z5448,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2383 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z980,Z4802,Z980,Z980⟩,⟨(R u108 Z1859 108),Z5718,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2649 u60 60),Z7238,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z297,Z4008,Z297,Z297⟩,⟨(R u24 (R Z1226 u20 20) 24),(R (R Z5000 u62 62) u126 126),(R u24 (R Z1226 u20 20) 24),(R u24 (R Z1226 u20 20) 24)⟩,⟨Z2048,Z6130,Z2048,Z2048⟩,⟨(R u24 Z2849 24),(R (R Z7439 u16 16) u80 80),(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨Z486,Z4314,Z486,Z486⟩,⟨(R u84 Z1450 84),Z5211,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u108 Z2269 108),Z6494,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7756,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4546 u62 62) u126 126),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5497 u62 62) u126 126),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2492 49),Z6833,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z722,(R (R Z4667 u62 62) u126 126),Z722,Z722⟩,⟨Z1756,Z5552,Z1756,Z1756⟩,⟨(R u113 Z2521 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3795,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1070 93),Z4849,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,(R (R Z5848 u62 62) u126 126),Z1943,Z1943⟩,⟨(R Z2731 u125 125),(R (R Z7301 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u103 Z342 103),Z4076,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1354,Z5067,Z1354,Z1354⟩,⟨Z2082,(R (R Z6234 u16 16) u80 80),Z2082,Z2082⟩,⟨(R Z2889 u88 88),(R (R Z7466 u16 16) u80 80),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z513,Z4376,Z513,Z513⟩,⟨(R u93 Z1489 93),(R (R Z5256 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2297 45),Z6598,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3586,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4738,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1809 103),Z5610,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2554 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z247,Z3847,Z247,Z247⟩,⟨(R Z1145 u88 88),(R (R Z4896 u62 62) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1971,Z6006,Z1971,Z1971⟩,⟨(R Z2784 u126 126),Z7354,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u24 Z372 24),Z4134,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1394,Z5117,Z1394,Z1394⟩,⟨(R u108 Z2164 108),(R (R Z6314 u16 16) u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z2971 u62 62),Z7516,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z548,(R (R Z4416 u62 62) u126 126),Z548,Z548⟩,⟨(R u93 Z1531 93),Z5418,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2331 45),Z6743,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3642,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z934,Z4764,Z934,Z934⟩,⟨Z1847,Z5674,Z1847,Z1847⟩,⟨(R u49 Z2591 49),Z7180,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z285,Z3922,Z285,Z285⟩,⟨(R Z1199 u88 88),Z4962,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u103 Z2024 103) u111 111),Z6070,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R Z7407 u16 16) u80 80),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z455,Z4211,Z455,Z455⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5155 u62 62) u126 126),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2211 u44 44),Z6390,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 (R u124 Z3026 124) 127),Z7709,(R u127 (R u124 Z3026 124) 127),(R u127 (R u124 Z3026 124) 127)⟩⟩,⟨⟨Z573,Z4492,Z573,Z573⟩,⟨(R u93 Z1591 93),Z5457,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2443,(R (R Z6784 u16 16) u80 80),Z2443,Z2443⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3721,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1019 84),Z4809,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1863,Z5734,Z1863,Z1863⟩,⟨(R (R Z2653 u20 20) u60 60),Z7249,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z308,Z4016,Z308,Z308⟩,⟨(R u93 Z1286 93),(R (R Z5010 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2055 u39 39),Z6150,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2854,(R (R Z7445 u16 16) u80 80),Z2854,Z2854⟩⟩,⟨⟨Z492,Z4318,Z492,Z492⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5218,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6522,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7773,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4556,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5512,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2499 49),Z6842,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3546,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z747 u16 16),(R (R Z4686 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1761,(R (R Z5570 u62 62) u126 126),Z1761,Z1761⟩,⟨(R u49 Z2525 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3810,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1083 93),(R (R Z4857 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1951,Z5879,Z1951,Z1951⟩,⟨Z2757,(R (R Z7306 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u103 Z346 103),Z4084,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1358,Z5089,Z1358,Z1358⟩,⟨(R u109 Z2110 109),Z6254,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2895 49),(R (R Z7476 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z524,Z4382,Z524,Z524⟩,⟨(R u93 Z1494 93),Z5262,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2304 45),Z6618,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z906 u20 20),Z4745,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1821,(R (R Z5623 u62 62) u126 126),Z1821,Z1821⟩,⟨(R u113 Z2558 113),(R (R Z7081 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z262,Z3853,Z262,Z262⟩,⟨(R u24 Z1151 24),Z4915,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1975,Z6022,Z1975,Z1975⟩,⟨(R (R Z2808 u39 39) u63 63),Z7364,(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z392,Z4152,Z392,Z392⟩,⟨Z1407,(R (R Z5125 u62 62) u126 126),Z1407,Z1407⟩,⟨(R u108 Z2173 108),(R (R Z6330 u16 16) u80 80),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 Z2986 124),Z7607,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z556,Z4432,Z556,Z556⟩,⟨Z1553,Z5427,Z1553,Z1553⟩,⟨(R u45 Z2338 45),Z6756,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3649,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z959 u20 20),Z4771,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1851,Z5694,Z1851,Z1851⟩,⟨(R u113 Z2605 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z289,Z3980,Z289,Z289⟩,⟨(R u24 Z1209 24),Z4979,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R (R u103 Z2029 103) u111 111),Z6090,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u127 Z2831 127),(R (R Z7415 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z466,Z4220,Z466,Z466⟩,⟨(R u84 Z1441 84),Z5173,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u108 Z2217 108),Z6414,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 (R u124 Z3031 124) 127),Z7736,(R u127 (R u124 Z3031 124) 127),(R u127 (R u124 Z3031 124) 127)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4507 u62 62) u126 126),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5466,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z6790 u16 16) u80 80),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3385⟩⟩,⟨⟨⟨Z139,Z3735,Z139,Z139⟩,⟨(R u84 Z1029 84),Z4817,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5748 u62 62) u126 126),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u124 Z2665 124),Z7257,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z4041 u62 62) u126 126),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u93 Z1299 93),Z5025,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2060 103),Z6170,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u24 Z2859 24),(R (R Z7451 u16 16) u80 80),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z499,Z4328,Z499,Z499⟩,⟨(R u124 Z1458 124),Z5228,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6546,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z7786,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4583 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5522,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),Z6850,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3465⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32938 ok32938)
