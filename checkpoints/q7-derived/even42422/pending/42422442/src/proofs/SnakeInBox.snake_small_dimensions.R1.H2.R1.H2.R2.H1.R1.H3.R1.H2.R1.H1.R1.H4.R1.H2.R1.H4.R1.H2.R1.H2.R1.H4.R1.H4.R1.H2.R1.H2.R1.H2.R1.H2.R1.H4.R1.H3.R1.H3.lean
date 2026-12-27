import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s32812 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9408965512754617893054) (lf 7674737329858134196246) (lf 57349)) (node (lf 52228882882575) (lf 1008895937332641822) (lf 52228882882575) (lf 52228882882575)) (node (lf 7822338331541218279556) (lf 819740898383806492) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2056413) (lf 107756703186971) (lf 2056413) (lf 2056413))) (node (node (lf 9739988966106397196292) (lf 3326245) (lf 1071986461069115424) (lf 9739988966106397196292)) (node (lf 12416508069) (lf 123151745286179) (lf 12416508069) (lf 12416508069)) (node (lf 8560262142083443753096) (lf 9371909846634584522782) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 843843) (lf 1130538760896692312) (lf 843843) (lf 843843))) (node (node (lf 14161191059) (lf 3473749) (lf 9002947965552190685254) (lf 14161191059)) (node (lf 93089501971846011145191444) (lf 86864371630096) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027432137) (lf 954862082686713908) (lf 14027432137) (lf 14027432137)) (node (lf 7449976939) (lf 8707754990291166740488) (lf 7449976939) (lf 7449976939))) (node (node (lf 7896026205551422750854) (lf 734172511369134104) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548443) (lf 9371648634557661675544) (lf 1548443) (lf 1548443)) (node (lf 135804250415303) (lf 8265105227498765598796) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041812513980596) (lf 1062927584633028622) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1335443) (lf 3449251) (lf 1044925280483049504) (lf 1335443)) (node (lf 53328528793629) (lf 138549404860460) (lf 53328528793629) (lf 53328528793629)) (node (lf 8486466154191170060422) (lf 7896125283639350624284) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6510321693) (lf 1130504672546062372) (lf 6510321693) (lf 6510321693))) (node (node (lf 9597722763) (lf 3162419) (lf 8707908128071660404772) (lf 9597722763)) (node (lf 1044936279761125512) (lf 954875282128011340) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 100344827885064449117683724) (lf 109955995140140) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1876069) (lf 7305541231908302716936) (lf 1876069) (lf 1876069))) (node (node (lf 117108525670547) (lf 3408225) (lf 9003074071839315427408) (lf 117108525670547)) (node (lf 31339772698647) (lf 117653515894800) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916691) (lf 954863182198341686) (lf 14295916691) (lf 14295916691)) (node (lf 139104127639757) (lf 9003074032256896827400) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 48932092846101) (lf 954852741401444376) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094074925) (lf 6715425574329711493144) (lf 4094074925) (lf 4094074925)) (node (lf 1777753) (lf 85221278220296) (lf 1777753) (lf 1777753)) (node (lf 135805189939383) (lf 747678904554356756) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11074084997) (lf 3408145) (lf 972878680487821344) (lf 11074084997)) (node (lf 53330676293649) (lf 819754099167117364) (lf 53330676293649) (lf 53330676293649)) (node (lf 48933166948361) (lf 86865713938462) (lf 48933166948361) (lf 48933166948361)) (node (lf 16980353181) (lf 1130522266074546232) (lf 16980353181) (lf 16980353181))) (node (node (lf 85771370446980) (lf 3522875) (lf 8560226100085774745656) (lf 85771370446980)) (node (lf 25841409253391) (lf 1008923970718318659) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898132620) (lf 1008923970718318636) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676901) (lf 738665108095631368) (lf 15906676901) (lf 15906676901))) (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 1135007169977434128) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311307530437) (lf 9371954895824997842998) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114718443) (lf 936825693675978764) (lf 17114718443) (lf 17114718443))) (node (node (lf 119309428007061) (lf 89620667170844) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228309023) (lf 7822320290746845429784) (lf 4228309023) (lf 4228309023)) (node (lf 6510288921) (lf 137998104789004) (lf 6510288921) (lf 6510288921)) (node (lf 958521) (lf 9076680871163843870740) (lf 958521) (lf 958521)))) (node (node (node (lf 2617434119) (lf 3440925) (lf 1098987168514752544) (lf 2617434119)) (node (lf 10773348923200854310916) (lf 1008906378532118582) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119310502125705) (lf 963857187447767070) (lf 119310502125705) (lf 119310502125705)) (node (lf 17114587295) (lf 1130538759554515012) (lf 17114587295) (lf 17114587295))) (node (node (lf 18143082831881) (lf 3260743) (lf 7969930296323065118788) (lf 18143082831881)) (node (lf 12282405043) (lf 819738698689216528) (lf 12282405043) (lf 12282405043)) (node (lf 16040648847) (lf 918844280247222318) (lf 16040648847) (lf 16040648847)) (node (lf 16577847527) (lf 8707610875103090622472) (lf 16577847527) (lf 16577847527))) (node (node (lf 118208171548823) (lf 10939105296) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416622745) (lf 1008918473160097808) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834291348) (lf 1144030862041055296) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880275) (lf 9002947933666353479692) (lf 16577880275) (lf 16577880275))) (node (node (lf 85835946946058649289785356) (lf 1144003926019784732) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1663171) (lf 7526983236581629083676) (lf 1663171) (lf 1663171)) (node (lf 1008925627905540248) (lf 1107970730417373204) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8389566573) (lf 936831191234117654) (lf 8389566573) (lf 8389566573))))) (node (node (node (node (lf 1106053) (lf 1040481) (lf 8707800033984021921814) (lf 1106053)) (node (lf 86441664369572614550798350) (lf 1134993975838007326) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1630279) (lf 9371765730346996776988) (lf 1630279) (lf 1630279)) (node (lf 2056415) (lf 138001997414432) (lf 2056415) (lf 2056415))) (node (node (lf 9740205143287027277830) (lf 3260711) (lf 1108019656671526944) (lf 9740205143287027277830)) (node (lf 1908903) (lf 138549404860480) (lf 1908903) (lf 1908903)) (node (lf 15772262603) (lf 4295344172) (lf 15772262603) (lf 15772262603)) (node (lf 1990885) (lf 1130537662458789992) (lf 1990885) (lf 1990885))) (node (node (lf 1220629) (lf 3424599) (lf 8707908146763358076998) (lf 1220629)) (node (lf 101716973625493) (lf 918821190502694928) (lf 101716973625493) (lf 101716973625493)) (node (lf 1712329) (lf 1144013269854847028) (lf 1712329) (lf 1712329)) (node (lf 16040943819) (lf 8560226073697495678984) (lf 16040943819) (lf 16040943819))) (node (node (lf 31337759301653) (lf 89620398571544) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564827) (lf 7822131139562495524888) (lf 1564827) (lf 1564827)) (node (lf 118211661586583) (lf 9372081008709192351820) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041811574325428) (lf 7674584203072756809742) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 872488965) (lf 3383707) (lf 1107975676205760544) (lf 872488965)) (node (lf 35736342749201) (lf 100066497314862) (lf 35736342749201) (lf 35736342749201)) (node (lf 57729259987013) (lf 8265096193911231774748) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389369933) (lf 1130537657895387172) (lf 8389369933) (lf 8389369933))) (node (node (lf 13624270987) (lf 3522869) (lf 8707836071577133973542) (lf 13624270987)) (node (lf 7181033515) (lf 1008918473160097859) (lf 7181033515) (lf 7181033515)) (node (lf 114912724082885) (lf 123151745286188) (lf 114912724082885) (lf 114912724082885)) (node (lf 7047258149) (lf 9076428662987640897544) (lf 7047258149) (lf 7047258149))) (node (node (lf 99516071190661) (lf 3195235) (lf 9003056061838852423768) (lf 99516071190661)) (node (lf 93694038668630720082395158) (lf 4295344144) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 1144014369366474806) (lf 1744981) (lf 1744981)) (node (lf 139104127590605) (lf 639588115048153100) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 48932092846089) (lf 1008913529116033048) (lf 48932092846089) (lf 48932092846089)) (node (lf 8389107757) (lf 9371756720948718764056) (lf 8389107757) (lf 8389107757)) (node (lf 48934106603545) (lf 1130511267736879112) (lf 48934106603545) (lf 48934106603545)) (node (lf 1112522164304265398) (lf 936830091722489876) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13221601413) (lf 3522833) (lf 1098979471933243424) (lf 13221601413)) (node (lf 87046201075363972785569808) (lf 954862087988478004) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 57729796874249) (lf 1134993975837835294) (lf 57729796874249) (lf 57729796874249)) (node (lf 8523604055) (lf 1130537659237564472) (lf 8523604055) (lf 8523604055))) (node (node (lf 112160656171140) (lf 3440961) (lf 9002983986652628320312) (lf 112160656171140)) (node (lf 61026049777679) (lf 1144031961552699459) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040730827) (lf 1008905279020367918) (lf 16040730827) (lf 16040730827)) (node (lf 1892455) (lf 891787497707929608) (lf 1892455) (lf 1892455))) (node (node (lf 30238650327059) (lf 3375485) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772813337) (lf 116553870213136) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704738771141) (lf 963880277192015936) (lf 134704738771141) (lf 134704738771141)) (node (lf 1958125) (lf 1071933684510359564) (lf 1958125) (lf 1958125))) (node (node (lf 972878684850667668) (lf 900805692213452828) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8523341855) (lf 9298077831044803428376) (lf 8523341855) (lf 8523341855)) (node (lf 119311441764505) (lf 1098955282677194764) (lf 119311441764505) (lf 119311441764505)) (node (lf 860249) (lf 8560226080294565445652) (lf 860249) (lf 860249)))) (node (node (node (lf 10134560903) (lf 3359007) (lf 1062963868517138464) (lf 10134560903)) (node (lf 1026919682161262724) (lf 109962102112320) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912455598217) (lf 7527172388865490616350) (lf 114912455598217) (lf 114912455598217)) (node (lf 53332287299617) (lf 1098987168514752539) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 44531361882121) (lf 3424585) (lf 9076734940747651481668) (lf 44531361882121)) (node (lf 16308953267) (lf 1008889885857349648) (lf 16308953267) (lf 16308953267)) (node (lf 1071971074081079438) (lf 1008922871206674478) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16577781927) (lf 7969822176946659196936) (lf 16577781927) (lf 16577781927))) (node (node (lf 100615985488019) (lf 4496818192) (lf 100615985488019) (lf 100615985488019)) (node (lf 499739) (lf 1144030862041055248) (lf 499739) (lf 499739)) (node (lf 65426780905495) (lf 1135030259721961536) (lf 65426780905495) (lf 65426780905495)) (node (lf 64329148440629) (lf 9076861010750892507148) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 85837127663780156267462668) (lf 810737553727979550) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 55531042086981) (lf 85766202294300) (lf 55531042086981) (lf 55531042086981)) (node (lf 761931) (lf 1130511268676403222) (lf 761931) (lf 761931)) (node (lf 1139548161054703836) (lf 1107967979624333334) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1597573) (lf 1024065) (lf 9076843001849941131286) (lf 1597573)) (node (lf 855771350710796430) (lf 98966985670700) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 98531217821732469624815622) (lf 963856087936139292) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1728667) (lf 138004547862560) (lf 1728667) (lf 1728667))) (node (node (lf 13490004103) (lf 3391789) (lf 7674737337554715590692) (lf 13490004103)) (node (lf 1351817) (lf 139651063988288) (lf 1351817) (lf 1351817)) (node (lf 1679437) (lf 98960341893164) (lf 1679437) (lf 1679437)) (node (lf 1990887) (lf 1099008061853302892) (lf 1990887) (lf 1990887))) (node (node (lf 46732801155093) (lf 3359067) (lf 8560262142076933308496) (lf 46732801155093)) (node (lf 6936804533563976614036) (lf 1134993975837704208) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206733) (lf 8265060178308352278580) (lf 15101206733) (lf 15101206733)) (node (lf 59930564993069) (lf 8560262102494514708488) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 31337759301641) (lf 819738699561877528) (lf 31337759301641) (lf 31337759301641)) (node (lf 1400987) (lf 1008889885857513496) (lf 1400987) (lf 1400987)) (node (lf 135804653068439) (lf 9372081013107238862932) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986667575) (lf 8707800029585975410702) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1409392645) (lf 3260681) (lf 972868784883023904) (lf 1409392645)) (node (lf 35736342732825) (lf 116559171977262) (lf 35736342732825) (lf 35736342732825)) (node (lf 44535120453641) (lf 9298167905236374257692) (lf 44535120453641) (lf 44535120453641)) (node (lf 15101305037) (lf 1130522264866586662) (lf 15101305037) (lf 15101305037))) (node (node (lf 42334217674763) (lf 3473719) (lf 7674728341350577111096) (lf 42334217674763)) (node (lf 33538124849165) (lf 1144026466477916236) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510062301381) (lf 1008916274136809516) (lf 121510062301381) (lf 121510062301381)) (node (lf 7852564517) (lf 8707529810309797806088) (lf 7852564517) (lf 7852564517))) (node (node (lf 117108525670533) (lf 3309929) (lf 9076861052532334362712) (lf 117108525670533)) (node (lf 135802102669479) (lf 138546786975760) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327403610133) (lf 9298059833138968330294) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826438291503) (lf 9002677717688710758412) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 84122774184073) (lf 734173611149213724) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091037) (lf 9297978751853001097240) (lf 16980091037) (lf 16980091037)) (node (lf 48934106505241) (lf 1062934733338279944) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986913385) (lf 1098959680723746836) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 7231862348606289805445) (lf 3162391) (lf 972885277557686304) (lf 7231862348606289805445)) (node (lf 1351843) (lf 1008913530995081268) (lf 1351843) (lf 1351843)) (node (lf 114912455614661) (lf 819741997895434270) (lf 114912455614661) (lf 114912455614661)) (node (lf 1843423) (lf 891820486613844036) (lf 1843423) (lf 1843423))) (node (node (lf 9961376916589078724614) (lf 3178821) (lf 9076861034940148318264) (lf 9961376916589078724614)) (node (lf 11142328850567594852366) (lf 1144037459110920259) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14027382927) (lf 1008906378532012078) (lf 14027382927) (lf 14027382927)) (node (lf 7449927751) (lf 1062924286098145288) (lf 7449927751) (lf 7449927751))) (node (node (lf 84022336846697872777953286) (lf 3539325) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3825655833) (lf 139646432968720) (lf 3825655833) (lf 3825655833)) (node (lf 121510330671253) (lf 954875276826345536) (lf 121510330671253) (lf 121510330671253)) (node (lf 1941713) (lf 9002758782482003574796) (lf 1941713) (lf 1941713))) (node (node (lf 237595) (lf 954848888547205148) (lf 237595) (lf 237595)) (node (lf 4362543137) (lf 8265105198911463276568) (lf 4362543137) (lf 4362543137)) (node (lf 123709622493385) (lf 1062934733740933134) (lf 123709622493385) (lf 123709622493385)) (node (lf 1024123) (lf 9076770943156391444500) (lf 1024123) (lf 1024123)))) (node (node (node (lf 11208351879) (lf 3490079) (lf 1044953867785797664) (lf 11208351879)) (node (lf 10846928735012479320070) (lf 112155286855744) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 128107668971721) (lf 7822338308443889827870) (lf 128107668971721) (lf 128107668971721)) (node (lf 123709890961617) (lf 1130533262801600592) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 10035389081661512728588) (lf 3440973) (lf 8707908145663846449220) (lf 10035389081661512728588)) (node (lf 31339638579221) (lf 85766202163216) (lf 31339638579221) (lf 31339638579221)) (node (lf 1712209) (lf 1135030259721961518) (lf 1712209) (lf 1712209)) (node (lf 7047274569) (lf 7969876220142187741192) (lf 7047274569) (lf 7047274569))) (node (node (lf 118208171532423) (lf 112161125400592) (lf 118208171532423) (lf 118208171532423)) (node (lf 1007679) (lf 1135030259721961488) (lf 1007679) (lf 1007679)) (node (lf 103367511405016791359471638) (lf 9298077857433082495048) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 68727329169461) (lf 738668406630514702) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 990878240020267148) (lf 86865915412510) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681115943859833552900) (lf 1134992876326191132) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1007711) (lf 1130537656955863062) (lf 1007711) (lf 1007711)) (node (lf 9335178535360133824700) (lf 7231952421693516349462) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1597575) (lf 3195139) (lf 828752495148040224) (lf 1597575)) (node (lf 8191210140077751713934) (lf 112161125400620) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13490512007) (lf 7822320292945868685340) (lf 13490512007) (lf 13490512007)) (node (lf 1810525) (lf 135247849324571) (lf 1810525) (lf 1810525))) (node (node (lf 13490135177) (lf 3359023) (lf 8781587017975575740452) (lf 13490135177)) (node (lf 1515657) (lf 1008916280780783688) (lf 1515657) (lf 1515657)) (node (lf 59928820162573) (lf 900819985864507436) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925283) (lf 1130538762238869612) (lf 1925283) (lf 1925283))) (node (node (lf 86321931657363) (lf 3490139) (lf 8707908152260916215888) (lf 86321931657363)) (node (lf 9002857884217955877012) (lf 4295327760) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7718215763) (lf 9298167918430513791028) (lf 7718215763) (lf 7718215763)) (node (lf 13429788191944845590604) (lf 8707908112678497615880) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 31338296188949) (lf 900803493189935128) (lf 31338296188949) (lf 31338296188949)) (node (lf 4362575925) (lf 900803493190025240) (lf 4362575925) (lf 4362575925)) (node (lf 9076798002144061571222) (lf 9372081019704308629600) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805995245751) (lf 9076861011850404134926) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4630683653) (lf 3244301) (lf 1107976775717404704) (lf 4630683653)) (node (lf 53330676293661) (lf 123158389325870) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852101) (lf 900806791724892190) (lf 48933703852101) (lf 48933703852101)) (node (lf 16980353237) (lf 1130538757541249062) (lf 16980353237) (lf 16980353237))) (node (node (lf 42334217805837) (lf 3391803) (lf 7674737348549831868472) (lf 42334217805837)) (node (lf 11068532865973856059428) (lf 1008922877850550356) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130305886822541) (lf 1135019264605519916) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638241477) (lf 7305586267904576503816) (lf 15638241477) (lf 15638241477))) (node (node (lf 7822230220957885309074) (lf 3285391) (lf 9076897090125446414440) (lf 7822230220957885309074)) (node (lf 7010591510958326464662) (lf 1008905279020367888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632852) (lf 8265096208204882935862) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1958123) (lf 747674506507845644) (lf 1958123) (lf 1958123))) (node (node (lf 119307280507017) (lf 85766403620892) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362592303) (lf 963853888912883736) (lf 4362592303) (lf 4362592303)) (node (lf 5973385289) (lf 1130538755527983112) (lf 5973385289) (lf 5973385289)) (node (lf 974905) (lf 9002839851673342902292) (lf 974905) (lf 974905)))) (node (node (node (lf 2617319431) (lf 3424537) (lf 1107993268392067104) (lf 2617319431)) (node (lf 1351717) (lf 100066497396790) (lf 1351717) (lf 1351717)) (node (lf 119311039013063) (lf 8264961087021922041886) (lf 119311039013063) (lf 119311039013063)) (node (lf 17114587351) (lf 1130531062973005892) (lf 17114587351) (lf 17114587351))) (node (node (lf 86871016292486) (lf 3342661) (lf 8560181070686570725444) (lf 86871016292486)) (node (lf 3557187603) (lf 1144052856904466556) (lf 3557187603) (lf 3557187603)) (node (lf 13624729743) (lf 117653516058670) (lf 13624729743) (lf 13624729743)) (node (lf 6912794663) (lf 7674584199774221926408) (lf 6912794663) (lf 6912794663))) (node (node (lf 100615582834835) (lf 89620666875920) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543129) (lf 1135017065582231568) (lf 4362543129) (lf 4362543129)) (node (lf 8117540287063797563540) (lf 1144026463994478656) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 111830139851395719213236274) (lf 9076680866765797359628) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1269907) (lf 1008892084880957468) (lf 1269907) (lf 1269907)) (node (lf 614467) (lf 9372080980121890029592) (lf 614467) (lf 614467)) (node (lf 1008925627905638600) (lf 1130512368053829652) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2089211) (lf 9076897043945958047764) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13356032135) (lf 3195173) (lf 1108004263508508704) (lf 13356032135)) (node (lf 12282290311) (lf 116561319460928) (lf 12282290311) (lf 12282290311)) (node (lf 7969930299079227113608) (lf 8265096195010743402526) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 123709958095056) (lf 1130531064315183192) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1543675923) (lf 3244369) (lf 9076897070334237114436) (lf 1543675923)) (node (lf 31339638464533) (lf 963856087935844368) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750363153) (lf 7379517383576880857140) (lf 53331750363153) (lf 53331750363153)) (node (lf 1908967) (lf 9076680864566774104072) (lf 1908967) (lf 1908967))) (node (node (lf 7895918115861830975622) (lf 123158389325840) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178124558540946620442) (lf 702645109048705048) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804250415315) (lf 9298167929425630068808) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664461525) (lf 891790796242812942) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1302559) (lf 954852741804097566) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 810733699129049116) (lf 117111478853765) (lf 117111478853765)) (node (lf 104576584825608356753915930) (lf 101158828113947) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1148555360443678942) (lf 7674728322658879438870) (lf 1148555360443678942) (lf 1148555360443678942)))))) (node (node (node (node (node (lf 90117) (lf 1040509) (lf 8560181045397803286550) (lf 90117)) (node (lf 86440483642843358226989070) (lf 1008893184392585246) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8412634141899923931268) (lf 7379517370382741323804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1810587) (lf 107762541953056) (lf 1810587) (lf 1810587))) (node (node (lf 79791760533807327459983364) (lf 3162407) (lf 1099008059235991584) (lf 79791760533807327459983364)) (node (lf 11208532105) (lf 123156241842240) (lf 11208532105) (lf 11208532105)) (node (lf 1663051) (lf 9298167906335885885470) (lf 1663051) (lf 1663051)) (node (lf 106994141370981130044981282) (lf 1062977065811017832) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 12013723795) (lf 3539285) (lf 9076734941847163109446) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 86864505847824) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101206733) (lf 963869282075672628) (lf 15101206733) (lf 15101206733)) (node (lf 16040960235) (lf 9002902895471056437256) (lf 16040960235) (lf 16040960235))) (node (node (lf 1253401) (lf 702645109250031640) (lf 1253401) (lf 1253401)) (node (lf 2056381) (lf 6715326495137909162008) (lf 2056381) (lf 2056381)) (node (lf 119311441649815) (lf 9298122895628379537484) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041812513849524) (lf 1071934784021987342) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1597587) (lf 3482023) (lf 1062939679260966944) (lf 1597587)) (node (lf 18144022437905) (lf 138546787147820) (lf 18144022437905) (lf 18144022437905)) (node (lf 1646665) (lf 8265060165114212745244) (lf 1646665) (lf 1646665)) (node (lf 6241820749) (lf 936838892849070116) (lf 6241820749) (lf 6241820749))) (node (node (lf 11476770955) (lf 3391797) (lf 9076861023945032040484) (lf 11476770955)) (node (lf 1400875) (lf 954875276826345539) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 112155286831148) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315726437) (lf 7674476113383164837896) (lf 7315726437) (lf 7315726437))) (node (node (lf 86321931657349) (lf 3473761) (lf 9076861048134287851600) (lf 86321931657349)) (node (lf 65424767508519) (lf 123151745122320) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309215443) (lf 963870381587300406) (lf 16309215443) (lf 16309215443)) (node (lf 16980484325) (lf 9076861008551869251592) (lf 16980484325) (lf 16980484325))) (node (node (lf 31338296188937) (lf 954846689523949592) (lf 31338296188937) (lf 31338296188937)) (node (lf 4094074909) (lf 810731500105793560) (lf 4094074909) (lf 4094074909)) (node (lf 53332287348821) (lf 137997836353544) (lf 53332287348821) (lf 53332287348821)) (node (lf 1144050111280365782) (lf 828743699054985236) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 13221568645) (lf 3440913) (lf 1044936275599491104) (lf 13221568645)) (node (lf 87045020344130017658339344) (lf 98966985769012) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57729259970569) (lf 900806791724908574) (lf 57729259970569) (lf 57729259970569)) (node (lf 6510338135) (lf 1130531062167699512) (lf 6510338135) (lf 6510338135))) (node (node (lf 918820095354028164) (lf 3350935) (lf 8707800052675719594040) (lf 918820095354028164)) (node (lf 61026049810471) (lf 1008923977362178134) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854107422429315212) (lf 1135030259721961516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443547845) (lf 747672307484590088) (lf 16443547845) (lf 16443547845))) (node (node (lf 30238650343447) (lf 3449251) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 1144014369366392848) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470319301) (lf 9372080996614564446262) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114718439) (lf 972854491231813644) (lf 17114718439) (lf 17114718439))) (node (node (lf 119309428007049) (lf 85766403784732) (lf 119309428007049) (lf 119309428007049)) (node (lf 8523341879) (lf 8265042148516679974936) (lf 8523341879) (lf 8523341879)) (node (lf 5973286937) (lf 1130504670935449612) (lf 5973286937) (lf 5973286937)) (node (lf 7852597337) (lf 7674737328758622568468) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 4764917767) (lf 3473693) (lf 1107994367903711264) (lf 4764917767)) (node (lf 10773348927598900822020) (lf 1008913531129298998) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128106595147913) (lf 1008893184392560670) (lf 128106595147913) (lf 128106595147913)) (node (lf 1843297) (lf 1130522267014070342) (lf 1843297) (lf 1843297))) (node (node (lf 44531361898505) (lf 3293511) (lf 8560226106682844512324) (lf 44531361898505)) (node (lf 12148170899) (lf 83567178874896) (lf 12148170899) (lf 12148170899)) (node (lf 16040845455) (lf 1008916274136809518) (lf 16040845455) (lf 16040845455)) (node (lf 16040911047) (lf 7231952413996934955016) (lf 16040911047) (lf 16040911047))) (node (node (lf 100615582834823) (lf 10939121680) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717040857240) (lf 1135019264605519888) (lf 101717040857240) (lf 101717040857240)) (node (lf 1761367) (lf 1008923970718318656) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 9076734909961325903884) (lf 16577880243) (lf 16577880243))) (node (node (lf 85837127537679366701088780) (lf 1144000075715338268) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1728707) (lf 7822131141761518780444) (lf 1728707) (lf 1728707)) (node (lf 1008925627771322520) (lf 1130538756333289492) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 114852565098911132447113276) (lf 972859988789952534) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1138821) (lf 1040449) (lf 9076770944255903072278) (lf 1138821)) (node (lf 86441664369572064459407374) (lf 1144003926154002462) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12027736550504451858498) (lf 900805692213428252) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1826971) (lf 118753161642011) (lf 1826971) (lf 1826971))) (node (node (lf 9740205143287027277828) (lf 3309863) (lf 7674593222366639472676) (lf 9740205143287027277828)) (node (lf 15637880999) (lf 138546787147840) (lf 15637880999) (lf 15637880999)) (node (lf 1925323) (lf 109955994992684) (lf 1925323) (lf 1925323)) (node (lf 1876163) (lf 1108013062084804712) (lf 1876163) (lf 1876163))) (node (node (lf 46731190509587) (lf 3473751) (lf 9003056051943247773766) (lf 46731190509587)) (node (lf 134702591025317) (lf 954849988058529808) (lf 134702591025317) (lf 134702591025317)) (node (lf 1843409) (lf 7822320306140008218676) (lf 1843409) (lf 1843409)) (node (lf 16040943787) (lf 8707800026287440527368) (lf 16040943787) (lf 16040943787))) (node (node (lf 18143619768329) (lf 810737553325326360) (lf 18143619768329) (lf 18143619768329)) (node (lf 2056383) (lf 8264852997332330070040) (lf 2056383) (lf 2056383)) (node (lf 135804116164759) (lf 8265105231896812109908) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 9002839848374808018958) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409359877) (lf 3178761) (lf 828753594659684384) (lf 1409359877)) (node (lf 53328528793617) (lf 10939269166) (lf 53328528793617) (lf 53328528793617)) (node (lf 40136939708425) (lf 8265105201110486532124) (lf 40136939708425) (lf 40136939708425)) (node (lf 6241755165) (lf 1130504672680280102) (lf 6241755165) (lf 6241755165))) (node (node (lf 7453250302387237781643) (lf 3359031) (lf 8707908129171172032550) (lf 7453250302387237781643)) (node (lf 128654337392778) (lf 1008918479804039244) (lf 128654337392778) (lf 128654337392778)) (node (lf 114912724082829) (lf 138546787123244) (lf 114912724082829) (lf 114912724082829)) (node (lf 7852630117) (lf 639585916024897544) (lf 7852630117) (lf 7852630117))) (node (node (lf 117108257235077) (lf 3309923) (lf 9076843038133824847960) (lf 117108257235077)) (node (lf 93696104730989123407855654) (lf 109955994992656) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972369477) (lf 7527172402059630149686) (lf 48933972369477) (lf 48933972369477)) (node (lf 1135037413930598604) (lf 8707502790911056789516) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 84628054252200188107210772) (lf 1134996726496591896) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107741) (lf 819738699360550936) (lf 8389107741) (lf 8389107741)) (node (lf 6510288983) (lf 1130512367248523272) (lf 6510288983) (lf 6510288983)) (node (lf 1144050110474928310) (lf 972858889278324756) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 11074183301) (lf 3522835) (lf 1107986671322202144) (lf 11074183301)) (node (lf 303139) (lf 954862082686738484) (lf 303139) (lf 303139)) (node (lf 57730333745161) (lf 810734798640676894) (lf 57730333745161) (lf 57730333745161)) (node (lf 6376054815) (lf 1107986671322202139) (lf 6376054815) (lf 6376054815))) (node (node (lf 1171471) (lf 3473729) (lf 9076770962947600744504) (lf 1171471)) (node (lf 11142112669538808283150) (lf 1135030262339436640) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14027415695) (lf 100059853537326) (lf 14027415695) (lf 14027415695)) (node (lf 7449944167) (lf 936823494652723208) (lf 7449944167) (lf 7449944167))) (node (node (lf 47832446984211) (lf 3416479) (lf 47832446984211) (lf 47832446984211)) (node (lf 3825655861) (lf 117653516058640) (lf 3825655861) (lf 3825655861)) (node (lf 119311307415701) (lf 1008916274136809536) (lf 119311307415701) (lf 119311307415701)) (node (lf 1958121) (lf 1098955282677235724) (lf 1958121) (lf 1958121))) (node (node (lf 972878684850667656) (lf 918823944650850332) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819292319) (lf 9371864807339775852568) (lf 12819292319) (lf 12819292319)) (node (lf 123709622509769) (lf 1107962482066153484) (lf 123709622509769) (lf 123709622509769)) (node (lf 860217) (lf 8707800032884510294036) (lf 860217) (lf 860217)))) (node (node (node (lf 11208302727) (lf 3408159) (lf 1071971067906097184) (lf 11208302727)) (node (lf 1368103) (lf 109955995164736) (lf 1368103) (lf 1368103)) (node (lf 128107668906181) (lf 8265042151815214858270) (lf 128107668906181) (lf 128107668906181)) (node (lf 6510223393) (lf 1130538759688732742) (lf 6510223393) (lf 6510223393))) (node (node (lf 44532435656717) (lf 3457353) (lf 8560262135479863541828) (lf 44532435656717)) (node (lf 8929043885775664726162) (lf 1134990677302771728) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071978771065159822) (lf 1008923970718318638) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 15503777959) (lf 9002839845076273135624) (lf 15503777959) (lf 15503777959))) (node (node (lf 118208171532435) (lf 13086752784) (lf 118208171532435) (lf 118208171532435)) (node (lf 1007677) (lf 1008923970718318608) (lf 1007677) (lf 1007677)) (node (lf 103367511432038939215151174) (lf 1144037459110920256) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566549) (lf 9003083041655174840332) (lf 8389566549) (lf 8389566549))) (node (node (lf 103914386137229) (lf 819744752982736926) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734412128261) (lf 918820090991181852) (lf 46734412128261) (lf 46734412128261)) (node (lf 1007709) (lf 1130512368188047382) (lf 1007709) (lf 1007709)) (node (lf 1139548161054703804) (lf 7674584207470803320854) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1138823) (lf 8389402689) (lf 9076861016248450646038) (lf 1138823)) (node (lf 999886538786652302) (lf 10939269164) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12027736550504384708614) (lf 1008892084880932892) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2056395) (lf 134148203479067) (lf 2056395) (lf 2056395))) (node (node (lf 10268778629) (lf 3440941) (lf 7969930278730879074340) (lf 10268778629)) (node (lf 1908901) (lf 918844280247222339) (lf 1908901) (lf 1908901)) (node (lf 42336231399437) (lf 918833285130780716) (lf 42336231399437) (lf 42336231399437)) (node (lf 1892547) (lf 1108015258624950299) (lf 1892547) (lf 1892547))) (node (node (lf 46732801187861) (lf 3391835) (lf 8707836094666878156880) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 1144001175226662928) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206729) (lf 8265096207105371308084) (lf 15101206729) (lf 15101206729)) (node (lf 68726792429613) (lf 8707836055084459556872) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 48929945346057) (lf 89620398735384) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056347) (lf 1134990677302935576) (lf 2056347) (lf 2056347)) (node (lf 135804116066455) (lf 9298167937122211463254) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975031351) (lf 8707836058382994440206) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2483134469) (lf 3293449) (lf 1044926379994693664) (lf 2483134469)) (node (lf 53328528777241) (lf 116553870237742) (lf 53328528777241) (lf 53328528777241)) (node (lf 57730333745223) (lf 9371954881531346681884) (lf 57730333745223) (lf 57730333745223)) (node (lf 16980386013) (lf 1130531060959739942) (lf 16980386013) (lf 16980386013))) (node (node (lf 24740957921293) (lf 3506487) (lf 8560172056890246201400) (lf 24740957921293)) (node (lf 59927477723173) (lf 1144026463994478659) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306155323589) (lf 1144024264971190316) (lf 130306155323589) (lf 130306155323589)) (node (lf 6778560549) (lf 9076464691784659927048) (lf 6778560549) (lf 6778560549))) (node (node (lf 117110136348821) (lf 3342697) (lf 8781713156148537688168) (lf 117110136348821)) (node (lf 135802102669463) (lf 98960341893136) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327135043605) (lf 9371846809433940754486) (lf 64327135043605) (lf 64327135043605)) (node (lf 1648386740300103782) (lf 9076464693983683182604) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 101715094462613) (lf 711654507528044572) (lf 101715094462613) (lf 101715094462613)) (node (lf 138551150149788) (lf 900803493190172696) (lf 138551150149788) (lf 138551150149788)) (node (lf 5973401625) (lf 1130533257969762312) (lf 5973401625) (lf 5973401625)) (node (lf 7986913337) (lf 1107966880112705556) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1105927) (lf 3277079) (lf 1044942872669356064) (lf 1105927)) (node (lf 1368227) (lf 1135006073083625524) (lf 1368227) (lf 1368227)) (node (lf 119310502125765) (lf 7379517371482252951582) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114603743) (lf 1130512371275055172) (lf 17114603743) (lf 17114603743))) (node (node (lf 9961448974183116652550) (lf 3195205) (lf 9003083065844430651448) (lf 9961448974183116652550)) (node (lf 11142328850567594819598) (lf 1144037463741677664) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14966988943) (lf 109955995140142) (lf 14966988943) (lf 14966988943)) (node (lf 7449927719) (lf 1071931485487104008) (lf 7449927719) (lf 7449927719))) (node (node (lf 84023517438318590189256710) (lf 3383707) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737953542169) (lf 918844280247222288) (lf 35737953542169) (lf 35737953542169)) (node (lf 134705007206549) (lf 963882476215304256) (lf 134705007206549) (lf 134705007206549)) (node (lf 1908945) (lf 7674674273965792755724) (lf 1908945) (lf 1908945))) (node (node (lf 253979) (lf 963859940924637212) (lf 253979) (lf 253979)) (node (lf 11806208975238779568160) (lf 9298122867041077215256) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 123709622493337) (lf 1130493676355878932) (lf 123709622493337) (lf 123709622493337)) (node (lf 1040507) (lf 8707908119275567382548) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13355835527) (lf 3522847) (lf 1062968266563715104) (lf 13355835527)) (node (lf 10847144907794593103878) (lf 112163272884288) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119311039013001) (lf 7896125284738862252062) (lf 119311039013001) (lf 119311039013001)) (node (lf 1013431976714764496) (lf 1098992666072973339) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 10035389081661512728584) (lf 3457357) (lf 9003056050843736145988) (lf 10035389081661512728584)) (node (lf 29140480991253) (lf 900805692213133328) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395977) (lf 1144037459110920238) (lf 53331750395977) (lf 53331750395977)) (node (lf 7047258185) (lf 8560172030501967134728) (lf 7047258185) (lf 7047258185))) (node (node (lf 118209782210711) (lf 116553870237712) (lf 118209782210711) (lf 118209782210711)) (node (lf 417835) (lf 1144037459110920208) (lf 417835) (lf 417835)) (node (lf 103367511432038939215052822) (lf 9371864833728054919240) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664576213) (lf 747675606019473422) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 990895282651873428) (lf 107212987432990) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 117111747322053) (lf 1144000075715149852) (lf 117111747322053) (lf 117111747322053)) (node (lf 680011) (lf 1130538756467507222) (lf 680011) (lf 680011)) (node (lf 2089087) (lf 7674674279463350894614) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 882795691481792544) (lf 1204363)) (node (lf 18144022470681) (lf 117658683621420) (lf 18144022470681) (lf 18144022470681)) (node (lf 118210990497927) (lf 8265042150715703230492) (lf 118210990497927) (lf 118210990497927)) (node (lf 6510321749) (lf 135250333057056) (lf 6510321749) (lf 6510321749))) (node (node (lf 900803497552822404) (lf 3408175) (lf 9002947946860493013028) (lf 900803497552822404)) (node (lf 1908921) (lf 1135017068199903304) (lf 1908921) (lf 1908921)) (node (lf 59928551661581) (lf 918834384642424876) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990851) (lf 1130538762775740532) (lf 1990851) (lf 1990851))) (node (node (lf 99516071190675) (lf 3539291) (lf 9003056057440805912656) (lf 99516071190675)) (node (lf 9002857885867424645268) (lf 109955994976272) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704933395) (lf 9371954894725486215220) (lf 5704933395) (lf 5704933395)) (node (lf 13429720636300764741676) (lf 9003056017858387312648) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 48930482233365) (lf 900803493190197272) (lf 48930482233365) (lf 48930482233365)) (node (lf 4362575917) (lf 1008889885857529880) (lf 4362575917) (lf 4362575917)) (node (lf 9076770979996205891734) (lf 129752774959212) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310323415) (lf 8559964871516177481748) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 4630814725) (lf 3162383) (lf 882806686598234144) (lf 4630814725)) (node (lf 35736342700049) (lf 138549404860462) (lf 35736342700049) (lf 35736342700049)) (node (lf 57729796874309) (lf 918821190502809630) (lf 57729796874309) (lf 57729796874309)) (node (lf 14832803997) (lf 1130511270958104632) (lf 14832803997) (lf 14832803997))) (node (node (lf 81000833945388945089052676) (lf 3440955) (lf 8560181064089500958776) (lf 81000833945388945089052676)) (node (lf 11068532857727317475340) (lf 1135023665269669972) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854109071898132676) (lf 1144026463994478636) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638241445) (lf 7674521149379438624776) (lf 15638241445) (lf 15638241445))) (node (node (lf 7822230218758660702340) (lf 3342703) (lf 9076870070726705397868) (lf 7822230218758660702340)) (node (lf 9076653869361651925158) (lf 100059853537296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974708232082422267924) (lf 8265105215404137693238) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114718439) (lf 828739301008474124) (lf 17114718439) (lf 17114718439))) (node (node (lf 119309428007063) (lf 89620667023388) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362592287) (lf 1008889885857677336) (lf 4362592287) (lf 4362592287)) (node (lf 5973385241) (lf 76967961649164) (lf 5973385241) (lf 5973385241)) (node (lf 7986815065) (lf 7305793440084505690132) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 4764803079) (lf 3522841) (lf 936857579513495584) (lf 4764803079)) (node (lf 29140078338053) (lf 100060054945846) (lf 29140078338053) (lf 29140078338053)) (node (lf 128107132035271) (lf 900806791725056030) (lf 128107132035271) (lf 128107132035271)) (node (lf 14967038111) (lf 1062957274601717828) (lf 14967038111) (lf 14967038111))) (node (node (lf 9346855575561) (lf 3162439) (lf 8707755023276515573828) (lf 9346855575561)) (node (lf 7717953587) (lf 702645106632753168) (lf 7717953587) (lf 7717953587)) (node (lf 16040681615) (lf 123151745286190) (lf 16040681615) (lf 16040681615)) (node (lf 16577798375) (lf 8707601867903835865096) (lf 16577798375) (lf 16577798375))) (node (node (lf 118207768879251) (lf 85766403489808) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639157) (lf 1144024264971190288) (lf 12416639157) (lf 12416639157)) (node (lf 9003002018649834406036) (lf 963886874261880896) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896691) (lf 8560181039900245147660) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269899) (lf 1008913529384468508) (lf 1269899) (lf 1269899)) (node (lf 680003) (lf 711654506118758428) (lf 680003) (lf 680003)) (node (lf 8265118743802991411352) (lf 1130531059751780372) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 2056435) (lf 738672804677025814) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1122313) (lf 3227941) (lf 1062977062656868384) (lf 1122313)) (node (lf 15503646887) (lf 117658683621440) (lf 15503646887) (lf 15503646887)) (node (lf 8560226109437932765320) (lf 9371900839435329765406) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 123709958062288) (lf 1062968269717995608) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 82814444134824463330082835) (lf 3375445) (lf 7969930297422576746566) (lf 82814444134824463330082835)) (node (lf 64325255864357) (lf 1008892084880637968) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396644407632368042000) (lf 8264961099116549947444) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 15638241481) (lf 7674737322161552801800) (lf 15638241481) (lf 15638241481))) (node (node (lf 7896026205551489900690) (lf 138549404860432) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564861) (lf 7379400274593406222360) (lf 1564861) (lf 1564861)) (node (lf 119311441748119) (lf 9371954905720602493000) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664461493) (lf 936826793187606542) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 18144022421519) (lf 954849988058832926) (lf 18144022421519) (lf 18144022421519)) (node (lf 125908377247941) (lf 7379508363183486566428) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827037) (lf 101165472088096) (lf 1827037) (lf 1827037)) (node (lf 1148555360443678910) (lf 8560172038198548529174) (lf 1148555360443678910) (lf 1148555360443678910)))))) (node (node (node (node (node (lf 155653) (lf 8523849825) (lf 9076689879462610255894) (lf 155653)) (node (lf 86441664234464075638292494) (lf 1008913529518686238) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 8412670170696942895236) (lf 7896026204447548293148) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1827027) (lf 107760394469408) (lf 1827027) (lf 1827027))) (node (node (lf 9740205138888510980100) (lf 3211559) (lf 1108015258624950304) (lf 9740205138888510980100)) (node (lf 1515687) (lf 123151745310784) (lf 1515687) (lf 1515687)) (node (lf 7181279307) (lf 9371954882630858309662) (lf 7181279307) (lf 7181279307)) (node (lf 1892581) (lf 1130533264412213352) (lf 1892581) (lf 1892581))) (node (node (lf 14161207443) (lf 3359063) (lf 8560262136579375169606) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 86865713807376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712333) (lf 1008905279020466228) (lf 1712333) (lf 1712333)) (node (lf 15906726091) (lf 9076689871766028861448) (lf 15906726091) (lf 15906726091))) (node (node (lf 18143619768341) (lf 734173610880778264) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564851) (lf 711652308303462424) (lf 1564851) (lf 1564851)) (node (lf 135804250415255) (lf 9298167931624653324364) (lf 135804250415255) (lf 135804250415255)) (node (lf 1103514964915290292) (lf 1098956382188863502) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 1071946878649925664) (lf 7158066364012550996100)) (node (lf 35736342749209) (lf 139648916504620) (lf 35736342749209) (lf 35736342749209)) (node (lf 44535120453701) (lf 9298077833243826683932) (lf 44535120453701) (lf 44535120453701)) (node (lf 8389369941) (lf 1130517866685792292) (lf 8389369941) (lf 8389369941))) (node (node (lf 13624254603) (lf 3424565) (lf 7674737338654227218470) (lf 13624254603)) (node (lf 3154485291) (lf 963882476215304259) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939107644646129676) (lf 116553870213164) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7852597349) (lf 8559919828922833928200) (lf 7852597349) (lf 7852597349))) (node (node (lf 99516339658901) (lf 3514795) (lf 9076897076931306881104) (lf 99516339658901)) (node (lf 30239992635415) (lf 138546786959376) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134419) (lf 1008906378532094006) (lf 14430134419) (lf 14430134419)) (node (lf 15906676941) (lf 9076870015751124008968) (lf 15906676941) (lf 15906676941))) (node (node (lf 48930482233353) (lf 963853888912908312) (lf 48930482233353) (lf 48930482233353)) (node (lf 8389107765) (lf 7379508360984463310872) (lf 8389107765) (lf 8389107765)) (node (lf 48934106603593) (lf 1130494775062216712) (lf 48934106603593) (lf 48934106603593)) (node (lf 1144050111280365750) (lf 882786895388737556) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 10000375941) (lf 3457297) (lf 1062950674377408544) (lf 10000375941)) (node (lf 87046200935750735069642768) (lf 98960543318068) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57730333810761) (lf 954849988058660894) (lf 57730333810761) (lf 57730333810761)) (node (lf 8523620447) (lf 1062950677531951160) (lf 8523620447) (lf 8523620447))) (node (node (lf 112159649513604) (lf 3375425) (lf 9002947957855609290808) (lf 112159649513604)) (node (lf 34637770711055) (lf 1135024764781297750) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898083468) (lf 1144037459110920236) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443547813) (lf 828737101985218568) (lf 16443547813) (lf 16443547813))) (node (node (lf 47830836387863) (lf 3187075) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515577) (lf 109955995140112) (lf 1515577) (lf 1515577)) (node (lf 117112149942421) (lf 918844280247222336) (lf 117112149942421) (lf 117112149942421)) (node (lf 16040960233) (lf 1044912086343483404) (lf 16040960233) (lf 16040960233))) (node (node (lf 828746454143238280) (lf 107212853215260) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228243487) (lf 9298059816646293913624) (lf 4228243487) (lf 4228243487)) (node (lf 123709622509781) (lf 1130531059214909452) (lf 123709622509781) (lf 123709622509781)) (node (lf 7852597305) (lf 8560181044298291658772) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 4765048839) (lf 3490077) (lf 972891874627551264) (lf 4765048839)) (node (lf 12148056197) (lf 1135007172595253302) (lf 12148056197) (lf 12148056197)) (node (lf 119311039013061) (lf 1134993975837982750) (lf 119311039013061) (lf 119311039013061)) (node (lf 6510321745) (lf 1130531063107223622) (lf 6510321745) (lf 6510321745))) (node (node (lf 44532435656719) (lf 3342663) (lf 8707800059272789360708) (lf 44532435656719)) (node (lf 16308936883) (lf 900803493189845008) (lf 16308936883) (lf 16308936883)) (node (lf 1071978771065159878) (lf 1135017065582231598) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16040911015) (lf 7305739390291907379208) (lf 16040911015) (lf 16040911015))) (node (node (lf 118207768879239) (lf 100066497314832) (lf 118207768879239) (lf 118207768879239)) (node (lf 499763) (lf 1144026463994478608) (lf 499763) (lf 499763)) (node (lf 65426915254343) (lf 1135024762163740736) (lf 65426915254343) (lf 65426915254343)) (node (lf 9224480056519836713138) (lf 8707836057283482812428) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85837127663781805736280084) (lf 89620801224734) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 8264852999531353325596) (lf 1613893) (lf 1613893)) (node (lf 778333) (lf 1130494776001740822) (lf 778333) (lf 778333)) (node (lf 139104664527069) (lf 1044917583901622294) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1204357) (lf 8523620417) (lf 8707908120375079010326) (lf 1204357)) (node (lf 105014031999119) (lf 1144001175226966046) (lf 105014031999119) (lf 105014031999119)) (node (lf 12027664485213765386246) (lf 918820090991345692) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1728715) (lf 138004279394336) (lf 1728715) (lf 1728715))) (node (node (lf 10268778631) (lf 3326247) (lf 7674674287159932289060) (lf 10268778631)) (node (lf 15637733513) (lf 139648916504640) (lf 15637733513) (lf 15637733513)) (node (lf 1663115) (lf 112155286683692) (lf 1663115) (lf 1663115)) (node (lf 1876131) (lf 1130538761970434152) (lf 1876131) (lf 1876131))) (node (node (lf 29139004497941) (lf 3490135) (lf 9076843028238220197958) (lf 29139004497941)) (node (lf 134702591025301) (lf 963857187447488528) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085556937) (lf 8265042163909842763828) (lf 123709085556937) (lf 123709085556937)) (node (lf 9224444023324234301610) (lf 9002947931467330224136) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 31338296188951) (lf 810731500307120152) (lf 31338296188951) (lf 31338296188951)) (node (lf 1466523) (lf 9297870665461944008728) (lf 1466523) (lf 1466523)) (node (lf 135804653068487) (lf 9298167936022699835476) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800663) (lf 8707745986390446866446) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 2483101701) (lf 3211529) (lf 891803990382395424) (lf 2483101701)) (node (lf 53330676293663) (lf 4496818222) (lf 53330676293663) (lf 53330676293663)) (node (lf 48933703852103) (lf 9298122869240100470812) (lf 48933703852103) (lf 48933703852103)) (node (lf 8389369885) (lf 1130511269750145062) (lf 8389369885) (lf 8389369885))) (node (node (lf 1155085) (lf 3408183) (lf 9076861025044543668262) (lf 1155085)) (node (lf 24741897609229) (lf 1135019267223158860) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 139646432968748) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693605) (lf 8707502788712033533960) (lf 7315693605) (lf 7315693605))) (node (node (lf 117110136316053) (lf 3178857) (lf 8781713147352444665944) (lf 117110136316053)) (node (lf 93696104730989123407855638) (lf 117653515911184) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610181) (lf 7896107283534492270646) (lf 64327403610181) (lf 64327403610181)) (node (lf 1957999) (lf 666609712812425228) (lf 1957999) (lf 1957999))) (node (node (lf 84628054252200188107210760) (lf 1134990677303123992) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685058205) (lf 7379517368183718068248) (lf 12685058205) (lf 12685058205)) (node (lf 53332287348761) (lf 1130522262853320712) (lf 53332287348761) (lf 53332287348761)) (node (lf 9372058511608756486326) (lf 1044916484389994516) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13221666949) (lf 3195157) (lf 891820483057057824) (lf 13221666949)) (node (lf 319523) (lf 1008905283517022260) (lf 319523) (lf 319523)) (node (lf 99135164195684672269221896) (lf 7379508364282998194206) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8523603999) (lf 1130538758749208632) (lf 8523603999) (lf 8523603999))) (node (node (lf 25840603766799) (lf 3522881) (lf 9003056044246666379320) (lf 25840603766799)) (node (lf 11142328850567594852390) (lf 1135030259721961539) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14966988999) (lf 900819985864507438) (lf 14966988999) (lf 14966988999)) (node (lf 7047274567) (lf 972852292208558088) (lf 7047274567) (lf 7047274567))) (node (node (lf 47830836371463) (lf 3441021) (lf 47830836371463) (lf 47830836371463)) (node (lf 35737953558553) (lf 123151745286160) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704738771093) (lf 1135017065582231616) (lf 134704738771093) (lf 134704738771093)) (node (lf 1958097) (lf 1107962482066194444) (lf 1958097) (lf 1958097))) (node (node (lf 972878684850651272) (lf 918820090991370268) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 17114325175) (lf 7896161310237346398232) (lf 17114325175) (lf 17114325175)) (node (lf 123709622509721) (lf 1130504671069667342) (lf 123709622509721) (lf 123709622509721)) (node (lf 729145) (lf 9076734914359372414996) (lf 729145) (lf 729145)))) (node (node (node (lf 13355786375) (lf 3440927) (lf 1098992666072973344) (lf 13355786375)) (node (lf 30239724199943) (lf 109964249595968) (lf 30239724199943) (lf 30239724199943)) (node (lf 119310502109321) (lf 9298059819944828796958) (lf 119310502109321) (lf 119310502109321)) (node (lf 106389051217826615441096736) (lf 1130531063778312272) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 44532435656713) (lf 3375437) (lf 8707836088069808390212) (lf 44532435656713)) (node (lf 1482805) (lf 711654505045000208) (lf 1482805) (lf 1482805)) (node (lf 1071978771065127054) (lf 1135024762163740718) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9076870068535266164902) (lf 7305793433487435923464) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 118209782145171) (lf 109962102112272) (lf 118209782145171) (lf 118209782145171)) (node (lf 516147) (lf 1135024762163740688) (lf 516147) (lf 516147)) (node (lf 103366625961301253300994070) (lf 1144052852273938496) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389566517) (lf 666610812324053006) (lf 8389566517) (lf 8389566517))) (node (node (lf 121506572181645) (lf 819741998096760862) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681079912863791333380) (lf 954848888547016732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778323) (lf 1130531059885998102) (lf 778323) (lf 778323)) (node (lf 1139548161054572732) (lf 7305658333195195957270) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1204359) (lf 794689) (lf 9076897045045469675542) (lf 1204359)) (node (lf 999903581552459926) (lf 4496818220) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14430052551) (lf 1134992876326354972) (lf 14430052551) (lf 14430052551)) (node (lf 1663131) (lf 134150821412896) (lf 1663131) (lf 1663131))) (node (node (lf 110511187370117) (lf 3457325) (lf 8560226089090658467876) (lf 110511187370117)) (node (lf 12416491657) (lf 954873077803057219) (lf 12416491657) (lf 12416491657)) (node (lf 59928820162629) (lf 1008905279020367916) (lf 59928820162629) (lf 59928820162629)) (node (lf 1892515) (lf 1108015261108060268) (lf 1892515) (lf 1892515))) (node (node (lf 83417800140907063963435012) (lf 3440987) (lf 9002983999846767853648) (lf 83417800140907063963435012)) (node (lf 9002857885867424759956) (lf 98959536521232) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728595) (lf 9371900851529957670964) (lf 1728595) (lf 1728595)) (node (lf 59930162339885) (lf 9002983960264349253640) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 48932092846103) (lf 83567380529176) (lf 48932092846103) (lf 48932092846103)) (node (lf 9224227824150015983770) (lf 1143997876691894296) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9076798002144061571270) (lf 9371954913417183887446) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310421719) (lf 9076770939857856561166) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 4630618117) (lf 3326217) (lf 1062940778772611104) (lf 4630618117)) (node (lf 35736342732817) (lf 123156241842222) (lf 35736342732817) (lf 35736342732817)) (node (lf 48933166964745) (lf 9372080982320913285148) (lf 48933166964745) (lf 48933166964745)) (node (lf 15101304989) (lf 1062940781927301158) (lf 15101304989) (lf 15101304989))) (node (node (lf 42333143965709) (lf 3522871) (lf 9002893914660080746552) (lf 42333143965709)) (node (lf 59926403915789) (lf 963886874261880899) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 963882476215304236) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906709733) (lf 6124994647185017716744) (lf 15906709733) (lf 15906709733))) (node (node (lf 6641530511650192507012) (lf 3195245) (lf 9003074085033454960744) (lf 6641530511650192507012)) (node (lf 135801968418967) (lf 900818886352863248) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762974726248130400632900) (lf 7896125297933001785398) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1648378493627318318) (lf 6789077436038792790028) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 119307280507029) (lf 878288799225069596) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564735) (lf 918817891968090136) (lf 1564735) (lf 1564735)) (node (lf 53332287332425) (lf 1098953083653939208) (lf 53332287332425) (lf 53332287332425)) (node (lf 974953) (lf 7674584206371291693076) (lf 974953) (lf 974953)))) (node (node (node (lf 1006706695) (lf 3375385) (lf 1062957271447273504) (lf 1006706695)) (node (lf 1400995) (lf 1135006070465912884) (lf 1400995) (lf 1400995)) (node (lf 128106595147973) (lf 7527091324072197799966) (lf 128106595147973) (lf 128106595147973)) (node (lf 15101321375) (lf 972885277557686299) (lf 15101321375) (lf 15101321375))) (node (node (lf 10671480971) (lf 3227973) (lf 7674737355146901635140) (lf 10671480971)) (node (lf 1466419) (lf 1144052854756982908) (lf 1466419) (lf 1466419)) (node (lf 16040730767) (lf 112155286831150) (lf 16040730767) (lf 16040730767)) (node (lf 7986798663) (lf 1098953083653980168) (lf 7986798663) (lf 7986798663))) (node (node (lf 84023517546404981246148614) (lf 3441023) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362543157) (lf 954873077803057168) (lf 4362543157) (lf 4362543157)) (node (lf 134704470204565) (lf 1008918473160097856) (lf 134704470204565) (lf 134704470204565)) (node (lf 130857723298000) (lf 9076626823570268815372) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1286299) (lf 963856087936163868) (lf 1286299) (lf 1286299)) (node (lf 565315) (lf 9298167903037351002136) (lf 565315) (lf 565315)) (node (lf 119311307448473) (lf 1130494775867523092) (lf 119311307448473) (lf 119311307448473)) (node (lf 1007731) (lf 9076843000750429503508) (lf 1007731) (lf 1007731)))) (node (node (node (lf 11208417415) (lf 3244321) (lf 1071975465952673824) (lf 11208417415)) (node (lf 10847144912192639614982) (lf 116559171977280) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107132035209) (lf 8265060166213724373022) (lf 128107132035209) (lf 128107132035209)) (node (lf 1013431976714764496) (lf 1107999867945271376) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 10035389081661512712200) (lf 3490125) (lf 9076843027138708570180) (lf 10035389081661512712200)) (node (lf 64324987412517) (lf 918820090991050768) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535388905489) (lf 1144052852273938478) (lf 44535388905489) (lf 44535388905489)) (node (lf 1621353597059760200) (lf 8707745983091911983112) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 118209782145159) (lf 123156241842192) (lf 118209782145159) (lf 118209782145159)) (node (lf 417819) (lf 1144052852273938448) (lf 417819) (lf 417819)) (node (lf 103367511432038389123694614) (lf 8265096218100487585864) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664576181) (lf 828740400520101902) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 990895282651873420) (lf 918823944785068062) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 112713432342661) (lf 85766202310684) (lf 112713432342661) (lf 112713432342661)) (node (lf 1007699) (lf 90170355646496) (lf 1007699) (lf 1007699)) (node (lf 8523800687) (lf 9076626829067826954262) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 1335435) (lf 3293443) (lf 936838887815544864) (lf 1335435)) (node (lf 18144022470673) (lf 123156241842220) (lf 18144022470673) (lf 18144022470673)) (node (lf 15503909063) (lf 9298059818845317169180) (lf 15503909063) (lf 15503909063)) (node (lf 6510321741) (lf 135248185573408) (lf 6510321741) (lf 6510321741))) (node (node (lf 1138699) (lf 3457327) (lf 9076734923155465437220) (lf 1138699)) (node (lf 1908873) (lf 1135017065582231619) (lf 1908873) (lf 1908873)) (node (lf 100344827939109294114947140) (lf 1008906378532012076) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1990819) (lf 630578716770140168) (lf 1990819) (lf 1990819))) (node (node (lf 117108257235091) (lf 3318163) (lf 9076843033735778336848) (lf 117108257235091)) (node (lf 1499191) (lf 112155286667280) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 900819985864589366) (lf 14430150867) (lf 14430150867)) (node (lf 16980484331) (lf 9076842994153359736840) (lf 16980484331) (lf 16980484331))) (node (node (lf 31337759285257) (lf 918823944382414872) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575901) (lf 1134990677302951960) (lf 4362575901) (lf 4362575901)) (node (lf 9076798002144061472918) (lf 1130484879457419272) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310323383) (lf 8707538824106122330132) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 9463472261) (lf 3244303) (lf 891813885987192864) (lf 9463472261)) (node (lf 53328528744465) (lf 138546787147822) (lf 53328528744465) (lf 53328528744465)) (node (lf 44535120437257) (lf 954849988058644510) (lf 44535120437257) (lf 44535120437257)) (node (lf 16980353229) (lf 1130512370469748792) (lf 16980353229) (lf 16980353229))) (node (node (lf 112710479093899) (lf 3473723) (lf 9002902921859335503928) (lf 112710479093899)) (node (lf 11068532865973856059404) (lf 1135023662652096579) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8117504253868195217548) (lf 963886874261880876) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443613413) (lf 8559964864919107715080) (lf 16443613413) (lf 16443613413))) (node (node (lf 7822230220957683957892) (lf 3482023) (lf 9076897092324469669996) (lf 7822230220957683957892)) (node (lf 9076653869361651925142) (lf 900819985864507408) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726246480931749908) (lf 9298122883533751631926) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1958119) (lf 882782497342226444) (lf 1958119) (lf 1958119))) (node (node (lf 101715094446217) (lf 810737553593761820) (lf 101715094446217) (lf 101715094446217)) (node (lf 8523358271) (lf 1134990677303099416) (lf 8523358271) (lf 8523358271)) (node (lf 6510288969) (lf 85221546655756) (lf 6510288969) (lf 6510288969)) (node (lf 7986815033) (lf 7674728321559367811092) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 2617368583) (lf 3375389) (lf 972886377069330464) (lf 2617368583)) (node (lf 55528894341157) (lf 963870381587324982) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455614601) (lf 918821190502973470) (lf 114912455614601) (lf 114912455614601)) (node (lf 2089183) (lf 1130533261996294212) (lf 2089183) (lf 2089183))) (node (node (lf 18143082831885) (lf 3211591) (lf 9002902928456405270596) (lf 18143082831885)) (node (lf 7717969971) (lf 711652306021711888) (lf 7717969971) (lf 7717969971)) (node (lf 16040845511) (lf 138546787123246) (lf 16040845511) (lf 16040845511)) (node (lf 15638257863) (lf 9076536749378697986056) (lf 15638257863) (lf 15638257863))) (node (node (lf 87421443301511) (lf 89620801110032) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107974297) (lf 954875276826345488) (lf 101717107974297) (lf 101717107974297)) (node (lf 9002984002601856041108) (lf 1008922871206674496) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662547) (lf 9002902897670079692812) (lf 16443662547) (lf 16443662547))) (node (node (lf 1286173) (lf 1134996726765027356) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 711654507326717980) (lf 1614019) (lf 1614019)) (node (lf 1008925627905638552) (lf 1062934734143586324) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 2056427) (lf 828744798566613014) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13745036271621) (lf 3260709) (lf 1099005860212703264) (lf 13745036271621)) (node (lf 1035927981061849222) (lf 117653516083264) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560262138234951729288) (lf 8265105202209998159902) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 123709823844560) (lf 1130533263338471512) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 10134659219) (lf 3391829) (lf 8560226107782356140102) (lf 10134659219)) (node (lf 64325255864341) (lf 1134992876326060048) (lf 64325255864341) (lf 64325255864341)) (node (lf 1513254010118275088) (lf 900818886352961588) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1908965) (lf 7969885227341442498568) (lf 1908965) (lf 1908965))) (node (node (lf 7896026202252887867526) (lf 138546787147792) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548467) (lf 8264843990133075312664) (lf 1548467) (lf 1548467)) (node (lf 122610110881991) (lf 9372081006510169096264) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664330421) (lf 972855590743441422) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 52229017165839) (lf 963859941058854942) (lf 52229017165839) (lf 52229017165839)) (node (lf 117111747289221) (lf 7527082315773431414812) (lf 117111747289221) (lf 117111747289221)) (node (lf 1810643) (lf 101163324604448) (lf 1810643) (lf 1810643)) (node (lf 1148555360443547838) (lf 8707745990788493377558) (lf 1148555360443547838) (lf 1148555360443547838)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8523849793) (lf 8560226081394077073430) (lf 77978150488493595035746308)) (node (lf 86441664369572614550798358) (lf 1134996726899245086) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8412670172895966150788) (lf 8264961085922410414108) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1827019) (lf 108856349032475) (lf 1827019) (lf 1827019))) (node (node (lf 9740205143286557491204) (lf 3227943) (lf 1108016358136594464) (lf 9740205143286557491204)) (node (lf 1368201) (lf 123158389325888) (lf 1368201) (lf 1368201)) (node (lf 1679563) (lf 9372080983420424912926) (lf 1679563) (lf 1679563)) (node (lf 1925349) (lf 1130534363923857512) (lf 1925349) (lf 1925349))) (node (node (lf 7748434236364146507923) (lf 3408215) (lf 9076770970644182138950) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 900806791724777488) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101206729) (lf 1135006070465888308) (lf 15101206729) (lf 15101206729)) (node (lf 15906726059) (lf 7969930263337716285448) (lf 15906726059) (lf 15906726059))) (node (node (lf 13745439023113) (lf 711652308504789016) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564843) (lf 7379409281792660979736) (lf 1564843) (lf 1564843)) (node (lf 135804116164807) (lf 9371954907919625748556) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298262528114529304756) (lf 1107963581577822222) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1089541) (lf 3547567) (lf 1098968476816801824) (lf 1089541)) (node (lf 53328528793625) (lf 98966985670702) (lf 53328528793625) (lf 53328528793625)) (node (lf 48933166964805) (lf 9371864809538799108124) (lf 48933166964805) (lf 48933166964805)) (node (lf 6241820701) (lf 1062939682415673380) (lf 6241820701) (lf 6241820701))) (node (node (lf 11476787339) (lf 3473717) (lf 8707800042780114944038) (lf 11476787339)) (node (lf 3154468875) (lf 1008918477656555596) (lf 3154468875) (lf 3154468875)) (node (lf 100344827939109294114897932) (lf 117653516058668) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7047258181) (lf 8707493781512778776584) (lf 7047258181) (lf 7047258181))) (node (node (lf 117108525703317) (lf 3162467) (lf 8707908156658962727000) (lf 117108525703317)) (node (lf 65424633159703) (lf 139646432804880) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929188018558074372242) (lf 1135007169977516086) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980484301) (lf 9076897037348888281096) (lf 16980484301) (lf 16980484301))) (node (node (lf 48932092911641) (lf 1008889885857701912) (lf 48932092911641) (lf 48932092911641)) (node (lf 4094009373) (lf 8264952076524132401176) (lf 4094009373) (lf 4094009373)) (node (lf 5973401685) (lf 1130504670667014152) (lf 5973401685) (lf 5973401685)) (node (lf 1144050111280234678) (lf 891794094777696276) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 11074117765) (lf 3490065) (lf 1071957873766367264) (lf 11074117765)) (node (lf 87046201075363972919787536) (lf 918833290969448500) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 48933703852041) (lf 1008893184392413214) (lf 48933703852041) (lf 48933703852041)) (node (lf 6510338079) (lf 1130534360702631992) (lf 6510338079) (lf 6510338079))) (node (node (lf 112160656171146) (lf 3408193) (lf 9076734934150581715000) (lf 112160656171146)) (node (lf 61027123585063) (lf 1135024762163740739) (lf 61027123585063) (lf 61027123585063)) (node (lf 14027415751) (lf 98960341893166) (lf 14027415751) (lf 14027415751)) (node (lf 15369543845) (lf 882780298318970888) (lf 15369543845) (lf 15369543845))) (node (node (lf 47832447000599) (lf 3219847) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558581) (lf 112155286831120) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510599237829) (lf 954873077803057216) (lf 121510599237829) (lf 121510599237829)) (node (lf 16040960209) (lf 1062926485121400844) (lf 16040960209) (lf 16040960209))) (node (node (lf 972861642219094152) (lf 900809546141335580) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8523341871) (lf 8265060162915189489688) (lf 8523341871) (lf 8523341871)) (node (lf 119311441764553) (lf 1062934733606715404) (lf 119311441764553) (lf 119311441764553)) (node (lf 7852466233) (lf 9076689878363098628116) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 9597689991) (lf 3522845) (lf 1044949469739221024) (lf 9597689991)) (node (lf 15369412773) (lf 1135007169977540662) (lf 15369412773) (lf 15369412773)) (node (lf 128107132035269) (lf 1144001175226941470) (lf 128107132035269) (lf 128107132035269)) (node (lf 6510288977) (lf 1062958374113345606) (lf 6510288977) (lf 6510288977))) (node (node (lf 18143082815497) (lf 3408201) (lf 9002947964452679057476) (lf 18143082815497)) (node (lf 12282388627) (lf 963853888912556048) (lf 12282388627) (lf 12282388627)) (node (lf 999913480043151502) (lf 1144024264971190318) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16577781959) (lf 7674674271766769500168) (lf 16577781959) (lf 16577781959))) (node (node (lf 118209782161559) (lf 10939269136) (lf 118209782161559) (lf 118209782161559)) (node (lf 499755) (lf 1008922871206674448) (lf 499755) (lf 499755)) (node (lf 48934106488855) (lf 1144031961552699456) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 9076770938758344933388) (lf 2007157) (lf 2007157))) (node (node (lf 85837127663781805736280076) (lf 89620801241118) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 46734412161093) (lf 9371657643955939688476) (lf 46734412161093) (lf 46734412161093)) (node (lf 761939) (lf 1130504671606538262) (lf 761939) (lf 761939)) (node (lf 139104664527037) (lf 1062931982679539734) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1335429) (lf 1024097) (lf 9003056025554968707094) (lf 1335429)) (node (lf 122606218043535) (lf 10939121708) (lf 122606218043535) (lf 122606218043535)) (node (lf 12027736542807803314182) (lf 954848888547180572) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2056403) (lf 129752774836256) (lf 2056403) (lf 2056403))) (node (node (lf 110511187370119) (lf 3375405) (lf 7674728330355460833316) (lf 110511187370119)) (node (lf 1515685) (lf 139646432993344) (lf 1515685) (lf 1515685)) (node (lf 15772246155) (lf 123151745138732) (lf 15772246155) (lf 15772246155)) (node (lf 1925351) (lf 1071986464089030764) (lf 1925351) (lf 1925351))) (node (node (lf 46731190542357) (lf 3539287) (lf 9076861042636729712710) (lf 46731190542357)) (node (lf 134702322458773) (lf 1008893184392282128) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027432137) (lf 7822338320538517733428) (lf 14027432137) (lf 14027432137)) (node (lf 1941613) (lf 9076734907762302648328) (lf 1941613) (lf 1941613))) (node (node (lf 48930482233367) (lf 819744752580083736) (lf 48930482233367) (lf 48930482233367)) (node (lf 2056371) (lf 83567179038744) (lf 2056371) (lf 2056371)) (node (lf 122609976533143) (lf 9371954912317672259668) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800631) (lf 9002893891570336563214) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4630585349) (lf 3227913) (lf 936839987327189024) (lf 4630585349)) (node (lf 18143888220177) (lf 112161125400622) (lf 18143888220177) (lf 18143888220177)) (node (lf 57729796874311) (lf 9371909845535072895004) (lf 57729796874311) (lf 57729796874311)) (node (lf 15101305045) (lf 1130512369261789222) (lf 15101305045) (lf 15101305045))) (node (node (lf 15944059559947) (lf 3424567) (lf 7305793459875714990136) (lf 15944059559947)) (node (lf 59926403964965) (lf 1135019264605519939) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871693) (lf 918844280247222316) (lf 130305886871693) (lf 130305886871693)) (node (lf 7852564549) (lf 666607513789169672) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516339626117) (lf 3211625) (lf 9003074076237361938520) (lf 99516339626117)) (node (lf 101717107859607) (lf 123151745138704) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972254741) (lf 8265042165009354391606) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438324271) (lf 7231790286609372577804) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 84628054252200188107194376) (lf 1143997876692082712) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091061) (lf 8264961083723387158552) (lf 16980091061) (lf 16980091061)) (node (lf 5973401673) (lf 1130531058946473992) (lf 5973401673) (lf 5973401673)) (node (lf 974965) (lf 1062930883167911956) (lf 974965) (lf 974965)))) (node (node (node (lf 13221798021) (lf 3277077) (lf 936856480001851424) (lf 13221798021)) (node (lf 417827) (lf 1008905279020490804) (lf 417827) (lf 417827)) (node (lf 99135754527527676485861384) (lf 8264952079822667284510) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15101321431) (lf 891820483057057819) (lf 15101321431) (lf 15101321431))) (node (node (lf 25840603750411) (lf 3547567) (lf 9076843020541638803512) (lf 25840603750411)) (node (lf 11142328842320922066958) (lf 1135030264486920288) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16040730823) (lf 954863182198259758) (lf 16040730823) (lf 16040730823)) (node (lf 7047274535) (lf 1044909887320227848) (lf 7047274535) (lf 7047274535))) (node (node (lf 47832447049751) (lf 3473789) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543159) (lf 138546787123216) (lf 4362543159) (lf 4362543159)) (node (lf 134705007206597) (lf 1144024264971190336) (lf 134705007206597) (lf 134705007206597)) (node (lf 1941737) (lf 7674584201973245181964) (lf 1941737) (lf 1941737))) (node (node (lf 1269787) (lf 954852741669879836) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 8265096191712208519192) (lf 17114325151) (lf 17114325151)) (node (lf 119311441666201) (lf 1130531059349127182) (lf 119311441666201) (lf 119311441666201)) (node (lf 7047159865) (lf 8707836061681529323540) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 10134610055) (lf 3473695) (lf 1107999865461932064) (lf 10134610055)) (node (lf 56628540203047) (lf 112161125400640) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595131529) (lf 9371846796239801221150) (lf 128106595131529) (lf 128106595131529)) (node (lf 123710025179345) (lf 1062963871671484496) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 10035172900632860393480) (lf 3391821) (lf 9076770969544670511172) (lf 10035172900632860393480)) (node (lf 31339638579237) (lf 810733698323546128) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071978770662473870) (lf 1144031961552699438) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1908841) (lf 7674728314962298044424) (lf 1908841) (lf 1908841))) (node (node (lf 100615985488007) (lf 109964249595920) (lf 100615985488007) (lf 100615985488007)) (node (lf 516139) (lf 1144031961552699408) (lf 516139) (lf 516139)) (node (lf 103367511432038939215151126) (lf 7822338331533634011208) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852433461) (lf 675618011578810382) (lf 7852433461) (lf 7852433461))) (node (node (lf 846763051944411276) (lf 89620801388574) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 97926681115941660810297348) (lf 1008892084880769052) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778315) (lf 1062934734277804054) (lf 778315) (lf 778315)) (node (lf 1139548160517701820) (lf 8560036930209727168534) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 747687700647411744) (lf 1335431)) (node (lf 999903581552459918) (lf 109962102112300) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 15503794375) (lf 1144000075715313692) (lf 15503794375) (lf 15503794375)) (node (lf 9224371956932425629850) (lf 138005084799008) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13490004101) (lf 3506477) (lf 8707800041680603316260) (lf 13490004101)) (node (lf 15637717129) (lf 1008916274136809539) (lf 15637717129) (lf 15637717129)) (node (lf 44535388872717) (lf 100059853537324) (lf 44535388872717) (lf 44535388872717)) (node (lf 1990891) (lf 1108015258960576620) (lf 1990891) (lf 1990891))) (node (node (lf 83418980840614172431630340) (lf 3473755) (lf 9076770976141740277840) (lf 83418980840614172431630340)) (node (lf 9002839869819446395028) (lf 100059182366736) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 8265105214304626065460) (lf 5839167571) (lf 5839167571)) (node (lf 68726792233005) (lf 9076770936559321677832) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 18143619751945) (lf 107212584779800) (lf 18143619751945) (lf 18143619751945)) (node (lf 1548349) (lf 83567179055128) (lf 1548349) (lf 1548349)) (node (lf 8191327264458147414166) (lf 9372081014206750490710) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310421687) (lf 8707908115977032499214) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 2483200005) (lf 3195149) (lf 1098969576328445984) (lf 2483200005)) (node (lf 53328528777233) (lf 123151745310766) (lf 53328528777233) (lf 53328528777233)) (node (lf 57729259986953) (lf 86865713922078) (lf 57729259986953) (lf 57729259986953)) (node (lf 14832804045) (lf 1130537658029604902) (lf 14832804045) (lf 14832804045))) (node (node (lf 42334217707533) (lf 3359035) (lf 9076680890955053170744) (lf 42334217707533)) (node (lf 11068316684945203691532) (lf 1008922871206674499) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 121509793800333) (lf 1008918473160097836) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443580645) (lf 7231799291609604079624) (lf 16443580645) (lf 16443580645))) (node (node (lf 7822122132367603810436) (lf 3244397) (lf 9076861061328427384936) (lf 7822122132367603810436)) (node (lf 135801968320663) (lf 918833285130780688) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762089264516544363790356) (lf 8265060179407863906358) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114718443) (lf 738667307118886924) (lf 17114718443) (lf 17114718443))) (node (node (lf 101715094462601) (lf 89620667007004) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592311) (lf 954846689523925016) (lf 4362592311) (lf 4362592311)) (node (lf 6510288981) (lf 1107970729612066824) (lf 6510288981) (lf 6510288981)) (node (lf 974937) (lf 7969822183543728963604) (lf 974937) (lf 974937)))) (node (node (node (lf 1543577607) (lf 3408153) (lf 1098986069003108384) (lf 1543577607)) (node (lf 1466531) (lf 1144013272338382900) (lf 1466531) (lf 1466531)) (node (lf 110514274869385) (lf 7822239229252087496734) (lf 110514274869385) (lf 110514274869385)) (node (lf 1827031) (lf 1130522266879852612) (lf 1827031) (lf 1827031))) (node (node (lf 10671480967) (lf 3293509) (lf 7969885260326791331908) (lf 10671480967)) (node (lf 3691421747) (lf 1144052852273938499) (lf 3691421747) (lf 3691421747)) (node (lf 16040681671) (lf 116553870213166) (lf 16040681671) (lf 16040681671)) (node (lf 7986798631) (lf 1107960283042938888) (lf 7986798631) (lf 7986798631))) (node (node (lf 87421443301523) (lf 83567380201488) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825639449) (lf 1008916274136809488) (lf 3825639449) (lf 3825639449)) (node (lf 9003002018649834406084) (lf 1135019264605519936) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1990771) (lf 9002893890470824935436) (lf 1990771) (lf 1990771))) (node (node (lf 1302683) (lf 1008895937198424092) (lf 1302683) (lf 1302683)) (node (lf 581699) (lf 9371954879332323426328) (lf 581699) (lf 581699)) (node (lf 123709622395033) (lf 1130504671472320532) (lf 123709622395033) (lf 123709622395033)) (node (lf 2072827) (lf 9076861015148939018260) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13355901063) (lf 3178789) (lf 1098997064119549984) (lf 13355901063)) (node (lf 88859811120685952352403462) (lf 116553870237760) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8560262142083443769540) (lf 7896161313535881281566) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 123709958095064) (lf 1130538760359821392) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1204243) (lf 3178833) (lf 9076861041537218084932) (lf 1204243)) (node (lf 33538930286629) (lf 954848888546885648) (lf 33538930286629) (lf 33538930286629)) (node (lf 53331750395921) (lf 819754092523339828) (lf 53331750395921) (lf 53331750395921)) (node (lf 15638257865) (lf 9002893888271801679880) (lf 15638257865) (lf 15638257865))) (node (node (lf 6715326495144419672198) (lf 123151745310736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1007667) (lf 5829873772398985314328) (lf 1007667) (lf 1007667)) (node (lf 119311441748167) (lf 8265105225299742343240) (lf 119311441748167) (lf 119311441748167)) (node (lf 134706483601589) (lf 882783596853854222) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 8117414155484147122316) (lf 918821190502998046) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377215173) (lf 1008892084880785436) (lf 125908377215173) (lf 125908377215173)) (node (lf 614427) (lf 137999715434528) (lf 614427) (lf 614427)) (node (lf 115457101795695841518534718) (lf 7305793441184017317910) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1597579) (lf 3350935) (lf 972867685371379744) (lf 1597579)) (node (lf 35736342749213) (lf 123151745310764) (lf 35736342749213) (lf 35736342749213)) (node (lf 14430036103) (lf 7822338307344378200092) (lf 14430036103) (lf 14430036103)) (node (lf 8389402717) (lf 138005219033120) (lf 8389402717) (lf 8389402717))) (node (node (lf 1006739467) (lf 3506479) (lf 8707836070477622345764) (lf 1006739467)) (node (lf 15637880969) (lf 1144024264971190339) (lf 15637880969) (lf 15637880969)) (node (lf 100344237589254090412032012) (lf 1135007169977434156) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8929278100447367282850) (lf 6789032397843495747592) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 99516339626131) (lf 3375457) (lf 8781713142954398154832) (lf 99516339626131)) (node (lf 31339772796967) (lf 116553870049296) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309199059) (lf 918834384642506806) (lf 16309199059) (lf 16309199059)) (node (lf 15906726093) (lf 8781713103371979554824) (lf 15906726093) (lf 15906726093))) (node (node (lf 48929945329673) (lf 918817891968114712) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389140541) (lf 1143997876691910680) (lf 8389140541) (lf 8389140541)) (node (lf 9076798001593970114710) (lf 1130485978969063432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310192311) (lf 738671705165398036) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 10000343173) (lf 3375377) (lf 936849882931986464) (lf 10000343173)) (node (lf 53330676293657) (lf 139648916504622) (lf 53330676293657) (lf 53330676293657)) (node (lf 57730333745221) (lf 1008893184392396830) (lf 57730333745221) (lf 57730333745221)) (node (lf 14832738461) (lf 1130517868027969592) (lf 14832738461) (lf 14832738461))) (node (node (lf 112710479093893) (lf 3506491) (lf 9076689898154307928120) (lf 112710479093893)) (node (lf 11068532865973856010252) (lf 1144030862041055299) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8707800064226900869260) (lf 1008922871206674476) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676933) (lf 8707538817509052563464) (lf 15906676933) (lf 15906676933))) (node (node (lf 7822230220957885309060) (lf 3539315) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076626847213796245654) (lf 1008906378532012048) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400518164) (lf 9298167919530025418806) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2089199) (lf 891789696731185164) (lf 2089199) (lf 2089199))) (node (node (lf 119307280490633) (lf 810733699330375708) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309039) (lf 1143997876692058136) (lf 4228309039) (lf 4228309039)) (node (lf 53332287234073) (lf 76974068596748) (lf 53332287234073) (lf 53332287234073)) (node (lf 958569) (lf 8560172037099036901396) (lf 958569) (lf 958569)))) (node (node (node (lf 4764852231) (lf 3391773) (lf 1044943972181000224) (lf 4764852231)) (node (lf 10773132750418740527108) (lf 1008906383028650038) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 128107668906183) (lf 954849988058808350) (lf 128107668906183) (lf 128107668906183)) (node (lf 1826975) (lf 1098986069003108379) (lf 1826975) (lf 1826975))) (node (node (lf 44531361898509) (lf 3227975) (lf 9076689904751377694788) (lf 44531361898509)) (node (lf 92487031301390908245950482) (lf 83565836697616) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14966907023) (lf 139646432968750) (lf 14966907023) (lf 14966907023)) (node (lf 15638257831) (lf 7305658325498614562824) (lf 15638257831) (lf 15638257831))) (node (node (lf 100615985504407) (lf 86865915133968) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639129) (lf 963882476215304208) (lf 12416639129) (lf 12416639129)) (node (lf 9003002017000365523092) (lf 1135023662652096576) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662515) (lf 8560226075896518934540) (lf 16443662515) (lf 16443662515))) (node (node (lf 18143888187405) (lf 1134992876326379548) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630403) (lf 7379409283991684235292) (lf 1630403) (lf 1630403)) (node (lf 977398781112287384) (lf 1130537656821645332) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 2072701) (lf 891795194289324054) (lf 2072701) (lf 2072701)))) (node (node (node (lf 40133852274697) (lf 3309861) (lf 1108013059601661984) (lf 40133852274697)) (node (lf 1368229) (lf 117660831105088) (lf 1368229) (lf 1368229)) (node (lf 8560262142083443769480) (lf 9298122870339612098590) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 843877) (lf 1098997064119549979) (lf 843877) (lf 843877))) (node (node (lf 12013707411) (lf 3424597) (lf 8707800060372300988486) (lf 12013707411)) (node (lf 64324987297813) (lf 1144000075715018768) (lf 64324987297813) (lf 64324987297813)) (node (lf 1513262256791027728) (lf 918833285130879028) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1908937) (lf 8560181037701221892104) (lf 1908937) (lf 1908937))) (node (node (lf 7896026205551489900678) (lf 139648916504592) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548459) (lf 9297861658262689251352) (lf 1548459) (lf 1548459)) (node (lf 122610110881943) (lf 8265096220299510841420) (lf 122610110881943) (lf 122610110881943)) (node (lf 1135041812513980628) (lf 1044913185855111182) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 34636696838159) (lf 963857187447791646) (lf 34636696838159) (lf 34636696838159)) (node (lf 8412670172896167502018) (lf 8264952078723155656732) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1810635) (lf 138001057775648) (lf 1810635) (lf 1810635)) (node (lf 1148555359906676926) (lf 9076680872263355498518) (lf 1148555359906676926) (lf 1148555359906676926)))))))
set_option maxRecDepth 524288 in
private def p32812 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47ba2cdc59b0c0a1672947c5c9251b14742cc528b8a5e0fba8f8c6c30a9247c28adc3dd22b54a2602b8155000a021a943c087250b062c80e5283864e49b2940c02d00523d3a93fc3d70822054c18d88e0a4fb1b542b48410a4f724c493cc08724ef247441943418dce01b4210433f867e0e141a05275807a1eaa8ebc24b23ad49b6126926c910f221c41ec941107949ce2c18420a4e300340048176a4df00240bc526d8d9e018413a526b849a03e40c4832104ea0554444831b9272214a18bc31b06fa0c5a934c657082a1652933c62f24cb193c33a5263824e18ec2ad52618a16497e3288678a4bb197439f87f882ff18042fd83cd0ff905ee0bf801502f5496e7578ed505fe3b0292cc48709cd495e07e81348f1318bc2e886748f071e243448782a4ab006c05e9164929f253c44ac93d1129494e3b6876f1abd494627684e501520362927c92d128a236c905524d854a0b42925c6c704d149262a28616a48f028406052458eb61e02921c75b0d861e02920c0d5004909f61e5827ca47f0f743638269023e04cc01280bd080d48f691e89930452261291ec223047627ba91dc0fd02f148e65f79237816e308a91ac8c31265205e40b892ca14b1b3436790a484c3092c01982b504c148ce07e813aa463028406c522f8cae185a3d5c0a101891e9e3d386910f5548b612986e904f948ae2fd85ff09c9085632f8214a453200c6b4467d977a200c5df467b8cfa17ec33d48c186f2233c46048af928622ba913c3dd0d86101c31d855522854896111822f17c9488e9109223048208ac5c25223a4422e2c1148bbaa443088c11e823b18c507d60ea81f4a05b40b4120823d046e2de25bbd221047608a411a8b76a44348845bc821d17094886111822f17b9487e05080c2a43b076c0ea80c2a437147c3b2521989b6185a90bc05b23ed48561918274a427016c01691f6a42320ac40bc817241f236c207520d802e1a7a905c6d9081f0f5c207520987ae01942085207809a04da902c2752407455c41552018ca2139a8ffc08510f321e48fec947105947ee8ab892ca3f3479c47b51f787ae103c04291f591b625144154ddf9c920be46ef51f38a6a253447fc94311fd47c61ee846d23df010c20251ed8d3e1f6c3b08616a3d7013420251e986a20d6468e43ed87aa0fb2797c03300763cba205c3d70815479e4a288daa3cb092c13051e380d2026a8f0cadd043e2b8a8ecc7db23b1477e1ea86a708760fb28eec4870979476e3288674a3b31d7430b51d785f21aa401b8262a3ab1df43f651d381fa04da064c661079e1ffa063c0c7001603228e8c4f7045603c28aec3cb22b9473e31b83f3097947363ec86590f3e1ff28e5c1d30782050c10345e98ef21dcc34f44a783ae0852250c4a10bd2129a8e4c64b03a6088c0a28205238f15bc8d8c82110d940b68168b7d046a2eea816c22f0476304a3f7c63d0fdd04fe3eb87ed0fde1d6c35e869e827304e4006813e9fbf0134200481b800e206c40c44ab814a12ac0624859928621627b7c6b907fd0cde02b805900b6014c0738f6f1fbe40b4144905f066e1ba483187bd050a40f219bc28920be094c142827d207a0cdc3de90629fc31aa41304f6f81ce03a402b805523623f842688f6ea363039c074805900a646c48178289232a0a148338337207e1ef483751b181ce016402a805323621bac440828509a20a247becf7f1efa1f3c7ba488187be22028e2c3cd0ff5470e2a685dca383160421051bf8a86153c30b51bd85d20e528ddc637098146e6170833aa36f013409d51b585fa426a8d9c0fd02f920063ec8800a36313447b951af87ba09440278024a35b147430b51ab8c6e185a8d4c9471099469e26384cd0b12185a8d2d1a1125d468e363804f0805235e48e88d6a343251c43c519f8eb61ea2440c58308b2108240fc81f110102ae0ed80aa90d318c42438503097904c60988868a33b1f6413e86e50dd220028cdc0fd02ed04c64a9891e824304c4090802482570474095802483e718ec0f951998c6e15628cbc4d509c2416a8cac2530dd609f241cc9411071213e49c884e926f250449b48a98eb61dfa413c8271151464e3199191875e463e3eb87eea31b251c469490592a624128c5c847124122464a5889090432084484490d921a2494459518183aa46028c4c8d7123a21fa8c3c63d09854616452894310c1460632091808ff71f643fd518391a6251c4975181876207d28bfc6850f491f1e3e387c30f8a41023e3d0430f8e41c28bed04920ee1f3c83e517b86ca0cb28bcc0bf03e945de12a8257072945d61db915e9047208c42280f090bf231c423c94b10bd20964128846a2e70c1446388a39296228a4b7c3e107c6185a4b6c96f12da00928b8c5a70a2e14e28b7c5170add45b62938616a2d72f7c5c38c4d22d30eb40929142a2cf08d410f8b06905320a4482856ea2cb07d40f883ad0275458e1dc83b71999458616883730659457e16b832ca2bb075c0af8214a2b71b0c202515990ee455e4a28882919b209c4664927902e249c341489d927a227244cc9531131455607e8024842f075c10b51538a3a156a8a8c8c5229f254c4344871924a21c28a6c683125a2514493514b904a21928a4c1d10166079c8a3c0f1228b217c4a5884083e7075409381f2a28707540f95141891212ea1c8c70d0722185a89fc48b09c9) (ReplayFast.packedGroup 6 0x24a476c806b21161b6412680671f12014c84a874b0e9e426484b820d85921c04106827692532064045909102a610ac8478423086a424c952909b0f824232426c74b09d113b6243861689d313a430384ec81172064045483b928a20ea40cc29b21291b7e0dd92de81174b2c84a808b053a3b62045d091116e422c0a990950856423c057808b0dbe3e223abc5490bbd1b7e36c8065049a1d2c3a79099212e0b243808273041b1cd444688c3127502be35c86de8117424445b908b212a054c215908f0d724234958806508463ed40ce80af0d2a1b6c84e808b110a220c4a38945109a20ac040928707ba01240508405004a14a42a480f7236a045a057d091116e422c0578feb212a054c215908f0d724234958806508461d2c3a79099212e1c041068081250e0f7402492310806083c25684e4841b1b64032824d07ae20b44198947123a24a4445808b2572427418e85850f521d5c3ad86830d56426a057d09502a610ac84786b907ba423495886d900ca09341eb842325e206444428883128e251440c884d105608340408405255e01247da8f4f24d603e42b18569000e427405786db25ea46d408a49998ca619e245bc289212921462e487a28dbf152c957440d92a622dc1bc420d8a52152c2a48fb5213603e48f74153a12a08340a9829b00ee01b403c8ed900a601cc7c4908b211a3fac96092d72409054e84a820d0536054a121c75b0f45054e14e90911db24a84965908d00a6054c03a908b25624ab49274153a56242340298feb0486054c845424383224bca0a9d08d1fd6064495883d700a6002400a80711f12407407081fb010620b44178153128e25044698875081a04dc0ee83d10485103696892b482a71b7c1eb8053105a20d4415894711862514469881911ca214493e909d02a611ac847840d0ac64bdc29483ef0cfe103a206c835118623941eb840c82a73ed407c80711f121b7c029899925d6001c3ad82790f522e642b180cf02a54a868488053257601d4037908b1db23e240c1901d01c24a8295dd2bb21214bde7da92f521361abc29983eea5eb1adc3ad87850efe1ea417083af06214bce043920325e14aee0e58feb03063b6484680532562021c419891d11164aec978c32125714bbe0df92ed807e026a36ac0650daa4ae22b0c88701a515762ae85fd0ac11b5636a888ca5d73ed4846909b062e0bf45d2420d841a3b6414e9094a5d30f7420252e78c7607c2972c60d0c0e1652971d2311f110a2e4a28850841b4254106828aa5c30c8413a52c387ba012496152d18a961534968908ea5bf1614199817aa5bb0c342a68784a49f493c04352bf890e13aa045c24d01150c8e1918321257e427296dc7010e354b3e3b187a4a567158c3d34215842a48c2106c20d00b24aea106c20d250f3d3c073901c841b083484892db25664274144908b0dae09349438feb25b2424c80e81a5010e20cc48e888b259d4a1e36b824d064e09d4441894510564a1a96cc6dd07be4b6296dc6dd07be38947118027005e00ac8478fb50d7211542018405096e12b42108545245d4b6622f9272a5334a6447152d781c24072961c4b908054ace106909125664b0a96ac4b7095a185a959d1c1256523862c38616841b0a2484580590536423492792d5212606a4043800511c208347f548e183520164190856702aa214c49c88e0a5ab0a248458059249e0a6c84692b1255a021a8e0c3df0db6117c8e052d38da2103a968c6af2135159602d85648ebf1d7c1ca52cf84ea0c8c96152cd8c0e19e2965d2b321194b262aa830d0f094b1e7da819720394856126805901171b5c90a40898112000404552c587aa00bc1f751b3836646ca957c3dd255d4aae36c921685174254955828b25870a6c84652c18da61d2c84c52bf8b263faa95ec84710d547f68fe88d2a56f00bc948428b85164ace3e6909285171b741ef845f0842160c2c08feb213a015c9598833123a222c145908b049a1b5c193827485171b741ef845f0842160484e87b905164232955d09521224aac95b9094a5770a2484552af809a4aba95cc24d0db209d295bc05b2562021441a88c311ca0a24905908aa56b14a42a583ef211d4ac6013802f00564ac2959c089010a061c013802f25633ed4847854b07ba1ae4957c46b0809481612681910642481404452ad83464072955d0930f9a4234955828b21154aae8499091203a016c0d292a0a553238c94c8272a5430224927c8350dab230c472920a8acb0f5c36a856508214296927901d214a4aa476c806d212210cc95052a981c210dc7c480732121429692790a51db21f24950d09323e2426c3e292a0a14b407402980e11f1201c403990a52122483e9078945125a1bd2953c3cf0cc2129a952c00900321b0c2a48404a52f152c09b524f80a6423c9278ed9005e110c80e80e11f1201c4039806f214a42447f59297031649ea951d18d11b94a8614c908ca53f1efc84d529d8a9a0c3409d524fa11e01b4848806b21164294029924ea5371ed484e5299923a222a927c429249e4a5e21486f4a52b002400986a3212e1a9c847857f897203122bdc57f0af6185a106d01d00563ed407e802f211e0f7494080271c4a388c0708f890142009412b8255252a0e541069230a52b07ac92352938d2e1dfa948c3d50d5e14b41f751ef85fa045a470c3d711c210322cec3df08ae)) (q (ReplayFast.packedGroup 6 0x7440f041e383a2078a1f8c3d507e1233e1a391748417074c105420783a6081a102c1d3040909c6126827088230f5c2084273849a09ca3fbc7d30fed104e1eb8412910710fc44140fb919e03ea45ac8cf116921ce467887290cf233c433485b919e216a424c8cf1091230e49288f4906b230c41a4007923a001a471c91d11c523ce49e88f291d724f44754845927a2112474c94311d122964a188a49173252c45c481d92962072477c94b11dd22ee4a988ba9157254c45548f9928223e243ac94110e920de4a3883685bf251416f4759927e1d62341c92b0d0517e648d85f8917f24542fc48bd922e17e245dc9110bf122e648985f886f322fc1bc48a191760de2425c8bd06f1207645c837885bf228416f40fb909603ea003c81d000d42360ea92e6a11717149334feb80ca4ae21a0c3df0681159621a856484fb094c13e4fdf84a2492a7dac7db2435098635682609f131f6492e4f6f80ca482a797c0371e5d1fbe3eb87ee9db30f747ef4e2587ba3dba440c0771101041e0ec81068ecb1f6c3b242ab84aa0aaa3fcc7d90ff11ff63ec87fc8fff1f643ff41ef83aa07ba0f8c1d503e107de0ea81f684d30944134440187ba1002203c3dd080d1c363ee870c8fdb1f5c3f647eb8fae1faa3f4c7d70fd110861ef842085d7095c175452787c6149a109c1d7042508660eb82188423075c10847f18fae1fc2201c3dd08050ffe1ee83fe84ef1b9c13b4e23879a4732064c7d9019124e603c9194926b0f748d14919896a100a470c1570049234e2ff84ea8e6b17e41bc87351231223621f91b2910700e48d94865826a006c060485388c20f7c2c08340800b2384002908c902f17ec2ff84e68feb1afc96147bd90ca0de439ac925117d1c66176813a8de7230c44646f1890e1302002c299000914ce8fd86f4880b1b3440b42758cbe121c272408b8c7e4952002ced9011600142118443086e112c847909121260f7413a805300b2015c8458feb0dd649ca13aced901160014221908f07ba112c84984372122108c7128e230f7a09d40e0854b009a3f7c20286890d0a1b0c84d85330b0224d2299d0950bb509d63de8ed901160014221908f07ba112c84984372122108c13a81bb0b0601dc21086e7213a1d5c3fa42759db23ed401587bd011600142259093086e42447f580f9030e09d42b18581213a14cc0aa88531272222493688d284eb3b64002808b0886423c21b909108461bcc378871907ba022c373842100e601e47c4908b04ea220c4a2882b214a020213ac24d04ea09cc18e82c90e6a42623dec00508463b640458443211e10dc848844b21261ef484648fd929623f23dec3dd01161f143de909b213a4a942c086e7084146ce1ea86a72515467e42f83d2800b00148da9092a12f0f5c84b43318dd20cc48cf501da3b2185c0828526926715449244533864e234a002c08b0a66407400245339db249f4299805911a70a148454833849a0b24139453381164a6c299800512663fac03b927d1db21b9c199929f249d14ce00289331fd601dc93e8ed9011620b4419926b128e247484588d3111609343678275063a46cc7da802b0e3201dc8d98fb501161b9c13b919f08a6426c84786a50a660fbe1ea83ee92674a0484e8ed924fa24cc04587b121364a14043924f00561a4434292dd1f694a0676c8933000a1b9c942924e9267001404588351066230c48e8933111649ac84586cf250649b484e831d0dce467c84d927f8d4a1bd2935c28524f9493e00283df1db2022c0448087005e4a048478453249e108246dc24d04e91b7e12686cf25c1001604586df000a161494d40059fd63b64848805b24fa022c36683d70dbe158c20888e3123a222c142908b049a09cc942808b0d9a0f5c76c805b0822236c4a2882b0112021c002928124fe49ac0fc80cd25c524a61d783948dbf1c6493e892906661cd493e86df06661e9c33083cf1c4a1ffa94fd1b3258d48d612692d305924aa2494d0911fd63b64942923524fa3b6402d808b010e00bc015908f1f6a24a494f473581161b8439a52958d9a4842943c0db010949f6470908ca4d7022c927d295214948d676c805b106a230c472808b23df1b3420751eb809a00928dac7c9011545b6015819f010d425e2b38410a12b18c42108015090e19448b649098ad617e44848943122940762c0929a9e9f029430b4b998d961bd249ac7b1213924a63ad86c3259123863e5808a916f021c40cc835246a1bd23fac7b121351cd68cf929e8e3342743da808a8b1b1634470408b9032022a355c07725b10c8e26f861684ef0f7c03b859308410836030926a8117425414e808a82a7013420284030aa213b2045d08d1db2022c0a980771fd622dc845832100e63e2402c824d212a1d2c3a79099212e1b4c1064153916e422c8468ed900b2093484a808b0dba0f7c0a984230842158c191827721361ecc84e91c10b26424c7f58441211e1ae43a5874f2132425c36987010fc21aac13a926b110a3ed44a3804d126a100c248871884ef022c0a98423212a1b741ef84210cae423445b908b0646158c76c8059049a389471186b70e961d3c84c90970da61c0413a888d118624ec39a873305921fd47c4909d09b247042c9858721263fac30b844124d6423c7da854f23d5022e84a89291db20a7c04589291db201a47f5806b2116423419090910116) (ReplayFast.packedGroup 6 0x40448d910f1d323a542688323224607b427e8491243d4bc699192f0a5174b2c791805501a6221c9818084910f4b2c791805502a644dc89d882b22ae09fc85684df85924ad2069c91b221e054c89b913b25963c8c74c8e950002009c001802d005e00ac85190f71fae1b1c93591232646137c7cc827f215a0b2406988872569137e36380a100e646bc08084d909be0c8c499928aa6474b2c9888f22a4d71144847491ba5963c8c02d913b02a644dc365891b009249ac87b530d830e021a48dd13b25963c8c02d8153226e1b2c842891b081d4aee2a58ed892374c3489192cb1e46016c89d8153226e1b2c47288e3106a24c495d80870346062c0cb81a521a2404c7eb913101fa246c93f913ca577054c89b92cb1e4600b4017802b214643dc7eb86c7096a423c20384650aaa4aea986d2cb1e46016c89d8153226e1b2c968930d01da103c35086a70d4a00ac46f90f7227a3f5c47c855509fa1244203530da5963c8c02d913b02a644dc36592d1081e1aa447290a3106a4b76043828f262a4342269c4d30c2d4b46365920ea3f31ae4233908ea3ef01348d9508f809224625e2d2cb1e46111c21e92dd2261163e35c93048647136419142c785f64cc2158c66709fd054e89d92cb1e464c8c8fc8f6905260a6c14490a321a242b4369815305623e6404f80db211d0ac621192cb1e460ac48878073128613442b19123087a111c87b9131015e1aac9688fd68563108c9658f2300524c8c74c8e95086210d42159123226243dc0578fd705f206749848081105a20ac8d0915704c64bfc3589013227a152471284b1095215ec2ec86511281054e89d8289215a4b2c79191f91ed200a4991815322460ac47cc84d1221e4c1c163454f8d660fb2163d13b0da64b2c8fb8f2285631b4c01480db2619054e89d8289215a1b4c14d90d10526428c9658f2323f23da401493231d263a6474a8e9701d24cb49879329010a48147cc910f105a20ac8098073231a46848ab86ab12864cbc13988db2262163c2c484d921ee0b0c163831f0352185c35c861902a63f5c17c825f04c60ac435888c1227a25442a787e31c4a18f40e68bc4a6631ac4131532d88464b2c79191f91ed200a4991913b01d20214416918d265e4cb487b532f8d664652996c455221e4cae3689329805203a490b532789121c32992c2e1067947e63a991f8a6474b2c791805926430a24856487d90fa045a98fc0fd094d4c763698272a63744c498cc1a521094c5e88792cb1e4613449818f98a3f344ec9658f2322460a4c14d828921464344856802d0da647e4211843d0862111c87b910f2262012435c80af25d21aac7eb85292026067407c82f925fe045c4278888a3f344ec14490ad0da64b2c79180590526428c016829b21a2448c98a8087105620bc8ab88f925fe404c93e910f0d56421489880ed23f14c569658f2303464212989c085262303b4842530f8da60164071930d859202149018272a61711048985309a5963c8c983c0e721094c1622a8402a60703848425301831642128f1c1b923c54bae97583ec807300e417c8262a5ff018419088daa5fb056c08352bba57644c297dc51d245d4be63028674a5ef14bc1f752eba31a4baa97ac4b522454bce35486f4a5e3134489152eb925e1bd2973c1fb21094b8e13190a2a5c3467462952df8f9644da96ec0af21ed4b668d0834b04c54b5e8d08262a5a7197c25352d1841a404a43ec84f10f94b2e965829d226d4b2e14c92c98f964342963c125075a4b0e31f9142a4eb00ec35486f5125e46341f6849124e94b0643b82628e3300ec1f782630a521c6295dc7c322794ae6211845322ea43da197c32f12714ad63678272a56320b441591a122ae098c8f2827311b60e8417982a5077e2074456c8ad0659131602c916c897f12fc2ff84c4a55f00940b480d8a2fb45f401a52ad87960cf20a8c0f90312054284bc063212d4aa63ad87e70f011c1e1ca870725354a8e44a884a832b159c0ca52a185c20c42174c2e91f694a7e2aa8406a53b1c2c94dc0a30555477e24a91dea3f319a427f4ae79ede47e427d4195832a2b9a94cc3cd07294a2e25b8406a50b01a491d528180c21b7a93ed1e71edd49ce366926b881e479c4969174a4cf198410b51498342407a01ac035229149760a38410a4ab152c974524f8086492e35c8402a4930f2c108523f85c6041a91ac6db0485489631f81f0a43720ec068520ba54610428fdc5590c1a12f28eac6550425473635f86f0a36b40843e79018a36715548ad51a380da250a10cc6610431467632f8212a32b125c1f6517da30645d28bcd1750d4e00e4497918d07dd45d635386f4a2cb4a647f55149892e477a852c6bf0805427680f87cf2041426e07e894aa1331d9434f50958c0a183427350938caa085a848c63503e1423e164901d81a6221c1394fe18bbe1784317925e92a7197c1e78216929705e40be89478796197c10b49458dd610824a1c6dd0841033e067881a928325bc80e415387ba054a49fc251247d24f60ea916492570e9c8a449258da248d248ec25323390e463ee83908f8f1f1c8be491987ba246248dc1c12539245e03292f0922b092c7f04913847a4892488c7d723a907960e881e48407074c101420983a6082247ac63f22f11f8e3e887e284bf092c12f42638496098a0f3c1d103cd07a60e881e883c3))) (q (q (ReplayFast.packedGroup 6 0xbc0a88f9900aa4b9c042882d231a0fb48d086eb009601148518f6901724792138c66904e2448a340c00321ee1acc35390a3052644da2bec263061e428a138c0d3099e4bc20a8c0d325963c8c00190f70856443c21e857c80071bac26690ad25963c8c7cc80551d263a5c0a88f6904e244c4057854b226e000c851802d09ba4b24042842308924bd476c44dd8d5200b43678055105a20ac8d09157122a098c95a88db05ae0e8416082c501a3103444782bc8007133485686eb009a09c489880af226e1b3c2a581511ed24b2c7918f9900aa1b1c935925525d2124425a910f0846448c7b780e311be239490b8ae7107a20d400180d10112089c842427182a23da43758f9925963c8c26e913723f2448c0718bc504e113769658f231f32112c981827184e24b2c7919319011109c6138882b23ce05447b486eb009a133485680d31d323a5435c91f922462f147b7910f08aa4c1497484ad09ba24ca0a8c6eb009a054489b8681236644f441b87c3226120de0a891370dd6013434091b3227a1a949658f231f32036c04f802900aa034c2a592e908021b1c24890a3106e20b445b8084906f4b2c7918029106e468405d82c704c6077486882ed038204e2340c4cd215a4b2c7918f99084621f441591e70d0244c422992f08d030544138c7c9226d05467cc92cb1e46036c01486eb099a42b4057913102a2443c36c8435242d054635c86eb009a4c1424386eb0d72013422a92e90aa24c1406980ad099e1302067c82b0516455c416824d25fe0c8407c868104e2033c0a852df88a64ba2375c6eb21a2034c3a592de8dd71bac7eb52e7a5923e62375d2cb1e463e6498192e7226e133485686cf25963c8c0158f9900aa1bac042927712621bd4354888690771b1c41d5301921a15ba978cf6f221d4b9e3a580d2a5934b2c9818f228e331acc38c52b9a5963c8c01785290a9a4c2c1f746eba5963c8c21b86eb221d4a2e483856aa50f0124200525588a64952375c0d325961bac791526b8d8e013c20351a58d5213f289dc2ab07291c2e38582aa899b034c2668b998e9644da48dc65d065d22de22484372246133c8874831805e021a375c4490afb133c89144cd850a4b22197c3cd0ff9054e34b86870f09034e41884cd20260cbc0698f692276054c89b86cb25963c8c498927710fa3e6403786eb25963c8c0698f69065e24c493b857c906344ec1978153226e20c485186a9173121f60148055250d20c645b9131106249dc498832f01a63da489d8153226e1b2c9658f2322ea1bd443e90f70d421a94891804f227a4ca42a4910f25724ba2418c4cd20260cbc0698f692276054c89b86cb25963c8c41880530dd7016419b805b215a022488786eb224645f487b931b1103160c22989448dd71bac9658f2311024c6a418c32f25963c8c0698f690afb00a49838084899b0cbc9658f2301a63da401480570afa133485192cb1e46015c19780d31ed244ec0a991370d9620b493b918d126220c489193290ac200d488786a10d4a43dc89e804f123643443e7913125721524974491b899a221e14790a2906313348518153226e221c4189130916f054c89b88318f9e20c2443d27712621334851887d865e44ec0a991370d961bd48ba86a10d4a43dc89e84650a9220ee02792e8899b4b2c7918057065e034c7b4913b02a644dc36586a90ac2448c266910f24220cbc9658f2301a63da402b80290afb4c04043456180521b2c07484fd90320212266d2cb1e46034c7b4930725963c8c02b832f01a63da40148085105620ec2688f99013e4b9c068432f82a644dc27e9013099a428c354832e899b4b2c791842302a644dc2249123086e443c2259131088643dc74c8e950d8e24d402784a909624ba42a084cd0c2d13f60698f6902a644dc9658f230892448c21b910f089644c4984913b11021bac26890ad1f320164164809f0ac2137a197c0d31ed24b2c79193090052015c197930101010cbe9658f2302a644dc22190f7089644c421b910f0892448c21180d31ed200a474c8e95105a20ac8d0915704c60cbc27e857d109f131c08a457d8962151c1ff8ed90d863f5c17f913c865f054c89b913b00f201cc19744fda5963c8c0a99137086e443c2249123084644ec4a284d1065f42b426f8f98822b15f42bb861681a7054c89b92cb1e46034c2118449086e112c2219123221e44c487b8049096a49ac49a84010d421a1436190a30a52152c440913d005a3f5c80982ff030e03e407bc87d04c5034e9658f2301a60164856828521a24b2c79180d300aa3e640508059215a094c02b901300a6054c89b80f721461aa448d910f07be44ec3658939255e012402290f71fae45d48d2803881a704540a9913701ee428c35480d322761b2c96588b71e4504560a9913701ee428c354913b0d960cbc40c8114865f246c88792cb1e46015c02c9013215a42140d1832f21a1045606992cb1e4602149658f23022a4c44891411592364c5a07bc0d325963c8c27e8fd701ee3e6402a8115010e0674418c28f21a1045607b88871f3103de023891b221e0f7c12880730142009407b84fd1fae034c9658f231d323a5426884d90f56491c0ee863f09760c8c7ef810505da404c02b8187010e0454427883089fb4b2c79180471236443c1ef825125163e6403980a1004a03f4809805701a64bc4042882f11f2) (ReplayFast.packedGroup 6 0x4c863209320a66b19743fe532d87363da2994c64107621fb2970c64125c14c5e3628268a607190499452dd824e423295ac3ad260543de039842092932f7c98b89489ed30a9415e4cfd875e4ad24a4cbdf1ed24cdc4a48d4f265a18d492f863519fa19bc7494cfda30218d4990812309561f5c31a81d50c2e4c8408c83b103e619dc3f685cd23b2149a4a4d1690c6a075432992dd22d218d499a86530cee33f46a6876d19420e842888d4521ee252497153398c6a19e299bcbdf0452202c2858b5b26463fb299ac63513314c263cf930899f30d541a78cf8a667049c2ac4f6998de3da2998c3cd0f51484e3c69212a65b200c6a651698c6a45a2994c12526414c8e3198998a6430ec48a1531b901635f298ccd4d1006353a7b4cf6918154c5e10e821f16894c562e691a2a627149408353118a0619d2985c277128a0cea984c16706794c1e24680aaa60704940f752f5822a177a978c62f24c14b9e2888631133121d6317887486070dcc181516b85ae0d2c1814bdf97be316a8b3c7270fdd31be319926097bf2b945839167030609045ef8c6b0c6a31bc8b552e38e2e18a43f152e18762463a637c2ed0c6a0754405881118de31b432992dda1a226641d891810ba6450c8c787ed02464b2e39184ab17314b2624384baa5730ec40f952b58e1e463a955c36d06094a460848536a427145c2d3856ea423193c33c51d1800e1a0a8d9c81118d9468e285867aa1ef194c48290f71a3a0f3439f87fea2ab1afc974513d860a44de4138902a26308a41168b56a24709e419c490d921a0cb2887c62f0c66351c3b58d4ca1ef16842e685d31a92351c325814f0f2245ba868c6530ced42b66a5822b1689428e4078d4ca10b22bc43650138d86100a7f6c81116b13f5e29081069f33219c4814f6990223072791c8111af13b7e09283149d6b14742cb4e998c663a4a74bc64f0b9a19da749c6510ced2e1e31a926095cb2e1c114822515c92e1e5c3823b160d2f1632a915c973347643c24b83821a0792573c51d0aad24a6099914291bf23fc29a48b7828e0cb2446c2d7081921d632788749097212c24f4887822607a243ac5c50ced212e4798862907b211c42b48378c6a07d2375c0b7019a08248e884e3908a21ba031c4e30dd601940318eb48dd7138c76f80611d71138e02b805900b63fb226ec059086a1b6404391f50821136e0d8923a848f118c8d14245808a04f40ea81ed0c2d034e037915480071374123800301a64b2c7918e991d2a138c26d8245004e00b4017802b214643dc7eb86bb12664ba2122c6eb01a6000c270910f25963c8c26a91230862091498946eb81a6000c270910f25963c8c26a9123086220dc12344dd848e108c26e8455221e1bac41bc82b23ce3dbc99046eb848e13742339123084609149658f232626091c9658f23005a0a4c85146df8db209ca340c7850efe0b8449444dd88464b2c79190f7005e091c14d90d100060a24856824501a64b2c79184e1221e3dbc4728835262a021a122c0d300064b2c1228f22848f000c06992cb1e46091c122c05b0489091e00180d3048a4b2c79184dd004e00bc87b802b1fae091c851828f048e428c363913721a21f1489e830f04d113769658f23226e10dc36682472146484426e457d8e160e5226ed2cb25ba3c8a266c6a9005a20b441591a122ae245413192b507420a9422f4247a5963c8c89b84cd221e10dc366802d0006034c26a8246899b000c27080d2866f021c19b808888bf1b3c02c92b511b60b5c1df82d1113a212a138c6cf25e5092636c9212848f448c84280ed242d0916270910e82a300ac8b691fd1119000e123888725963c8c00190f7005e05447cc805525ce0214416918d048e1bac12481c122621a041f683ef210a06cc80981fb0306468426690ad1d263a5c8f28245053644da122c82f10ea13742db80b904890926123815125963c8c7cc8055000643dc01792e7010a20b48c686eb099a42b47498e97049244dc35383ef0a5209c409c828f21461efc26e913d015a46043c14271848e05449658f231f32015400190f7005e4b9c042882d23421bac176830925c5092614d8247a1a24b2c7918f99099a42b412490850346117c1239013064207ec8ce8b82848f05449658f23000643dc01792e7099a42b412392ab221d091e12492cb1e46434484281a308be20f42be81f90dd603f40a88f9900aa000c87b802f25ce0214417887500ee05f42c1913104e20d3c123457d8dd603f40a892cb1e463e6402a800321ee00bc97380851056455c26690ad1fd62eb48878077082a05f222fd2cb1e4605447cc8055000643dc01792e7010a20ac8ab84cd215a034c18e88db0d9e2e62124d0d102a24b2c7918f9900aa000c87b802f25ce02144159157099a42b41249013067e245c19086df221e44dc84281fb0396117c9704249830643440a892cb1e463e6402a800321ee00bc9738085105e21d4416918d0dd603f40da908522624a4489e86810afa4ae4138883707a2092241bc6eb03ba20dc09e4271a5963c8c00190f7005e05447cc805525ce021441591e7099a09c4856483d8dd603f40a892cb1e463e6402a800321ee00bc97380851056479c26690ad02ee05ec03b8563221e1b64208457d8d0205449658f231f32015400190f7005e4b9c042882d23421bac176857c906f4b2c791800321ee)) (q (ReplayFast.packedGroup 6 0x3a0a085c0bb00da399c214901d1d0502ee1c081d5071a407474191a91b8e02ec72d810b26da37449bc84431b6200fc02082991bba389c7078e450622077c06e82f915dd042e0ed81d701b202ec72d91a91b8e407474181171cde07640ed93790852399c1ef84cf166e009205dd1a91b8e407474181171cde07640ea81db07ba02ec012936d021639ec59b84cf1cce10cc4b689c70166285a59bcdd104a638d40ea8e8f0592258c4dd80b3141d042e0858db10532391480e8e8323e21f14748410b821620e69b68dd08217076c0ec83dd017600941298e352352371c80e8e83022e39bc06d896d086e399c2678e8f0592258a05dd1a91b8e076c0ec91af1c4e00cc08b8e6f008601346d88ddd166e12441fe810b1cce13446e8809f01b60154707819703be020405d8839105d2bce43c91d68217407474191a91b8e00cc12581d507ae10dc02d936d1ba2027c06d887d15e62d54416810b10352cde0ed901d1d06010c6d891a91b8e07540eb8b371cce10dc9c580db01b2374259bc04d1bba010c6d891a90702076c0ec91af1c4e371c80e8e83022e39bc0ea838d09a2374406d938b089639ec8ff86c31d220c6417f8aef162a02e459b51ff83b607648d78e27008636c40268ddd2352371c08b8e6f070207541c693831d220c6417f8e0f01ce077c57751eb8d864e0a8d4d01d1d06045c73781d7232a396c0c0803d1b62110c9ba51a5a2b247928cac049096a487284cc42b081d407608b87531cdd23560738e0e8ac307640ed825300f2009227dd1ff23c9045e08b8dc709e20e4630a81d50c06076c06380c1009212ea0c0c1d503b603020a5c1910111045e1c8814b022e09fc71a414b872213ec6d884f10c2a180c05684c1084610f449a8e5a822f0e4408b82931d05045e27d8db101d200a402c80851056479c8ab882d2352463413583910302374427886150c0602b426081d90702076c0eb86ef0d9e00d446d8e5b235e24d4935807300de14a4733847f1bde481420893870a9217540a781470296377474887f1171a1db408b439189f636c401480e90302366c0e78e2707223a0c22486a911aa38d402c8561099a021246ace2709f636c41c88e83089200a40c08dd103b2076c12980711c1e0a1472281a3066e20b48c691a1006a475c72d8ddd07ba47aa1c8c3910cd30a2471a43919c4e19a472d88d50d720f7427d8db109e2185430180ad0982182c1c68611084610c42239195080638947338e7b0722002400786dd2382152484c48d589f636c402c802901d2075c042882b23ce4dd422a8f6f1ccd19a627d8db1005203a421e932f11b20a2441a8e3500b2021227dc181273e3742273c6d322f906068d284f10c2a180c05684c1030236c430580cb09ce407472d849701be108c23184611d0639ec01a88d511f213ec3348e0ea34b13c430a8603015a13040c08db10c16032c273901d1cb613ac06f81d5234a10ec9c5501d80da010c9c684570d1a100a0c0c0cb09e2185430584eb203a39140c0802903b207548ca827f051221f47138e83105a1aa48c691a104c64cbc16391d705da396c7488ddd009a155409e501d850a060671a805501be027c80e8e8f232a21f49018180a32b11248d24181813e037c02a8e35203a3a3c0c08def232a49b48d2c74b1d05465601483211c8a1d2c741828f234a389a0c0ce35005201549bf887d105a20ac8c691e71ede399c8ca915711b60c740c051958cfe1b3c36b8e831d2a09dc22a91951cb54dfe2188449088e399c74186ab1cf5060641591e703b2075c7b78e6700ee06049bf8e0ea03b0b24369901ca34b112436791a4a7431934104539f83b6075c03380d8a73b1b9c21053918d461bd299ec1d503ae4e440ea81d726794e6e9cc8b4d16e7202c5b95399901220545a85397918e0f4a9cac4490d5215829c9c89511954e469c88aed045a2bea9c8c239043e2c3a94bc1d903aa4a5a995c4312655481671a8def1cce391473786d9086248122b3c1930ace137299ed33d16994e3e1ef84e4a71b07640ed83dd008600929c5cb5315e602e458d53899b0e202c6aa538783b207540258309038204d29c1c46527054c5e0259316a70b119425993838a920ffa9c0c05b08210c3e187813ca6ff10544a4537d8d7e12cc201517d887645f29bdc1a9010d4dbe9b78260a6f3075c9ba537789a237429bac9491c1d4dce02b818701014dc68ac8260a6df21fc93b8336a6db076c0eb80d8a6d71b3490b4205828a0812488c639075e244299bc241266d4da605c81e6a6cf1c7c392869ea6cb1afc35e8556a6c71f74384c7090c2d4d863108b82a6bf46040229320a6bb08e411f8adaa6b705ac0b88024a6b314742e38558a62f0c3c98b53578e461c7434f514d8eea1dec34f47158e2a1c448a653558796196c0b984a68c8b190c3228d66a6a71a443428784a6a3188411b933ea69f0f2c0af8210a69b196c0b08212a697196c0b084a6a6931c9c26153478c424cfa9a2c6c323ee4ba405f81f6857f1834303859885770afc1b382baa68717249995341819613ba95fc505257d4cfe1d380b303cd4cf699b933b95e208845825337846e08ac5ee4ee5938208dc4b34bdfa1c63c2421590fc95cb109421e8ee492932f7c4a48ae497bf2f7c4a48bb304462d128a6d14d0de944c608a84e6a15b145c2d4853892932f7c4a491312159) (q (ReplayFast.packedGroup 6 0xf2c19c48bd8e7e032241cc62d03cd14ce2998d4b10724982441c4870a06130241cc5331a960f3c5a289490c3218d43188633181635146a680b50756079c4338951221e4b8c650483580e248b22b2c56509d51cd641085748cd3013449991548a672d141e7837b0cc61cd432e86690a6613dc6a2881b8c7e07d239ac3cf1292316c1da8cd3168a0334323820910d6211c39a8c0a8cd3198c1e78949168a352c62d8647076a334c066820910d6211c8a7891f0cd219741bd8735181614cc0fa4735a68e328238cc5050de119a630c866d0b6e351c31c863b0c6e35346058d450756182e05a81e68a67252462d83b519a62d140668d4b0c8e082443788450c1614ca308c5b71a8d182e5a284f109ee351439f92bf090e1596918807309c914ce05680f1168908661e7821889270dcc1db849307a514ae1db82a507a60de4249c31f05950dde023826886eb00bc35386cd06ea021c416882b231a479c1f785a727010dd6366802f0d4e16ec2d9920b07dd0dae1bb837511790da61b58369117911f68c691a10e3111d6026929e88c7091c32b84630d72167492786370a3a13b2238c03b0d660fba234c6b908aa4c1403c92e91286117631b848725f5116e2e185c10b6635da228c5810f4d0fb617f8262871b1afc9c2434380ca4b42198d18d031d0c3e2998272852b140492c424b8f2a1a7a124c0651249091601d86b323c9080600c920c83ff119c9be41fd8072067493c887e839f182c1c487fe80731acc01c41bd90ee0a2c0aa41958222098a0c7c6a707d90606228937c822f1e7c1a1410b8216087c11689da821727141108a8681f7089c1128a86817707540eb809f93e626d411c8a04811307540eb93372679014e5bb91e115b500c601881171cde02246d8845d1cce11d474186cd08e639ec21181d903ae014c46891e7212e1eec6f78e950f9e01a47228333036e05da029c031022e39bc0448db108ea3a0c2398e7b013e396c0298e270d6600ec21181d903aa0fbc97b85291bba00fc09b81bd017502260448e6700b6027c72d80531c4e00ec018842303aa075c07d8087010a042c4898e0e821700c408b85131cdd03ee01881171cde03ec73d84711d06022473386cd00b6027c0c08e5a81f70224733805b013e396c0298e27007600c421180fb1bde064c043803100f6022404f85a108fa399c72d80531c4e1acc01d84230702180c416882b231a479c95b83ef0aca3a442948e950d6e042a07dc03100f6022404f85a108fa399c0298e27084603ec124866881f703ec6e8806f26d903ee0708e0e816314040634089813e396c0298e27007600c421181171cde116473d80890162021c0d28e0e816302240c78ddd00a6389c08b8e6f0062116c74184591cf6027c72d86b30076092c1ea84231b360e4c30a81d9039e0754305861103ae20b48c691a107de0fb413189150a52188c29582ed074209146e382ad016e124c05c80b110360b642688dd115da065407d85f903fa383a0cac1ff04021cd2044c117011239ba0c7c1171cde00c422d8e8308b239ec04f8e5b08460544044c05526ed014e04f8e5b0062108c08b8e6f00a601040258db11bba063c733845908b639ec741819f1106065446c88350111063e02980411b62027c72d8031022e39bc02d818f1cf611c474186cd052a06060c0882a852b00c40ca8053008236c402d8027084602120cac053008236c400480471b8e036c41c418f822e39bc02980310082102404f85a10ea611f2085c75b231e1dfa029c1171cde0e3401881171cde014c6d884731cf60a5405d4053813e396c35382510062108c08b8e6f03b207540ed802f0216399c1ef8459004a39ec029807702a237bc6ee8193010e20b48c683ef256e14a41878e908217042c366805b013e396c01780310846063c41588d50109063e02d809f1cb606068f39098821706046e3409f822e39bc4b681171cde00c42348db108ca39ec0858ddd033e027c71381db03b246bc01484511cce016c2338e830d9a108c0eb80871056455c8f39381212e158c6f780751c6a3fac18e828f039a05ea085c09f1c4e013c08b8e6f0062119473d84671d0607640ea87c31d221554187409f822e39bc01884691b6200a404f8ddd009a045c737803108d236c401484671d06119473d810b0f863a42085c09f1bba045c737803108ce3a0c2328e7b03b207542aa813d061a02ee3e78e44813f045c737803108d236c42338e830d521144733805b0d9a119473d84231b36073c8b6882b0f861f3c3dd91e71d22391474a9381212e158c95883311c6900c608b8e6f01764de40188dd100e6019c04f40f78d620bfc07b4031a6f202ec08b8e6f006237bc0348077013f36c47338437071900c60858e5b0176002408b8e6f013e00c46d8802d0052389c6e386c7123100c605d806d1cce027c57781410216396c00481171cde182c30891951b8e023401980311c4e377414a92971c8a39ec2cb8194813f042c72d81171cde285c0858e5b0176014c08b8e6f232a371c04f8e0f03f6063c0468db1166e486c415418f822e39bc0858e5b232a371c0ea81d715da077c6ee80bb00124a5c56e818f1cf52cde0858e5b0176014c004808126e6060c0c98ddd252e39ea577c10b1cb6045c7378a17a32a371c06e8e0e92db46546e3410b83ae4dd408b8e6f021636c4221838d8ea6) (ReplayFast.packedGroup 6 0x197495f4d3990224adc91c8d3f19a2301c6a083af1222459c1ce8d3926fe34dc313885d10c6218442380b5229e211444a88ff118e0f4c45e87cd0f8231649c1820901e232742f6932d092a14d291cc34f24714e460948310a4734adc40893a5118e211c9c88735a74a231c42388c5117a37f439f865d1f121ffc823878b06f61cd44889167018e4e8c91c8f3a8e6b22ac6188cf119060e7439a80cd06494e961e98c5b073a2fba9d1c39d1afe182c5778cb6a72330cc9c8939f873a182a9c8cd99198a361c1d7872715de18f46c7877d0fe14e3e32e873f0ac94e3620a84e8a717095c9975263900e33ca192c1d3229e2264192840c859b3314152839f0fa24e34619885d108e452c0e8938b1132231c1bc92630e2e0f4c06580cd1b0e0c7c6428505090e0b3432f872d09d54ab632692aca71b33148ca8c3291c305744705263873e1f4442e884722962264463852aa1ef43dc2755241819a30fc5f28c750e2e4e2a411c82310dd482e647919517ed3f5e0ab8fd6a393035c9204adb8b921474931481ba57e121c06b8ada8e6b0dcc161832a8df70f141044163a58e35520acc811095e482c8e3815902c61bec63183cd19522eec66d8929019a3554287865d0e7e121c40085650f161e7c8e78d631aba16cc28b91c88df719841e68ca915062a1c66d89291aaa143c39f92bf090e487406b80d50f3a1e7c3cb86fb094d058e40891c7241612bc0ac8ca902c6349463183c11776336c49491cd1aaa21ac28788470cba1cfc24391950aca206c60941638cc2075c6928ca917761f6466d89291aaa143c39f8487243a139420b841506a2358c3d485b30ec2185c31b85dd2081056640884af2416471c39a82e11d1e358c1e68ca915062a1c3ec8cdb12520a946aa938d18c603341e2864b041221ac4378847113a46541658c1304d607541d681250c7e0ce41ca831103ee058c0ac80a304ca00929c6ccdb054a0b84468815f258e09ac10c8c130196465442e8899059e1cb406447359022471c39f85090cba34946548cdb12520efc6aa8487257e13940658409082a358c45e8c630aca192c0a791cf04121e446ae886d0a2e1cd28f0c0cd078a47829c5c0b3232a4e1e9969385912a218a9c1c34f19a2033462c537f980e182c69b537da46200243d5537b8cc245729bcc3cd26ef1cfc957c65d0ffd1bee957936707ea12fc25d8045007a011c31b83170bba1dfc37d8480a6eb1dfc18a5373823e04bc012536f8efe0c5a9b6c0c71a6e308c1a780b31e754da61ac834f175d4d861f984bea6bb2e449a4c3591e754d1e1dc83bb188d499e1ac8b9a923b24740389266a68b051c0d5534397a2053c5c5533d975e34ec0a28c588ecb0b943b244c389861194260533389161c32997c2e3004912be90591c7102212ba984d1af1ab912be39f8ca919b624a46aa850f0fb2032463183c526221d3c1ad8361053234945dd91cd095e21ac9848c12a6231bfc3aa4929854a0ea43e88717016e45b4447914f1132197439f88bd0ffe318c1da83cd03a603340688d25064b0b2c1928202895f07541d6863f125207d425784b908f6120408a85dca613211c8ca520d8f3a4832982c11f0049185630684e48c071b9c3d443918c0618541c884c0a5c7450c97181f4a5ef0eec1db8c58a56f0ee495b52e3808a0312968c1f5228601143d552b7876e3342958c2e507294ab606682089aff30a43058d7ea53f1a2434287a8a52f24dc43d527987c24e3a067c73f019d45468a883d2a4db01242035255803605f2927c0670431206e1d6881aa4930fcc25d522d814e0aaa90ec661079e200290dc13303ed48363cb869e9a8f18ec6a3516d8e2e45b2905cd19240b2044682520384c6456446d51ff8baa4cca8f0c64b0411473606681430405471e6cc88111ad546be1d68928a353053c3258206a32b18b499f517b87e615728b6c0b70579443e39c873d0d3d426617092aca12f0eb48a1501d8cae13aa067c5090ea9018603080ce8dd70f1437549198ca224621bac42906e90d0e21783429fbf1b3c9c84edf80b24dea74ac03326dd054621f8150966f10bc968408b8016022a49fc04d127d285e3618b368ac3121c50b44698ac211a21f6c6b107d93a4602d90989d1f0f349844e838a3a4d0a73dc23326c139be120935c840b192c1024e678c7a4d2272dc3ad1dbd2e0e1d18b82866f00a419b44c58896131226fc05909bd1f56019932e8aff01242bf42df849e0b7a3acc7d50eb137761d38ddc9c8b19444da4839875620e2441c6311105022633180888a9f00ec2a746df80ca1b7a71ac441256d136e03484da9c4f0ea497149298c7624a24a2c63321a123d60269254910301dc44046c183aa23d21bbc6c106ed11d636184748ac30f7c2b0446f88de493a03cc0791289383e0278fde9bdf1f5c0ea83b10fe21ca439086170a461a7a181c303056d377631593689ba318ac8cf93689b8f19546d8c5d30ced366e0fa935f0189351e8a181f501420482669c625021e0eac0f24ca1875e04b43be8314865f194c1974c5b87360f4a59bc3ff0c7e4d12577c627267d182e315860a95b7139430b86e70b0e108250bd1cd097927ce0b99248936b18c4988496da38e081a492c20909c603ca48cc50b09d617fc33949138c96051410348d9a29e231443688af069a45ec1e948d58cc20f3c3fe48d182be))))) (q (q (q (ReplayFast.packedGroup 6 0x318c32f9321260646049af8d9b023e1eac00980a50426252c30b858909dd096615283c7019a4ab4435886f1122211444e82bb01de0b2c12c807b04d61be415051d18cbe4eb28e3c3ad025e0c5c02381eea24702dc6c24ce3a38e200c6714dd1890e1414275873927fd35fe1e59122859b0b349564ce39ad2251e4058d9882c7253c0b144e382124c821bcc64b0b524f72166c87106f10a8e27180ee849f093c16683af0546304c16f8b7d17de15bc0638c23016e4d2241ec03f026d17de15e80d1112e17dc46184a28adf18f44a342a385460b341d7824f12221fac3f6870f0c7a20f42b749478e4e1fc2151c2cd075e093c3f6863d018e0a8a41ec3a701660a946bf8735a70a0af2166c2cd107909be0b993d482b30b7c1ce82ed19e2323c90580b310c6211c42288c719e2201c6798b9b04de05644a98ce3019601fc077426fa68e499c1e9426d84de09b48e8417780de05da378c6f109760124923424f849e304c5fb82df07722df44a387df0efa30a41ac85bb208217744058c330e6a388c6034947849e20f660988111861207e609880b1865093e166877d075e093c8b380c7054615bc1d380b3054a35fc4318847112a231c15e870f103e0b7c9bc93fa903f0ebc8c7861922ce2a1c5418d55281a24ac27884f51a964f94988456f818e32a465b82df016a4d72151ccdb191e0b7c05992671e75093e166877d075e1f5c176871324c602cc2b7883d128e0ee46e882e1049e4e946fd8f3b1eea207c46392470796224402282a2849f251c05983a703a24db4577824f06b22f5a9b6c359179d251e05983a703a22eec6b58d5d049e4fba41ec713074e032c066883d07724ef44a38dd1874e4da46e8916726d94ef64058c84907b2eec41e8d5d18c616ec9f7865f233a218410b814110b20f2c0d583511a4915be05983a70efa074417682df1ad63574577885d049e241406580cd18c6197c8ae934d233a34946b181410f1e145c2d386490add498e654880b19891c4e66d880b19e50b3616688bd281e0b3416e872f245202cc40f871317aa0d646b447138e5e0bb43895241a77a2eea40fcf3b1eea1cce9188009248d1c4e15280b3074e1fcc8ca93c110ba218c9bb8899112a0ed416882cb057a0adc38086d30e2600b440f8732a45332a44088cc28e5f032c066895318c6320c32e873f257e490216ed3b119b50b36a089263059a471c05983a703a20bb4a0a824f878e1f4c152885d10c6211c8a58899081a211444a88c705a20b2c12780ef057a0adc398872f00b21ab4016826310ee455c46d82dd0a562a1449342cda4c60334a0980cb0cbe085c1da83cb245236646b582cd1a8148a6a089263019a504c065865f042e0f2c9149415a32a202c6b45229874e503c42388c727f648a2a09cc631906201c642526399b6498c67854119952330c4038cc4a81f0b7c6b48cdb19521f441d49195054a21744018d6b281a22f49bb8c63076a0f341928d24a81b033445e8c62a81712542a74e278c6e12ea4a7c3a91c4e253c8b654098dce1e92a03c65f22b9501618f840c9aff0e9c5778d7ea8071e4428b85a7029e15ba9e8c86727a1500635e86b70ea94ffe28284eb0e7a1a7c9b386c309751c7e39b871ea7fb0f3c8bb93eca68323bc42284a301e2120c9a053fba6d24adc1e953f98f224fce28b896d8c9625b29f2c74127c920f65dd93f3182506be41e81aea7df189c9f753f7a462002490f53f5a6420c3499453f3821e35720aec15d23394fc6313839d27df043c0f253ed8fae235406486610dc234e29f5c10f21594fa60088023026d4f9e32e87ff0ffa1d0490653e58e8645320f1c0b503c54f8e1d5860aa7c347248ce53df882e13a29eec51712d94f6e3c68d3aa7b310a477d53d789c2166a9eac2e10671493e034924ea7a71cec06453d192a21f8a9e7c4a700de085a108d1c904214f362fd85ff09dd4f2e3bf8312a793105432b84e4a78f00f404d46158cae18529e2c0cd1ee54efe3168cd3021e4efa9e1c00b01b14f0641c914501dd4efe7cc90ac82af197c2538157042d4ef603f8d4aa7770d445dd53b9801a05f2891c16f224545be2d4916e9277033449d53b78e5a0b429dac141094d4ece03f85c3035d486e31d921aa763204467848d98286236248ec661079e24728e6cbd519e2320c8e68d3ea2c3198406488d5094e085c396878b0282032c8b053af8f3e2002151c39b05454eb61c282e32757472410b53a9a33e07829d3c36707a51c7e38f9326a74704b418b42df90160b7a0abc15723914b0638782bc927722f464142dfa5820b7c092881126424de46cc481f84c6207c49d42a386220e5412c82a3056d185630a8596a5830b7c092881126424b029c1d39326594b0695b8d991a7e33c41a788bd1906330c1cd82a518b623148a780cd064a17c41044d3992de04fa16fcd3906ba0b7a69cc3611a7132863c58f888a371f643eb8d9885bf34e4170831d05da4e0c1d78ca122ce4de46198cf3198a363c6c381d1073a4e8c1dc80b3054a189c6e8885d10c621843e687c1112a23fc15b82bd04b21ab418881090a7214fc2fa85190a3600ec20682df25814e0e4088d3905c236646188cf119863a3c1ce83b90166364c9bd8c83019a4784325886b10de453c4238845118a4cfc0f080ef07a6179c084807b0f721f344b6814103894dfe1ce8dd0a473) (ReplayFast.packedGroup 6 0x4cbc1ca54538b6e16f45aa54518d221a143bf53cb84a2095c34e868d2795513e369820c8c2316f43084add8cc6488c56e8227047e2c1256ecadd045a2b8a9bac60d09dd24a618a875b12524dd25e6c5b717992b861a78ae0a89b190c2b5544b86a22cea92ac01324a951269d29447a57a46a2194c3c503a60ca2a22c64b029e082aa21c69b0d161e12642c3bd07763212a20c6390bd21fb242bc1ab10aa215c4558847065a0d949f752298ede48a2a1fc5b3028a2aac4894329a29e22ac206820305820ca2a1ec229189d4cf60ea943c895f12bc99e543d8c8234e2a18c6c50f01504ea1894131a3150c63b694309d0718ec74141fd805e07f2100c2d504021a7a9e1c0672786026a7f9d0c71fe615a485c410382060e529a4d43702ed4d0e5028229150d12be25793428afb006c173857c9ea70f3c0ea87d9076245dc9a4433586660d8a081c33502053a7e7a980eb01da3a7a7a9cf5301ce3b9aa1dc9d7046a2a0aa1cc9db046a2a1a0dbc1b7094d50de00d801501b10806100801f01b150d65ff82351a090bae1bd87ec8207040c1754763986208d46b442eb8ec60baaa14c2d7210b0f0484248878746189c44353b58c7e048ca14436f86de08d41148be486df304c10e8c62856f197c9da41e983a20dbc15b81e8a867033449252ad878e4ab29ffc10d27fd50c63b58d12a85f02b48c0542d85ae48a2a15c399060950a605f81f0a84f0e641cd8c94a84b18ec97d5423a46e4f1a0aed1c902ba0092083c525020e0e3c30b51ed8dce47b2a10c4f501e9507e15283a1103950761d287e2a8370d2418242f58016006c09d42b99122207417a82b8a83304347d154178d861e12914c3a327224e921b9d2bd23c10b5600e801701b10b2e1b982d524520b2aa0ac3490659504e3b78d8c911b0efc44653458b664d12a08c04502694eeea0893bb1a0950461aa834b1a49234e2fd88d2a7b71e3c9ed540f80360034061540d8036030a9ffc1111851217e42f93a4a723044c9c853fd8e4e1fa28e6c3b7077a3502733c3dd07c2473473352c191224b029fdc37b26ed4fd64058d1aa75f0f349d753dd82261dbc18253d18dba1a7a9e0c6ff07e6175424046f18c7a1c9c24386f0a7770d3c67d52a386aa0f4a178c37b042d0ade17c82f125460ada1b7c3a106dd4ee63ad93530f494eb63de81e085e70bcc15b493b92762182432c04510c94eae1db8c5a86df2174431840d112a0b4e1b982ef056d0b3e169836f059d4d862879360a74b0e8c313811303c946a61e091a8a10b053c325832d210a081a9d0c0ad097d4e468c28304a6db18b41d593d110714da600e800f01854d1e95f93db1a814afe3c787911b294ac691b93b9018949060048136a46f004c00480c4a39b007c00880c0a33309949c851238c9a0f24103472f87924e8234bc72f0d2d3b0e020831091b323642e185bb1ae923665e785b917851cbe9b493ba8e170d3462d4697a6d23492347c3b707a512be0a3814318f90c2634b868f0f51093e1f9919882df122c97d416982de05a4012424b8fb64ac20acc24f06b64db40ac824f0e160a1414d8299051e4eb20acd36d1d86093c1768159075a46bc0f7830d06120a1414d8299095e092c3a4874d278112be0ac83ad1d8607d431f84af2246330a257c159075a3b0c0fa863f268e204405b8d5484973ce47a28e9d1e6e3d247a586d30d5200b413191a1125e1bd43e193aa82b34e9445e824f05320a6c9b68ec3274a4ddc7c483b50f1623649bb83871f120564397865d0e7e47343f9824f05da12bc91b8505090e1c7c93c875509ca1c9403986e701b2108400e824aa46f48dc9208e9ca39b3ca495f9236a35b18dc8d64ec3a74a22f412782dd05320a149b693a50aca1cfc9bb8f8926fa0ed43c58ec327ba236669f8bd51906473446c8d68a7bb093c9b693a50fe60bb4257924190224902761ceab1d860b24769415999b605645fb53a5849e338c9b6828505360a6414793a527594f0679c8f451d3a3cdc7a08f47005a1aa41318449234224bc7ef53ada3020ebc176891122ce48dc79c8f451d3a3cdc367802d0d52098c8d0892f0dea1f249d5c4230bc63d0a9d2cce3049e1c2e1d793f50e154e4e31e87270e314e161d79166a46f48dc5f780b5196d1c2e8b380c6814f029c385536d86c2093a9aec5bb1b154d2632081d525c24fb438180c8a46f02cc91b524fa49e026a9a3c8111951206e90e86610fb2206a988c75b22fe1dfa45bc791116d1fd628e855f0ab6171c3fa53058a4a185a933c65f12de4eaa931d14f1132080c1658141245309ac19c4aab90da24ee42c81aa85bf46bc1d681d50c7e4b1c360808b260a425a12ccaa715560092127c24f05be4b8432082590fb20eb40ea871d27fa093c1d682df22ce4b84320825923024b8c0528751271d0b7e12c88bd05bd24a618886c506290b7e12c824f075a498c12c892927620b7c914926712762f546c280b706b23dd49be8f3aa4cf204449452638c7e498a494cd691952336c12c824f1252355445e863f075a498e0fa85658cba1cfc24385050ac9096612783ad19c64b8438782591ad633cc66282df07722f5c1ac8c5b118e224499680b722ce361a12ccce310160962905d39305790aee1e5833a84b3336c6548a83150e093c994877525c21af438786410fae0eb40ea916726ae355405b910f04b2)) (q (ReplayFast.packedGroup 6 0x393436b83df0886099c3718e4722ea110c0178059125a24c48ab927709be02146e68dff01da134471f42678fba1f6c128869f04ce0c6a1c9c7db0fb2164c37387a280c70a443ed838b0fb20e3c19c829300c6369c7158e431bce016436786ed1c9a245c1c98e3b22ea24c420892771c7a20c437381930f5a160472044118d9e0164496893122ae479c93b8feb0822051c41843938522369c1498e43122e01643ee861307261824300825107ba1b1c8f68e3d080a0a446d382931c86245c6cf8d9d1c91367e367927e9b3b383c304825107ba18043ee861307261b1c8f68e3d07061f5c1c793171bae00ac2b38e410a9224a248bc443086e38ec71e86e729751bb614880631b4e38ac02c8de70526390c1c1838f2506222c93b86ed0846112c22184371c8238ec71e88f51113383ca51883a8ddb1ec472493171bae00ac986431b8fb61f5c3d894311c910836211844b107639042a494b480c71ee4149838f07160ce414887db0fb2018c10694091b7108361ef87dd0c261f6c1c986090c021f64128820d1c66379471c805703221b9c8f694bb0f5a1b1471685811c6e20c4718831b1059083602c820d0dce3a346f992810322222c93b88311cc21bb4211844b10763a042a494c49063110c418420d80b20f7c3ee87db0fb20944a5d869f0d8a0834a6287ad0b021f6c30487d90c1e1e942cc420d841a1f6c3ec8ded1d1a396474481910f5a00bc0438581105a39e418dd18d1c6908363ed87d9041a3a3472c87ad0882160473c420d8fb61f6422584431cc2395c2c087ac80c70a4c1c7838b06720a443ed87d9041a52ec03194c71cc61c6c6d687ad296e158c18d84370886394a18dc2911b3a36aa031c0630fb61f6418d87a51b710c6e444831b1b3d22263ed87d90f4a37ca18dc32103220c6c48b92811cc90c6e3ed87d91112222c18d92772512021c2b1802f0f5a39826cfc7db0fb252f2106c29100c60a4c1c7838b06721f64364820d1c6636946f28e2f1c7210dc6cf882b23ce4acc2084d9f832210dc043802b1baa4c5ca5c420d8522018c149820d0dc23a346dc8df31cd610dc9408191111649dc376c0870f8a00ac74d93171bc50836148806305260e3c1c583390fb21bb410683211b3e37b43d38deb086e1a1436487db0c121f5c30785630b2e104446e918d0f8a37c43bf85490a5237a435392c4841b1b2414982910c12183c46d888911160c6c93b88e32982158c2cb94cb1cca37ac6d5820d0322376494484230886532472954cb852210442118d9d086e37b438d820d107636a62a58dda9b3b108c1488daf1b3e10a41068da91b3a53262a5883aa98f36e4735842b1cc1398e6d28e2f085638b26d6d4c71b5a398c2158e56a98f531c6d484351ca5531e21384411b5553163e28e9a91eb1b1c47a54c3a6760dbc5878b4d043e2beaa60c7d90f4d52fe69388031a5152f63d28e38a9771f743ed825107ba1b1c34f54b98f8a38daa5bc6cd0d9e38baa5ac7b11c911c6e7328e59085636ba380c701056a1c6a187c6cf061d0ca61dd839905ae0f4c19488c4a967043c49d93eea96318c493054af846a182a8d5c487235552b6033809aa41300b404250c38db248221e8d0c307a241a2920c3cf094d217e42f83d2a313005492043f1a3120fc28a9c62f0b8a454aa55d2bd040d528628391daa64f202457f47218e424c9a394c7290ef21fc2a22c3a303c9407680e84e8a807192ca0141e38c56078a8ffc63b23fd0dd602d8374811707540454c97873a325a7ebc225294139ee1e09444823b04747eb4dc78c5e371a1f6c03707d9227e1d18e7a8a57227c2954def8c8237ba181c3a1060544c632b9130a61701dc98549fd93fa16b44c24c219842168c60f54a98786332aa53c583293d524e1d381e6867b0dec19e4c97874e524a171cddd192d046e08d82e2a94b527497454a38a920c52a50c3bb12251bee06686faa6eb195c2cb46058c0a4dd2a4fc077084149b60248402a03b407421044b9897249b2a3cd4790abd52763428420a93718342ff855aa9330e9c0f24313870a0dec189549789363d02a4ac6410fe1524e1d58caaa9233f240ef8f5ea4370eb490d477780fe06b2172c2e50eed4dce9b99142a91f0e740f3548d8c3a186c6a8548b8282166a171c52505c52d7630e861b16b952260b393d4a90f24d41ff8ed90d860c5aa42c641230202846cd52938d7a4a4c39554838d724ba2a40c61f0c36357a132c265009a0c5aa3fcc171ab202d45a8547d8c42187430d8c1e980b1e3c6024c778b5616dc63b44bb8c7a12ea9c5c3ad27160c54189825126e551ee1288253054151e649a8316a8ef16f46a452fd986e37745ee4fb585c20f3419c42e385c64bf23bbc7771f6951d61c28fb4a8e7002c00480d89a8b13dc6a254718cba48741e78277094d51be47e8534a8db43ec88884371e0d51ae80c82b5208951a635f83fea4db1afc936412982520142a33cf75207e037c79d5463a8c6519ca348f40979b17045e6546981b63b2aa33c0df01c63a72a32c131040d518e7bd8f2901d23aaa5e6c5ab17994a663ec82e125315186094811b239139be3318e6f205a2bc41198ae2a8bf1b0c3bf545d8b5616dc6ad469188421a4429345878b0e0c8a99dd337267608e41168aeca8b702d45f45459819a28aaa2bc61f0c3a355aa2ad14f23954cbe1d681d522ee) (q (ReplayFast.packedGroup 6 0x485a0ddc1bb08ca47ac3ab84b1095215ea561ca2b101628fa55cc54b236d2a46021840094e729cc6fb4a87805a015c0434a7f8d460c3a53cc6a9061d29ce6ff82fb1c2d0bf60238a731c4238a417e8dd294e7377c17d82ff1bad1f563ea91fd082129b602c9208861f0b2402e830e94c7507c4634a51807e01a40d8809a940b1a143d149db83ee15642ad80490d8612b4201481b8e7e206a334c4c10cd247724e2c4b9282e1fc24cbc00d24dd25ae40488151ab1006647f88f08023004400c40238ca61fe200cc0190045245e48885dc91130f343ff484ba072421c1648f868d8f0f2448942cd83a61f4c1e482cc8d370804274469384664fba1eec42f08923bb2008c50b0022212a00fc3cb094d004600c8023170e006401194b10032008c8d1869300221a6c00f89db14e62714061896b016a1cfc54883dd132e222436384f514da17442e58a7927d229fc3d1810f0f1a3cca1eeca9123461a4c34d83dd0b9a174c2eb8a7f0f46245c3c68f5893b7202c40889db0e7e2b624edc01918de008a363d1a31e8219c43378dbd0d8d245e48b8a6c935345447eb4019803220544048a9092f3125c24a8f4692df4ca42a69320911325ac117899687c3413ca4b906887bf043c0f14259886e3bba0d7d3ef021e06ba00cc3df00320f8400f865d0e7e13bc45e80d88263188411b892a82171c9c97040fb826219b205dc3c52865008e0118a86813f1e048d7877e8047027c0118dcc813f09646d586611b9a36a46e140238046294412c809f140a4c0c07d89a88047373412c80231b5225e45679342804709644ed82311352042c05d809f159e008a1f1c6270ede45c2011c7d705da0f8c011801122ba25bc5318dc50c722ae4a21813d0ede3f643c88ad302c22b0a12cc889003e096451cc6410762459c6cd46e987720f4a12cc0230032004400f89db150e0e74374897906aa378c12c860b108e231c6ea83b91471378e73388889bb74e947cc85389bab0f4c5434a998ee23ec2345c8c718b50f8e1f18ddb13b50f8e0849321153226a4345869b07ba0f8c6f18a510f0204446ea4de38212004400f83ad212e07bc31f80c49bb725e454c89a9021a08bc3744dd9876207da6eacab90c76157a6e2c6930d361ea43d28daf879e4d2a567c6611b552a666d781090d161a6c4bc8acf038637141768ddb06be375454c8de30b922ae43c2876f1bb1378e531869307be1a6c1ee8ac30f521e4476b90590856418a6ecc3df07ba3b546ec90609bab298c17686930d161a6c2e785d515861ea455c87850f221dbc8444ad39baa196c3308ac30f1a2b4a6eac78b07be0f8c253915d0b3e0f3c95f8a629b8b25e46e28a86959f25e45438109159e37166e286e8959f25e4543810906aa376c6ff8dfb159e4c844ed8113157218e46ea896e959f0bb4345869b159e1e043b690489bb72a1c6e2cdc52871376621590569bab19746d54dcf85ae0d2c3c890849b8b20449908ace9b5f22240848daf1572371452881132642276a6e2d3031b8937364088ace9b8b276c084868b0d360f746e189790dd205640898ab90aba36bc3c04dc3a87225e26d7c3dd07c636b631c85589b57202c5694da98fae0754320896e9b4f41dc82082fb203d369611b866c9b3f141c33d40dd81ba03847534d9d9d5a039c7954bb38caa18d433b493f8c66499248bca7307ce29e247ac6590c2d22265678811150d212e32892788f67194430b47ad88864f6238dc0b510951bb643088ff0a6d1ba64bc815914a11b7624c90548d8f37044b7420184ea0802362c0db0101064602b81908a63455c8f3925d11b513ee02d802d09f506460168191010d14be32a86768a5b14bc7d2852d1f6114be298852f20ad1aee8da901e8ceb18bc33a409f8216027a304c03b07dd137602c830e8727017c8f7438f8d9a3a42134c05b00560674043424995ba488c5748b4d044a2c3a106d02d1cde2ba45a6823115f5011e13f804680c71ba43d1404f8d4e110c9624047851e0a4c106804f00c61f743ed87d904a2011c12483df0d3e1b1474482690b261e8a134c7b31d190926149820d008e52ec71982911cca1c6c30487db0fb21e8c3d28563063a0e4a023c38f041a0a4c7198059009e018c3ec86c90d261a1430486e70dc2399474384dd0f4e0c7446d888b24ee011c6e280290492039c70642499cca0a44042808108461c6c21a819d107636a473c40479d0e3994148804704d21aec6e78249084610c438d908f1cd91aee02383830c02094403780a126e6491a26ec5630b0a39e40d4843509ba0924013802f005200ac6e78e591b8a376c037893f248d18261068293009e1ee47464405a3d22eb41a78bb287274594861438f841a0a441498dae866f1f743ed83df27a10c6e02387aa84cf0f7c8f6420d8f96013e03182911b4e38ac1338e3b080a38f41c98e4d29761b8c72386dd1c8601dc02783dd04a20834496893122ae49dc26f8dcd0636390422584c51bae03f401280a11b860cdc0d28dfe86370e0c1c788f508a62222106d4bb0dba390c106831a880b10141498e42880b099c71d82911b4e38ac02c8437080a0c6a208c02901d2021218dd4bb0d921f5c37a86a51c9251442a487c91c81099e71582671c7a0a4c72186a70522369c21586d900b2483a133c7dd0fb609441ef82671c861aec9e842679c56018c1488da70726) (ReplayFast.packedGroup 6 0x3fac81e827708461bfc1389042806700cc130825f23ca411417686b12552412206fc0df068a094c12b82cd13ca23440d042cd81be068406f8a0f019a07e416a82cd068a02b426983d104a23dc41298f730ea21d243a78f7b28c63e0c7bf809906821aa41a18f7889a707e416a8a0f019a094c12b833b067e3e1c1e68167144a1e3450d42cd868a094c166825109a602644cec6ff0541134e06f834504a6095c16688d113ca134c50782d52789134e1a2825701be0c7412982cd11a2005c34a83d1084227941288a0f05aa03347c08f791ee24dc47f543d184ae3a3c512880b14250b3606f81a193120d6450940df868a02b400782550042095c12880b701660b341e880df133a271c0d082b51bee0e54269850f000a12fc07483f31d82214409b846d1cde45247cf41a1815a003c12a802104ae38441ca84d30a1e41a425f80e907e63b44428813708da39bc7d781a120e5271e00780170136274c15a8ed101d2271c83449d384a23b040748005138f1d4ca3d499d9bea0ad40184851801e008431f893c89a7272c4ce83ad148e0d4c53740df859a0d141e880df04a6095c19d84d310a2003c00b809b016602dc05686990d1a1bfc3a489d30e561f2c0078017013613c405686990d2a1a3434e8f7f0402121c42991cf0cf641c44e3866702b1271e056800f004204ec91289c693a71c9c8c089ca90a30d1442844d3868a134c428c74f28f5134e007801701361bfc3a887cb20cd037e056800f002e094406580df01b6214438789d30136134c3a8800493a71d44a314851801e005c1288851056a3b04002809b053a11cc84e49c7937a39bc1a989c090a3003c00b8ed120d2026c14e847320f61f3c83943d187a2037c06d8253001e005c1288851202e3b04002829d01361d443a690210846408c53f902490a30ad4129800f002e0944269809b10a20a82269c25308461bfc269903520f641a4354830f0e9a4202269c7510e9240bc8338a7920d50f461e582d504a6003c00b82511ee23dcc15a8f81138e1d443a4947b1efe3dec7c1809b0d52139c1a18f7708ae3de2166c0b3016e0d1412984d313960b341e893d51f6a0dec4f089c1100e459c4ee43d184a6095c468825107a20c440d882a11cf20ad442880db138f0b543a78f8090a31d3c76843d181660ebc4ee881113810b3626980b3068a094c12b88d104a226f41e88099138e0b340d881670372274c2d7901f05f23eaa166c3a113620d14129825704a20ce41e682d51376278406682a51ee20bbc16643d189a60d1434a8253001e008434e825707a20ce419f81c503960f34428813c87a3134c05989bd04a2094c1a282a11cf20ad417c83d11d5e06d43e68ecc87a303a43a7875307a2270273cc2511d8203a43a9800489a70d1405692b525ba460473c84d31543294c3b78aba89a702b496e92b503aa0d141298257016e008434e82511d0e37dc550863f1d1207d4760837b01b603a419c8f71000a059c293848709a52a86523877115413a2612982570c7e48940fa81b106f60ce2743c2fb1d031dac5244e79815a4ad4346869d23024b743c3869904a6095c1289027056a420c395863f244a1d440fa906d06f603a419c81b11da939be4c080b3131139b640a880f151139ae16b94149ccf0d1ca14470d8e3a399c3ff85fb0c0e463c1bf870c9ccf0dec1c3918f0bfe1c32732cdcd2389398e3cd8e349cc30d1ca164bf3816e02d45f94e5982b22d5a72bc0130012030a14ac657082a0a52729c14f06961e441e0915e9c9b169c9fc4e49825a454a18ac2e106ba0c52723c7d10c4a22e23ddd04b20821eec82145f3893e17cc29b4e4381363b1271fc6b71151351e32f8217279e351a713c52502d61662394c79b0f2a1a7a362c0b30e6a4d422a1c63d0e521f5c0eb865f2356147c24384eb24b2389c36285430fe1389e24384eb24b21b147134e3d882a4dd271dc4d5019138e62dd8359296538de11192ac9c6b19643fc4e338c6619da555c22507762aac1034e31875e1fb2717c6530c661ff430487fe9c5b18d48684ddb8c4e044c6ed4379828a0de23a1c7430e821a7a04ac02d00b2469446d408f812a023c01246a19bee37d435086a70eae406a008c0a1008a0042715c21706f607d2381c6330caa0ec48a1883726be424c25380a100211826370918f0e0604fa0cac037231a46840ca86089c5300dc37a9179125e044496b4a87830e2a1a362c7030dc61a7a014c05500521b12710d06f1f0e038c76b44bd843a4f8a1fac3f5017e12f23b4c64728ca19b2357c6af07aa091413187690e2937ce3d492990f4537c602484b9080e034e36187f0802300440694def80224dca6f6c011271537ae00894609bd300449974de7802251020b4c01102d10576008815c91c300444704de580224f826f1c01127c937460088dd085bf004416f4ddf8022443a108c0110421055e00881569baf00448e84dd580224f9a6e9c01123913736008920c9a8f00446a34dc5802237ba6e1c01126b504ae008812a9b5700449ab4da980224d9a6cdc0112299048600881208bd300442f4413f802204fa34fc0110d3d0096008802495b310f4a054ad38d9e01640168ad311b62b641a8808695b31aa496c882c95a70164354802d110a222c8d0927704c60d5c0434acf80b213345364757808601b422b84210b3a1174201457b81c6)))) (q (q (ReplayFast.packedGroup 6 0x95c2e3813b04b60dec19d858506710806128803300fa00e40ca809f01be1d9c100425583aa1f5c1d891768403026400b8021040209540fc817904b9080600e800f018a1404060863f01321a6434a868d04a6005c010869d04ae11b423092c904e2096c1bd83390e9208044a54271803a003c0628501018218fc23692c908c2097426d874904e9097634a82530d3a095c19c833f079a1e8a12ac00f003a0304062863f03aa0bb401082511b4e391412e81eb02760fcc2ab860f22ee0f2c12a425d803a003c0628487018218fc0ea8253002e008434e825705fa096c1bd833902f2197c30b917b0a4d065679b82fb1e75037e04f800f01be478c03e809f00721d9c14e87c681bf027c00780170136094403e803904a6095c46882d504e20ce4019800f003a1dbc0ca825d019a27bc06f89f884e33dd417d8f7084bb003c00e8a2b1462037e1aa92b901823cea04fc0390ece01f4129825704a2027c19c83cd07960c4c16a82ff01be06563b681951511037e52b880314a5027e128825300fa0a8401c8033002e0c7404f8f371e723cec74e86b105f600b4131887710fe455c93b8feb242a3cfc7a691c104ee3d0c2118ede813f01f412882530542003c00e80c50dfe094412982a10d2a005c12b87530e96027c19d83cb05aa121c80e409f8d321a54346869d04ee1a6a01cc07d00660c7406f80390796027a12dc00f003a030496180c484ab27f4500409f85aa0dec007801d013e095416785550662108c19986ff059a3df412e8f45018a143c12d847684bb108c166805d068211dc3a6827104b90b3612982cc84b715542a9868d001e1a7400e8f7d00ba0d047a280c1018a46bc12d878086831a5412886cf11b6455c49686f525e61a82199c25304a22672198c68d04a6003c34e8251003a0cc415082ff0ea61e04a3191af01810cc60078017003a026c0f98330859f0b541bd809f04aa1a3400780170d3a00743bf8785059e0bfc04d81250663030479d8f430f9e0a747a242ff84a6003c128801d05421d4c3a7946325c20302167c25304a2267400e800f0042026409b9181018a0dec8b342cda05640c43e7903284e31aa418790470f9e41d212ec2510d7509561bd868d001e1a7400e854d0efe095406081ed003a003c12e80c484ab094c007802104a2460409b81bf05421d4ca31409f85aa1a34007869d04ae094400e83110f024c840608f371e763ca479682f904bd00e606f807d00661a34129800f04aa1a7412b8251003a0c7419d8339013e03046e08f371e7236f479d86810a5209c42a685491e5a3cf479786b3007221dc43f915711ae3fac1f78f3f084609da138c033001e007406f809f018201f479d87cd1e85027e129807d04ae0cec346869d04e21f5c04f427183aa1a340078255002e095c00e8de9072a0ec492240df803a003c03e801700663d2c0608ded2092037c16a8f8504be0d54a2c89ee84bf27a40668a2681bf007400780171bda385c128902720923854129825504ae0f2c468839503d63ec417c8a4306b2262a03ec0330d1a094c007869d003a0c741ad835f00fa031406f825f0f0240dc14d829920fa3b54367805911b6455c4968253206e1b3c12890270d52141437a844920d9097e007801d063a00cc1ad835f00fa030408580c484bb1c9c8c7425b8e4e4b2206fc00f003a0c74019835b06be01f4060876726520d6c1af800f003a0c74019807d0182031412e80df06b60d7c12f876703aa094418e876d0ede2a2455d829905360654138917703d6096c92d8f9f2042061c3d88fdb066640a212dc49104a6096c17f8eaf1f423eb402c807f0d9e2a6c46d83f3110a0cc47d242718f7e38320cac3cd10162b5203ec195230201f212eca110eda288203ec68d0d3a1e047a5825f04e2097403e82991d3909c61298f3904a23cdc007802105fe3cb409d829b05323d1474e86cf0f86016403f88db1e8622142a5847d1e79097e4c5876d135506561298f3904a23cdc346800f00421a7409a8f2d006e097c12e82ff032a3d2c4c0878502260a6c14c8f451d3a1b3c02c88db110a222c8c69277009e131479e85491e8509761298f3904a23cdc14d82991e8a3a7435486cf00b2480a0cac2531e72094479b825d05fe04340888f4b139e0a6c14c8f451d3a1b3c02c819f00fe236c7a188850a92065479e425f9422262408689b681bf290c4088a5280674de412f81f905aa00cc05980b701be02b4007801704e23dd4a3380db019a3b1451789bb059a3a2404d427184be09c401942cd816e1404517427183f20b5405682510532518c3a881ad019a2b0a12fc033016602b416681d70cbe457401980b3015a09c48c0825e84e300cc05980b7015a09c44e082cf14dd09c601980b3016e02b413882cf13c2201c4ee42cf890e18fc912885103ea0e0c499850523b90b364d88a0b2302281c40389ee84e329bc4058ab084bf278440589c0835b3dc415a8f808067037c0198a1304be0d6c508839906be262418e8a0f07720f4c46288c9229e226442c827126aa286c40585b3144a19844a984a7019605041998777035a2004074872d232e1b541674271941e279406682050e5e286c7118a2484bf0f344058a248067037c50780330796279416a81a1819a3dd2019c25301be40ac12890191bf637fc3468257063a0cec19c9177006621dc8d09157125e) (ReplayFast.packedGroup 6 0xb42248ad31fbe1374497892d126246848ab9277122a098c46d808705660abc16b83bf0f56228440e845f095a12dc45788c7068639ac1e990630326051c83c8453022a35224c4c0cb1c3238744c28ed700b211240749395159d261614c904b0f9e41e44c0d1f112971f1484441b19f6606c47f4492b89a2418a46bc4cf210d23463e49078916f1f540fe8f4d00223eca442c627022614e2428c51f2355208e0ea86590a3a4b54741481b87625252380c5d10a2619ca337c617022a19bc2ed46a1801a00240be469b89321ab413092970e01181e0eb86a086830d0434d43198c0e0c62167c637059d0fd631f83f48a5b0f0429643e382260f8a3d8c6a325b51eb621d87ac89a7191c26942fb8c5e0bea381c65b1c4d095612a87028f4b08c49f84393885e0e4a3d1c39d295d1e1e1df916085730e8415c41e9874e07a2136c24d04d90c961df83248eef1f5c69c44cd80b21332375c7d726790b2e1b682ca8dab075c933449386ca124a2bec1d90af91ac692a92b08d43141440d469b83ae4fb234cc3ad1bdd1a061a888b68aaf0d449a242d386ca0b4a295c3a922d9134e11586ea86df4cdc1b7433986c2466212bc2571bad0c861e68dd4863f196439487fc862314742e38e3c85ab1c3c9704033803a28e401940df868e0b5ca15403398de00cca1d82411dc900ce04f82d518de0c7c0658953272600cc06f831106422a0c4eb8159143a297c8e68a4d068e4dfa190c2531e7213dc7a0874d1e920b2419c431f80660b54637939301be0c7c45e8311064228d419cca2b101a28fa188c311154d0c866df8dbb0642275c4e0880d117a2782190c62b074e37744958847229613dc4638a830a56297a18fc0df143a26dc50c8a1309ee451c9cf42d5813e0b549c980de85ab027c01982d518de094c79c8f291b7636fc9c986b1063e033451a8a2b1376283c5148647273e134c9bf832129550c7e4f789e7136227944f5939f09a60e74160937f063e1ef218cc60d09ae1652188ca6f101a2ac2138c3a30c1507ae186836281bf1b5406f411785fa033441140ef80422b2a01cca43004229344098a5280430ce4188802104e200e41b181ea8043095c3468339022e1a742e2877f06220084007813704a20c641bd8699068a172c97485a10c9e155c1ce860f0eee1ffc3fe85810b0a1d34340881113562a6c08780ef035d1a66346800f00421a74128813726dd09be1e5826e84e3388c30741eb8d1a003c010869d0f0204d48a982cd03d5045e4088a21062226ac1ac82710672045c32787870aad045e1dd83bd076e281c56a811714c90c4619c83110aae1a641a285cd0c9e26d434d88110d411dde4088aba86230c4434c83390aae1a6c346869d0f021734327839d1022294c1aa83d3118e211c9d28abb22a60424a22862b0eed0c4634c83390b9a193c2ab825306220deca44934b09a620445328a21069e1e1e9bf8777936a2ab236ac0b3016a286234cc6990672173432786950d3a1b545e281610f4a16642fe86768dab1a642ab821f1016282a34cc557067236bc34c46bb8d2a1a747c4933126ed1ac651789f5019a25c234dc3bb076e0ee44f38bc514510ce6408833883d707ac7dc4699843e08d44ae43398aae0ce411a897a86731a6c2ab860f0d32294c19c83550682281c1dd86a1873a467c556939f12f51a6e973860e8d33183c51085570d3226ac51d83b90d360d14188833986f60ce234dd37f25ce2ab234cc60f158a155c1ce835914760ee41e988c5229e3f5c50383cf06711a06118821f130a1954253431184ae0944188460f9016204456a45918ca626d22abc81113b90c46188812d2795154e2e5867a8683075c1a0452d829e393208bc3cb04a6095c0b9811689b718f49fe44d387760edc4f544c58b6606521e8c5bb29650e5605981e086831f641e79176854704241a283c1028606ac42a914f28b2080a13bc81510222b2a0f5c1eb054626820f5c1eb04ee292219cc81110164ddc56a433387a60cc640a92b685ff19046ec40398072290452c8353131d0bf6323822b0df50bee2e894a0859f143c92442cd95421db474042bb88764baa151c98b0226260212fc9931512290c346800f00421a743c3813b04be29d213bc10d139d09d612980170042095c0bc82bb02f909c6544823113b9097e0888a9884bb08ec11789c0840301f44f782351361037606e8d9c827b003c010862f0c6a04f20f5c10f022226f20cac64b028a2aaa077c0ef1f8610f47dd40ef885610c47de40df936e02dc4e5409f801e0074060407d80fa087c114895880fb270410e8966807300e41a48347132500e64c5834d148500ce129800f002e095c128801d006601f401c8767013e065419c80df1bda0c5c06081b11e76026c37f87c51e89037e129807d04ae065419c80df013e01ec0198a1103d64d54468898b0402289c07788451196290c1cd83b904b70d641e94201802e0084065894a83d727a412b8a2704be0a941e280ef24c620fa0cac0df013e01ec01c876700fa00cc12883cd07960c4c52b89e904be289c15192ac81bf027c01c876700fa00cc007802104a2007417680df0132065406080c50c7e080412e8da703d60dec12d813b07e62b9a0f5c2510ece29cc0ea825304ae0cec19c825522ee162c2c8863f03aa1d9c1c181eb25aa4d64296876d15750976129800f0042)) (q (ReplayFast.packedGroup 6 0x40e402c802f0faa2b647a68003008a1d143d59087261e3e1a038c28920720164015905900c207f47d98345005e01ec76f8191010e021483c8fe9030603f435590630ea641bc71088b7001e09d423e856311ba430a030c02b20b210f422b402b80c241fc015845e80c300ac4c28ed6805700ac8148061052641fa015c02b00c241fc35c804d1c36387c038906308aa4ba42a8854506463e1c030907f08ae00ac026806120fe387c038906308d240e401680af20f2111c987874b210d01c603a8071207101d6015806120fe02bc83c8435010600b435c804d1c36387c2b386d91fd201d483791f908ce07fc2548f4d25d2000c49986ad056a3a5404a84fb03060c7406d8f87041e4d2203ac02d0056018483f80af00ea41e2041c02d0056018483f80af20f21ae4026858f0806418c233906f00e240e403ac5670db23fa42318f8700de0d0a038c061051241fa030c02b00c201c423a908900ea11940aa407580e203e403086ef00f600ac837847f0352152c935902880e3020c81c80f920c60184211807b033a41bc0d4902902020a04038807520963e1c7108fe9072647d40a541a9810640e407c90630d9a00b42318f8700e204020cec061084600ac23284b5096641e47a68003033a40a474a8183032606ec7f4419d896212d4030846507e6020c81c807b005601340808281002a01d40e5893d026d020e0ce8083051e40a2041c08324ee24c4367806108464bca041c05900c2108c03d802b035240a40168a6d010e060c0d8846520f2064c7f48083037703f402683f3096a12c449e91d2836341bc0d88e2083530a3c0cec061084600ac8258ad320521f1498b9088820303e483186cd04a60184211802b1c36040484386e5050a09fc82590290f9e00b483c846520de118c7c3819d01d23d34008821504fa48c20cec02d26d5040607c9063020241e40c0c7cf050a412a041c4750105040602d80610056152c232906f166e4cac3518f4d0972000a07cc06108a62342030c02b23ee42243e2802b23ee422403090291076152c0aa4061a0960ac4825802b23ee42240aa82991dae016436781810056013470d8e1f0382152c76c9155000603e403084b5095212c408080fd1e9a19bc7f482611d2a418c2988876830300ac70d8e1f05323b5c2258437089241e4831906f0382152c0308ed9020212a4258866e82ab1f0c83c40f99dae0164367802d005647dc84486a520de06c471084fc80c301342a58ab91db204dc18384b5096207d2015c061209600ac83f894b02aa03e48318061209603dc015907f1f6647c42a48ed7107610dc1348af32051055607c906300c2412c07b802b20fe3ecc211846d1dae016c0d440f980c2412c07b802b20fe114c07c9029107615244a540f981ee0184825802b20fe03e44c08ed681f30604030904b005641fc07c903904d62b4a07cc06120963ecc0ce802b20fe475c43b828b01ee114c44080791fd2158c02b80f902aa0c7449c418180c2412c07b802b20fe3ecc36686cf20c640e4229827f110201e414390291fd2158c76b893923ae015c0c380f9063a06f2030c02b20fe0be41588fb3051e40a41c682991dae016403080491e9a060484483ed10ee21fc93b841110fa41bc7c3927d1255060603080491e9a0a3c814838d05323b5c02c80f71f66386c70f818108222a1c83781bb1fd10606015907f0d522062030c28f205200ac83f838d05323b5c02c8fb3006e03dc70c8e1d00c23d340c090890d861524974845308ca418c837932b08c61334208418180b23ecc07b83ed10ee21fc93b841120de11940c082b280c30a3c814802b20fe0a6476b8061005641fc7d9803701ee1b0c2a4840725d212d4229906f20c606c42318f86871b0a3c814826b04e70a6476b426b884600ac83f826b00b210dc224906320de060402484cf1e9a0e3443b9157096e09ca1c6c0f71f660fb41309089071a000a0c0c0f71c36387c0c0800309ba0ad47a6908f096a1a1494392370956151c08a842089bb00ac83f8fb3006e09ac48a887722ae09cc26784b789a2212a17cc6cf05630a1481c41a9a52a09a207bd07900561f2483f40838f864222040c7cb209501863df9088805703dc70d8e1f0ea600ac1588ed680573ecc07b80830ea641bc7c380e30056015414d82930512412c814903903520be4040882d00c246847f482630d5619fc8318463886215ea041c08308bf0a7476b42b188c62132041d07901ee3ecc015819f0ea63e1c02a807b20de38842238083105e23e415840f788be01c481c80f708d5117e22f846b852640a222fc45f051240e222fc34308af1d4c83740f7853a3b5c01686b9001201bc0398fe920c6159c83c846b015e4a949748fb3211214a40c380f901ed0d0e0d8907f053a3b5c14d904b0686108c218844720c641e44a184e1015e160c2b190871f66513c7f44343836241fc14e8ed70536412c0d4802d00b2021c416882b23420b1c84483431f6647dc22a82b2868706c483f829b20960a7476b802d00b206a4043882d23420be413186ad0e9e000a159d27d20c506a60d4819d20f202bc7d941b193123d341598ed70362111483c829923e2252c82541b180ce012436786a90dea24bc49691a122ae49f4831845701360a6482591d725fe06c2159c9891e9a02842bf800300921b3c35480cb1c32386c70f8e1d00b2) (q (ReplayFast.packedGroup 6 0xaee1ec83db1c8e26b431988fd07aa14d43b3876f1c622632159c2fb14ed0ac629d85e70a7d0a8e3738756812b0c9c04a428b99c62054671880f101235b2144c15916e10a061ec83db117102061f985d50c6e049c8ff808123f6148428f80f9017a023c37b848084ff0d3c1a8834b174509f6039894280730c4c9ea4021804200e209bc045281a04da13bc65504eb05a42534273896651a2135c7df05da1db43c1904884d30ec4a4242679cb23432131c26304ce2dec0898bc084cf04340888c1884c72fec5d2810f1a1500ee35e8705013d003e007803a84bf003c6a3425d801e0c7a008c00f0021094e007854284a3003c732408f801e023a127c00f0e8509360078728842b003c3044211801e38ba107c00f066d0806007869883ff003c6f541fd801e379a0dec00f0dd506ee007826682d3003c0b4415d801e05720d8c00f11c106a60078de4833b003c6f14193801e37420c8c00f05bd063e0078dde8303003c1084157801e055a0aac00f0da9054600783208297003c6e9413f801e373209ec00f0eed04b60078dc48257003c6e14121801e04aa080c00f1b5503e60078da881ef003c6cd40ef801e0482061c00f0bd10306007813e813f003c34f4025801e0092042c75f0fd9020e5a38af5043e2c22040c2cf0c1a093a03ec87907d901d632a933880e31e4401540618e9e4b8202ac225239500e64bc8f3c806702e49c38ddc80430f844bc86dc803b18bc38040178e7e48e2007c00f006639b2007c00f150600cc13b400f8066003c5448663170e03ba007c811004201540198993001e18d400b85a1003a48f44f792f104be0eb484b93cb05460d6c52c401d801e18d432a850b0cf1005e03e800f801e1dac9788a74801f2704010899300aa0974019868d0d3a003c00b8e4514de018405a877f1e8616cc2e18a7b14d2144c845400f801e007406192e700e1005e4e0899304ba005c0598a12802f264c346800f002e1a747a5877f0ba2026c534807f1d39008602a80330d2a1a3400780170d3a007401c91690042270403a850b2346174c2eb85cd0efe4ba453484210182284c0598f571ec210947ae40758ece45a434a869d04a21dac53a93a3025a39242e98dc706ba157453d820114b21ea43c880f68073204401c85cd10061aec546403980aa1a3434e80330f0200e4521876d00ea01f64018e2d151901d61008e4500c327049b48a6f016a3d2a01cc68d0d3a00cc3c080551b8e0b34030852f0c6218d409e9369004200e44e08a7514de044c05a8f3080c32f1434a869d0b9a1ea446a806100e3200c54640618066183a02dd0b5219a10ec86240578bae528202ac967006620444bd403384a60074019896312ce25841dc839b054a015c4ae81d300aa25fc51c8959013e01f49bb9393079a25c44b28ddd01724dfc42e8dbf280a3ce202acc6f006601544b340578066259c45e897f18de01564068974809f14742e28598807704ac8cd4035901a2dd2017c63d0fe100ae030907f0102018483f802b20b200bc2218272805f018483f808100c200ac01d804f20de416476b802f20fe052c0c88055125e24c48c69277031e00d404284911e9a015c710405580c200ac0a5905922ea41fa027c03b1dae013c015905900c241fc02a882b22ae479c1c7906308b2133c2689079210e3e1c26f81812071015601d8ed7009e018483f802b20b2016c22c84d1082a106483c8f8700aa05444188fb30306064c84d8fe880b700ac82c803b1dae018483f906300b649ca01dc02b20b2018483f86a70106000c038906f092a03e415d803b00e903e6030907f0d9e03e2041c0830e92421a041c02b20b20a44814806120fe1a9c365807120de45f47a692751f0e0c3c07c4071809e018483f847311a1015e015905900c241fc353819106361eac4189029008a38a47d9404f805641640ce9063009e015c030907f00e23b5c35386f5125a455c3a687cb2096064414284d10105015e030907f0d96235a027c19d20c6018483f802b20b201c476b802f02aa46340c78491009e14a48d086a71c36387c837849723be3d3400187c90f961efc83c904b211206a4814826302020bb43f287e726a6529c7f48057036213f436786cb2072421c03c84e109ae44c20d8ce2125a2031a0d4c30b06ed0676030907f005641640388ed702aa463402785290d9a0dd483c91750d9a016c496893123ce49dc9c088310ac6060c2ef419180b20ac20aac92f00564164030907f0f96412c8ba814b80c20be483f4101a31a153c23884910a524a4a038c07101f30a1c81c408785ce4c4a038c07100eb0a44814407180c241fc3678075125e01c203ac06120fe00ac82c803b234224543538263231a11c40c786cf049a01ec1ea8087000601d48ef871509361c5c357851905b61d6442480f516b1021e030907f0d9e00ac82c86a70e921d44843906f09ce0c3c7a692751f0d01d6248802b20b2000c24d8f4d25c2031a038c02b22ea4162030c45f00c20a6c825406188d60a2481c80590056416401786b300c207f47d98071105a20ac8c691a123ce091413182c705de0bdc03a906f010e13447b79062810f00ac82c854f08e2479c8ab828920721acc12683d51c3238747c380830e8e000c1578711099e418c36c86df2186249c162851711821d62041d039210e212c98e4075805641642a784910512) (ReplayFast.packedGroup 6 0xb34487887309f612861e28a2c889b0f6c1eb844c858b0b141908a7713860c8425089f110062a2c4b78bb2894312c41908a7d0c920f6c1eb805514d616bc3c6856b120e23bc1ea8803151612cc9708a7112d21c3c50a84f5016e1282273c63524bd137600f8a5a896719241ed83d70f1a0c8402a8a6b0b5e15ac41089550c5e0f243fb872d0a22459c393837f0fd21d5439086f901850b1627381dd03a213742d784b3296231bc16244dd80aa1374a588a9289f7086c48944e789620c8453e44dd83a218ac266c4b1064201545358a7d0b5e12ce3e983db07ae0f64324878d12110066311849f003214da258d1a30b9a17142d0832100aa29ac53b8995096213c42598a8b12d213d415d8a711386200c03a8495151d12ce25884f10c9e0d0a23ec32100aa29ac27a847d14e112c619091a30b9a26542e28a770b4212c42598a8a896352c48d185c50c9e015431984b10cf209cc8f587e889670c8402a8a6b07aa0f6c312876b0a6a2404475841112d112c619084b113e2468c2e689950c9e0f541eb87d70c6619e44b48223209a380c42744b18642468c9aa8a5b0962160c2c284b3096f235454744b387ae1e3c2859102896312c48d185a10642171453b85cd132a0154535864f07aa475425380d701aa0dec4b4822f0822270c4738635228623f4100810905621dbc52244b18642468c9aa8a5b03ae193c1eb84ab151e1e3c01584510b0a15e4704905b23aa19c4265861689574a9c2c288d48913122404f42c5858a277c3158aae86eb0f6c1eb8374893b202c56b4321a9620c846378811155d125e4a984e128e1013e327804e892b121c2818631002e4e3ca3988690ac24ba20edc48725f614740ed81d9092a059420f8eb4892b048401283fd0ab112060a791a9236215b223ec4870a2218c4393939309761fa4024915a86430c848d14465893a1f8429a432190160c844088c6f15ad0c86637832087270ee49bf4321970e0c8440889de864322f419085d30726204455e8a09158e087c296937914cd0c865c3805508ca266c4c1832112ad11961c98b870b4211944ea845f08e722f44d9446580aa204454e832112f91136140928a864313d4190441187aa0f5c03f844c8727202c02a85cd072626bc4cd895709ea204419089ad08d2260a1c9c5c50b9a168402a8b8708221194190839309ea2a52232c23b00aa272427a8465016e26e2235c023280222a2234d32925c21af438e824d1f11119e20083ff00125272208c41112b5119603f83d507ae03d422688e91085118e036809a88bf192c16691b11fad115e22b895288b304640ae44579c764c8a20cc389070208421c6d29122850dde0e888b880ab141c02a42b387f24d6202ac67b06ee0acc2d085d10bae0e34208880b056608d402a83db083226b44d789a3130e0f3c10883af131a11563b78dda88330acc02a8393157e22f44fd439387aa0f6c1c9441187aa0f6c4b989570727189c08786ed0f490e361bb8055071a257c03a895a871b175c2e885cb0b420acc02a83db07ae0e341c98a0d136627fc4c38a0904760d641d882ef042227b41da81470f2215c448788cd116a0f4c1b2868087270f5403a89d11306278c4ef823b06b20f3c1088397075e26fc3b781110562240c466882725560f4a1c7c7a700e10e3640582b286ef204415943758502241c2b64337a3e61f8a159c9690a0e0acc33d42bb8c5a0f541ed82ba85670acc19b89c307aa0f6c2d085cb0ba2175c53e8a77132a189c117810f0a6e240c42d88670aae334c9f78a5b15160e5c177433780aa141c03a89f085bf3e649f742bb8ed608bc15d8cd285672a3c19b8a8b0a0e0acc2a98a7c8567141c02a89f100ea270c0e882b30c9218942d382de866f141c19b43438c6619e219bc63324bd0c9e48288fa86430f541ec87a30c561c6a18fc70f10350bde32581d307b60f642d48e4705ed0c6e1ed83d70f2615d2189c1d307b60f642fc8873040d0be63cf926885ef241c16642e7849a156c3619358858b18b431489cc80ab01546cf42bb91be218202ac1d30b42172c2e885d700aa26944d182c50c9614b44c882bb135a0b1e31282de8577192c0e983db07ae0b1c2b589070576188c313899f0216260a163c78b0f1a0b1a02ac5d10b9616841ea83db00aa23f4173864b059a243c4398fd705ee0be41898a8f060e270c313810f0a6d0c1e32582cd121e21cc7eb83b104220ed418389128627192c166890f10e63f5c0a29123060f088c4b442f98b96174402a88fd05ce168432582cd121e21cc7eb8a7685ef172c2e8805511fa0b9c2d0864b059a243c439814505ee186417c8abd0c522a8c286899910062afa17cc61903a60f6c1ec8e470c462abc286897d1332088c8918ad685ef192c166890f10e63f5c0e982810fa22a2a173c5a107aa0f6c55a82e7158e1dac312853485cf0b9c3118627154a042c4ea40558ba2172c2d0886b120e0bdc2f282cd156a18943138ac713aa0ec453e805514ba0bbc4058ac885ef17442e582f70c9a192c564850726462b1c4088a7c85ef241c43585a103a60f6c1ec82cd156a0b7c56382e711f6240c45d88670fa62b2453e87a500aa275452e83b105df0f3410842e78b420f541ed85370212043c99089d485bf0f541ed83d90fa21dac167c8df117d0b361ed83d7028a15b2163c32f135d0b164ab82291329)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x74c1158e051175006610380810502190c12a83d507b60f5c1ec84f70c3a4c840848127024a4604056849f003223b447888f314962414452836906d6513499487670f720c12140c81512d109561678375058a09544098a7109ee0a040e989f1100a22f454742818c861f44140844d12421e2c336822b06290dd617b82ce86e308a4501431b80aa02dc50f43159026201425b89f0859f25f45578055159a187432184f707aa0f6454582410cda2484477849f016e288a12ac0550c3e18a4554423f80aa06c455b8623155106c630d861d1545039e16a84a48103081c085831b0c86039c0d8823f058a074c1ec83db0c3e1f4445c89210456204c33684f109f20204535423f83620c6c321897d045610445339379093a2a2a0d8c0e7036228240f993b506f6055a0d8c0e706360dc402a93b525ba02f40d892a70515039e18d8255047e039c162c81312d1039e18d8255047e039c4098a7681cf0c6c12a823f0c8618fc96393b510260c54522861f0c86158c1ea83db07ae0e9416787710cd614d447f894d0fc61c3c3c18e731cfe39a472f84b50952130c1628dc901ce36d218ac3d507ae291416787711c02382c7038e130d864b7a11fca0912fa4b1c52a8a23280e299c5458241068e4eac11f88c5079e226445587871479095618d864307aa0f6c1eb8375157a25f430d822b0822299c1bb838d0f162954a2683ad024a0c5412a890688230f6c1eb8480871b186c1ea83db07ae0ddc3c5944d120e23f43b7853486ef074c1bb87d312362b5a1bbc61b0c860f541ed83d9089a22ec47d87af0a690dd60e98643258e204c53b82cf14890c6e02a82f715990b3e3e883d507b60f643128771059d09563b3946e840f081c4c18055134e095430e899f0c3e042c4d6425580aa269c12a880f1359095612a89af00aa269c1eb83db06361e2ca26890f116a241c47e83d51ea64b8499489870ece1d6c29a89a31222263472989910f3a040218dc31b135a01544d38375101226ba1bac055134e190c1ed83d71ea6261c99a83cd132a26441168480863701544d388051f1226ba12ac0551012269a103c207028e051412a8815028227c452d82cd87964b4a12fc2cd235508fe409880d15ad081e12a825f040e08fc18d432189260cb218dc31b0c864d7c970932907620f5408592271c0a38041ba87510cca413a18dc8150c860f541eb89f115161f4430f880506ea2a3c7038e011c16114c24b42cd8a42052a12fc8151385081e1eb83db0c8615b4487887308be089c250820684ab095402a89d9156e097c56888bd1406117c54242bb81de423212fc64900aa097c50182cd0792243c4398913044625da12fc055235e293c18d8a6105762b341d883cb04bd0c6e32483c30f26051c18d834905ae243215dc0550719095602a8255064227641bb82bb12ed0e364038a84857701542088acd0c4a0e34294856300aa0f541ed82bb02b20c1c52788fb022214da208c5290762101c8c084b90fdd101e1d886411be20bfc0268475080e1afc40d4377864214a42b1805512ee0ddc1c6c23b15090dde02a83d50bba4142190c80904a90b16036949d0b390aee02a83d507ae382c70383211c0108fe11e823f12d1095612a82bb13c6095423942bb80aa0aec1628377101e2b421bbc8bd00aa280c1b8c81313e10c8622985da85ef01544088a84858f050495342c580aa2b3440a8a8a85770f541ed864107620ac430d82bb071a240447992e10e1e0b140858ab2858b0f541ec942f09490aee30d864307aa0f6c1eb932925c23d4c3b386bd0a6a23ec482856d028e05444f642b180aa2b447a98a0284ab01541ed83d903a6117c3258145059a0bdc483890f104223f44398255040e0dc445f861b1509095602a83d5044e2764566932102124ca43b382b080330f541ed83d90031015616284b1064201541ed83d707b229ac53e85a504aa265415d8a8f0fa6192416389f10caa2f1452d87930ad6241c20884f100ea19e44e1861906ed1046258832114fa0aec547864904aa265416389f1178a296c3c982c500aa29ac2d283db07ae15ac48388fd11de0f541ec94b124c231bc538861908ca2a2a163c1d306420aec54782c5296229c431184cc85770c8415d8c6f15150aee1908255132a0b1402a852907ae1f7c15d81d103a6270c4f89169092e29143b887831cd10aee19082bb117a27c215dc2c509620c8453e805514d6169432582c684ab0c842588a7d04aa270c162805514d616942088a8b057625a2208c321096229f412a89c303a20b14313810f07aa015453585a507b614dc47d8307151e060c29485df12890c1e1ed83d90fa6192445d4255858a12c41908a7d00aa29ac2d2852907aa0f6c2598255120e242c47e88eb0a6e1894545896908fa104212ac4b1064229f412a8a8f0c920b1402a8a6b0b4a0f6c1eb82cd0ada27c40a081470caa137212ac4b3058a12c41908a7d00aa29ac2d283d507b60f5c18389f1079e4a9c12a81411516189429b88fb120a15c43c588d4896718d416283210212044484b8a44860f0b14258832114fa015453585a505ee0c1c54542c586420b145c389c2858b0b141908a8f0ca629dc31784b31b622652259c321058a2a3c2588a7d00aa29ac1ea83d70b6212cc4f892a7092e25a4117807f20ba4134764804323c512ce258832114fa192c02a8a6b0b62) (ReplayFast.packedGroup 6 0x459c538841114fa02a427884f314d61cfc7c484151cc61c3491580c08153006402a82210c8e1884336891f229e0bf44b4405580aa02a412a8ad08153015454281db00aa04f455b80a9158200641ed85a712ee056422a8a4e83b7015400c823512ed04f602a82f7159a18e409e82eb26ed04f602a82f7159a2a143be87790ee6293c127813c82e3087c842413d8cba01540548ac1003222f43fc815114061e2c530821f1ccd02a6054865900aa1ff41bd8a85146e04f402a88d514060bdc56687ed0c7a2aa43f58019043e01543878033143d04f602a813d156e00640548a8511aa280c10f8e2314c238d417b8acd0ece39840ce8a4e827b015405486590ffa0e241bd8e3505ee2b3428e863926c61cec0fe40a98cb2015417b8acd0f3e1e6c53081710b1616140ed8a4f01522adc31c813d042a0e049b180c3049a4d943f4413d8fb21ffc0e7837b027a185c382918e83b7015417b8acd075e05c42c985850f36081c12680f703b61faa103c05505ee05ac56641db87aa0f5c35f86b521ba435c3e190d882e301543cf8a610f360bdc5668171156e076c3a0824d0152293c1d780f70e461faa054c0190c4e0e8c16b876f0696044c89e80a883b701540b88ab7150a076c02a865905ee2b34542879f14c21e543cd80190ffe0dec080870d0fd609343b3877b1cc2293a0edc01900aa087c9538a0282e31e543cd805505ee2b3431c81010fd2030c0b5c7370e1902062e480808267487428e866105020862054c01907aa0f6c089853c810318dc0ed401980aa0204542808100aa04cc00c816b01521edc01540a980aa020400c80a9156e16ec4d389d9264204649af918105462b442d38ac10c822a1410383b102d616e454b87d903aa0f541eb8795138a413420d858d014a00920b5c08100aa0a8c568801901522adc2d38a8502d625da054c08100aa2a14054813390222b32054c0550102276400c80a9158216cc14a40a980aa02044ec863b05462b443ec81d50032168428e86590c2e02a40938adb1d062a143618207026649142ca817113b60dec26b880082e3015404089d901522b6c74186c305462b4454282070266491428e80190b4249a2099c0550102276495c80a9810201541518ad10a3a00642d089a70b862a5c17c808100aa276454280a910224c8456640a980aa02044d380a914062a141128a6106a2050c00c85c3152e0a8c568865913b2075431d87d90a3a185c2d083d507ae04cc1b1817101de106c81e41718cb2004c247919b251a3fc41fb824c8153020402a8019134e170c54b82a315a219644ec81d50c761f6428e8617056205c400580a906650ac6040805505462b4432c9240854701540408254852b4ae44d342078ac60154040897702d60562096c65b03aa140424382950c2e0fd4292814a8103020440482a300320dac00c880f054604b416241b187620ac450b820705fd04b61d886410fae07542d0865d06360da40d884870c2e148c29283a5025a140415993c9042a166a096c65d0b420c6c1b481b1074a1f5c0ea8641090e185c29283b106e236bc1ba83bb045a191c8c080ad0632514c0b2859b0f36085409684e5142e13c418981170c3628ca1d2c7d703aa190424386170a4a148c1d88415083a107c0968a1706320bfc8c381250d7a1e1218cc0bd017e00920d8c5a106360da46d783750c8219741b883bb045a191c1d887d703aa06c420383190c1a0c4c2c6873f0ff10c4e1ea83db07ae0f647278e51117221ac10480cb0c0a0854a458312863316841b487d703aa19743208617074a0c643fc43a586d21f5c0ea865d0c82185c24583b10f3603021c6c41f26e90b162db8abc856718fc2438501052a0fd49e4806f004a093c0508560854700644078809071a0a8c95c85ab158d0a8e1c685a1058a3a0c1fc82a302ca056c01282b30a3a18ec0ea87d90cb2185c05292dc858b0e342de8e8315b61b0c0938a9d153e0bfc162926c85470a8c159d2b915ad0a8e741812715b61b0c0ea87d90cb24a3c75a82a3038d05c631d8171025603bc159438d8b8226b44d785ab060e269218dc5c106350dde024922686eb16dc4fd43718b6e29da1b5c5b7157d0da62d585b715690cce32d851d0c76075410982171c5604ac1c58f4e863716dc4d142b1809a47dc8aa881a80330ac440480188563006402a825590162a1211fc7a10185081e25c881a8033020400c8055040e09545668ac115a20ac402a8a85047e08a44bb431585fe19043fa881a847f015454283b107aa0f6c8b38307047e287c9948e23156e0e6c3b38a610a6a0d3c48188cd0665095640a8a8f102a081c545825508d20202183d2e126521c7406182cf8e76398a162c7d71046049c17f428189c2167a12ac019102a29f2103c80f05ed05ae02a8241045208ec5608a031b5e269a073c52502d6047c91f40818102270a00cc01913860064040c055102a276200cc20700aa020412a801912ee039c95c823e81cf0154542805515520f5407393210246049c08c84070502074c72a8a03036a06a2140c119024601541838ad10502192c501814b12a50a06482805507aa0f6c1eb83d9117615b40a081a906e23812073c3d507b223b418d80e68033081c040825500324c84140864304aa0f541ed83d70212048c0938119047e101c551853711f624142b6814107aa0f6c1ec81a913ee)) (q (ReplayFast.packedGroup 6 0x121c28284e4872f173c1cb439f873e0e7461a44af80864292252c1d926091286021804d038d12765708ae2892f0d64a25412d8c7e04b224ac36304fe4102247c73f0a1248aa240d0950b3d025636b86b3012909fe13f8480872f142420a839684ff09fc247417582ea05b401244939c460d8a247c35906aa2e82240c27f17560d5c67b447da4a6341c3b58d0088eb3a0c8098ada88e72c144088b1088d71dac29c425997be1eb412c90d488cb0ef41e394a888bf13e46a240ab8bfe02aa22bc03f05fd1136191859e8277002c09d82fe883f18149ba43d982ca0f6220dc09b23c6019c10944118b6e317a1fcc61b0c3a31c21edc80916250f660ad8024874b056c08c81c8872f49440b2861486eb203c5a74371901e2ef201ac371102600d21b8cb51100a2d3a0aed34b070a4d340b080d502ba11649894237848208dc1b6c809182d03fe00d80ff22750c7e5e6935d17a1055632f931f02a9055e10c8c6f02ad094e1a9810d2751081e1aa8aef2452211c1b6939683cf005421041578022055c6b181e704520dd41298c7d04324ae499081190c8207549af91810fae11640d4865f07b1079e0f381571ac6081c008821918fa042c61581d30e4e18f438c80ad090e14140ac8d17073233ac9c780cd1b2a1cbc3e9886b108e07841c48cc0840f079c10c87270c7a1c6428292c90092055c008815903ae197c103924703261fa2103c65f03ae1c9c31e87190a0a4b2402484871036081c8ec941683cf055c6c080111ac6079c615831f18fa0eec3d18847118e056468b839925450c7e0ab8d63117a0dc20f3c1571b02358c0088219063e31f466080b703ce33aa1b8c80b1b29079e66083bb02b2345c1aa81e6863f08647a98d95077a360400881591a2e33ac66083db016e2f441a981e798b6231c44882d52659055e10c801103ce08ac0448371048208dc6308c11021608641d881f31ab6186c7a98d670fa600446a984f72606340c8c080ad264204641d881f326be19043eb940702ae197c22c81a9194e348c66c83b5014a0e8416b82a512820c7c2fb41e7874a08648b38381072e0dec31e87270fd2042c00885050e324ddc96480ad0092491c0c9865f03ce20346178c8119de18841fc948e83cf30446308cd90c42079c1fcd2bd05f9064e24391d903250e9640a83f918c200446a983a5194d0fe645e83f79012359a1f0c5b719790f6e10c8641076207543eb932103e6197c0918459230209a48ce83d9814a250499443d7908e1e8a1eac1bd0dce460496892e3014a13ba1d2c4d319b10e26448839907720a94179941e840f0ec40ea87d7040d04163b081050a4d0dd61b88bd10476358a1b8c241047a2ee21b5d2571f450b0e6b3878f1a45096e16b834b2451094e1208235185508661298d6504b600441298d6506e231fc11482c304320dd4616836b1b0616442e985d709290dd65c382c286e3094c45e825a86d7094c6b2839d19da0ee400887a326ee211c1e688c71a7a0c861a783d286270e8c0f342c384a6093e1278d9284a7204412942958ba63a4a129c29504a600441618b871822087445e8c608587094c973831318220eac008821904a633643e88d5327c602d442e850b26ee22f439f8f89079a318469180cd064a0a8c27a8d490bae0bec48c8d5b08d64fdc41a876b1ed60b0c7a84313970e094e4088252800f001c18942b1980a30ba13bd2bd26a1094e4078d628433094ca58821880470ac4101878b10de453c011889d118a1cb413b42b187760d340a1820310de21b48a7889d115e2314190425b9016365a129c2b117a600446b2823b1b0633b41dc8253185a0e743d18847118e096a1b4c0b505450ac640882b0863705f435880fd212109b63ed91bc80330064136431380321a0a003c019000d0ac61588bb885f315048d542f79106455443442d18b762212010c02107c10ac6129821905a20ac2175c48309810b460088c11045e4f8c42e914f05a231841758d671c6e3362175ccd9019a0f14101814326ee0f3469142d1917a0a52162c2a50a550ace03f9420856352c46a942a3a28e20e214ac8031acd0a069438ed92121094e5c3821881430eb405042198432364c1298d63100e22f46ca4277a74e0b4210cc24f04a622f410c425f9a761e9c95f802a84ab1e0c83b424b849637ca129c0112446094c6c98d6304aa33ac5e881591a2e0d4c1cf8c7d077603341e988c5229e080c9bc84ae84ab358c6c988071b29094e407824f902a359210cc8051026359a0edc1430ed1004610c825503b6093c5b792a712a6004457c845716d608e45a541db84aa2d2c12f8b6b04a6076c5b7425f9696204c5b6425584322c345a5821f15f208b45c38b6a814318d441b9143008a0f2c13b80a12125004699080112301094e4018b6c843308641298b4b10222db412a8af925c21d44991425596962c841298b2d27f608644088b6d0c66459c8c78b5f0e1e00ca129cb6f049f200c5b68c6f04332dac40a8b4a840f097c12941db88ae20445b6413d89c20862054c6590a3a18e43eb87e9231e1de41bd838104ba1c243ff40558d860ffa00cc055003202a44049377151d02a640a8054807718e406187e88033015440a838b07120dec02a8809101e2a3c54583cf079a27c452d8a2d00320dc42d5863914fa1fb48c792fb0e7e1dcc731803a8033006402a82210c8e) (ReplayFast.packedGroup 6 0x201c5e442c5864a1a041928315171e2efc57182a50a1631bc5de83a90e2e0b142bf888f16f2453c03a92ad17090c5640883250cfe2e1c1928683064a18cc4058b81062a00cc1aa870f23222ea2192c325176a20446378bc8864b0dcc34683730fa21a545c78ae307520a94162888f117a4ddc5c283cd019a0c945d5469590220dce1b98c6f17790dce1b98c6f17390dce45e837318de2e4a1b9c3b9170e31bc5bf837326fe055c1a78e2317610dce5758b8d16fe0dcc3d1468d90222e5a341c80b17b11a065cb880b173d19fe4058b948c8b0ee41a382d714c615821eacbbb0c8a2f1c5748159174e2eec1cc8b9b07720d541e988c7108e09c45be88c5229e0f545c58f530cdd0f5695683d517ad19963328bd48cdf202c5eb466590222eea322c81117a918a65bc8bb702262e8a2d2c52d1aa10aae2e082ab07aa191209dd2e10e4619040b583b103aa1f641e681db02750aae11385a50555183e40a8cfe8b5b205468f42ab8b8222f4113807b0cc618a40bd86450c1e16b42fc82aa8c8b089c2834629a6f2170230ac81518b9183e40a8d528a0f2054283426d84da2e0a304c5e7105117e60a3814518a9076e0b581db04a31a1412845f78f2e04fc08085568bd317a45fe8111183d17a6086810f1a1d094639d82508b83089c4b5459b8e1e3da22bec35307320f4a1eac3b10c8205ac39f8f890cba0f522b0c39b0dd1089e40a822684db043449d4227844e22f41364417901e357a136c22700f6198c0ab8add0b5a09b49bb83cd02f60f6c155cfe3122e0fda136c07b02ae16b430e850106ea13bc27b80fa8277094439d857d03fa0404136929d02760aaa1fbc27f06c63f721edc147028a3142159c80f182908ce1e387f6844f01ec24a8233044e0acc11e9398856719142ce85c125c21c8c38793290c82075430e866310124e6c27b80b70cda248447784a30906197c8ec8101031e0acc23184171a9d089e1fb8227047a0f6a1fbc07b092a08cc99486630b3617041fb8145264246048e1923724763f8a1f4c1470f2239aa119c3e9046608f499343e980f6187440483f70c8616b42b0884712420fa433645db8f5e4faa125c6e104950b4e169941e8bab0f2c0aac7d70c824d7c0aa932082d303540b445bf8ea24b822ded35f24664c822d8c39b073a2faa2d2c233047a2bd2054c63926ca02a22cec809102a32b22cdc8090b33205463345618ac2305a2cac815182d163e3eb86570a86476430b81db031e1074302457f9bba02e439a457b901e327a2bcc1d10f7a4cfa2bac1d1267e0e9c3de418182e6021c0c0456d97e62bfc05c8b26891f17042de85b71781003e28e8e230e7e195c20a93c9271a123c89f800e81f708ac07d410783b2041a168c76f05a1116609184588acf0754a1244cd874613322adc7db10a1015e31a805686530d1c19441178456045a2a3c3a70d8912063108da4837b0ec40de416f8fae075ca12848d0cae05cc4f980d702dd003e246800e80f7205403d42e782d60ebc0ed80f70bfa1fac3918101049a1d92131c76b181d01ee131850704c601ec27b8374801f105432b83110b8e01bc00782e70b290fae32b848084c7098c4b5807b04c60fa627b939883b70ebc07b87ec80f720541f4807b0a8e33545cb8c410c3a08fc7118ccb0782076a1f4c81507d6515c2a3807b07d2198c280828b078a388c0ed84c3901e349a1f5c54707d6156c4048d590c3a198c26180fb273515866ee8cac8ab7388c1f583c50a8e0fa42b08d1f0b82050c2ad87688ac30fac2a383e908d215820edc5c103b515862e0861d1c460f1432387690cda050c490884705c50fae03d854f04c7151c13143e986e21514131ce230cc6098a003c3eb07d2001a2adc621291a0c1c6064559917a0a2a18ac3b917022f2c9bf8b94847f202466f407b917a151c331935500f64e6a0b7c6410fae1474077816f089a08fc18a42e385c630022abc3af0ef61faa2a8c10f1a01151e40a85468a9f2024633454795ba151c40488bd16a1151e56e823d117a15164048bbe80f7202403d42b38b7e153c15944958cc60a2a03dc815092a151405b86630a8e098c6948bbf09860d4403d80c71e863cec7a083630a1224442f1407b816e4ca4970870f0a9e03d4159807b1a9e105428486ff08f611fc2a484068a9f1874420884511de248c25185ef0cd9151e331828b09de22f426985008a8b205466a896b176a170433188bd18ba098ca2b80fa892b2e3c6518c890b82187407d8809186e22f4656446392424d0449142639f121e5439f8e6326ee0dec32b816b03fa040427e81bd0fd650043bd86c30d6e142413f83630272178c81d90431f46125421f82628157085c1c380ab1c55115e231803d807a115a2a1c6570a6e2e6229fc041013504ce0b9879f026505be3ee816e8a774c4c0a544fb87b213ea29cc80f10122f6229bc7d70c724bea298c7d911e914be28e8dac8a571a248bf451f8cae4ebc3cf93d68a1b147428c850d01351466021803f0ab11436034806d1d69020632b8080810f05b404340fb8c8e03ec17e4375902a0dd2283c80f1aad14064078c6489fb05ac126809f0e7638d227dc5cf1c7913ce1b18f7489df203c66e44dd901e341a266c2d7021a506a261c5c1177d13066908d1f07ce347225cc6571f121cfc2c084b0896f063c20e84b08967187c3108c148963))) (q (q (ReplayFast.packedGroup 6 0x4e3c0fa441786ea105c11586de882f22f41ba87d90a02191c9bb8f8926f20ed4277878b0df6453c48f88150986186c27c85b5082e155c04085b709a6141a2abc2190aae179c07d44c38a024de440a84c30e7e0e5c6e782188bcf179c30f86a512d91bae44688c48d1f0e64347422d8dd608b41158b288dd72c0c1208c40844f31445ee825b18bd01ee03d8bb9044e354a19ec37d0679151640a85448aa318a437085508dd31e343c88d288dcb20246b046e1821a044460744dd902a137236fc8bd0a011b7648f8921229e211c8d482e289f72e8c27d8b9681bf0e648c09321015a042406f46db994a0d2c690461b902a428a27dcb8f06962eaa13bc52509f5088611082768b6b186c2da42c38fe60b0a25fc3bb097d0b1631282c485672054159400f8a12003a100d1af04011b6631393ea8daf1924909418187960602247c48f11b11ac631b86b0878b0eec1e242098ac60822155c18305551b5611c8cc88bb70bb42ed45c185da0822226c1830b81089e2488226872f195c1cb42078cae11320ecc39d040d03fe0ec80fe810b1f6c042406180c211ea362c6430c8e31822f9c8ef11fa17ca35ac6b5186e08ac58c46b5845a1ad2298c53102ad0f161e483c519bd1afe28286f089374464871849b1ebd0d2e0e9814f06950e360b2838c85c70b8c68f45f58ada2d921a5c3bf05ae190c1a585ab0f221a3419685f526011aee3c6879118111ade9aa815685730b5c1a582b88d6b090458046b183b2148427646afa806300213bc27723c11a966b2814f1a4d0f862d583e08d3f012480946958ea21faa2adc2ed0ab50dc640a8370840318fc04582008c071a7c24045ef886244122edc13115ba156a276c7d90cba13b22adc8150ab5161e39f84e88ab7156c1048131170a203c4048bbd177e24440bf8bb70a5a2eaa2adc209047204c440a855b0556158c9c2866309660a2a2adc55b078a244c435884705564e142c385ef122621ac47e8379056652042ed45ef9abe303c1d585ee8b0f156c155880f0c7e4e141e28d5f06f21e2c1d681d50cc60a2c29687b9098650fc94c91c502124a740fb455b8d4a0aaa104c157102a156c10482390b0e180c0ed85b709a60dd2301c59d09a64e622c3c50703b625aa2adc8150262140440481db18cd082640a8209101e4e146b244b38e7e4ddc32e81cf09621fe41e6855b0c050826357823902621a542c388150cc64e1414583c50c8e12cc15985b70a0a005c39f8f8926ee0b3c0658795070e03e4104871f0eaa21ac12688470d724e84a494587a70a198c14586590fb218fc0ea80170e7e3e242c384b08d5f04c4352d3850a03205428046a38a0a4b2234acadd258e4cea11cc2390d4516d62da84f90cd908e6407869502621abc11c822d044233749818bf48473310462482390d491abe09886b10d5e13bc48888151012336466b8cdf0a5a05fc66546b189de076c11f46af902a3102352d30317b51a5634a86a3902a331a34ac695270a13be40a84ee8d2b205434a469fa3164d4234acb97044e3352098c8bd026208fe40a823e826322f40988693902a202468445ef8d26105a098c8bd026116de4078caa8aaf16aca3b42c38f1a0b0a098c69f102a04c224fc791168504c69cc88090d4618843318cad26a202cc34a8863108e1c3c479892105160ebc8b389110fd6463c2ab896b1ac21dd40c784f70b6e04c424080cb0bde234c24f850907ce353a351c66305164c0c1b64257929e1d9c12b469f902a1a7c40485c1177d1a7e9c284948d3b18f40c9856e8d3316ac0ab42579cb6471c12b4695854a151a244c3bb0911029e0eb87d9079e032446a8953014e4a9a346c2d7077e507c45643fb81f20fea25fc22507a5122611289a884eb0f2c13a43fb897e46ec1fd848882074de469240a7814e040a341c749019119be8398ed1033e3eba304cf0928da10cc77d45f7809a100a150ce0f054117ae07e92068603060c18044fd801204d21b2c2d706c911ae1e4878d06f10f8e393816b22ce00ec1bd873b0ff61b6c3aa42eb8b72352a12fc62708d60f8c28b80ad11f60bac45d425182d6235406486e1007504fe0b58251027d06ae08681ab0bd609b2038c25f09fa1e9c0388d408bd7182442a44fd8f4e4f6c015438982860d441e843018b660c7a0f2c3b707360f4c46381d1021a0b5c0f242b987c644dc33742ad908e524c0f085eb07110796451884703ca078418083050bd60ad415682b882a31fb48c786bd02a113161ac84c486cb0d4c8b9857c85cf0d9484242d5a80646c473d425d838a16140e640df81be0a94453889505aa0af2054c16b015213f412e824d0ee651d209fc16b0076030c391813f0201092e0eb8953079e2354064922d0495076e16782e682ff05ac0ed817f0f3a17da337c3a327b919961d188870ede4e42235c8871f320f8a22ac455230a221a22ac1130ede037a054c5c90a3a02a209fc13f05d10c9628b85a708a90b1628b846a80a71994162866f064a22f45c380528cdf1994162866f117a31bc1d4466f98de204433746818f1e0f9c85b467f8c4645c2337cbbd171a08a45754211875e0842332c66517760b141068ae904d2488c4a9866e8aff09f427543d7874e15fa1eac3d7118d0c965df8c6f06490ea6405881117b10dce3ba8100864b200c5de43158202463a162c3d5058a2ed41928bcb18de) (ReplayFast.packedGroup 6 0x1c0428035000e01ec6788f530e250216176808480f72e1c03d40858c6a19540ea92b923024d7c03a932925964b8203dc035000e02140e7894700f6001a0e7c03507724dec7a992a712a634fc0a080cb0f22233c458889d01921cb49268cc2810b00d40038d6900f71f5c3209321257246049af807b2651001e0038811010905463c6849e829b200c6b04085970e0212081c035268d021600387df051600d4003876d19b6318c5a68ca9054a253c6aa80851aba159496e4085806a2d3466d80cd05aa040a003cb87006a0534042800719e200d41d88641188e08a44058dcf19e60544668414d806a02145c38b2e81bf0ee4114915123c102165c38035000e0ee41cc808516e205346414085800e021401a80df021630fc63a932925c202dc3b3870f265a224c47f803525724c840e78c7881bf0ee41cc814c810b00d40038b7302d600d499492e10d7a1d9c59183b10c820bb40ea92b92302037c3c2929b167e0f34042419d901633d20a6c22923c2453c46292a2813b202c5ba4007800e52c401a8007021635a202bc89105a5001e01a819d05da001c6b48b4f0c6a0a5401a8d691aae357c02b850b1a9a0a0427a83e70f0611f48734007a57231bc01a93210212460405686490fa62a046318d55169a336c6ae81d30792033428b862326524b8451c87670e1e027465483a1054a034415e82db05b2223c449914f113222ec47f820b249a121429e814d0e62001a0cec035033a08246b492e71ad90826085819c83ef033416a419d806a0bb40ce8d6918ca2d3c66e8d6d1aae18d406686531c5a19e42e985d724a6357c3c18d4d05020b541f38d271f1e0f3426a92ae833b00d499492e10d7a0bb48c08a39014a067495c864103aa19745cc41cf821219fa0cecc6f1ad5064e06182e882bb17747d5414f890e48ba098c3572765045e32f81d70d7e0bc434e40fb8cae064a044c56702ad00d640a8035026203ec044854e81f7205407d815d011200d462585db022e4c0c99d4117806a08e40ae8089189603ec0ed81571222317c28b8b05270a185427b817f18a21e441fc86c5082219b4189891f120a15ac204811726524b8461b819d0e1e02dc32e8462822f022497e40fb82ba1404044c0890b3a00d407d8089022e053c9c2896b09a608e20a7c089006a1a4a08bc089092903ee9cc808981f600d411c814f0456073c9c2891103b605fc2e085db0112049417f80ad03ee045a044c22b011207de27b85ad102a1692044d47d05fa453c48f822b0c8e0224336822107c1073e01a8239029e0bf4435884701f6073c269935103ee042c40a8bf883ef00d430741cf806a2054648414f81f6053c9c2891103b605fc2e085db0d3207dc0e7866b102a14b45a441cf829e24445ae9303039d07de40a8b3a839f191c0fc933b0cda205436e414f806a205459940fb86ea08ac01a84dd0c8e1704104823905fa21b441080fb0cce13dc283865d0e7e3e242599379090e12c40e7878b06124a7c20481bb0ae6513431f814f0a2e0acc113857a81f70dd401a823905fa453c48f84dd041208ac2ad864701f60acc09283ad045a02b490d81f70c3218fc336850709a60f82116c11706e903ee1ba803504720bf48a7891f09ba170432380fa82bb00d4098407b8232075c32f81a908b205740528940806b01ec116823704820db401a823d0a71090611b81d5045a01ec176866327320a2c120822b0c824ca49708a392572460435e8785014a476432f854e846f08b403d823727310db608583808697516c65142ab868e1a3a11fc63d06e108b603d823f00f616741d0866305160aac152822d02164b84226896b0e1e1c8c27b861d016e134c15e88971186209425180f10906032c2a288090cc601ec1459329076219040ea87d705da16642a1865f233a07cc4a0422d80f61674155834b0c424cfc42e914f05fa08b41b68381889a15121b8c65f0d7e064a116c2ab00f616741a580b3054a188499f885d229e0bf42a3870f06e225ac27b822d01962024331807b051616649a7838100f62054694825b0dc90e0632f863905e2463a1b8c07b06db2024331828b22ce0e0431e84db0d7e064c32f859886970db4406859486272174423914f12420bf463b866c85631aec15842e3854a2232155c07b273108b68a38312844f08849a89447199d07f6152857882f301a40bc40fb8b561202044d47d01f6168c61084d317d901ee45e9379102a0dc4176807b160a2cec0fe8add01124cec116918114724ae4320932925c202949a981010d6a1d741a5853083fb205403d8b0516760dc40b58dcf02ae4ddc23482cf06f62bc40fe825b169101ee40a8371044e08b49bb837b19960aac8b3815700f611a40548bf504b6335a155cc411b9e332a113c37102d60bb432e8f89044e2b7499d9329037a4ae49a9422786e24ddc1bd91670e7e2054155815700f611a40548397291a089c22f861101f50aae1b8937706f6459c1558f890f160ed439f881502d60bb432184170df613ec435884709de07f437382e3024e13e417f84f126fa13a2171cdcf05c513e609382ff015a045a277c56328ba523436d80fb27e613dc0a785ac882f190c62e8c370b5613dc30e83a1054a02dc301866d17ba248496092e086e322f420b837106ea08f415585010c8e13bc37d886b108e227c15984c38c7e4ddc243850506f6)) (q (ReplayFast.packedGroup 6 0x15c0f4886b0c5a18ac27c84f70d7e4d3ca6192ad0a0d1a960ac869fa80e0dba162c05b04120bb40d3c32d02c607da0c8c3450306198c1ac8357095a0b8434f82ff0bb605648169221031a06640d381d504120f2c6bf93550322151c27b86d70c46241c47e82c5215a13e43b387d70d251a7e0c193790cc5097608d934d269609740a583851d851a76189881109dd1a6626386168d2f20441f0469390360ec43839180806b00d49ff468f806a207a029c03500a501c601a8070851300d41444267806a099a340c035271119fe01a94128cdb00d4642466b806a4732333c0352775198e01a869682b300d40ac4659806a4bda28dc0350a35191e01a8d3a8c8700d45c54621806a2e4230fc035167d187601a8b2e8c3700d46474615806a311a308c0351735183e01a8cf08c0700d46c245e7806a30c22edc0351699170601a8b6089ff00d427f45b7806a362a2dac03519a116b601a8c068b5700d467d45a5806a34da2d1c0351a5d167601a8d248b3300d469f4597806a35022cac0351ae9163e01a8b668b1b00d463c457b806a2f3a2bcc0351ab9159601a8ce88ab700d46c64557806a363a2a7c0351aed151e01a8d628a8b00d4635453d806a2f9229cc03518e914c601a8c588a3300d46274507806a318a280c035161d13ee01a8bba89f300d46b444f7806a3552277c0351a95137601a8c9489ab00d468844d3806a2ce2261c035174d12d601a8d12896700d468b44ad806a3412251c0351a31127e01a8d1a892b00d45d74485806a2f5a241c03516f9120601a8bd488eb00d45e14463806a2c8a22fc0351939116601a8cc2889b00d461f441f806a32da20bc0351951104601a8cbe87f300d45f743e1806a304a1ecc03518650f2601a8c1a874b00d46114397806a2ffa1cac03518510e3601a8afa870300d45744375806a2dc21b8c03517ed0db601a8cea865b00d466d4319806a320a189c0351af10bfe01a8d6a85fb00d46c342f7806a3662178c03519e50bae01a8cc485d300d46bd42e7806a2d5a16ec0351a190b6e01a8cb085b30e9c1ca4023869a050c1dd80cd00450b5660a80b51aad0ace4058c3484432c4c5f3823518cd07be32981ef0cf507d601a8b4f1ad2088c10e8bbd046e30520f7c5df0c5e19e20e6c3570355072e40b925e83933b6402682f6836700d403a8d6882cb100494380431d45049e1ce919f0f49048e01a8cdb046a2fda08cc035180e08d46924107806a50d2070c06d084102f601a8762814b00d461982351ad5023632785cd1c65016e11b8025804a0a74012800702ae0b5404680a5051600d471193bb053600d4a09878320923bac11687530441009602d8299011a001c0ab8025014b049c56d92dd0b923a0c05e869e804b0b54145800702ae36bc2618035000e055c070811905aa016c0468783282636bc32c87d91f121cfc9bb837b070e041c09181b3014a07d42fe8597071a009498384d105663c8c6a540a583aa07b491b9231018a107c052858c820f001c0ab81c7228607bc0b2859324624f32070c05b000e055c6d781c109723e2439f93770b020dec8a181ef26fa4f3205ed3b5038e489405e83d8811b0b54145800702ae36bc39f839680b70b54003815701c2072c04681cd00b5023631d81270a3a4b742e4851908ea0e940e481650631016e16a828b006a0b54a0987830396038400381571c464eec86690491292024c04682d90cb206fc0dc805b080218fc083922480b7433485a805b08521d3485e85811c69072e04c80e185aa001c0ab81cb0b92173c07081cd9b5e0a2a070c28b006a504c3c18e23277643348248eeb045a252421b80ed01c242f486284d11f15072e01a82d5000e055c0e581cd02ce049c9dd87832826433416cc7c921910b56003815726524b8435e92b902a6460432081d5021628e413480a50b1d0b4e01a93bc857b00d41758d5c85670acc15e8f1b088a3c3215ec44b088e446a159cf152252112488a4295896a4a1a083c4ad020e0c6212bc03504ae352a140c035284d095e01a8d5d1ad634943408d54848300d40ad8d4a847b00d41aa93f484734e0c2b0415b806a202c6bd41198232056c0e342378c6a001c74b8156845b00d45a6881116e108ae01a93b0844f00d44088c82844303b486241d3a6f20a2a003cb87000d067601a92c71aaa32a4152825680f700d4641828903a607da003c035000e01ec36a930305b901ee03d819d04171f7c14541f3806a20445a6419d800e01ec0ce93030515067601a93f503ed01ee45e800700f606743ef807b0515067601a81f703e6021601a93f480f7001c0429379006a067401a81f700f607ce0f9803502b208a49818c8283e74c0c5b8407b806a2ce467d8c4f277601ec3c882e701bd06760ce83ad0412082c0ac822903e631e2105c035235e2d9a104c0352611067601a9204810b4de40ce8811010906760039379010a00d40ce4163806a32a45a68d05054a1dac0b141f7806a35a49818d04833b06740e793031906074e1148b70839f00d40ac8b0f0a5a2cfa0cec03519f6313c03d852c810b00d46318b4d03ee349203dc035287a2ce2003cb87006a001c03d8cda800f001c03dc81100f5001e03d87df051600d400382ed26f64a9c4a98d250282032c9dd83bf05ae1e4419688b1113a0324396924d195101ee003807b010a337445e819c810b) (q (ReplayFast.packedGroup 6 0x24c01289f302e6046c2f1851f0a0a0a2c393811d836212ea08dc09302de04cc14540f98e4a12dc07c40d5902213ea049c8bd0416035404985e7022e0e92049c0ab004a046c049822f022e014a08dc0d501560254012865b03ae046c059845909ba188420f87d70c7a121c8d6814f0822145409093a48237035404a80250cb6075c08d845909ba188420f87d70c7a0e8c0868487235a053c0f081290821046e012811b00a6045c240411b823a046a094c5150243218447f82d0823b025408b84a3074e04340f08847118e4d5408b8599055613e208dc3a701aa025426a88bd021a0bf40f08847118e4d5427b84650b4a316a06bc0b5016e0fe206ac0d5012a035c9aa85aa81af02541cb80250922014c055822f09ba377442388c7117a127c1e1870b0959035606a80d726aa124405580c7004a014c11783a30c16217405a81d101cf167419684171b7e0b8a06bc3e101ab00942488053015608ec9aa833101aa16b41b888bd07b21f4c1fc80c70c8a02dc6dd40d5847602d412940ab917a4e6a04ac8bd011d024e2f3822f0901023e9cd808f004a196c0eb8159205a039c09781a9029604ac10b848d01560e2c0f686170b1242543a68604811f4e6c0128159205a4c841454087a35e0832028c6d506e24e942b24025810e17342e78daf004a0902017d30300b500960b08093004a00bc025828f0389009604385cd0b92173c6d7934b06f6023c04a80d5012600bc06b8025051615bc063805128d21faa089c025020e1c0c09180a502320b5c1f08579082e1f4c36e40d7833a0704026804501ae0a2a017c0870b9a17242e78daf269a4d2c1bd808f012a03540128093070a06740b0814b26260704145802f0ade487c06bc6951d3e40ec81f843d1d89024e9a58385269a021c0b08093037e14ea04ac0870b9a36bc9cd408fa6960dec9a693551b5e021c2e481610cb6023c268809501aa4d4c9dc859f0bfa148c18a40d5a6960dec1c2934d02360ce40a54095810e36bc2e6828a811f36bc04385cd0516021c2e6808f26060092047c0870b9e17240eb823f00aa075c11f808f26960e2c1c3934d26aa36bc04385cd033a173c2e4816101aa10742bb84e1064624e43f293330eaa03dc149829d0536095c06387031e7640ec7ee902b203200ac762946b01290356047934b06f6058432d859f0bfa183429184e50e7a0c52047d34b06f64d349aa8daf010e173c2e481d70a564ee4988811b03fe4c0c11f814b04ba0ffc0e1830b018e04a2043c0870cf6021c9a6816109a24dd42fe8e96810f36bc374934d01aa035c043935502261c0c256859d05ae023a089d34b070a4d340e3816126261b92047c5db004a0f84256819d02420a2c2bc81170cca02d427b4087a69a035c06a86e9004a0ed4043812126aa09da043c3b50dd200941f084ad269a071c06a819d023a058432d852f04ee15e41e58087022606dc04782bd1f6d0ed69a683b50dda157237bc80b05e11bb61da86f726990ed637480251b5e1a3a0e3c6e9004a36bc0b080d501ae1bb49aa934b038e0ed40908703065a176c17f84ad07c216742bc87d305ae1b7420b47038e0608d49cd4703804a1c0640583d88ddb035c06a86e9004a36bc0b09355038e048438082768abb1ba46d7819d023a058432d86ed0a5f4a3c75a852f0aba491426884e128011c0634786f79b5e1ba406a80d702421bc60ce86ed90160e74178849f0aae0ee442f46e98dd205849a681ff038d1ba69a6811b0dcb024c0a544a182b24e6a08ecdaf02c2128408e46df87b21e8c17e4277895a0f842ce825b0af104760b0934d01aa052c292827726ea10749aa8703259e0472017c02f05150476381811d0a564ba22d2c4f709aa0d1c2d246dd8746074415280b3081a217444346db82b212b236bc609085e3c42304c5eb0bde11142168efe8bdf112422385ee8bd71824a36844b086a43f21eec5fd25f109662a585ea8327064c12c87ad07b91b167f386c51da1114e2c0845327391b160c38fae8d773f940c38fac8d23045434846b58bf2050c639419384b2064c21e84251dfd064e779843121b1027e0c9809e805f4554200915b005d1a962ff92cc864f0c9c8b74253873a094a34fc10f098909b6725868c835706ac2f2826c8ccf18cc71842c385861ba46b345f1873a08c4a5945a784620e7471c457b828608941558329118a17c4a2a43f987f22fa4637881117e10b1607a914503c10a8e059821d0545037606e8ed11e8e036c7c042838c624b2212ac56d0166309a11ed2230bb608941c042018b4e15ea0fbc5dd0602069e33f8254833b015c9bc80570cc6199c176819d0bb6056445e94c3034e08220cec6670cc6015c1a7861f02b208a408c8531000e36bc0ab405780ae06741a781e99016165a0cec05703220d140ce805307020d5426182e102b2488c1068d7f0401067602b823d27360d140ac869f02cf0b840038125075a46bc9818157254224a40b3833f0506071202bc2ff0bb6064427d834500ae199c17681e9065a0b140ce81f6858b0a2c2ed841707c202cc17f81e9075e045c06382c502364d349a5814b070a0ce2162c2ff0b3a1e3c3d3854702b20b1427785af1ece24442ec42c581323aa407685091ec507a62ed815905da530c40181f680af064427d85db05fe0b1435284ad065a0f1c1f081d10fa6176c20b80b3054a) (ReplayFast.packedGroup 6 0x19ac0ac80b109ba06749bf8680816322f434081e90f46211c46382aa812702b40ac802502ae001c45e859d09ee12b41f082ff05ae07441d180930fa60f0c42e840d082e0a9419640998f4e3d52040c0ad006a120427c808109460a2411480bd01620c62040c4f90b320bb402d85e7017a020418c880b09f20bb402d80bd0bce096c2ad82ab118e211c3d18603013218dc30382f68133143c04c93c08103166412d855b1b9e202c127851b0b320aac4638081108e1e8c30140b1800e08aa056c375015300d41c0802f033a187c056858f1222134c16b939b0bb60e3405481570f2205c4280868304a102b61c685db0c3e02c43b3939b02d602b473084d301ee4f4c0e740ad82d60e34a618daf02ae02b415c84d28163118c2ed838d033a187c1db84db0b8207b422a84d3075e1fac38e937f29864e6c056c3af03b6092a01ac0c1006a02ac280403583fe030401a80ad030602c42ce85071ea60bfc06d84ad02b2021c10485bb26424d7c3c7811f007a052c3d385dd1f29036e2838f53082e0cb42ce82ff0f1e060c176836306921f4c01e81570f4e051c13640b181620d4c11d815903060d8c08582691ee902c611d81590a323d4c13840ad83fe03040c1902d02b202c405683970a3213742d5834d076e4dfc08b84d4815b02c40c1902d015a16b422f80b30662094a056c0b1015a0fe429e811706a6060c81680c7038e36fc6dd8212815b060c81680b10556232442c88c7108e0edc1a981e504a6043409387a3015a104420f872726c204c406d40b1830640b40ac859d082e0f8425683a103a202cc08681e110ba218445280e7099a031c3b384da80af0b4c2834035819607fc060818300ae40b40ac866306c608f405881391f4600d428c8953020508f60c18663205a05641b18df91bfa032c06d807f1d8a0a1c815823d082e137422f861b06620a041e982c10dd508f60c1902d0cc605641b18dfd04d616741f084ad065a0efc16b83a7021a08f2135c1830cc640b40ac83631bf237f4135851912a609c2135c331042616b40598252842719140f2837081b70f2427782670b46079416d40b184263b1406d80e31e7602c481f4213884614a406586ff05220a1c821901920561aa436786f5061e24bc823918d0e9a11c4a33903b07e6031a0f5c05d22ae0702081c4ad072e12d4335812680af4ca43b3826b1ea6032c0c1932100ae040c0f58159235e08ec2bc82ff0b3a1e3c2dd803d0f4e470c865410380ae4c840c183630426055c08187a7238616cc8654213a6be196c19985bd042509c601e807084d711342838531244219641cd932102b204241b2851884af035c0f6841e83ff13e40608319117a07fa11ec1d101660a949d6422b807a093a060c1f9030608f412b8143018213e4144834d09460d8c6fe8329045503060a1818303f208f406084a100ae060c1fb836324e2021412e868f14724c84009919a84bb060c0ee810d06d5021604284ac8183050c0c180c104ba176a060c16b03f208f40ac83f702f64d247c493770e7e0b3c2c9837b279a030212ec18303f208f430e81cf0af6134a0e7c91103b6163c0e7815684af060c0fc823d0b3a187c2cc815904ae165c1b1861f02b216ac1cc835303f2060c2da80cd01be3dd43239473286e11a409a94190b59095e405859c83ef00f40ab416383a20e640b1417582ea4c920b1c0b3055905263b6904120921534135409382b209c425640198126006431d857909f2176c145832d117a488c02d82ed02c5024e00c863b09f2176c0ac84ad00b613ec049859d06920d8c13540938bb6056400c863b00b613ec0ac828b1c4607da00cc01903a6167201bd02d22ba0dba00cc31d09f20f841d581d10c321f442ed819d05160cb41df82570a8e097431b84f70126141ca6184bd019a056442e886110ce12b48a788ab114a25447c482d7111a1db437d820322d650743c5832b060a0aa415385ed029200dc3568759003109762bc829304ba0dba149c15904ed09761f092a71b5e050427d902d07a1095e14588bd0bb6141ca618dcf0db5059e1ae816684ab17ac30485ef0dae3bf2126c6b50bf234d211fc18b1d6108563448a04840f18c424387b283ff202c17b41ed838e170405c838c838f02dc05983a4838b09542fa41c18da620ca0decd57100635620dbc0d7069602cc60641b18aa21b845fc418190222bf2069c3ff28d2034a0b9c62f25f505be60b88031829058698c815390224c6a0a7c811168d04ce7e381971e0904b6285922b24c104ae85890b908563b9a094c34d06a616aa090c11b065a0f1c17f411b877a0ee417840ff88ea0b741a984ee807b00f40eb85590a6e123451c8092807b22f401e40f98bc6123c86440618fb21834245824d040d00f6145803d0126025401285bc807b024c08d8509082a03e4145840700c20484049828b0c820ec43eb80950cb6075c01e814b0a4a1294103848b26524ee41e580ff03010486049811b0a121054145864107620fac10a938c8237024c14586410156009407c8053033a025432d81d70bc6123c120932925c201fc9a981530e4606f42a182bf25ca05cc22b83631dd103e604981d70c7e046c07c812d023b1f643eb828a8237121c28e853709da0a2a07cc093012a009408d83630c7e067432d81d70bc6123c720814f0a46181c243828b0a0a03e408e411b890e))))) (q (q (q (ReplayFast.packedGroup 6 0x75c0adcb7701a2054e582821b15e1052e0a58c1681ff03fc019414b821e358209dc583015104c6319808e808f011c49a883b095246b2097c22f03ba0564017812f0a320564256819d07761b5406f80cd097e12cc462914f255a080c24f81431c4616aa097c22f02b212b40ee802f06b20214953814107a212d44088017027e128a095c1830361049e3b5876d1a2904260a88010810f021c0ac410382062dd44058b4e8207200c4088b5081ff04ac5728ee3086242ba07dc497093903de24a8347098503c623f8255006502a623d81930065028e3ef85d5002d023e3ef8017011e01bc0ac824900de056404780a326be0832051c3cb0cbe085c0b484a6811f028ca03808e814701bc0ac93032985023e3ef801681030f9c019406f8152023c078939b0bb6023c05482e1010207543ec83cd014601bc18688110d260dd2037c5db00de0202051c5db0102028c037d32100dd028e04081f306ea3d4c0f983750102023c097810901520f340ea83ad25320e040ce85db0a0209241dd943f2302055c051879f02e903c60b3808081cf15cc2f68570811f08b43ef8017045a020402d813b273500ce019808f0fe605840198c6f09dd036ea079410811f353c019853326ed00ce019808f25ce03fa019c08f006603dc11b8053101603ec06d80f106b222f463491b31886040c9708c390e1e0e6c15280b72416158206dc0f1011e00cc07b823700a60d6440581030776039c07d81571fae453c4628c5b19163f5c437889d011e194c1dd8103019a008c06f80db06ce4edc44440e780a60d64405810301ce339c6b988111afa32cc1cd80b70ac2232c44a859b25c1039e081808f08d2039c09340f1811e00cc07b823700a60d644058b5b165622f458380f1166a0e642bd848901b6388c0ab40f1811e00cc07b823710162d6c45e8b07020620445ac91af08d204ec5aa81570a5a036a019c0f11fda03c459583b9011e2d4c0ee81030c662c6c019937f0e1e0d548c783af166903c6405813101b6052c0ad813101b60e744058103011e1e8c0788847118e054c0e383b907a60d641aa8053178a03ec0bf8c4c838f202c0478ce7188604fc5e28e230bbd056e0ad80f1038e054e0a98811117a31b20e3ce99011d056e09880db1016052e9bc8d7282630e7408183b7069e0f4c46388470f4604c44088d708263202c1ce8103076e0d3c0a583d3118e211c3d18d73011e04c44a2414b869e040c67087a3108e231c9d58c8a82630d3c1db839d0206023c1e988c7108e1e8c09880530ba635bc5778cae8263202c1ce8103076e0d3c1e988c7108e1e8c6b9808f004622f463441279022339208fd4b100a5040e4a488bd01ff202c07d408f85ce03fc4a48235020603dc003805b0a9e36bc04740ff848203fc089c811002d03fe71182e7023e056402d811301fe11d4091c5e108b6410208fc26705ce03dc16d815b10220c4c00b813f03b21652089c15b0226016c23a8363023e15147118157098a138c34e411f8226016c953833511a9044e173815902064c0c34e410388ea08ec17340fb85d203ec6378d7c81f720446a7403381ee2d1458d8b5300662caa078c7a3108e231c1ce8229077603c419080da81e303c49bc880b19cd03c63d18847118e218c422885d229e02d41ce8229077603348f080f107a6055c278819d06b2388c02981610b9a24fa07bc0f7183a31bc1e440f79022302a073ce230046036e68e80db01ee2cf411d8235175a039c60140f7901634cc64c839b01ee300c0738f53175a10142348c53091234b207bc5a30c66326466682a522c603dc695937f07ae33f467c40f78b46202c69985110b464c8c06d40e7846e168a06dc8111a610346112823115d902c613082b510f624dc3d840ad90220cb2055c20b002d0206040838d0bb602ac008939b102208b4056817f027e134c192858e81574e6c71180a9845a1f7c05440818156530a037c81106e900d601a81f280b34a9c0378952806b05643ef85592445005e01a80ad0102005c029938500b101c6405848480b3014c02c810b0905016627d849509860d1c0e8823506c637f431086450c2100be01784ad073a0e5a017c39907460f82012c395046a15e200bc081004a005c0178116805b0bc40b182ea802f020401280ad01b6056402d85050e4e18f426d86bf0722005c07d8070804b009404080ad01b602c4040937706f602b40ce873f006a056402d80c70132095c7a4829b051e0a641428f451e6e3a7479c86cb00b200b4224844b08863d047a18f3d23d61a52058c035015a0094068836100b60dbc03880c704ae0a6c1478299050a3d1479b8e9d1e720164367802d0892112c7a08f430e9a039c2e48f491e5209dc16480b0805b00b493d92f281cf14242688f3f086e0902068c025010202b406880db805e0dba068c19d02b2016c04c40b182b21bc41b84099818e095c79d40938a0e12b41f094490af1009604080ad117a00940ab80070126029408c8793018e02c406b80d106c20262068c02502ae001c05880d70246031c08c88bd014a1e4c1e187d30cbe041c16b80db068a1e9c0898dcb101618e41f0841707460a9434680d102821c3c253837b231d036e0128157000e02c406b80c7023222f405287930133067404c40b189ee08d41d24093815a00940ab8007117a024c05887008183202c2ab40b1917a) (ReplayFast.packedGroup 6 0x4de440894c3024a024c2ce41a785561f7c07c88bd040217740d3410581f2176412582ab0fbe22f40d3800726f2530c0928104834f071c12481a68127530c049424b81f2092a113c309253e1cac24384b10c7e06ea100c30104020c7a07cc0f91c46005a07cc8bd01f2089c138c06f04e2071a113c12501f10646113850681f3388c45e80f901aa016c082c811298609da07cc8bd0fbe19fc3c183490322060c711836301f2142486285630e7e105414290d3217a23dc3688104869306440c1922109264122153c349054d0dae01a84f8861b0c341854367845e08ec60643658c5e026c35085c50a190d761ae904e86c306e44cb91e2847b0d848708eef047a43521b0c36104d6085c87d43619df6084478342a786c243920c9c193054d0d8687f82171e150d76765821720b50d36804906903163c2a1a5cec704564132011c02319450d261a4820b04563bd21a4d0db04a63c021a3c2030562389489343399d8e094476743379d4212647804335866a419c35d822b0b06417a19ac19703163f247cd822b0b063f12199c25320a50cc680382531ff50cae4018b4e8653085c800428185024404786821721cd0c4e88c82531e310bde12882671e150b7628b80810ed60cda160cf0504ce437a159c2b321da082487842b384ce09ac89342b184a6093c8764281850243741158ef68503094c140423f90220aca0b6c2411d95054e3628153032e061475f4153847e3e72098c2b11d95034688990ff294e4022020c2c11e3100de12f85e88033006401b863105ee014c07a80d10c5e04c40a986711c460b741ad80411522059c14b816d062e38fc189404186b616042c1806d25da026c992804106f64a8216ec1e10206097c16e4153806e142c19440d1a6aa034207ac0370c620bdc029801901ea4d545bb815281eb03d401b863105ee014c31781311c460cac712825520a219c4827810304be06f2195ce2301ea00dc31882f700a618bc098832b0ce209548288a91020601fc766432ba6aa388c01b863105ee014c31781310cf6040c03f832b1d8e059c14c85810b060a1c19f432b88024a1c54882dba8e6518a07ac0370c6204c407a8d571006388c6ac40f5806e18bc00c863105b60bdc029813101022d246af807f27c602d407a43298cf600da18ac81106290c86401814a86330d6c14b831682db0bdc01b862f003204c42fd85fd051a20f41ad829702da167c71f8038862b202c6c84313a5420dec14691b885ef4c5401bc0190bf601bc01b812482cf0bdc0b390530416417a0b3c251044a413200cc63f0c6a059c029813100de049411d8018861f197c01b806e815b02b4307430d821a04ba185c30b0b5a4de4347430b863a1a5c00b42e7a18242c410990b881ef03dc17384fa860b04bc1cb42f7a0b6413c109906685db524483342e9823e12120bac17500dd0b9e07b859d069212b2171c3a90cf90b7603f8eca85b7303c0408c0c85ab0f841928578800f001c0ab42d19df2082c78242cfa1d2440c10b8f0e8563419c133904e85033c0c1058f0c83db0dcc0f6427186de01ee03d805a81bf214c06f41278f221e340938d4284db0b0c11a82b080030a04000827082ff1b3435388e312620a22082d1e704d9037e03c833e8047107c58e880b19760b3c06f8c8d117a30ec01193791935037e029841f163a202c65d86530fb220440bf8cb90c66106464680df1876371c08240df883e08dc2d880df1d2e32d2167c23b046a014c11b83f882ff204465c880b19760d3c1aa8c9b02fe324a164cf1b223608ac88542bf8a260afa160cf0909323a9215ecc5f057a2e241ac880b18f60b045c3858c8583163462283b916160b045f1839d25ce0f4c1ea8c70857b0af4585858d046e2f8c1648c710f46211c4638c3d058231142b0834f26f2315a164c58d10164b9c63d42c19616163411a823b17c608dc5c442bf8b9624fa15ec80b18f50ab630a848906d90aae9bc8016812b45941384033810200cc04a88e684c7303c0408c1504c618942d085170a6a23ec4018c17120a22f49bc86af17b9041695380c911aa254c082921884b30964128826120c9096682881ff209d071610e81028327064c0e28b0a8327087412c4083810608d40c942a9832608a45f042a7981e2f8c1148af68527089410990e684b308d462f40f584be218c42280f48497096412585b68513108c37a4285884613fa140c42307dd09c6211840e84db108c2054033889e00ca135c4410065099e221803284c310fc019425f89ea00ca12cc5b9006509562e1803284a710f40194251887600ca127c4470065092e2d78032848310dc019423d886a00ca116c433006508ae2188032844b10bc019421b885a00ca10bc42b0065084e21480328423109c019420b884a00ca104c44b0065080e224803283ff111401941698ada05a20f9c21b0711070616a8b4e825704ac31440d1847603420b0c18302c1017602e81c0836b06d412c41058b1604120f6c667011d07a6108808e83cb074412f41e1901620446c441d98d7217da0e7c01509f904a621c803281ef04a407b41c780de09240ac41c595ee087c5a441b195fe087c5a8419398ba0874606412582b201ba03fc07f0065025631185f280f705d404a8125212e023c1768019102201ea04ac08f000e025410c4175811e05642ac836e82d3071465d416183aa)) (q (ReplayFast.packedGroup 6 0x14a40168085002e022c185803d004e0c34022c07f007f0a647574027804e011401f804d00960144284807f1d3a3b1c76080b501661acc1f8824480a300fc02282da807b00b4042830d002e022c0ce8fa3007a011401f8f3b1d8a01fc0748509207d00f60168087002e022c0ce8085061a3e8c0e792571fba00f4028805902ae051402b405986220092028c07f1c8500f60ce8017011600b40438085061a3e8c09a80250d62026200bc02d010e02140ce8051002e0d8c3ef803d05164a9c3508059061640b412e830480b3024c02880170fbe00b401e828b254e1cfc90e805902fa03f402d8952812700b4028803d033a005c3ef808706c60a2c95386a1010a116c2f0807f249e3ba202dc02d010e014400b87df007a4a7c922830906c60a2c012863b0cc2075c02d86ff0a1218ec330891d0e7e1394306949b0abe11b4150402d804a00b48d7817480b713640dd402d805a024c283805b011612b4185819d082e02cc053801706be3cec39981a10659029e18580b3033a1f44316876d100646549b682ff10c621849bc8895114a167418182d707820abc2ba4093805a016c02880170fbe0ecc40180a705fd00b6060802d26f2044a016c05b012600bc185819d02360f4c46288c7229e0b4c01692ad0ded03060288112812708ec11a808500b60c2a043c08700490216042864300a222f42428017100e13ea042c0c100a6024c04283e301aa1202060c485101613ea05fc06f0116056402d80bd804a4c8432083b1017a1c9c2b785550d4502f601291810c820ec43eb806f0116014c13492e3246e12342b387ed25c225bc1bb87790ee616fc080818f09d24f7c22b894304b201fc76740bb829a357a05cc1e10379020e0568083055102de127821b02523bb2056cb4710162d9445e8b09010a01bc0a7932316c502ae8c492ee811b2c640568b190156004405d83f901722c7c0468adf0462169c4058b271c462c5c0a1825b160202dc58a408d811a01ba05dcb19015600444058469164d02e643a806e81572c6405580ad90222c92055c0ab015a2c5205bc3cf03d102b61d7806f0c66202c593816b06822c040429322815701bc1aa80ad15be08dc1fc80ab162e0ae43c882d7163e05c46e38b00815b2044592806f015a02dc05c8b1707620bbc4058b2681730edc1f440b7916621c47eb880b160222f459340ad8b660d541fc80ab04622c5c3c88147035502ae1fc806f06aa02ac56f85b3021a08c44058195164e2c04197878b058e06aa055c06f178a2c0410f881110160c945928b27027e2c7a052c7a7021200aa051cb6315fa02e4592408b80de0dbc138808a80f7142c2828053010a07e428480a32786029403d86f7065901ee0378223010a142427880cd00f63ca43268751052206b417540a58a12028c28294228147142c037850500a6088c284807f014602940fc850b00de141402982230a1201fc9be8eab0b7e033405640a58a160094037850500a6088c284807f1b4613c48c080ad019a01ec755864b09960222051c12500a601bc1868eaf01b6095c74e40858a16021204ac06906c9023e0ad8052810b07e4284806f020a021410e830b235e022e02d8248810b01bc278808506164de400b87df015a0334151836901150216047806f02b2142408281f900b6021406686d50c2202b41a98399060e0ab2042c08f00de056402d83bb0a12041403784f10a0a014c03f80f3010a2492047c06f02b2142408284f1011e0cb402d80cd09f601fc03d80f3010b192c41f8157229e11a4042408f861601bc2789379065a005c06683690a0a13da045c505083d02160fc8249038e1f6410282190112388c26580f709e501ee03f8223017501c68d880e680cb019404a4051a6f201bc0ce805100e20bfc11d82eb051601ec387872705fa02dc11c82f080f70a2c970830b00a201bc03882ff0476049424f81210afa231c42381dd022e1b7a038c051030601bc1e5808f061640b4097935502ae19242d9878d056e0732028c071051600944888085101613ec028835f02420cb41878417054a01bc0128051061602cc0e883a10fa601ec44d88471122507c17982d880f7105c012806f00a20c2c0af87d307964d3c06586bf059613dc31581fc80e30a2c03780251222067417482ff05d6014418580a5024200b43454051a35e016a016c02d093d00d62eb811e804b00d4012809301090096012807100a203e405182d50d6d009607c805107960094049820d02aa0a2a038c0f900a200940eb806f00e2083411d8053011618fc243865f0a0a09d436080bf07ea0e0c33481f080e30094049807100f60144012803501f20444051813926aa055c2d4815c814703e4049808f81460a2a03dc0930181014604980aa804b009401a805b01f2024c042805105aa07da028c093006a01bc02d802f004a02140ce812106160f4c463884700a24e940b18410804b00d4037805b01f2024c01280a50fa601bc02d830b046a041c20b830f02320f0c16b86dd065900d60378035024a023c05e80931006029201ac08f00de01ec1b5806f024a01ec047823b006a120207cc0f904e2049207cc0f9005e530c185806f033a069c049866d07a6231c4238085274a03020d3c093095a15e428382ff274a193442e914f0df60cb207cc0930516016c99082f51471024e45e80f905561f7c10c81a7000e) (q (ReplayFast.packedGroup 6 0x3f4077c18d03320672062c299216e06340cc819a808b000c12a81830086011404d806920160a6412a90cb031a00aa022c003008a014454840458056021c022854b018a000c0cc80ef044a03f614c90be81df0a6486340c59f8e08947e6404d83aa423496a80c4808b000c8f88043010e478c022808b15210116015854b0f7e3f640c290148007021c12a815f008a000c160821304823be2022c0451e0a080c88140038056000c2a4854b026609043df8f26800700ac0018f05032e3f1c04592ba800709cc001883b052a00ac1208ea91dba0ad407e804d1d6603bc0ef83f881fb022c200408784aa060c895910d010e3c7410b822b21ea447403d802b0316065c8088fd5036a152c02680fd052a24f2043c02b032a40445288fd50332021a0cac02b031a021e14c90ce809f021c78b804f033d021e0ca802f222e094c87780871c49067e78b8ef9025200bc7874195834a00aa027c19524961ae471281d9126a0024024820f012e250c02781a1033e093c6f091a71f99068602780970d72083c6db8edd1d524bec8d384d71e1e3c943a7869b0005065612a8194833b40145288fc683373ffc5288fc0832b065414e8f16832b441c10b90ef03b23f440cb802a83230b3c16882530456437a016c02d0c2d05ae117816e8213001c084940702d5063e0c7810921f244e41289124831f063c82b417582ea0644128820b2215064686e822521e5063e836825120f905760ae8fc882ff08947fd417d9652204459841799d763adc1288ebc82eb446c149910082e7440c88e821321d105c61b380ac82bf3c5c8958241220d05767e182131f7905560ae8154816f08f405b823d02be3bc41058efc82d71e340ac410984da0422043c099012e021a0afc23d0456094c86b415982b20884114821d182d05760af81ff02b9057e0af821b025243620afc15f21c5058e0fa8c6482bf084487e415d82aa08b413090d482b71af4454415983622c4a0aac15521c2435c11290ea82ab055487d8213222105561058251220900061418000829f464c000414d8636000204ac095000105260e58000806b00d40004143857e000209fd201000104d60b98000825f081c000412d825a0002092d21100010286050800082471a94000412187ba000208fc1ef000104760e4800082370d0c000407580ea000208cd1a30001045e2a98000809f013c000401d803a0002089cc6f000104462c88000821b0bec00041078cea0002082c9b500010406991800081f3266400040f7a5ce0002079ce93000103be848800081d3498400040dda116000206dd1db000103663c4800081ab21a400040cd8c9e0002060c5c5000102fe2e98000817b174400040b18b9a0002053c5cb000102663288000812f18bc00040938bae0002048c6550001022e2818000811319e400040878cee0002042c673000101ee338800080df18d4000405f8c66000202dc6310001016633d800080af39140004051a9620002025c05100963c3c1288f1c8097099c129911c801b000424385030ca218c4006804b00b23a2c88e8e8d049e015c89540598002121c28186510c6208241018e75222e39dc02bc11505f25292025c00107ca140c7878f1d03fe012a006c001090e140c318800d07fa015c7878f1d1b6e36e40ff82070d223c5a02bc001090e140c31880571d1644747468207049e1a4489540578002121c28186310412080c73a91171cee1a441034051a1ea3be410190e88097000424386510c6236dc6dc8ef91e2e0be497a4045844a0904787403f9106000201ec66f0336065c789402f8a160002016c0010c024982013cb870001009692f80008037139c00040179ff24004109900680030004037400f92860024925400b84163ae2000c001005a021c1b1802f03a50006013800b002e009408e803d012200042b18089001e123414580ef26410006013803d0122025c0008025001618ec0ea802d002e022c042819d02ae05147ee81792476006c2909321211a0a2c27680c4807b00b400b808b010a06740918027004a002c31d802d007a195c286403d833a0474013800b03aa00b400b808b010e00942d0803d207e097c22e84d5017e508c3018149211900f60ce811d004e002c0168017011600fc0124001833a0474013800b005a005c0458085004a000412a90410bc200f481f803f8ac618ec0ea8089109e123426484cb207a411c7ba86d100be104c47286f300ba40ac03593c7057500f600581d5002e009412f845d0a71000600b8027005a022c042819d004a14a437f9043007a055c2d9904108c211b481e903b0d9a05fc35382892306000201ec6ff0a12005c005802d0116021c0ce80250b8e1f1c3dd80590b2611dc9218555264100be005802d002e02f2013c02d010a009c017807f0dfe005c00580bf03aa0094145873f0cba3e240079379044e1d52017c017005a002c05f808b010e067476281d306c5009e00b802d001602fc03d8190801700b400b808b010e0214185802f061a00f40058027007e0114432946309e2142414d828f0ea21d3403f82c51d9e3b0406e8ed3016a02c2022c02d010e002c042801701160c3401e8027286e04d201fc2990079009e02285091f5200fc07180e91eda491c796400b805a0214186830b002e022c012852900160024013804b0a12025c7d48eaf01c603647b6404b804a) (ReplayFast.packedGroup 6 0x5dc00580c72456093437e806080e700bc02c80b9000e00147c485810115002605c8005005e01cc0418009027a0322004c02f000a02e402980730106002402c800726f23e244298581049a01f2004c0070e7e3e243aa8059214a0024229408381064a9c00385870e7e51cc85287548107001c0548587117a4f0a039c007117a016408f80dd1c4649c420091e30275015602a8169100e06da02bc05f02490156051805501ae02cc61240558146035c65c404780be03ac8c74035800a014c01a8104808320445d84031992e06ba003d3790062029c7c48309000e010428480f702021caa020c6ff019d00c62848058800b00bc00240298502520c010c2c9004209041128f0c80433c0c1019100800b001402c400f824238f2003c21526f24a7a002c0b1012602640178005024600a40588093000a00bc091800f01d2014408980070041003e01780991f121cfc37390f6800f060c049815f081202c410c802f0062001c05f85a10212012c37387a70842501c03980830326056446985170c92202c396856b04c620840e2895504663102002c05101fe00bc0108031012602fc054946900aa3b64943800f000a01041128203008e0cdc0564041801e015c02080d31d49015e076822b015a12647ad4005817e024c0178031015220ec0588007000a015c1768f5f056a0fe202bc0310126015c12087bf1e19015e3df9100804300c40588007012602fc0c1802f004200f40288e25007f00fc06a4021832a00bc02b894304fa014401780570132395ca3180ad00421d1409184ea807b00f41ae4031805e044c049803101c2014400a40318062038606f88531f11037e39f812c8063044c05881c302ae06fc04980bf00a203f401880df28a2090c070811502ce04240b94115a8a2038407fc74b0259037e1488316806302fc02880fd022602c40e181570372001c0498783006203fc06f8247031e1f0409390c6806302fc089878300a203f40e1809310a604b43a5803081ff3fcc3e087b9224900c601887c102e903ae1bd933481cb02a407f87c10f721bf414088a90321038e0f6814e807f00fc115820320bd015e09880570671035682d816d20cd034603680cba78e035200bc01701a2032c7fb40db8086106a005c00b1ff20ca475d400b801608ac1298ff681a309441059002819705fc00b40c781321392062c0c502b9022e01285de80fb05e4198826704063fe2005c00b1d6d01ee170807926164f5202ec0f700a5015e0988203066501260b08da0808f08940758ea0807f3b3c1128ec8806300c4173403d8696082c1298ec8806300c41058251217500c68598225215d00b603780888023016c044400f805e004400782a7004a3894a418049007d009604b80e8802300bc00780111e023c2c1128f1880230044101822b2211004688c824121fd003e0178011001e0bdc1894011805e003c1f28011004a017c0378097005a3c2c0948f131da200c412f80e51d5a09f40b880b100a500c6768800f1e1604a478986ab1d7e00c4756827d09c2160471a81028063032c0fd919d057a0204056402d801e00942ff83e500220264135825322261aac1a68053016200a63a5857e802b02e412f81028023016c351400f806200a4008800f00ae022c00084870132016c17c81150309003e014800f00233a1472e86b9041d003e017800f005a4394158802921e21aac01e8025005a439401490f104fa3e3407189430012005415886ab1ffa093c30c805f00de025c82a81a903f62c440568011057a2bb41d582dc807b02c40998052801f02640168029006200f400781351db2389488c824f068e0cd40af400f8062119c00780972232185c1278541224d00f649a802d0052136426b803d00f2119c0079119049e449c2a492bb21423e5c89990ab226a3f4c02e915907d900f62ff802d0052107406d94a701824aec0af8e251fa6061c806402d805200c477a8f191b661ae401683ff0806025c004894325f6030426380da805b1ae46d98031007e04bc02492e90a82015a014c03100523bd46d9802d1e2607fc785803d1e42022c02a8099098e46fa01ec02d0f863c4a016c02d0b0600f495d815302bd00f601685771b6600c4097402d9b6600c40c580791dc236cc01889352576119c76d8eb1012e15242a0809906463c8430b8ead07da135c43b81eb1e3d00a6018820300f600a401e804700f2014449a92bb08ce025c2a48541005a3f2c0c3807c805b0264263802c80fb080c1048409006239c485380052242034419183ed0dc63e4443b911f22ae137a023c0290b06014495d8152807b01ec0148203041200c473e9113008e131c04581351db200f2023ce7d00620264263808b08ce24cc01ec03d1f9d00a61018209032a444c02380792152134404584cf1f26014c896800709be222c93b8029018e3d92023c209040606548898e7d0062033402380970a3a1a62023c0cd0062011c84f82951eca1344045811d1f2601547e7802900fa44ba0cac05102bd062e0c28541025d061601f812f00924ba4344868503ce149a0afc053017e02c4233407b8dde0acc10190e500f603a2099cffd20aa062c77a40fd88da2a42069c0eb01590316062822504a23eea062cfc504163efa057c72712220ebc069408784aa441c001802b015e3f1c0998199053e42fa001c0450006021c01580c50426)))) (q (q (ReplayFast.packedGroup 6 0x204418a81af1869009e405800e80430014089805301ee0b8a006c00f02260014006881115d5003604c800f069e0c74089802f000a00a410c81470f220124052823100420214018800d004e177a006c09900921e9c0178005017a46bc0098363217e3fd43558077012a012c006814c806301244058afe804316cc0378097004100a6007834f022600bc002802901f203dc0378059015a12ac047818102fa0e4c04640298226040a007c113001e040c007802f005203745a48113169e001457180f900de016457884ab075607cc23940298226003c5a78005005e00a4401811f16a100a60078113000e00a2007c113000a006c00782e28037328400d400f8132044c018800f005e02ec019c097011100c604c831d022600bc3c782c301ba35842dd811700fe1ed4044806f00b6052ca3f8d59002a00ca00dc02f000a03e400380f700de016408f84ab011e00ac2c080de801f16ec2948351063a044c017803902ae00ec0159311001e1dac824907720da029c228807f20c23b54112829f20f9003e089802f0072055c01d85bb06a235b41e1801b182a010c0a0803100fe029c0074043821e215a01dc113005e08bc111803b182a06cc0b1403b900600bc60b807518cd00e604c831d0ac61e9c015822f005a05ba014c32b16a1009e04c8035000e044c11d8102804700142ef4021847e17c44058b68800700bc0a440018006000471187c10f721f2c1a28005005e001c06e827f03b6008c1ac835101f6008400494870982097c87190e71c7e43a2011c001000a0172010c0010006033425c81048003000c002802100020ba2010c803000600bc00280210002015c5de402186b2202c00282e880170b7c36c4003800a00bc00587cb0f821f340018113000a1ee41a287a705c6008c1ac8357100635946838021004e058c632801708d6004c0868d5e804f2d3c6b280910796028460a822f004e00746af86d9021e189c655890310ce5262013c01300fe01ec77f9105008647c4885402185c22d3c6b28005246a1bfc009807f002e0f2c6bf807b1e064bb418c401782c631940a280710d8d000e0178005068a000c02f801700a64e1439384db0216459c13f804706fa0dec174833b0fa6202c13d8b7917722e8c32481e5176e030c8a085490231005e3e587b900061f0400b891b0042008a00bc00504fe038c37c80168007000c002802700a60b8c08880070bbd009e00187cd0f821ee41a2835906a20d5c013891b0046200c6838d651abe192466e83c70052028484c8c1502820112014c16306f23192013c005297e348c00388d507b6177c0bd900a80073e24002800300a60d64004802f0f9a1ee43e580231006009c5a7801300fe097c88e9103048e3c3a001c00500063e2417140039f120d5c1a88359000a1f343e087b90f960d1401194bf10062d3c683802700fe00a437c912b2272000c78e854901a100a600982e5005e0fec014833f2372527c1e5910706c23c12014c013005e001413c8079278e021c0c840278dfe02f4895402186ae0d641a28021270a136c08591671a062fe41be837b06fe0cf4324833b028209ec0228d010ef2027c39c87208043005c37f80130042091c077802a804301f4027401780be00bc0158183031a06640d1808920223f5478e809125090006011880306a20d640c187cb000209fc693805f02864e1448880e3029e00bc05784c11a3e1be4871825f01f50006066802310060d5c1ac802f0002046c6834001805e045c1a287c106b200a43d080e3004e1e6401780dd019a03d404285810b0a0004a2f802080030d6401487a101c60d143e08027019a00bc07a80850b0a160406e87cb02ea005c072815b0312031414392ef000209bc91b80b90076126a014c7cd0f721f2c01480a70dfe44aa014c02f019a0d6407a808880470d5c1a883591a52342401180cd005e022408b801880430084017817510760a1c01c4027805e037406686ff1c7e03d404285810b0a009c14b828d0071009e07282650051008e1ac83571a121f046b38023120e23f40268d610db2009c60b404d922235b4026810280470d641a883571a121f343e087b90f96359c694802300aa05141668c6680ab359c07380130dfe4044807875b0486018c36480651fdd008e0178d670282039c00980611ac245bc2f2864b18ce01d460b814b16a208bc36c8055120635b44339385267e078c01140559ace0504017804d01ce004c0308d6122de192c6338075182e08bc9df404d805e241c487884710e6013460b807518ce088c1e28912809b08bc8ca8cac808b0c9c36c4043805e010a01dc03b0029010e0aa80051fc1004e0ab800500e610240178013004a177c14e8154807700bc00293c30b0d004e0398067008600ec002802f0136102454894ad027e184c0099095012e0264079854b009900ee204807300ce11bc0028053152200bc02194ad0b0e100c10a80450ad21b0c3438685013601a40359095012e12bc72b80f30a96025c002803b053251e419f827f02a2015479a406780e6102401780050132496403394ad0086032a039c051000a1024041802f1fc201ca041c083004a3892041c409005e03c403ec005011501ce23c80b680c302f402c4049800a00bc005c007023d002605c88bd00e602e40028009005e161c0038053015a01fc9e19473286e0124925873f26f2) (ReplayFast.packedGroup 4 0xbc0108005000e4d540168b76800f0264017802d000600840068005175608bc60040039016204404c8003000e4de4089802f005a30d2001c099000e4de40108113073a08d40018035003a0464053821910160c54005869f0b4e1dac0a0801f190d000e04c8007004208d40ee802f000a008c06e8003010a041400c8053027209547d5803720c9000e003802326aa008411a800500a2000c00a802700da14fa013c051005e008c06e8015000a07740558021046a001c9aa805306b2000c2c18581053240fc7d1833d254200da00ac007005e4de40108235000a0144029807f022600547654003805e0374001803f1c4a00f2001c003000a4f0a011c02f0132022402c80970045001e0068113004e001c40588111a85009e0068113000a01040108113004e097c0288008804f008403f823b005e3b2c1ac8299207d00860068021004e204459d40278226009c089804902050086089800d16820084013ce23020500860898b4f00920272007c07f0102097c0b2904e801b0c74089800f001a008411d8027043201241c74027813200bc016802f00b2009c3c5800f001a008411d834f014e01fc7c48099022600bc044805b002a00bc765903f0f6a0a7c8334027805e003c006802104760d3c089802b004e0464053858100fe037c2d080dd073e)) (q (ReplayFast.packedGroup 3 0x36406085a100fe097c10c80131d5e355c3c680171f4e036c068400b800e0054004c099005e044c0068003000e006ca5f8005004a002c1ad80110002000c0898d5f0b7600243138007004200bc0028d57038204dc1ef800f1e76218437f80a711fe3d1410c87c52159002604c80070006044c0028105038204dc7a140018006006c0128321013200bc089800d0006001c010801b297e0014012800b06b60064044805b001204dc05a80011e750066003801582260034001801b297e0014005835b00023e8a005c13902561e0c23e8fb0800f0264017802d013200bc00880050042000c0038049022605ac02940078132) (q (ReplayFast.packedGroup 1 0x14089801b05c6000c00d811302de0264017811300060004003810f0066357a003c09902260084001801b000235b4003802f000a00247d4800b020e) (ReplayFast.packedGroup 0 0x4c802f005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32812 : (runProg 6 (evenMask 217) (s32812,get4 s32812 0) p32812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h60 h64 h72 h80 h84 h88 h103 h120 h124
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u84 Z1234 84) 88) 120)
  have u86 := (R u120 (R u88 (R u84 Z1240 84) 88) 120)
  have u96 := (R u120 (R u88 (R u84 Z1245 84) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32812 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3263,Z7362,(R u1 Z3 1)⟩,⟨Z742,Z4234,Z742,Z742⟩,⟨Z1760,(R Z5127 u96 96),Z1760,Z1760⟩,⟨(R u109 Z2316 109),(R Z6309 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z162 u20 20),Z3496,(R Z7479 u80 80),(R Z162 u20 20)⟩,⟨(R u84 Z1017 84),(R Z4533 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1870,Z5302,Z1870,Z1870⟩,⟨(R u49 Z2497 49),Z6648,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3712,Z7773,(R u65 Z441 65)⟩,⟨Z1328,(R (R Z4769 u72 72) u86 86),Z1328,Z1328⟩,⟨(R u103 Z2057 103),(R Z5601 u96 96),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u49 Z2682 49),Z6851,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z564,Z4050,Z564,Z564⟩,⟨(R u93 Z1487 93),Z4920,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2223,Z5802,Z2223,Z2223⟩,⟨(R Z2994 u124 124),(R Z7077 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3333,(R Z7405 u80 80),(R u65 Z31 65)⟩,⟨Z781,(R Z4362 u86 86),Z781,Z781⟩,⟨Z1815,Z5159,Z1815,Z1815⟩,⟨(R u45 Z2333 45),Z6360,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3553,Z7552,(R u65 Z221 65)⟩,⟨(R u84 Z1039 84),Z4594,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1947,(R (R Z5454 u86 86) u96 96),Z1947,Z1947⟩,⟨Z2522,Z6722,Z2522,Z2522⟩⟩,⟨⟨Z492,Z3759,Z7809,Z492⟩,⟨Z1368,(R (R Z4807 u72 72) u86 86),Z1368,Z1368⟩,⟨(R u109 Z2116 109),(R Z5656 u96 96),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2768,Z6875,Z2768,Z2768⟩⟩,⟨⟨Z581,Z4094,Z581,Z581⟩,⟨(R u29 Z1505 29),Z4979,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2242,(R Z5970 u80 80),Z2242,Z2242⟩,⟨Z3045,(R Z7189 u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3393,(R Z7437 u80 80),(R u65 Z64 65)⟩,⟨Z797,Z4422,Z797,Z797⟩,⟨Z1833,(R (R Z5224 u87 87) u96 96),Z1833,Z1833⟩,⟨(R u109 Z2365 109),Z6508,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3596,Z7706,(R (R Z294 u72 72) u86 86)⟩,⟨Z1160,Z4675,Z1160,Z1160⟩,⟨Z1974,(R Z5494 u86 86),Z1974,Z1974⟩,⟨(R u113 Z2555 113),(R Z6779 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z512,Z3854,Z512,Z512⟩,⟨Z1411,(R Z4847 u72 72),Z1411,Z1411⟩,⟨Z2164,Z5701,Z2164,Z2164⟩,⟨(R u103 Z2827 103),(R Z6938 u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z607,(R Z4146 u96 96),Z607,Z607⟩,⟨(R u29 Z1565 29),Z5014,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u60 Z2261 60),(R Z6044 u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7255,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3454,(R Z7458 u80 80),(R u1 Z102 1)⟩,⟨(R Z906 u20 20),Z4495,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1853,(R Z5262 u96 96),Z1853,Z1853⟩,⟨(R u109 Z2424 109),Z6564,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z358,Z3647,Z7741,Z358⟩,⟨(R u93 Z1281 93),(R Z4739 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2022 103),(R Z5542 u87 87),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2612 113),Z6813,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z545,(R (R Z3990 u72 72) u86 86),Z545,Z545⟩,⟨(R u84 Z1453 84),(R Z4871 u72 72),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2188,(R Z5737 u96 96),Z2188,Z2188⟩,⟨(R u113 Z2933 113),Z7013,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z692,Z4186,Z692,Z692⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5064,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2293 u124 124),Z6226,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u64 Z3169 64),(R Z7299 u80 80),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 (R u60 Z3270 60) 64),Z7372,(R u65 Z19 65)⟩,⟨Z748,Z4247,Z748,Z748⟩,⟨Z1765,Z5137,Z1765,Z1765⟩,⟨(R u109 Z2320 109),(R Z6316 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3503,(R Z7486 u80 80),(R Z166 u20 20)⟩,⟨(R u88 (R u84 Z1022 84) 88),(R Z4546 u96 96),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u109 Z1905 109),(R (R (R Z5420 u86 86) u87 87) u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2508 113),Z6664,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z459,Z3719,Z7782,Z459⟩,⟨Z1347,(R Z4775 u72 72),Z1347,Z1347⟩,⟨(R u120 (R u103 Z2062 103) 120),(R Z5607 u96 96),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u113 Z2719 113),Z6857,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z568,(R Z4062 u86 86),Z568,Z568⟩,⟨(R u93 Z1491 93),Z4930,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2230,Z5816,Z2230,Z2230⟩,⟨(R Z2998 u124 124),Z7087,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3341,(R Z7409 u80 80),(R u1 Z36 1)⟩,⟨Z785,(R Z4374 u87 87),Z785,Z785⟩,⟨Z1821,Z5173,Z1821,Z1821⟩,⟨(R u45 Z2337 45),Z6392,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3570,Z7613,(R u65 Z233 65)⟩,⟨(R u29 Z1057 29),Z4603,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1951,(R (R Z5459 u86 86) u96 96),Z1951,Z1951⟩,⟨(R u49 Z2526 49),Z6729,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z499,Z3767,Z7820,Z499⟩,⟨Z1381,(R (R (R Z4815 u72 72) u87 87) u96 96),Z1381,Z1381⟩,⟨Z2136,(R Z5662 u96 96),Z2136,Z2136⟩,⟨Z2777,(R Z6886 u80 80),Z2777,Z2777⟩⟩,⟨⟨Z585,Z4104,Z585,Z585⟩,⟨(R u29 Z1509 29),Z4990,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2246,Z5992,Z2246,Z2246⟩,⟨(R Z3049 u124 124),(R Z7194 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3399,(R Z7441 u80 80),(R u65 Z68 65)⟩,⟨Z803,Z4442,Z803,Z803⟩,⟨Z1837,(R Z5233 u87 87),Z1837,Z1837⟩,⟨(R u45 Z2394 45),Z6524,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),Z3616,Z7715,(R (R Z299 u72 72) u86 86)⟩,⟨Z1167,Z4691,Z1167,Z1167⟩,⟨(R u103 Z2006 103),(R Z5516 u87 87),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2575,(R Z6784 u80 80),Z2575,Z2575⟩⟩,⟨⟨Z524,Z3873,Z524,Z524⟩,⟨Z1416,(R (R Z4852 u72 72) u96 96),Z1416,Z1416⟩,⟨Z2176,(R Z5711 u96 96),Z2176,Z2176⟩,⟨(R u120 (R u88 Z2870 88) 120),(R Z6942 u80 80),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R Z614 u80 80),Z4151,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1569 29),Z5027,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2272,Z6089,Z2272,Z2272⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7266,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3460,(R Z7463 u80 80),(R u65 Z116 65)⟩,⟨(R Z934 u86 86),(R Z4514 u96 96),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1857,Z5268,Z1857,Z1857⟩,⟨Z2453,Z6589,Z2453,Z2453⟩⟩,⟨⟨Z366,Z3654,Z7746,Z366⟩,⟨(R u93 Z1293 93),(R Z4746 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2026 103),(R Z5567 u87 87),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u113 Z2616 113),Z6832,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z550,(R (R Z4007 u72 72) u96 96),Z550,Z550⟩,⟨(R u29 Z1471 29),(R Z4888 u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2209,(R Z5745 u96 96),Z2209,Z2209⟩,⟨Z2956,Z7029,Z2956,Z2956⟩⟩,⟨⟨Z696,Z4202,Z696,Z696⟩,⟨Z1729,(R (R Z5091 u86 86) u96 96),Z1729,Z1729⟩,⟨(R u45 Z2299 45),Z6256,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3205 u128 128),(R Z7305 u80 80),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 (R u60 Z3277 60) 64),Z7386,(R u65 Z23 65)⟩,⟨(R Z771 u80 80),(R Z4318 u86 86),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1789,(R Z5142 u96 96),Z1789,Z1789⟩,⟨(R u109 Z2324 109),(R Z6332 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3528,Z7531,(R u84 Z177 84)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R Z4552 u96 96),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1924,(R (R Z5432 u86 86) u96 96),Z1924,Z1924⟩,⟨(R u113 Z2512 113),Z6678,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z475,Z3733,Z7797,Z475⟩,⟨Z1354,(R Z4782 u72 72),Z1354,Z1354⟩,⟨(R u120 Z2070 120),Z5620,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2744,Z6863,Z2744,Z2744⟩⟩,⟨⟨Z573,Z4075,Z573,Z573⟩,⟨(R u93 Z1496 93),(R Z4961 u86 86),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2234,Z5852,Z2234,Z2234⟩,⟨(R u60 Z3009 60),Z7147,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3355,(R Z7416 u80 80),(R u1 Z40 1)⟩,⟨Z789,(R Z4394 u87 87),Z789,Z789⟩,⟨Z1825,Z5185,Z1825,Z1825⟩,⟨(R u109 Z2357 109),Z6424,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z257,Z3577,Z7689,Z257⟩,⟨Z1112,Z4618,Z1112,Z1112⟩,⟨Z1961,(R Z5468 u86 86),Z1961,Z1961⟩,⟨(R u49 Z2531 49),Z6759,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z503,Z3799,Z7825,Z503⟩,⟨Z1395,(R (R Z4824 u72 72) u87 87),Z1395,Z1395⟩,⟨Z2152,Z5670,Z2152,Z2152⟩,⟨Z2805,Z6914,Z2805,Z2805⟩⟩,⟨⟨Z593,Z4122,Z593,Z593⟩,⟨(R u93 Z1536 93),Z5000,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2251,Z6010,Z2251,Z2251⟩,⟨(R u60 Z3054 60),(R Z7199 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨Z87,Z3422,(R Z7446 u80 80),Z87⟩,⟨(R u113 (R u65 Z866 65) 113),Z4452,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1845,(R Z5247 u96 96),Z1845,Z1845⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6535,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z322 u39 39),Z3632,Z7725,(R Z322 u39 39)⟩,⟨(R Z1172 u24 24),Z4707,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2010 103),(R Z5527 u87 87),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u49 Z2587 49),(R Z6788 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z533,Z3879,Z533,Z533⟩,⟨(R u60 Z1423 60),(R (R Z4858 u72 72) u96 96),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2180,(R Z5718 u96 96),Z2180,Z2180⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6968,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4163,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u64 Z1625 64),Z5042,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2279,Z6150,Z2279,Z2279⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7276,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3465,(R Z7468 u80 80),(R u65 Z126 65)⟩,⟨(R Z957 u20 20),(R Z4519 u96 96),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1861,Z5278,Z1861,Z1861⟩,⟨Z2472,Z6612,Z2472,Z2472⟩⟩,⟨⟨(R Z377 u24 24),Z3674,Z7754,(R Z377 u24 24)⟩,⟨Z1310,(R (R Z4757 u72 72) u96 96),Z1310,Z1310⟩,⟨Z2030,(R Z5579 u87 87),Z2030,Z2030⟩,⟨(R u60 Z2636 60),Z6841,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z556,(R Z4014 u72 72),Z556,Z556⟩,⟨(R u29 Z1476 29),(R Z4896 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2213,Z5759,Z2213,Z2213⟩,⟨Z2965,(R Z7068 u80 80),Z2965,Z2965⟩⟩,⟨⟨(R Z719 u80 80),(R Z4211 u96 96),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1737,(R Z5100 u86 86),Z1737,Z1737⟩,⟨(R u45 Z2304 45),Z6284,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3209,Z7343,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3319,(R Z7400 u80 80),(R u65 Z27 65)⟩,⟨Z776,(R Z4334 u86 86),Z776,Z776⟩,⟨(R u103 Z1798 103),Z5150,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2329,(R Z6341 u80 80),Z2329,Z2329⟩⟩,⟨⟨(R u84 Z187 84),Z3536,Z7542,(R u84 Z187 84)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z4572,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1940,(R Z5444 u86 86),Z1940,Z1940⟩,⟨(R u113 Z2517 113),Z6684,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z486,Z3739,Z7803,Z486⟩,⟨Z1358,(R (R (R Z4802 u72 72) u86 86) u96 96),Z1358,Z1358⟩,⟨(R u45 Z2089 45),Z5645,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2755 u56 56),Z6869,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z577,Z4081,Z577,Z577⟩,⟨(R u29 Z1501 29),(R Z4969 u87 87),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2238,Z5868,Z2238,Z2238⟩,⟨Z3041,Z7165,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3375,(R Z7421 u80 80),(R u1 Z44 1)⟩,⟨Z793,(R Z4404 u87 87),Z793,Z793⟩,⟨Z1829,(R Z5212 u86 86),Z1829,Z1829⟩,⟨(R u109 Z2361 109),Z6444,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z267,Z3591,Z7697,Z267⟩,⟨(R Z1117 u24 24),Z4656,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1969,(R Z5479 u86 86),Z1969,Z1969⟩,⟨(R u113 Z2551 113),Z6770,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z508,Z3823,Z7840,Z508⟩,⟨Z1407,(R Z4833 u72 72),Z1407,Z1407⟩,⟨Z2159,Z5688,Z2159,Z2159⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z6933 u80 80),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z600,(R Z4131 u86 86),Z600,Z600⟩,⟨(R u29 Z1555 29),(R Z5006 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u60 Z2256 60),Z6024,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7245,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3434,(R Z7451 u80 80),(R u1 Z91 1)⟩,⟨Z883,(R Z4470 u96 96),Z883,Z883⟩,⟨Z1849,Z5253,Z1849,Z1849⟩,⟨(R u109 Z2420 109),Z6548,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3641,Z7735,(R (R Z347 u72 72) u87 87)⟩,⟨(R u29 Z1260 29),Z4732,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2016 103),(R (R Z5536 u87 87) u96 96),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u49 Z2591 49),Z6798,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z541,(R Z3978 u72 72),Z541,Z541⟩,⟨(R u60 Z1432 60),(R Z4866 u72 72),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2184,(R Z5724 u96 96),Z2184,Z2184⟩,⟨Z2916,Z6999,Z2916,Z2916⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4171,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5056,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2289 u124 124),Z6200,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7290,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3489,(R Z7472 u80 80),(R u65 Z130 65)⟩,⟨(R u84 Z970 84),(R Z4528 u96 96),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1866,Z5293,Z1866,Z1866⟩,⟨(R (R Z2485 u80 80) u128 128),Z6632,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u1 Z408 1),Z3691,Z7766,(R u1 Z408 1)⟩,⟨Z1321,(R Z4762 u72 72),Z1321,Z1321⟩,⟨Z2048,Z5588,Z2048,Z2048⟩,⟨(R u120 (R u84 Z2661 84) 120),Z6846,(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨Z560,(R Z4032 u72 72),Z560,Z560⟩,⟨(R u29 Z1483 29),(R Z4910 u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2218,Z5781,Z2218,Z2218⟩,⟨Z2989,(R Z7073 u80 80),Z2989,Z2989⟩⟩,⟨⟨Z724,Z4226,Z724,Z724⟩,⟨Z1753,(R Z5116 u96 96),Z1753,Z1753⟩,⟨(R u45 Z2312 45),(R Z6305 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3258 u128 128),Z7354,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 (R u60 Z3265 60) 64),Z7364,(R u1 Z4 1)⟩,⟨Z745,Z4235,Z745,Z745⟩,⟨Z1761,Z5128,Z1761,Z1761⟩,⟨(R u109 Z2317 109),(R Z6310 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z163,Z3498,(R Z7480 u80 80),Z163⟩,⟨(R u84 Z1018 84),(R Z4534 u96 96),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1871,Z5305,Z1871,Z1871⟩,⟨(R u49 Z2505 49),Z6654,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3715,Z7774,(R u65 Z446 65)⟩,⟨Z1329,(R (R Z4770 u72 72) u87 87),Z1329,Z1329⟩,⟨(R u103 Z2058 103),(R Z5602 u96 96),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u113 Z2708 113),Z6853,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z565,Z4051,Z565,Z565⟩,⟨(R u93 Z1488 93),Z4925,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2224,Z5805,Z2224,Z2224⟩,⟨(R Z2995 u124 124),(R Z7078 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3335,(R Z7406 u80 80),(R u65 Z32 65)⟩,⟨Z782,(R Z4363 u86 86),Z782,Z782⟩,⟨Z1818,Z5160,Z1818,Z1818⟩,⟨(R u45 Z2334 45),Z6370,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3564,Z7559,(R u65 Z226 65)⟩,⟨Z1042,Z4595,Z1042,Z1042⟩,⟨Z1948,(R (R Z5455 u86 86) u96 96),Z1948,Z1948⟩,⟨(R u49 Z2523 49),Z6723,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z496,Z3761,Z7810,Z496⟩,⟨Z1369,(R (R Z4808 u72 72) u86 86),Z1369,Z1369⟩,⟨(R u109 Z2121 109),(R Z5657 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2771 120),Z6876,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z582,Z4095,Z582,Z582⟩,⟨(R u29 Z1506 29),(R Z4980 u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2243,(R Z5972 u80 80),Z2243,Z2243⟩,⟨(R Z3046 u124 124),(R Z7191 u80 80),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3394,(R Z7438 u80 80),(R u65 Z65 65)⟩,⟨Z798,(R Z4426 u96 96),Z798,Z798⟩,⟨Z1834,(R Z5225 u87 87),Z1834,Z1834⟩,⟨(R u45 Z2383 45),Z6512,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3613,Z7707,(R Z295 u72 72)⟩,⟨Z1161,Z4676,Z1161,Z1161⟩,⟨Z1975,(R Z5501 u86 86),Z1975,Z1975⟩,⟨(R u113 Z2556 113),(R Z6780 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z518,Z3861,Z518,Z518⟩,⟨Z1412,(R Z4848 u72 72),Z1412,Z1412⟩,⟨Z2170,Z5707,Z2170,Z2170⟩,⟨(R u103 Z2830 103),(R Z6939 u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z611,(R Z4147 u96 96),Z611,Z611⟩,⟨(R u29 Z1566 29),Z5016,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u60 Z2262 60),Z6060,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3066 60),Z7257,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3455,(R Z7459 u80 80),(R u1 Z103 1)⟩,⟨(R Z907 u20 20),Z4496,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1854,(R Z5263 u96 96),Z1854,Z1854⟩,⟨Z2435,Z6576,Z2435,Z2435⟩⟩,⟨⟨Z360,Z3649,Z7742,Z360⟩,⟨(R u93 Z1286 93),(R (R Z4740 u72 72) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2023 103),(R Z5546 u87 87),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2613 113),Z6829,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z546,(R (R Z3994 u72 72) u87 87),Z546,Z546⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z4874 u72 72),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨Z2189,(R Z5738 u96 96),Z2189,Z2189⟩,⟨(R u113 Z2934 113),Z7014,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z693,Z4187,Z693,Z693⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5066,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2294 u124 124),Z6228,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3183,(R Z7300 u80 80),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 (R u60 Z3271 60) 64),Z7381,(R u65 Z20 65)⟩,⟨Z750,Z4250,Z750,Z750⟩,⟨(R Z1786 u39 39),(R Z5138 u96 96),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u109 Z2321 109),(R Z6321 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3505,Z7493,(R Z167 u20 20)⟩,⟨(R u84 Z1024 84),(R Z4547 u96 96),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5421 u86 86) u87 87),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2509 113),Z6666,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z466,Z3721,Z7784,Z466⟩,⟨Z1348,(R Z4777 u72 72),Z1348,Z1348⟩,⟨(R u120 (R u103 Z2064 103) 120),Z5610,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u113 Z2720 113),Z6858,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z570,Z4070,Z570,Z570⟩,⟨(R u93 Z1492 93),Z4932,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2231,Z5838,Z2231,Z2231⟩,⟨Z2999,Z7125,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3351,(R Z7412 u80 80),(R u1 Z37 1)⟩,⟨Z786,(R (R Z4378 u87 87) u96 96),Z786,Z786⟩,⟨Z1822,Z5178,Z1822,Z1822⟩,⟨(R u45 Z2338 45),Z6408,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z244,Z3572,Z7618,Z244⟩,⟨(R (R Z1091 u86 86) u87 87),Z4604,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1954,(R (R Z5462 u86 86) u96 96),Z1954,Z1954⟩,⟨(R u49 Z2527 49),(R Z6733 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z500,Z3773,Z7821,Z500⟩,⟨Z1382,(R (R Z4816 u72 72) u87 87),Z1382,Z1382⟩,⟨Z2138,Z5663,Z2138,Z2138⟩,⟨(R Z2785 u86 86),Z6896,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z588,Z4114,Z588,Z588⟩,⟨(R u29 Z1510 29),(R Z4991 u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u60 Z2248 60),Z5996,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3050 u124 124),(R Z7195 u80 80),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3410,(R Z7442 u80 80),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4443,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1838,(R Z5236 u96 96),Z1838,Z1838⟩,⟨(R u45 Z2395 45),Z6525,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z300,Z3617,Z7716,Z300⟩,⟨(R Z1169 u24 24),Z4702,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2007 103),(R (R Z5521 u87 87) u96 96),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u49 Z2576 49),(R Z6785 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z528,Z3875,Z528,Z528⟩,⟨(R u60 Z1417 60),(R (R Z4853 u72 72) u96 96),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2177,(R Z5712 u96 96),Z2177,Z2177⟩,⟨(R u120 (R u88 Z2873 88) 120),(R Z6943 u80 80),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R Z616 u80 80),Z4154,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1591 93),Z5028,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2273,Z6093,Z2273,Z2273⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7267,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3462,(R Z7464 u80 80),(R u65 Z117 65)⟩,⟨Z936,(R Z4515 u96 96),Z936,Z936⟩,⟨Z1858,Z5272,Z1858,Z1858⟩,⟨(R u64 Z2455 64),Z6596,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z368,Z3656,Z7748,Z368⟩,⟨Z1304,(R Z4749 u72 72),Z1304,Z1304⟩,⟨(R u103 Z2027 103),(R Z5572 u87 87),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u113 Z2617 113),Z6836,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z551,(R (R Z4008 u72 72) u96 96),Z551,Z551⟩,⟨(R u29 Z1472 29),(R Z4889 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2210,(R Z5746 u96 96),Z2210,Z2210⟩,⟨(R u60 Z2958 60),Z7031,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z714,Z4206,Z714,Z714⟩,⟨Z1730,(R Z5093 u86 86),Z1730,Z1730⟩,⟨(R u45 Z2300 45),Z6260,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3206 u128 128),Z7312,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3280 64),Z7390,(R u65 Z24 65)⟩,⟨(R Z772 u80 80),(R (R Z4326 u86 86) u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1791 u39 39),(R Z5143 u96 96),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u109 Z2325 109),(R Z6337 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3530,Z7539,(R u84 Z181 84)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z4555,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1931,(R Z5434 u86 86),Z1931,Z1931⟩,⟨(R u113 Z2513 113),Z6681,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z478,Z3735,Z7798,Z478⟩,⟨Z1355,(R Z4783 u72 72),Z1355,Z1355⟩,⟨(R u120 Z2073 120),Z5633,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2752,Z6864,Z2752,Z2752⟩⟩,⟨⟨Z574,(R Z4078 u96 96),Z574,Z574⟩,⟨(R u93 Z1498 93),(R Z4964 u86 86),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2235,Z5855,Z2235,Z2235⟩,⟨Z3018,Z7153,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3357,(R Z7417 u80 80),(R u1 Z41 1)⟩,⟨Z790,(R Z4395 u87 87),Z790,Z790⟩,⟨Z1826,Z5186,Z1826,Z1826⟩,⟨(R u109 Z2358 109),Z6428,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z261,Z3578,Z7691,Z261⟩,⟨Z1113,Z4619,Z1113,Z1113⟩,⟨Z1962,(R Z5472 u86 86),Z1962,Z1962⟩,⟨(R u49 Z2532 49),Z6762,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z504,Z3800,Z7833,Z504⟩,⟨Z1396,(R (R Z4827 u72 72) u96 96),Z1396,Z1396⟩,⟨Z2156,Z5671,Z2156,Z2156⟩,⟨(R (R Z2808 u39 39) u56 56),Z6915,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z594,Z4123,Z594,Z594⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5002 u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u60 Z2252 60),Z6012,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3056 60),(R Z7200 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨Z88,Z3427,(R Z7447 u80 80),Z88⟩,⟨(R u113 (R u65 Z872 65) 113),Z4462,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1846,Z5248,Z1846,Z1846⟩,⟨(R u109 Z2411 109),Z6536,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3633,Z7727,(R Z323 u39 39)⟩,⟨(R Z1173 u24 24),Z4708,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2012 103),(R (R Z5532 u87 87) u96 96),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u49 Z2588 49),(R Z6789 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z534,Z3881,Z534,Z534⟩,⟨Z1425,(R Z4859 u72 72),Z1425,Z1425⟩,⟨Z2181,(R Z5719 u96 96),Z2181,Z2181⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6984,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4166,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1627 u24 24),Z5045,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2281,Z6180,Z2281,Z2281⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7278,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3467,(R Z7469 u80 80),(R u65 Z127 65)⟩,⟨(R Z959 u20 20),(R Z4520 u96 96),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1862,Z5279,Z1862,Z1862⟩,⟨(R Z2482 u128 128),Z6617,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R Z378 u24 24),Z3675,Z7756,(R Z378 u24 24)⟩,⟨Z1315,(R Z4758 u72 72),Z1315,Z1315⟩,⟨Z2041,(R Z5580 u87 87),Z2041,Z2041⟩,⟨(R u60 Z2642 60),Z6842,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z557,(R Z4023 u72 72),Z557,Z557⟩,⟨(R u29 Z1477 29),(R Z4897 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2214,Z5760,Z2214,Z2214⟩,⟨Z2978,(R Z7069 u80 80),Z2978,Z2978⟩⟩,⟨⟨(R Z720 u80 80),(R Z4212 u96 96),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1749,(R Z5101 u86 86),Z1749,Z1749⟩,⟨(R u45 Z2306 45),Z6288,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3211,Z7345,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3320,(R Z7401 u80 80),(R u65 Z28 65)⟩,⟨Z778,(R Z4346 u86 86),Z778,Z778⟩,⟨Z1800,Z5152,Z1800,Z1800⟩,⟨(R u45 Z2330 45),(R Z6342 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3538,Z7543,(R Z189 u72 72)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z4582,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1943,(R Z5445 u86 86),Z1943,Z1943⟩,⟨(R u113 Z2518 113),Z6704,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z488,Z3741,Z7805,Z488⟩,⟨Z1359,(R (R Z4803 u72 72) u86 86),Z1359,Z1359⟩,⟨(R u45 Z2090 45),Z5646,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2757 u56 56),Z6871,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z578,Z4083,Z578,Z578⟩,⟨(R u29 Z1502 29),(R Z4974 u87 87),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2239,Z5935,Z2239,Z2239⟩,⟨Z3042,Z7182,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3382,(R Z7434 u80 80),(R u1 Z45 1)⟩,⟨Z794,(R Z4414 u87 87),Z794,Z794⟩,⟨Z1830,(R Z5213 u86 86),Z1830,Z1830⟩,⟨(R u109 Z2362 109),Z6496,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z269,Z3593,Z7699,Z269⟩,⟨(R Z1118 u24 24),Z4666,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1971,(R Z5480 u86 86),Z1971,Z1971⟩,⟨(R u113 Z2552 113),Z6771,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z509,Z3825,Z7844,Z509⟩,⟨Z1408,(R (R Z4838 u72 72) u96 96),Z1408,Z1408⟩,⟨Z2160,Z5693,Z2160,Z2160⟩,⟨(R u120 Z2818 120),(R Z6935 u80 80),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z601,(R Z4134 u87 87),Z601,Z601⟩,⟨(R u29 Z1556 29),(R Z5007 u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u60 Z2258 60),(R Z6041 u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3060 60),Z7248,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3439,(R Z7453 u80 80),(R u1 Z92 1)⟩,⟨Z900,(R Z4471 u96 96),Z900,Z900⟩,⟨Z1850,(R Z5258 u96 96),Z1850,Z1850⟩,⟨(R u109 Z2421 109),Z6550,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z354,Z3642,Z7736,Z354⟩,⟨(R u29 Z1261 29),(R Z4733 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2019 103),(R (R Z5537 u87 87) u96 96),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2603 113),Z6801,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z542,(R Z3979 u72 72),Z542,Z542⟩,⟨(R u84 Z1441 84),(R Z4867 u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2185,(R Z5732 u96 96),Z2185,Z2185⟩,⟨(R u113 Z2921 113),Z7003,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4172,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5059 u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2290,Z6212,Z2290,Z2290⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7293 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z141,Z3491,(R Z7474 u80 80),Z141⟩,⟨(R u84 Z971 84),(R Z4530 u96 96),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1867,Z5297,Z1867,Z1867⟩,⟨(R (R Z2486 u80 80) u128 128),Z6634,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z429,Z3707,Z7769,Z429⟩,⟨Z1322,(R Z4763 u72 72),Z1322,Z1322⟩,⟨(R Z2052 u39 39),Z5593,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u120 Z2666 120),Z6848,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z561,(R Z4042 u72 72),Z561,Z561⟩,⟨(R u93 Z1484 93),Z4911,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2219,Z5782,Z2219,Z2219⟩,⟨Z2990,(R Z7074 u80 80),Z2990,Z2990⟩⟩,⟨⟨Z729,Z4227,Z729,Z729⟩,⟨Z1755,Z5117,Z1755,Z1755⟩,⟨(R u109 Z2313 109),(R Z6306 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3259 u128 128),Z7356,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3267 64),Z7368,(R u1 Z5 1)⟩,⟨Z746,Z4236,Z746,Z746⟩,⟨Z1762,Z5132,Z1762,Z1762⟩,⟨(R u109 Z2318 109),(R Z6311 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3500,(R Z7481 u80 80),(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R Z4535 u96 96),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R u45 Z1879 45),Z5306,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2506 113),Z6656,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3716,Z7776,(R u65 Z447 65)⟩,⟨Z1330,(R (R Z4773 u72 72) u96 96),Z1330,Z1330⟩,⟨(R u120 (R u103 Z2059 103) 120),(R Z5603 u96 96),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u113 Z2713 113),Z6854,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z566,Z4054,Z566,Z566⟩,⟨(R u93 Z1489 93),(R Z4926 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2225,Z5809,Z2225,Z2225⟩,⟨(R Z2996 u124 124),(R Z7079 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3337,(R Z7407 u80 80),(R u65 Z34 65)⟩,⟨Z783,(R Z4366 u86 86),Z783,Z783⟩,⟨Z1819,Z5163,Z1819,Z1819⟩,⟨(R u45 Z2335 45),Z6372,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3566,Z7597,(R u65 Z227 65)⟩,⟨(R u29 Z1044 29),Z4599,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1949,(R (R Z5457 u86 86) u96 96),Z1949,Z1949⟩,⟨(R u49 Z2524 49),Z6725,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z497,Z3763,Z7815,Z497⟩,⟨Z1374,(R (R Z4811 u72 72) u86 86),Z1374,Z1374⟩,⟨(R u109 Z2122 109),(R Z5658 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2772 120),Z6879,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z583,Z4099,Z583,Z583⟩,⟨(R u29 Z1507 29),Z4981,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2244,Z5980,Z2244,Z2244⟩,⟨(R Z3047 u124 124),(R Z7192 u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3395,(R Z7439 u80 80),(R u65 Z66 65)⟩,⟨Z799,(R Z4427 u96 96),Z799,Z799⟩,⟨Z1835,(R Z5228 u87 87),Z1835,Z1835⟩,⟨(R u45 Z2385 45),Z6514,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3614,Z7709,(R (R Z296 u72 72) u86 86)⟩,⟨Z1165,Z4686,Z1165,Z1165⟩,⟨Z1976,(R Z5502 u86 86),Z1976,Z1976⟩,⟨(R u113 Z2557 113),(R Z6782 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z519,Z3866,Z519,Z519⟩,⟨Z1413,(R (R Z4849 u72 72) u96 96),Z1413,Z1413⟩,⟨Z2171,(R Z5708 u96 96),Z2171,Z2171⟩,⟨(R u120 Z2867 120),(R Z6940 u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4148 u96 96),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1567 29),Z5019,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2269,Z6080,Z2269,Z2269⟩,⟨(R u60 Z3067 60),Z7259,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3456,(R Z7461 u80 80),(R u1 Z104 1)⟩,⟨(R u84 Z923 84),Z4506,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1855,(R Z5266 u96 96),Z1855,Z1855⟩,⟨(R u64 Z2449 64),Z6580,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z362,Z3651,Z7743,Z362⟩,⟨(R u93 Z1287 93),(R Z4741 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2024 103),(R Z5549 u87 87),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u113 Z2614 113),Z6830,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z547,(R Z4002 u72 72),Z547,Z547⟩,⟨(R u29 Z1469 29),(R Z4875 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2197,(R Z5741 u96 96),Z2197,Z2197⟩,⟨Z2942,Z7017,Z2942,Z2942⟩⟩,⟨⟨Z694,(R Z4194 u86 86),Z694,Z694⟩,⟨Z1712,Z5068,Z1712,Z1712⟩,⟨(R u45 Z2297 45),Z6244,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3201,(R Z7301 u80 80),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3274 64),Z7383,(R u65 Z21 65)⟩,⟨Z767,Z4251,Z767,Z767⟩,⟨(R Z1787 u39 39),(R Z5139 u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u109 Z2322 109),(R Z6328 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3506,Z7514,(R u84 Z175 84)⟩,⟨(R u84 Z1025 84),(R Z4550 u96 96),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5422 u86 86) u87 87),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2510 113),Z6668,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z471,Z3722,Z7785,Z471⟩,⟨Z1349,(R Z4778 u72 72),Z1349,Z1349⟩,⟨Z2067,Z5612,Z2067,Z2067⟩,⟨Z2731,Z6860,Z2731,Z2731⟩⟩,⟨⟨Z571,Z4071,Z571,Z571⟩,⟨(R u93 Z1494 93),Z4935,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2232,Z5845,Z2232,Z2232⟩,⟨(R u60 Z3005 60),Z7132,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,(R Z7414 u80 80),(R u1 Z38 1)⟩,⟨Z787,(R (R Z4379 u87 87) u96 96),Z787,Z787⟩,⟨Z1823,Z5181,Z1823,Z1823⟩,⟨(R u45 Z2339 45),Z6412,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z247,Z3574,Z7625,Z247⟩,⟨Z1101,Z4614,Z1101,Z1101⟩,⟨Z1957,(R (R Z5463 u86 86) u96 96),Z1957,Z1957⟩,⟨(R u49 Z2529 49),Z6743,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z501,Z3793,Z7823,Z501⟩,⟨Z1383,(R (R Z4820 u72 72) u87 87),Z1383,Z1383⟩,⟨Z2150,Z5666,Z2150,Z2150⟩,⟨Z2787,(R Z6902 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z590,Z4115,Z590,Z590⟩,⟨(R u93 Z1532 93),Z4992,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2249,Z6004,Z2249,Z2249⟩,⟨Z3051,(R Z7196 u80 80),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3413,(R Z7444 u80 80),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4450,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1840,Z5237,Z1840,Z1840⟩,⟨(R u45 Z2398 45),Z6528,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z308,Z3619,Z7720,Z308⟩,⟨(R Z1170 u24 24),Z4703,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2008 103),(R Z5522 u87 87),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u49 Z2578 49),(R Z6786 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z530,Z3876,Z530,Z530⟩,⟨Z1419,(R (R Z4854 u72 72) u96 96),Z1419,Z1419⟩,⟨Z2178,(R Z5715 u96 96),Z2178,Z2178⟩,⟨(R u120 (R u88 Z2876 88) 120),(R Z6944 u80 80),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R Z617 u80 80),Z4155,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1592 93),Z5036,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2275,Z6128,Z2275,Z2275⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7270,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3463,(R Z7465 u80 80),(R u65 Z118 65)⟩,⟨Z953,(R Z4516 u96 96),Z953,Z953⟩,⟨Z1859,Z5275,Z1859,Z1859⟩,⟨Z2457,Z6608,Z2457,Z2457⟩⟩,⟨⟨Z371,Z3671,Z7749,Z371⟩,⟨Z1307,(R Z4751 u72 72),Z1307,Z1307⟩,⟨(R u103 Z2028 103),(R Z5575 u87 87),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2626,Z6839,Z2626,Z2626⟩⟩,⟨⟨Z554,(R Z4010 u72 72),Z554,Z554⟩,⟨(R u29 Z1473 29),(R Z4892 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2211,(R Z5752 u96 96),Z2211,Z2211⟩,⟨(R u60 Z2959 60),(R Z7038 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z715,Z4207,Z715,Z715⟩,⟨Z1735,(R Z5095 u86 86),Z1735,Z1735⟩,⟨(R u45 Z2302 45),Z6272,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3207 u128 128),Z7323,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 (R u60 Z3283 60) 64),Z7395,(R u65 Z25 65)⟩,⟨(R Z773 u80 80),(R (R Z4327 u86 86) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u103 Z1796 103),(R Z5146 u96 96),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u109 Z2326 109),(R Z6338 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z182,Z3531,Z7540,Z182⟩,⟨(R u84 Z1029 84),Z4563,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1936,(R Z5438 u86 86),Z1936,Z1936⟩,⟨(R u113 Z2514 113),Z6682,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z480,Z3737,Z7800,Z480⟩,⟨Z1356,(R (R Z4800 u72 72) u86 86),Z1356,Z1356⟩,⟨Z2083,Z5637,Z2083,Z2083⟩,⟨Z2753,Z6866,Z2753,Z2753⟩⟩,⟨⟨Z575,(R Z4079 u96 96),Z575,Z575⟩,⟨(R u93 Z1499 93),(R Z4965 u86 86),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2236,Z5856,Z2236,Z2236⟩,⟨Z3037,Z7156,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3359,(R Z7418 u80 80),(R u1 Z42 1)⟩,⟨Z791,(R Z4402 u87 87),Z791,Z791⟩,⟨Z1827,Z5192,Z1827,Z1827⟩,⟨(R u109 Z2359 109),Z6430,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z262,Z3579,Z7694,Z262⟩,⟨Z1114,Z4651,Z1114,Z1114⟩,⟨Z1963,(R Z5475 u86 86),Z1963,Z1963⟩,⟨(R u113 Z2549 113),Z6766,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z506,Z3811,Z7834,Z506⟩,⟨Z1402,(R Z4828 u72 72),Z1402,Z1402⟩,⟨Z2157,Z5674,Z2157,Z2157⟩,⟨(R (R Z2810 u39 39) u56 56),Z6921,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z595,Z4124,Z595,Z595⟩,⟨Z1553,(R Z5003 u96 96),Z1553,Z1553⟩,⟨Z2253,Z6017,Z2253,Z2253⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7207,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3432,(R Z7448 u80 80),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4463,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1847,Z5249,Z1847,Z1847⟩,⟨(R u109 Z2412 109),Z6541,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3635,Z7733,(R u103 Z341 103)⟩,⟨Z1254,Z4730,Z1254,Z1254⟩,⟨(R u103 Z2013 103),(R (R Z5533 u87 87) u96 96),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u49 Z2589 49),(R Z6790 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z536,Z3883,Z536,Z536⟩,⟨(R u60 Z1426 60),(R Z4861 u72 72),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2182,(R Z5720 u96 96),Z2182,Z2182⟩,⟨(R (R u120 Z2887 120) u128 128),Z6990,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4167,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5049,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2283,Z6184,Z2283,Z2283⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7281,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3471,(R Z7470 u80 80),(R u65 Z128 65)⟩,⟨(R Z960 u20 20),(R Z4526 u96 96),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1863,Z5280,Z1863,Z1863⟩,⟨(R Z2483 u80 80),Z6622,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z379 u24 24),Z3677,Z7757,(R Z379 u24 24)⟩,⟨Z1316,(R Z4759 u72 72),Z1316,Z1316⟩,⟨Z2043,(R Z5586 u87 87),Z2043,Z2043⟩,⟨(R (R Z2651 u20 20) u56 56),Z6843,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z558,(R Z4030 u72 72),Z558,Z558⟩,⟨(R u29 Z1478 29),(R Z4903 u72 72),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2215,Z5769,Z2215,Z2215⟩,⟨Z2979,(R Z7071 u80 80),Z2979,Z2979⟩⟩,⟨⟨(R Z721 u80 80),Z4218,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1751,(R (R Z5104 u87 87) u96 96),Z1751,Z1751⟩,⟨(R u45 Z2307 45),(R Z6294 u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u64 Z3216 64),Z7351,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3325,(R Z7403 u80 80),(R u65 Z29 65)⟩,⟨Z779,(R Z4350 u86 86),Z779,Z779⟩,⟨(R u103 Z1808 103),Z5155,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u45 Z2331 45),(R Z6343 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z194,Z3540,Z7544,Z194⟩,⟨(R u88 (R u84 Z1034 84) 88),Z4583,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1945,(R Z5449 u86 86),Z1945,Z1945⟩,⟨(R u113 Z2519 113),(R Z6716 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z489,Z3756,Z7806,Z489⟩,⟨Z1360,(R (R Z4804 u72 72) u86 86),Z1360,Z1360⟩,⟨(R u109 Z2110 109),(R Z5653 u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2762 120),Z6872,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z579,Z4086,Z579,Z579⟩,⟨(R u29 Z1503 29),(R Z4977 u87 87),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2240,Z5964,Z2240,Z2240⟩,⟨Z3043,Z7183,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3385,(R Z7435 u80 80),(R u65 Z62 65)⟩,⟨Z795,(R Z4415 u87 87),Z795,Z795⟩,⟨Z1831,(R Z5215 u86 86),Z1831,Z1831⟩,⟨(R u109 Z2363 109),Z6500,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z282,Z3594,Z7702,Z282⟩,⟨(R Z1119 u24 24),Z4667,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1972,(R Z5488 u86 86),Z1972,Z1972⟩,⟨(R u113 Z2553 113),Z6773,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z510,Z3830,Z7846,Z510⟩,⟨Z1409,(R Z4839 u72 72),Z1409,Z1409⟩,⟨Z2161,Z5696,Z2161,Z2161⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z6936 u80 80),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z605,Z4138,Z605,Z605⟩,⟨(R u29 Z1557 29),(R Z5010 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u60 Z2259 60),(R Z6042 u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3061 60),Z7249,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3451,(R Z7454 u80 80),(R u1 Z100 1)⟩,⟨Z901,Z4491,Z901,Z901⟩,⟨Z1851,(R Z5259 u96 96),Z1851,Z1851⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6552,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z355,Z3644,Z7738,Z355⟩,⟨(R u29 Z1267 29),(R Z4734 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2020 103),(R (R Z5540 u87 87) u96 96),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u113 Z2604 113),Z6804,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z543,(R Z3982 u72 72),Z543,Z543⟩,⟨Z1442,(R Z4869 u72 72),Z1442,Z1442⟩,⟨Z2186,(R Z5733 u96 96),Z2186,Z2186⟩,⟨(R u113 Z2927 113),Z7006,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z671,Z4182,Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5062 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2291 u124 124),Z6214,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7296 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z152,Z3493,(R Z7476 u80 80),Z152⟩,⟨(R Z988 u87 87),(R Z4531 u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1868,Z5298,Z1868,Z1868⟩,⟨(R (R Z2487 u80 80) u128 128),Z6636,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z3708,Z7770,(R u65 Z434 65)⟩,⟨Z1323,(R Z4766 u72 72),Z1323,Z1323⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z5598 u96 96),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u120 (R u84 Z2667 84) 120),Z6849,(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨Z562,(R Z4043 u72 72),Z562,Z562⟩,⟨(R u93 Z1485 93),Z4916,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2220,Z5788,Z2220,Z2220⟩,⟨Z2991,(R Z7075 u80 80),Z2991,Z2991⟩⟩,⟨⟨Z733,Z4230,Z733,Z733⟩,⟨Z1756,Z5118,Z1756,Z1756⟩,⟨(R u109 Z2314 109),(R Z6307 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3260 u128 128),Z7357,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3268 64),Z7371,(R u1 Z18 1)⟩,⟨Z747,Z4246,Z747,Z747⟩,⟨Z1763,Z5133,Z1763,Z1763⟩,⟨(R u109 Z2319 109),(R Z6313 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3501,(R Z7484 u80 80),(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1021 84) 88),(R Z4536 u96 96),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5312,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2507 113),Z6660,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z455,Z3718,Z7780,Z455⟩,⟨Z1345,(R Z4774 u72 72),Z1345,Z1345⟩,⟨(R u103 Z2061 103),(R Z5606 u96 96),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u113 Z2714 113),Z6856,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z567,Z4055,Z567,Z567⟩,⟨(R u93 Z1490 93),Z4927,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2229,Z5810,Z2229,Z2229⟩,⟨Z2997,(R Z7080 u80 80),Z2997,Z2997⟩⟩⟩,⟨⟨⟨Z35,Z3339,(R Z7408 u80 80),Z35⟩,⟨Z784,(R Z4370 u87 87),Z784,Z784⟩,⟨Z1820,Z5164,Z1820,Z1820⟩,⟨(R u45 Z2336 45),Z6382,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3568,Z7607,(R u65 Z232 65)⟩,⟨(R u29 Z1056 29),Z4602,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1950,(R (R Z5458 u86 86) u96 96),Z1950,Z1950⟩,⟨(R u49 Z2525 49),Z6726,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z498,Z3765,Z7818,Z498⟩,⟨Z1380,(R (R Z4812 u72 72) u86 86),Z1380,Z1380⟩,⟨Z2133,(R Z5661 u96 96),Z2133,Z2133⟩,⟨(R u120 Z2774 120),Z6881,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z584,Z4103,Z584,Z584⟩,⟨(R u29 Z1508 29),Z4986,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u60 Z2245 60),Z5988,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3048 u124 124),(R Z7193 u80 80),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3397,(R Z7440 u80 80),(R u65 Z67 65)⟩,⟨Z802,Z4434,Z802,Z802⟩,⟨Z1836,(R Z5230 u87 87),Z1836,Z1836⟩,⟨(R u45 Z2386 45),Z6520,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z3615,Z7710,(R (R Z297 u72 72) u86 86)⟩,⟨Z1166,Z4687,Z1166,Z1166⟩,⟨(R u103 Z2004 103),(R (R Z5510 u87 87) u96 96),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2558 113),(R Z6783 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z522,Z3868,Z522,Z522⟩,⟨Z1414,(R (R Z4850 u72 72) u96 96),Z1414,Z1414⟩,⟨Z2173,(R Z5710 u96 96),Z2173,Z2173⟩,⟨(R u120 Z2869 120),(R Z6941 u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z613 u80 80),Z4150,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1568 29),Z5024,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2270,Z6082,Z2270,Z2270⟩,⟨(R u60 Z3068 60),Z7263,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3458,(R Z7462 u80 80),(R u65 Z115 65)⟩,⟨(R u84 Z924 84),Z4507,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1856,(R Z5267 u96 96),Z1856,Z1856⟩,⟨(R u64 Z2452 64),Z6582,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z364,Z3653,Z7745,Z364⟩,⟨(R u93 Z1292 93),(R Z4745 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2025 103),(R Z5550 u87 87),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u113 Z2615 113),Z6831,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z548,(R (R Z4006 u72 72) u96 96),Z548,Z548⟩,⟨(R u29 Z1470 29),(R Z4884 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2198,(R Z5742 u96 96),Z2198,Z2198⟩,⟨Z2946,Z7020,Z2946,Z2946⟩⟩,⟨⟨Z695,(R Z4198 u87 87),Z695,Z695⟩,⟨Z1723,Z5072,Z1723,Z1723⟩,⟨(R u45 Z2298 45),Z6252,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3202,(R Z7302 u80 80),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 (R u60 Z3276 60) 64),Z7385,(R u65 Z22 65)⟩,⟨Z768,(R (R Z4314 u86 86) u87 87),Z768,Z768⟩,⟨(R Z1788 u39 39),(R Z5141 u96 96),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u109 Z2323 109),(R Z6330 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z176,Z3527,Z7523,Z176⟩,⟨(R u88 (R u84 Z1026 84) 88),(R Z4551 u96 96),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R u109 Z1917 109),(R (R Z5426 u86 86) u87 87),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2511 113),Z6674,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z472,Z3724,Z7789,Z472⟩,⟨Z1353,(R Z4779 u72 72),Z1353,Z1353⟩,⟨(R u120 Z2068 120),Z5618,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2734,Z6861,Z2734,Z2734⟩⟩,⟨⟨Z572,Z4074,Z572,Z572⟩,⟨(R u93 Z1495 93),(R (R Z4955 u86 86) u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2233,Z5846,Z2233,Z2233⟩,⟨(R u60 Z3006 60),Z7134,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3353,(R Z7415 u80 80),(R u1 Z39 1)⟩,⟨Z788,(R Z4386 u87 87),Z788,Z788⟩,⟨Z1824,Z5182,Z1824,Z1824⟩,⟨(R u109 Z2356 109),Z6416,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z249,Z3575,Z7688,Z249⟩,⟨Z1102,Z4615,Z1102,Z1102⟩,⟨Z1960,(R Z5464 u86 86),Z1960,Z1960⟩,⟨(R u49 Z2530 49),(R Z6749 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z502,Z3794,Z7824,Z502⟩,⟨Z1394,(R (R Z4821 u72 72) u87 87),Z1394,Z1394⟩,⟨Z2151,Z5667,Z2151,Z2151⟩,⟨Z2802,Z6907,Z2802,Z2802⟩⟩,⟨⟨Z591,Z4119,Z591,Z591⟩,⟨(R u93 Z1533 93),Z4997,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u60 Z2250 60),Z6008,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7197 u80 80),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3417,(R Z7445 u80 80),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4451,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1844,Z5242,Z1844,Z1844⟩,⟨(R u109 Z2409 109),Z6533,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z314,Z3620,Z7721,Z314⟩,⟨(R Z1171 u24 24),Z4704,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2009 103),(R Z5525 u87 87),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u49 Z2579 49),(R Z6787 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z531,Z3877,Z531,Z531⟩,⟨(R u60 Z1420 60),(R (R Z4857 u72 72) u96 96),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2179,(R Z5716 u96 96),Z2179,Z2179⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6951,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z618,Z4162,Z618,Z618⟩,⟨(R u93 Z1595 93),Z5037,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2277,Z6148,Z2277,Z2277⟩,⟨(R u60 Z3072 60),Z7273,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3464,(R Z7466 u80 80),(R u65 Z125 65)⟩,⟨Z954,(R Z4518 u96 96),Z954,Z954⟩,⟨Z1860,Z5276,Z1860,Z1860⟩,⟨Z2466,Z6610,Z2466,Z2466⟩⟩,⟨⟨(R Z374 u24 24),Z3672,Z7752,(R Z374 u24 24)⟩,⟨Z1309,(R Z4755 u72 72),Z1309,Z1309⟩,⟨(R u103 Z2029 103),(R Z5576 u87 87),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2628,Z6840,Z2628,Z2628⟩⟩,⟨⟨Z555,(R Z4012 u72 72),Z555,Z555⟩,⟨(R u29 Z1474 29),(R Z4893 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2212,Z5754,Z2212,Z2212⟩,⟨(R u60 Z2962 60),(R Z7053 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4210 u96 96),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1736,(R Z5097 u86 86),Z1736,Z1736⟩,⟨(R u45 Z2303 45),Z6274,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3208 u128 128),Z7326,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3318,(R Z7398 u80 80),(R u65 Z26 65)⟩,⟨(R Z774 u80 80),(R Z4330 u86 86),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u103 Z1797 103),(R Z5147 u96 96),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u109 Z2328 109),(R Z6340 u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3533,Z7541,(R u84 Z183 84)⟩,⟨(R u84 Z1031 84),Z4571,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1937,(R (R Z5443 u86 86) u96 96),Z1937,Z1937⟩,⟨(R u113 Z2515 113),Z6683,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z483,Z3738,Z7801,Z483⟩,⟨Z1357,(R (R Z4801 u72 72) u86 86),Z1357,Z1357⟩,⟨(R u45 Z2084 45),Z5638,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2754,Z6867,Z2754,Z2754⟩⟩,⟨⟨Z576,(R Z4080 u96 96),Z576,Z576⟩,⟨Z1500,(R (R Z4968 u87 87) u96 96),Z1500,Z1500⟩,⟨Z2237,Z5862,Z2237,Z2237⟩,⟨Z3038,Z7158,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3373,(R Z7420 u80 80),(R u1 Z43 1)⟩,⟨Z792,(R Z4403 u87 87),Z792,Z792⟩,⟨Z1828,(R (R Z5211 u86 86) u96 96),Z1828,Z1828⟩,⟨(R u109 Z2360 109),Z6440,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z263,Z3589,Z7695,Z263⟩,⟨(R Z1116 u24 24),Z4655,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1968,(R Z5476 u86 86),Z1968,Z1968⟩,⟨(R u113 Z2550 113),Z6769,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z507,Z3813,Z7835,Z507⟩,⟨Z1406,(R Z4829 u72 72),Z1406,Z1406⟩,⟨Z2158,Z5675,Z2158,Z2158⟩,⟨(R u120 Z2815 120),(R Z6932 u80 80),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z599,(R Z4130 u86 86),Z599,Z599⟩,⟨(R u29 Z1554 29),(R Z5005 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u60 Z2254 60),Z6022,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7241,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3433,(R Z7450 u80 80),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4466,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1848,Z5251,Z1848,Z1848⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6544,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u103 Z344 103),Z3639,Z7734,(R u103 Z344 103)⟩,⟨(R u29 Z1255 29),Z4731,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2015 103),(R (R Z5535 u87 87) u96 96),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u49 Z2590 49),(R Z6791 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z539,(R Z3975 u72 72),Z539,Z539⟩,⟨(R u60 Z1429 60),(R Z4863 u72 72),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2183,(R Z5723 u96 96),Z2183,Z2183⟩,⟨Z2893,Z6998,Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4170,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5050,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2286,Z6192,Z2286,Z2286⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7285,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3488,(R Z7471 u80 80),(R u65 Z129 65)⟩,⟨Z962,(R Z4527 u96 96),Z962,Z962⟩,⟨Z1865,Z5292,Z1865,Z1865⟩,⟨(R (R Z2484 u80 80) u128 128),Z6624,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z406,Z3689,Z7761,Z406⟩,⟨Z1318,(R Z4761 u72 72),Z1318,Z1318⟩,⟨Z2045,(R Z5587 u96 96),Z2045,Z2045⟩,⟨(R u120 Z2660 120),Z6845,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z559,(R Z4031 u72 72),Z559,Z559⟩,⟨(R u29 Z1479 29),Z4904,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2217,Z5774,Z2217,Z2217⟩,⟨Z2982,(R Z7072 u80 80),Z2982,Z2982⟩⟩,⟨⟨Z722,Z4219,Z722,Z722⟩,⟨Z1752,(R Z5110 u87 87),Z1752,Z1752⟩,⟨(R u45 Z2310 45),(R Z6296 u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3237,Z7353,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3328,(R Z7404 u80 80),(R u65 Z30 65)⟩,⟨Z780,(R Z4351 u86 86),Z780,Z780⟩,⟨(R u103 Z1809 103),Z5158,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u45 Z2332 45),(R Z6344 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3542,Z7547,(R u1 Z195 1)⟩,⟨(R u84 Z1035 84),Z4587,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1946,(R Z5452 u86 86),Z1946,Z1946⟩,⟨(R u113 Z2521 113),Z6720,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z491,Z3758,Z7808,Z491⟩,⟨Z1362,(R (R Z4806 u72 72) u86 86),Z1362,Z1362⟩,⟨(R u109 Z2115 109),(R Z5654 u96 96),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2763 120),Z6874,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z580,Z4087,Z580,Z580⟩,⟨(R u29 Z1504 29),(R Z4978 u87 87),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2241,Z5968,Z2241,Z2241⟩,⟨Z3044,(R Z7188 u80 80),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3392,(R Z7436 u80 80),(R u65 Z63 65)⟩,⟨Z796,(R Z4418 u87 87),Z796,Z796⟩,⟨Z1832,(R Z5217 u86 86),Z1832,Z1832⟩,⟨(R u109 Z2364 109),Z6504,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z291,Z3595,Z7703,Z291⟩,⟨(R Z1121 u24 24),Z4671,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1973,(R Z5489 u86 86),Z1973,Z1973⟩,⟨(R u113 Z2554 113),Z6774,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z511,Z3841,Z511,Z511⟩,⟨Z1410,(R Z4844 u72 72),Z1410,Z1410⟩,⟨Z2162,Z5700,Z2162,Z2162⟩,⟨(R u120 (R u103 Z2821 103) 120),(R Z6937 u80 80),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨Z606,Z4139,Z606,Z606⟩,⟨(R u29 Z1564 29),(R Z5011 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2260,(R Z6043 u80 80),Z2260,Z2260⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7251,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3452,(R Z7455 u80 80),(R u1 Z101 1)⟩,⟨(R Z904 u20 20),Z4494,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1852,(R Z5261 u96 96),Z1852,Z1852⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6557,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z357,Z3645,Z7739,Z357⟩,⟨Z1278,(R (R Z4736 u72 72) u86 86),Z1278,Z1278⟩,⟨(R u103 Z2021 103),(R (R Z5541 u87 87) u96 96),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2605 113),Z6809,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z544,(R Z3983 u72 72),Z544,Z544⟩,⟨(R u84 Z1447 84),(R Z4870 u72 72),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2187,(R Z5736 u96 96),Z2187,Z2187⟩,⟨(R u113 Z2928 113),Z7010,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z682,Z4183,Z682,Z682⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5063,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2292 u124 124),Z6224,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3158,(R Z7298 u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z159,Z3495,(R Z7477 u80 80),Z159⟩,⟨(R u88 (R u84 Z1016 84) 88),(R Z4532 u96 96),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1869,Z5301,Z1869,Z1869⟩,⟨(R u49 Z2490 49),Z6641,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3710,Z7771,(R u65 Z440 65)⟩,⟨Z1327,(R Z4767 u72 72),Z1327,Z1327⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z5599 u96 96),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u120 (R u84 Z2673 84) 120),Z6850,(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨Z563,(R Z4046 u72 72),Z563,Z563⟩,⟨(R u93 Z1486 93),Z4919,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2222,Z5797,Z2222,Z2222⟩,⟨(R Z2993 u124 124),(R Z7076 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z741,Z4231,Z741,Z741⟩,⟨Z1759,Z5122,Z1759,Z1759⟩,⟨(R u109 Z2315 109),(R Z6308 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3261 u128 128),Z7360,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32812 ok32812)
