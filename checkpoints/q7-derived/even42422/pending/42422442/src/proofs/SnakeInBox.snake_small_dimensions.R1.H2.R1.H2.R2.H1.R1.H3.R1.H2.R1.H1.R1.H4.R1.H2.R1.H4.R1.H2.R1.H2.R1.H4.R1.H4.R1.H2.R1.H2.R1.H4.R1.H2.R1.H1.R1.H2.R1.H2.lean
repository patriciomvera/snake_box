import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s35514 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 4496818192) (lf 1130537662458789992) (lf 57349)) (node (lf 1405154423445291048) (lf 131948912214083) (lf 134148203937848) (lf 1405154423445291048)) (node (lf 1585320401457315920) (lf 6715398561528040243240) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9150697582724241866934) (lf 918844280247222336) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 25840603750407) (lf 138546787147806) (lf 1044949469739221000) (lf 25840603750407)) (node (lf 97926681115943859833552900) (lf 139646432690192) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577847527) (lf 1080958476085526572) (lf 16577847527) (lf 16577847527)) (node (lf 3326211) (lf 1080976068271833164) (lf 3326211) (lf 3326211))) (node (node (lf 6715398561535624495238) (lf 963865988708352046) (lf 1153035863346249742) (lf 6715398561535624495238)) (node (lf 59928551710789) (lf 1135017065582231568) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127639725) (lf 136351119310894) (lf 139104127639725) (lf 139104127639725)) (node (lf 3309881) (lf 16845045768) (lf 3309881) (lf 3309881))) (node (node (lf 97318524510375) (lf 5637693504) (lf 8707800041680603316260) (lf 97318524510375)) (node (lf 1761367) (lf 112155286732830) (lf 1761367) (lf 1761367)) (node (lf 141303419314353) (lf 1080976068271767604) (lf 141303419314353) (lf 141303419314353)) (node (lf 3260771) (lf 16845766712) (lf 3260771) (lf 3260771)))) (node (node (node (lf 2483101701) (lf 6442999824) (lf 140747017928712) (lf 2483101701)) (node (lf 2056363) (lf 1080981571400237142) (lf 9002947964452679057476) (lf 2056363)) (node (lf 1925351) (lf 9371765736944066543656) (lf 1925351) (lf 1925351)) (node (lf 2072827) (lf 6443139136) (lf 2072827) (lf 2072827))) (node (node (lf 47830836371463) (lf 963877533915988008) (lf 936838887815544844) (lf 47830836371463)) (node (lf 118210990497927) (lf 136350984929296) (lf 118210990497927) (lf 118210990497927)) (node (lf 136905372803303) (lf 900814489917128748) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211535) (lf 1135043459230433356) (lf 3211535) (lf 3211535))) (node (node (lf 10920724715757726105608) (lf 109962102112308) (lf 17181310998) (lf 10920724715757726105608)) (node (lf 129756131049668) (lf 1080981565829988368) (lf 129756131049668) (lf 129756131049668)) (node (lf 9298226494919463764140) (lf 1080959575597416494) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3260741) (lf 138005219033100) (lf 3260741) (lf 3260741))) (node (node (lf 8781505959783715618958) (lf 138546787147840) (lf 882796792335859750) (lf 8781505959783715618958)) (node (lf 135254360342726) (lf 1144014369366392862) (lf 135254360342726) (lf 135254360342726)) (node (lf 9224480056519836713138) (lf 138546787385396) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3408241) (lf 16845045816) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11208351879) (lf 94562496643102) (lf 882796790993436680) (lf 11208351879)) (node (lf 4228243487) (lf 138549404860512) (lf 1062963868517204048) (lf 4228243487)) (node (lf 7315693605) (lf 918826688598081576) (lf 7315693605) (lf 7315693605)) (node (lf 14093884496544902529086) (lf 1144046255204073536) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1466531) (lf 94568939159596) (lf 140750642249740) (lf 1466531)) (node (lf 48933703852101) (lf 112155286732816) (lf 48933703852101) (lf 48933703852101)) (node (lf 8855486620552901755048) (lf 8855401020266358947884) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260709) (lf 1080981565830070358) (lf 3260709) (lf 3260709))) (node (node (lf 11745468587) (lf 138549404860468) (lf 17180590102) (lf 11745468587)) (node (lf 1071978771065159822) (lf 92365419511838) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 140203773485231) (lf 1135043457217167406) (lf 140203773485231) (lf 140203773485231)) (node (lf 3490125) (lf 138004547862550) (lf 3490125) (lf 3490125))) (node (node (lf 133053122240674) (lf 1135017068199903304) (lf 107763951403076) (lf 133053122240674)) (node (lf 1007711) (lf 1144024264971190302) (lf 1007711) (lf 1007711)) (node (lf 1135043461982863588) (lf 7896107283534492270646) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3375485) (lf 138001863344196) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11476787339) (lf 112163272884254) (lf 134148203675656) (lf 11476787339)) (node (lf 614467) (lf 1144052852273938499) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 1135043456814514216) (lf 1892455) (lf 1892455)) (node (lf 141304359002361) (lf 8855401035659521736776) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 125355869642914) (lf 1135001675037114412) (lf 140747017994254) (lf 125355869642914)) (node (lf 114362699792580) (lf 1135007169977434128) (lf 114362699792580) (lf 114362699792580)) (node (lf 68726792478765) (lf 963865983540690990) (lf 68726792478765) (lf 68726792478765)) (node (lf 3457325) (lf 1135043461646352496) (lf 3457325) (lf 3457325))) (node (node (lf 130303739125925) (lf 107214598307894) (lf 1107982276363206692) (lf 130303739125925)) (node (lf 14027432137) (lf 1144008871808172062) (lf 14027432137) (lf 14027432137)) (node (lf 132507192107241) (lf 117653516058676) (lf 132507192107241) (lf 132507192107241)) (node (lf 3359067) (lf 1130537657895387172) (lf 3359067) (lf 3359067))) (node (node (lf 65424633159703) (lf 1080976071694614604) (lf 140753059053672) (lf 65424633159703)) (node (lf 8389369941) (lf 136353803845662) (lf 8389369941) (lf 8389369941)) (node (lf 136905775538359) (lf 1135007169977679926) (lf 136905775538359) (lf 136905775538359)) (node (lf 131952334995523) (lf 1130538759688732742) (lf 131952334995523) (lf 131952334995523))))) (node (node (node (node (lf 286727) (lf 109964249595920) (lf 1130537662727225452) (lf 286727)) (node (lf 499739) (lf 16644595796) (lf 1099005860212703288) (lf 499739)) (node (lf 827459) (lf 819747494782468136) (lf 827459) (lf 827459)) (node (lf 136905775554793) (lf 1080973869248479296) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 95667109314694) (lf 139651063988254) (lf 135247849783304) (lf 95667109314694)) (node (lf 1026932878649893058) (lf 1134999473395925008) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577781927) (lf 819749694476828716) (lf 16577781927) (lf 16577781927)) (node (lf 3424517) (lf 963882476886474828) (lf 3424517) (lf 3424517))) (node (node (lf 8486322024707295297670) (lf 107214061436974) (lf 1153055654555844622) (lf 8486322024707295297670)) (node (lf 59928820162573) (lf 112156629106704) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823917) (lf 8855337970971087274030) (lf 132507057823917) (lf 132507057823917)) (node (lf 3522875) (lf 138005084798984) (lf 3522875) (lf 3522875))) (node (node (lf 131403519221927) (lf 117653516083264) (lf 1153035864822644772) (lf 131403519221927)) (node (lf 65426915254295) (lf 131948911951902) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445818464107210014896) (lf 117653516222516) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3424615) (lf 16845766744) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4630814725) (lf 16643285008) (lf 17180049416) (lf 4630814725)) (node (lf 8389140541) (lf 1135024764781297750) (lf 1098986069003272260) (lf 8389140541)) (node (lf 1990891) (lf 1080956277062369320) (lf 1990891) (lf 1990891)) (node (lf 2072701) (lf 139646433132608) (lf 2072701) (lf 2072701))) (node (node (lf 253979) (lf 1080956277062172707) (lf 91263223513100) (lf 253979)) (node (lf 8486466154191170060422) (lf 95661806960656) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915945) (lf 918828888426643500) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457297) (lf 1080981565829988436) (lf 3457297) (lf 3457297))) (node (node (lf 128104984289447) (lf 112163272884276) (lf 936856480001851414) (lf 128104984289447)) (node (lf 16040730823) (lf 131948912312336) (lf 16040730823) (lf 16040730823)) (node (lf 69826572574823) (lf 963865984212058158) (lf 69826572574823) (lf 69826572574823)) (node (lf 3211591) (lf 1130531059349127182) (lf 3211591) (lf 3211591))) (node (node (lf 132503030849705) (lf 139651063988288) (lf 140748629147686) (lf 132503030849705)) (node (lf 48934106603593) (lf 117653516058654) (lf 48934106603593) (lf 48934106603593)) (node (lf 64329148440629) (lf 138555109113908) (lf 64329148440629) (lf 64329148440629)) (node (lf 3178869) (lf 138005084799032) (lf 3178869) (lf 3178869)))) (node (node (node (lf 22541129293831) (lf 107214061027358) (lf 11811618824) (lf 22541129293831)) (node (lf 17114325175) (lf 139646433230915) (lf 140753326932056) (lf 17114325175)) (node (lf 107598678076773038304034852) (lf 1080956277062533160) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 141304358953199) (lf 918844280784126024) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 29139809902597) (lf 918828887084204067) (lf 17180590092) (lf 29139809902597)) (node (lf 48933166948361) (lf 131948911951888) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449976939) (lf 1080958476085887020) (lf 7449976939) (lf 7449976939)) (node (lf 3211559) (lf 1117024663345430614) (lf 3211559) (lf 3211559))) (node (node (lf 15772016811) (lf 100066497396790) (lf 140753863868438) (lf 15772016811)) (node (lf 53331750395977) (lf 783720896249823262) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911023) (lf 900819985864507444) (lf 16040911023) (lf 16040911023)) (node (lf 3391829) (lf 17181925398) (lf 3391829) (lf 3391829))) (node (node (lf 64325255864357) (lf 1144024267454660680) (lf 108863463030854) (lf 64325255864357)) (node (lf 104576584825608356753915930) (lf 1080976068271767582) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 138555110105316) (lf 9298059833138968330294) (lf 138555110105316) (lf 138555110105316)) (node (lf 3473789) (lf 1130537660042870852) (lf 3473789) (lf 3473789)))) (node (node (node (lf 42332338626565) (lf 117658683621406) (lf 107758045659144) (lf 42332338626565)) (node (lf 1663171) (lf 95660598870032) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 7527055302971760164908) (lf 7047274535) (lf 7047274535)) (node (lf 1157564759124410608) (lf 1080973869248675912) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 88859811084653856798556166) (lf 819750800632234030) (lf 792724803412082702) (lf 88859811084653856798556166)) (node (lf 127557309112516) (lf 117653516058640) (lf 127557309112516) (lf 127557309112516)) (node (lf 68727060930605) (lf 1135002771930906670) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408175) (lf 16845045787) (lf 3408175) (lf 3408175))) (node (node (lf 129754184655018) (lf 1135007172595253302) (lf 90165859516452) (lf 129754184655018)) (node (lf 131955422757064) (lf 900815587817930782) (lf 131955422757064) (lf 131955422757064)) (node (lf 141303419363561) (lf 138546787123252) (lf 141303419363561) (lf 141303419363561)) (node (lf 3539291) (lf 137999849816102) (lf 3539291) (lf 3539291))) (node (node (lf 135801968418983) (lf 1135019264605519939) (lf 140753998577782) (lf 135801968418983)) (node (lf 8523620447) (lf 16643784734) (lf 8523620447) (lf 8523620447)) (node (lf 136905775440087) (lf 9298122883533751631926) (lf 136905775440087) (lf 136905775440087)) (node (lf 92369915805712) (lf 1130533262801600592) (lf 92369915805712) (lf 92369915805712))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939432976) (lf 140754334629998) (lf 77978150488493595035746308)) (node (lf 1007679) (lf 139646433132611) (lf 140753863868472) (lf 1007679)) (node (lf 942187) (lf 1080956277062271016) (lf 942187) (lf 942187)) (node (lf 1153058410315284712) (lf 112155823800384) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 44531361882121) (lf 107213658423336) (lf 140753326931976) (lf 44531361882121)) (node (lf 12027664485213765386246) (lf 819749693805658128) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 62129454227497) (lf 918828887084367916) (lf 62129454227497) (lf 62129454227497)) (node (lf 3383707) (lf 9371909871923351961676) (lf 3383707) (lf 3383707))) (node (node (lf 57727112241189) (lf 1135002771931029550) (lf 140748494503958) (lf 57727112241189)) (node (lf 100344827885064449117683724) (lf 1144026463994478608) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127590605) (lf 7896125293534955274286) (lf 139104127590605) (lf 139104127590605)) (node (lf 3440961) (lf 16845766668) (lf 3440961) (lf 3440961))) (node (node (lf 96218744414351) (lf 13087014976) (lf 936845490657034278) (lf 96218744414351)) (node (lf 103367511432038939215151174) (lf 100059853537310) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913395) (lf 138546787287092) (lf 7986913395) (lf 7986913395)) (node (lf 3309929) (lf 138005085290612) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1543577607) (lf 138549404860432) (lf 882795691481792520) (lf 1543577607)) (node (lf 1564735) (lf 1144031961552699459) (lf 1153055658179723332) (lf 1564735)) (node (lf 8929278100447367282850) (lf 7527172394363048755240) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14020088513050138345532) (lf 1135024762163740736) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1335331) (lf 136350717468712) (lf 11811618828) (lf 1335331)) (node (lf 57729259987013) (lf 95663954444304) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899593) (lf 9371864818334892130348) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359007) (lf 16643784788) (lf 3359007) (lf 3359007))) (node (node (lf 127554691580068) (lf 117660831105076) (lf 1062958370958917654) (lf 127554691580068)) (node (lf 16040681671) (lf 136355548889104) (lf 16040681671) (lf 16040681671)) (node (lf 13503521126143666995246) (lf 9371909855430677545006) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3342663) (lf 137999849668630) (lf 3342663) (lf 3342663))) (node (node (lf 131953275027624) (lf 109964249694280) (lf 11811881016) (lf 131953275027624)) (node (lf 1549291054346977352) (lf 138546787123230) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 13724936101522781798484) (lf 918834384642506806) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3342709) (lf 17181925432) (lf 3342709) (lf 3342709)))) (node (node (node (lf 9740061023700435124228) (lf 100060054863902) (lf 127555160834056) (lf 9740061023700435124228)) (node (lf 1441187619047702584) (lf 1135039058432458864) (lf 1153055660864077932) (lf 1441187619047702584)) (node (lf 15638241445) (lf 963862685677174824) (lf 15638241445) (lf 15638241445)) (node (lf 140204310388959) (lf 1117004871196311624) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88255274414894044227608610) (lf 963864889196724268) (lf 738668406630432782) (lf 88255274414894044227608610)) (node (lf 57729796874249) (lf 100059853537296) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 9298239971626505338924) (lf 16040960235) (lf 16040960235)) (node (lf 3457321) (lf 1144050659156279382) (lf 3457321) (lf 3457321))) (node (node (lf 24741897609229) (lf 100066497560630) (lf 8560036937906308562980) (lf 24741897609229)) (node (lf 53331750395921) (lf 900814488306286622) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946281) (lf 100062001020980) (lf 62129856946281) (lf 62129856946281)) (node (lf 3359063) (lf 1130511269615927332) (lf 3359063) (lf 3359063))) (node (node (lf 1499191) (lf 112161125466188) (lf 1062963873080770640) (lf 1499191)) (node (lf 1728715) (lf 117653516222494) (lf 1728715) (lf 1728715)) (node (lf 69826975162455) (lf 8855355989767643299894) (lf 69826975162455) (lf 69826975162455)) (node (lf 3383707) (lf 140754334285892) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9887797121270128132100) (lf 6442999838) (lf 140750642249736) (lf 9887797121270128132100)) (node (lf 46734143692805) (lf 109955994861584) (lf 46734143692805) (lf 46734143692805)) (node (lf 7986798663) (lf 9297942734051098345516) (lf 7986798663) (lf 7986798663)) (node (lf 141304291852528) (lf 1117024662405906504) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 127005338443943) (lf 95662008434734) (lf 96766553161742) (lf 127005338443943)) (node (lf 12175328511995280900106) (lf 138546787123216) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 59930162339885) (lf 819750796135940142) (lf 59930162339885) (lf 59930162339885)) (node (lf 3391797) (lf 137999849668616) (lf 3391797) (lf 3391797))) (node (node (lf 25841409253391) (lf 1144021519950659638) (lf 140748494667812) (lf 25841409253391)) (node (lf 133055269986498) (lf 95663954444318) (lf 133055269986498) (lf 133055269986498)) (node (lf 132507191877809) (lf 963880277192015924) (lf 132507191877809) (lf 132507191877809)) (node (lf 3440993) (lf 137999850078246) (lf 3440993) (lf 3440993))) (node (node (lf 135252682399922) (lf 1144026468625399884) (lf 1044942872669356088) (lf 135252682399922)) (node (lf 8523603999) (lf 1135039055815114782) (lf 8523603999) (lf 8523603999)) (node (lf 140204310421687) (lf 1135007169977778230) (lf 140204310421687) (lf 140204310421687)) (node (lf 95660598910992) (lf 138004279394392) (lf 95660598910992) (lf 95660598910992))))) (node (node (node (node (lf 1335435) (lf 117658683621392) (lf 11811258376) (lf 1335435)) (node (lf 1564843) (lf 117654187327555) (lf 1153030369411907652) (lf 1564843)) (node (lf 1925349) (lf 819747497601056808) (lf 1925349) (lf 1925349)) (node (lf 140754200461544) (lf 136353132675136) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 3422740499) (lf 918826693899681832) (lf 11811340300) (lf 3422740499)) (node (lf 14430052551) (lf 94563637493776) (lf 14430052551) (lf 14430052551)) (node (lf 108807456308923179341512744) (lf 1080958476085624876) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293449) (lf 1144026463994642508) (lf 3293449) (lf 3293449))) (node (node (lf 31338833158153) (lf 100066497314868) (lf 11811618838) (lf 31338833158153)) (node (lf 130306155323589) (lf 16643686416) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368016167116) (lf 9298077843139431333934) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3547567) (lf 138002668584972) (lf 3547567) (lf 3547567))) (node (node (lf 7010555477762724118670) (lf 16643547200) (lf 140749300875302) (lf 7010555477762724118670)) (node (lf 135804653068487) (lf 100062001020958) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443662515) (lf 1135024762163740724) (lf 16443662515) (lf 16443662515)) (node (lf 3244399) (lf 17181925552) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4764852231) (lf 139646432993296) (lf 1062939679260966920) (lf 4764852231)) (node (lf 8523358271) (lf 131954482479200) (lf 1098987168514900038) (lf 8523358271)) (node (lf 7047258181) (lf 8855337967672552390696) (lf 7047258181) (lf 7047258181)) (node (lf 140754468946164) (lf 138546787385408) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 417827) (lf 1144006675268616232) (lf 5906038796) (lf 417827)) (node (lf 44535120453641) (lf 1144009971319816208) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789159081) (lf 136350985257004) (lf 132506789159081) (lf 132506789159081)) (node (lf 3490079) (lf 1144046255204073556) (lf 3490079) (lf 3490079))) (node (node (lf 3154485291) (lf 13087014964) (lf 1062963868517138454) (lf 3154485291)) (node (lf 16040648847) (lf 139654620758032) (lf 16040648847) (lf 16040648847)) (node (lf 17114734831) (lf 1144009971320225838) (lf 17114734831) (lf 17114734831)) (node (lf 3342667) (lf 138001997414422) (lf 3342667) (lf 3342667))) (node (node (lf 3557187603) (lf 1080973872671359048) (lf 134152230699064) (lf 3557187603)) (node (lf 1007709) (lf 109957605818398) (lf 1007709) (lf 1007709)) (node (lf 13724936101521842143284) (lf 1080963973643763766) (lf 13724936101521842143284) (lf 13724936101521842143284)) (node (lf 3342711) (lf 936856482887630916) (lf 3342711) (lf 3342711)))) (node (node (node (lf 9740205152083120300038) (lf 109955995164702) (lf 108856349229064) (lf 9740205152083120300038)) (node (lf 175926223011896) (lf 138555109113923) (lf 175926223011896) (lf 175926223011896)) (node (lf 16443547845) (lf 1134999473396383784) (lf 16443547845) (lf 16443547845)) (node (lf 9445881521099734106302) (lf 136352864305224) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125905692598437) (lf 107213927219244) (lf 936826793187524622) (lf 125905692598437)) (node (lf 128106595147973) (lf 963870381587218448) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444023324234301610) (lf 95661807009838) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326251) (lf 1144046255204073568) (lf 3326251) (lf 3326251))) (node (node (lf 11068532857727317475340) (lf 963877534855512118) (lf 936845490522816548) (lf 11068532857727317475340)) (node (lf 62127843385361) (lf 94564442800158) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577312605488510992464) (lf 1144014369366392884) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3211609) (lf 137999715860516) (lf 3211609) (lf 3211609))) (node (node (lf 65424767508503) (lf 963882476215304259) (lf 127555160834136) (lf 65424767508503)) (node (lf 6510321749) (lf 138546787287070) (lf 6510321749) (lf 6510321749)) (node (lf 13798732086116386258998) (lf 963870381587464246) (lf 13798732086116386258998) (lf 13798732086116386258998)) (node (lf 3539327) (lf 1130531063107223622) (lf 3539327) (lf 3539327)))) (node (node (node (lf 17043571204103) (lf 16644333598) (lf 1098987168514752520) (lf 17043571204103)) (node (lf 55531042021381) (lf 6442696720) (lf 55531042021381) (lf 55531042021381)) (node (lf 16040927463) (lf 918828887084269612) (lf 16040927463) (lf 16040927463)) (node (lf 3195139) (lf 1144050658216755272) (lf 3195139) (lf 3195139))) (node (node (lf 100617059360903) (lf 918829992434565166) (lf 936826793187803150) (lf 100617059360903)) (node (lf 1925323) (lf 963880277192015888) (lf 1925323) (lf 1925323)) (node (lf 139104396091627) (lf 95663149285422) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424567) (lf 138001997414408) (lf 3424567) (lf 3424567))) (node (node (lf 11142112669538808283150) (lf 112161125400640) (lf 7674737337554715590692) (lf 11142112669538808283150)) (node (lf 102762974726248130400632900) (lf 1144009971319816222) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419347153) (lf 1135017065582231604) (lf 141303419347153) (lf 141303419347153)) (node (lf 3539297) (lf 1130537658029604902) (lf 3539297) (lf 3539297))) (node (node (lf 35737953558581) (lf 10939531348) (lf 140750776483896) (lf 35737953558581)) (node (lf 12986944728738600517712) (lf 1144052852273938462) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204310192311) (lf 9372026953419035902006) (lf 140204310192311) (lf 140204310192311)) (node (lf 13086654480) (lf 138005219033176) (lf 13086654480) (lf 13086654480)))))) (node (node (node (node (node (lf 90117) (lf 13086752784) (lf 1130538761970434152) (lf 90117)) (node (lf 1405158271937331240) (lf 131954482479188) (lf 135247849783352) (lf 1405158271937331240)) (node (lf 1585320401323098192) (lf 7379481348182792060968) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9372063017957162926262) (lf 109956800512064) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 9961448974183116652550) (lf 138551552344094) (lf 140751447654408) (lf 9961448974183116652550)) (node (lf 125907840344261) (lf 963862685005709328) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911047) (lf 136350984994860) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 136353132740684) (lf 3350935) (lf 3350935))) (node (node (lf 8486322024707362447522) (lf 95663954444323) (lf 140747018534926) (lf 8486322024707362447522)) (node (lf 42336231399437) (lf 1144024264971190288) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900154029) (lf 1135002771931004974) (lf 130307900154029) (lf 130307900154029)) (node (lf 3359035) (lf 138004279394312) (lf 3359035) (lf 3359035))) (node (node (lf 97318524510351) (lf 13086916672) (lf 8781587017975575740452) (lf 97318524510351)) (node (lf 48934106587159) (lf 5637570590) (lf 48934106587159) (lf 48934106587159)) (node (lf 132506789224625) (lf 136353132675124) (lf 132506789224625) (lf 132506789224625)) (node (lf 3309923) (lf 138001864065092) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4630585349) (lf 13087014928) (lf 91262015422472) (lf 4630585349)) (node (lf 137451705614506) (lf 136353803845699) (lf 1153035866970128452) (lf 137451705614506)) (node (lf 1990887) (lf 900812289283194920) (lf 1990887) (lf 1990887)) (node (lf 2089211) (lf 131948912214080) (lf 2089211) (lf 2089211))) (node (node (lf 47832447049751) (lf 92369916264488) (lf 90165859352588) (lf 47832447049751)) (node (lf 15503909063) (lf 1135001672419213328) (lf 15503909063) (lf 15503909063)) (node (lf 132506789404873) (lf 1117002670293975084) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244303) (lf 1144050658485190732) (lf 3244303) (lf 3244303))) (node (node (lf 10920940896786378440740) (lf 109964249595956) (lf 114354578456598) (lf 10920940896786378440740)) (node (lf 14027415751) (lf 136353803845648) (lf 14027415751) (lf 14027415751)) (node (lf 9298240007367613317292) (lf 136351119474734) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3293509) (lf 1130493675953225742) (lf 3293509) (lf 3293509))) (node (node (lf 8781505959233624260750) (lf 138551552344128) (lf 1153029267886997542) (lf 8781505959233624260750)) (node (lf 135254830145734) (lf 109955995140126) (lf 135254830145734) (lf 135254830145734)) (node (lf 2007157) (lf 139646433230900) (lf 2007157) (lf 2007157)) (node (lf 3457393) (lf 138004279394360) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13355835527) (lf 107213926793246) (lf 891803990382395400) (lf 13355835527)) (node (lf 8523341871) (lf 138546787385411) (lf 140751447720016) (lf 8523341871)) (node (lf 7852564549) (lf 8855355982071061905448) (lf 7852564549) (lf 7852564549)) (node (lf 14093884496544902398014) (lf 138555109113920) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1351717) (lf 819749701120606252) (lf 114355115524108) (lf 1351717)) (node (lf 57729796874309) (lf 5637570576) (lf 57729796874309) (lf 57729796874309)) (node (lf 9150634525732254580904) (lf 1117010366875484204) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3309861) (lf 136353803927638) (lf 3309861) (lf 3309861))) (node (node (lf 11611234443) (lf 139648916504628) (lf 140753058463766) (lf 11611234443)) (node (lf 1071978771065127054) (lf 1080956277062172702) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16040943791) (lf 1144050656471924782) (lf 16040943791) (lf 16040943791)) (node (lf 3539277) (lf 138004682096662) (lf 3539277) (lf 3539277))) (node (node (lf 31339638579237) (lf 1135017065582231619) (lf 1062957276011003972) (lf 31339638579237)) (node (lf 778267) (lf 112155823800350) (lf 778267) (lf 778267)) (node (lf 138555110105330) (lf 900819987475267638) (lf 138555110105330) (lf 138555110105330)) (node (lf 3391869) (lf 1130531062973005892) (lf 3391869) (lf 3391869)))) (node (node (node (lf 111062084075659) (lf 10939432990) (lf 17180327944) (lf 111062084075659)) (node (lf 680003) (lf 1144052856904466556) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 783720896652492844) (lf 7449944167) (lf 7449944167)) (node (lf 141304359002353) (lf 1117010368754532424) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1368103) (lf 1144008874291871788) (lf 792723703900438542) (lf 1368103)) (node (lf 1044949476249747652) (lf 109955995140112) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68727060930661) (lf 95663954493486) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506477) (lf 1144050660901109872) (lf 3506477) (lf 3506477))) (node (node (lf 130304007577765) (lf 1080963977066709046) (lf 140749300858916) (lf 130304007577765)) (node (lf 16174948557) (lf 95661001654302) (lf 16174948557) (lf 16174948557)) (node (lf 141303419363565) (lf 6442975284) (lf 141303419363565) (lf 141303419363565)) (node (lf 3391835) (lf 1130538757407031332) (lf 3391835) (lf 3391835))) (node (node (lf 93696104730989123407855654) (lf 1080976073842098252) (lf 1099008063262589036) (lf 93696104730989123407855654)) (node (lf 8389369933) (lf 1135024762163740702) (lf 8389369933) (lf 8389369933)) (node (lf 140204444672231) (lf 1144014369366638646) (lf 140204444672231) (lf 140204444672231)) (node (lf 10938990608) (lf 140754334302278) (lf 10938990608) (lf 10938990608))))) (node (node (node (node (lf 548871) (lf 112161125400592) (lf 140754334613612) (lf 548871)) (node (lf 1007677) (lf 138549404860500) (lf 140753058463800) (lf 1007677)) (node (lf 827427) (lf 900812289283096616) (lf 827427) (lf 827427)) (node (lf 141303956300009) (lf 136352864206912) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 9346855575561) (lf 774711505823563816) (lf 17180590088) (lf 9346855575561)) (node (lf 125357748953282) (lf 1144006672784883728) (lf 125357748953282) (lf 125357748953282)) (node (lf 15503777959) (lf 7527091331768779194412) (lf 15503777959) (lf 15503777959)) (node (lf 3449251) (lf 8855401037858544992332) (lf 3449251) (lf 3449251))) (node (node (lf 1384489) (lf 1080959579020197934) (lf 1153056754067488782) (lf 1384489)) (node (lf 59928551661581) (lf 1080976068271767568) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091597) (lf 9298059828740921819182) (lf 139104396091597) (lf 139104396091597)) (node (lf 3350935) (lf 138005219033096) (lf 3350935) (lf 3350935))) (node (node (lf 105015240155279) (lf 117660831105088) (lf 140748494929956) (lf 105015240155279)) (node (lf 65426781003847) (lf 16643424286) (lf 65426781003847) (lf 65426781003847)) (node (lf 8892402629997261095088) (lf 6443139124) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 3178857) (lf 138004279984232) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9592613182895642705925) (lf 16644333584) (lf 747687700647411720) (lf 9592613182895642705925)) (node (lf 4094074925) (lf 1135024762163740739) (lf 1107993268392230980) (lf 4094074925)) (node (lf 1925315) (lf 136350716657704) (lf 1925315) (lf 1925315)) (node (lf 68727329366077) (lf 117654187327552) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10551816850382935736334) (lf 1080956280485314600) (lf 882796790993436684) (lf 10551816850382935736334)) (node (lf 1646665) (lf 918829986595848208) (lf 1646665) (lf 1646665)) (node (lf 128108608430249) (lf 8855355984270085161004) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162391) (lf 1135024762163740756) (lf 3162391) (lf 3162391))) (node (node (lf 128104984289445) (lf 10939433012) (lf 140750642249750) (lf 128104984289445)) (node (lf 14027382927) (lf 16643784720) (lf 14027382927) (lf 14027382927)) (node (lf 69826572574767) (lf 8855401021365870575662) (lf 69826572574767) (lf 69826572574767)) (node (lf 3227975) (lf 1130533258372415502) (lf 3227975) (lf 3227975))) (node (node (lf 132503030833321) (lf 918844280247222339) (lf 1153055656166457382) (lf 132503030833321)) (node (lf 53332287348809) (lf 6442975262) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329300533) (lf 139654620758068) (lf 68727329300533) (lf 68727329300533)) (node (lf 3195253) (lf 138005219033144) (lf 3195253) (lf 3195253)))) (node (node (node (lf 40133315338247) (lf 10939170846) (lf 107763951239176) (lf 40133315338247)) (node (lf 17114325167) (lf 139651063988320) (lf 140753863868504) (lf 17114325167)) (node (lf 15906709733) (lf 136350716821544) (lf 15906709733) (lf 15906709733)) (node (lf 141304358953151) (lf 7896125307828606435400) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 29140078338053) (lf 918841537910636588) (lf 1062977062656868364) (lf 29140078338053)) (node (lf 57729259970569) (lf 16643424272) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742795) (lf 136350985355308) (lf 7315742795) (lf 7315742795)) (node (lf 3260711) (lf 9298239994716249522262) (lf 3260711) (lf 3260711))) (node (node (lf 15771984011) (lf 900819991971561526) (lf 792724804888477732) (lf 15771984011)) (node (lf 62127843418185) (lf 94561490010142) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718383) (lf 918834384642424884) (lf 17114718383) (lf 17114718383)) (node (lf 3424597) (lf 1130494776941264932) (lf 3424597) (lf 3424597))) (node (node (lf 11363464596172608782372) (lf 1144024264971190339) (lf 140750777352262) (lf 11363464596172608782372)) (node (lf 1827027) (lf 136353132675102) (lf 1827027) (lf 1827027)) (node (lf 2023543) (lf 9371846809433940754486) (lf 2023543) (lf 2023543)) (node (lf 3506557) (lf 1130538759554515012) (lf 3506557) (lf 3506557)))) (node (node (node (lf 42334217707533) (lf 117653516083230) (lf 1044942872669356040) (lf 42334217707533)) (node (lf 1728707) (lf 3489906704) (lf 1728707) (lf 1728707)) (node (lf 7986864231) (lf 783720898799976492) (lf 7986864231) (lf 7986864231)) (node (lf 1157564759124410608) (lf 136352864403528) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 88859811120682653817520134) (lf 819750794189783086) (lf 747675607227482126) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 6442975248) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 1144009971319865390) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457327) (lf 16844423176) (lf 3457327) (lf 3457327))) (node (node (lf 129753983303844) (lf 1135007169977540662) (lf 1044925280483213348) (lf 129753983303844)) (node (lf 1728595) (lf 918829986595848222) (lf 1728595) (lf 1728595)) (node (lf 132507192074417) (lf 139646432968756) (lf 132507192074417) (lf 132507192074417)) (node (lf 3318163) (lf 1130511269750145062) (lf 3318163) (lf 3318163))) (node (node (lf 135802505322663) (lf 1135019269370642508) (lf 891820483057057848) (lf 135802505322663)) (node (lf 6510338079) (lf 138546787385374) (lf 6510338079) (lf 6510338079)) (node (lf 136905775440055) (lf 9371909859828724056118) (lf 136905775440055) (lf 136905775440055)) (node (lf 94568939094032) (lf 1130534362313244752) (lf 94568939094032) (lf 94568939094032))))) (node (node (node (node (lf 1138823) (lf 5637693456) (lf 1130538762775740532) (lf 1138823)) (node (lf 417835) (lf 139651063988308) (lf 7674737355146901635140) (lf 417835)) (node (lf 942147) (lf 7379517376979811090472) (lf 942147) (lf 942147)) (node (lf 140754200477940) (lf 963882476215304256) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1225023080250851340) (lf 819747502097350696) (lf 140753863868424) (lf 1225023080250851340)) (node (lf 12027736542807803314182) (lf 94562295316496) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129453998121) (lf 94563637657644) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178761) (lf 1080976068271931468) (lf 3178761) (lf 3178761))) (node (node (lf 31338833174537) (lf 1135014320159031342) (lf 96768163627030) (lf 31338833174537)) (node (lf 100344827939109294114947084) (lf 117653516222480) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590573) (lf 918829987938271278) (lf 139104127590573) (lf 139104127590573)) (node (lf 3473729) (lf 16844783628) (lf 3473729) (lf 3473729))) (node (node (lf 105015105872015) (lf 131952334995520) (lf 1044931881714122790) (lf 105015105872015)) (node (lf 103366625961301253300994070) (lf 918834384642424862) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986896947) (lf 139646433132596) (lf 7986896947) (lf 7986896947)) (node (lf 3342697) (lf 138005219508342) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2617319431) (lf 138546787147792) (lf 891802890870751240) (lf 2617319431)) (node (lf 4362592311) (lf 1144031966183538774) (lf 936857580050448454) (lf 4362592311)) (node (lf 1876069) (lf 900812290088566824) (lf 1876069) (lf 1876069)) (node (lf 114852565098911132447113276) (lf 1144031961552699456) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 303139) (lf 136352529449000) (lf 114361021104140) (lf 303139)) (node (lf 40136939708425) (lf 1080959575597105168) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899561) (lf 963864884029325356) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408159) (lf 139646433230932) (lf 3408159) (lf 3408159))) (node (node (lf 127555161366694) (lf 6442876963) (lf 1071965570347876374) (lf 127555161366694)) (node (lf 13624729743) (lf 1135039055815114768) (lf 13624729743) (lf 13624729743)) (node (lf 16175194347) (lf 1080959575597514798) (lf 16175194347) (lf 16175194347)) (node (lf 3457353) (lf 16845766678) (lf 3457353) (lf 3457353))) (node (node (lf 131953275011240) (lf 963880282359513160) (lf 127555160834104) (lf 131953275011240)) (node (lf 1549291054346960968) (lf 139646432968734) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 13724936101522781798452) (lf 100061195796534) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3211639) (lf 891820483057057819) (lf 3211639) (lf 3211639)))) (node (node (node (lf 9740205138888510980100) (lf 10939269150) (lf 134152230699016) (lf 9740205138888510980100)) (node (lf 1441187619047702584) (lf 1144046257687216240) (lf 1153055660998295662) (lf 1441187619047702584)) (node (lf 16443613413) (lf 8855401018067335692328) (lf 16443613413) (lf 16443613413)) (node (lf 140204310388927) (lf 9298077857433082495048) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88255274378863047984037892) (lf 963864884029186092) (lf 747675606019391502) (lf 88255274378863047984037892)) (node (lf 57730333745161) (lf 900819985864507408) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726091) (lf 9372026947921477763116) (lf 15906726091) (lf 15906726091)) (node (lf 3195179) (lf 9372081014206750490710) (lf 3195179) (lf 3195179))) (node (node (lf 59926403964965) (lf 100061195821110) (lf 1153012775078117412) (lf 59926403964965)) (node (lf 62127843418129) (lf 918828887084204062) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856946257) (lf 1080963973643681844) (lf 62129856946257) (lf 62129856946257)) (node (lf 3408215) (lf 1130512369127571492) (lf 3408215) (lf 3408215))) (node (node (lf 31339772796951) (lf 112155823800387) (lf 1098992670099800144) (lf 31339772796951)) (node (lf 2056403) (lf 6443139102) (lf 2056403) (lf 2056403)) (node (lf 69826975162423) (lf 1117004869988352054) (lf 69826975162423) (lf 69826975162423)) (node (lf 3408255) (lf 936857579513495579) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9887797121270329483268) (lf 13087014942) (lf 936857579513495560) (lf 9887797121270329483268)) (node (lf 55531042086981) (lf 112155286552592) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986798631) (lf 819749693805723692) (lf 7986798631) (lf 7986798631)) (node (lf 141304157634800) (lf 9298239987019668127816) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 100616656707719) (lf 107214061174830) (lf 936845489046421518) (lf 100616656707719)) (node (lf 1679563) (lf 139646432968720) (lf 1679563) (lf 1679563)) (node (lf 68726792233005) (lf 1116992774823395374) (lf 68726792233005) (lf 68726792233005)) (node (lf 3424565) (lf 16845766664) (lf 3424565) (lf 3424565))) (node (node (lf 61026049810471) (lf 109962102112320) (lf 7674728330355460833316) (lf 61026049810471)) (node (lf 64327135158341) (lf 1080959575597105182) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303419347177) (lf 109957605818420) (lf 141303419347177) (lf 141303419347177)) (node (lf 3473761) (lf 1130531060959739942) (lf 3473761) (lf 3473761))) (node (node (lf 135252212596902) (lf 117653516222499) (lf 1098986069003108408) (lf 135252212596902)) (node (lf 1827031) (lf 1144046255204073502) (lf 1827031) (lf 1827031)) (node (lf 135805995245751) (lf 1144014369366736950) (lf 135805995245751) (lf 135805995245751)) (node (lf 95668450738192) (lf 138004547862616) (lf 95668450738192) (lf 95668450738192))))) (node (node (node (node (lf 1597579) (lf 117653516083216) (lf 5905678344) (lf 1597579)) (node (lf 2056383) (lf 117660831187030) (lf 936856480538820676) (lf 2056383)) (node (lf 1990885) (lf 8855256902879259574312) (lf 1990885) (lf 1990885)) (node (lf 2056315) (lf 1135019264605519936) (lf 2056315) (lf 2056315))) (node (node (lf 30238650327059) (lf 918841537642201128) (lf 5905760268) (lf 30238650327059)) (node (lf 15503794375) (lf 963864884028997648) (lf 15503794375) (lf 15503794375)) (node (lf 13282128667113555558440) (lf 136350985093164) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3326217) (lf 1117024662674341964) (lf 3326217) (lf 3326217))) (node (node (lf 57728185999397) (lf 10939269172) (lf 108863462883350) (lf 57728185999397)) (node (lf 1062963875027697860) (lf 138546787287056) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9298240007368016167084) (lf 9371864819434403758126) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3178821) (lf 138004279394316) (lf 3178821) (lf 3178821))) (node (node (lf 8781505959783715651750) (lf 16644595776) (lf 91265371144230) (lf 8781505959783715651750)) (node (lf 1108007568553951430) (lf 1080963973643681822) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880275) (lf 1144031961552699444) (lf 16577880275) (lf 16577880275)) (node (lf 3285391) (lf 138001863180344) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617434119) (lf 139651063988240) (lf 140748494503944) (lf 2617434119)) (node (lf 4228309039) (lf 16643784739) (lf 1107994367903858758) (lf 4228309039)) (node (lf 7047258149) (lf 1117002670025539624) (lf 7047258149) (lf 7047258149)) (node (lf 140754468946156) (lf 139646433230912) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 1351843) (lf 1144021519011135528) (lf 134148203675660) (lf 1351843)) (node (lf 57730333745223) (lf 100059182432272) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835670185) (lf 1135001672419541036) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522847) (lf 138555109113940) (lf 3522847) (lf 3522847))) (node (node (lf 3020251147) (lf 131954482479156) (lf 1071971067906097174) (lf 3020251147)) (node (lf 1071978771065159878) (lf 1144052852273938448) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 140203907735727) (lf 1117024660661076014) (lf 140203907735727) (lf 140203907735727)) (node (lf 3391821) (lf 138002668584982) (lf 3391821) (lf 3391821))) (node (node (lf 7717953587) (lf 1080973869248479299) (lf 135251742343224) (lf 7717953587)) (node (lf 761883) (lf 1080973869248479262) (lf 761883) (lf 761883)) (node (lf 139104933028083) (lf 136351656181814) (lf 139104933028083) (lf 139104933028083)) (node (lf 3449251) (lf 1130517868833275972) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205152083120300036) (lf 109964249595934) (lf 5906038792) (lf 9740205152083120300036)) (node (lf 1597507) (lf 139654621061246) (lf 1597507) (lf 1597507)) (node (lf 16443547813) (lf 1144006672785342504) (lf 16443547813) (lf 16443547813)) (node (lf 9445881521099733975230) (lf 1135017065582329928) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 94569275629730) (lf 1080958476085461027) (lf 1044913185855029262) (lf 94569275629730)) (node (lf 128107132035271) (lf 100062001020944) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 900815587817979950) (lf 1941613) (lf 1941613)) (node (lf 3375405) (lf 138555109113952) (lf 3375405) (lf 3375405))) (node (node (lf 11068532865973856059404) (lf 100062001020963) (lf 96768029818916) (lf 11068532865973856059404)) (node (lf 62128917192721) (lf 1080958476085461022) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657386792662171752) (lf 109955995140148) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3277145) (lf 1130531060825522212) (lf 3277145) (lf 3277145))) (node (node (lf 30239992635415) (lf 112161125564492) (lf 129754184122456) (lf 30239992635415)) (node (lf 6510321741) (lf 139646433132574) (lf 6510321741) (lf 6510321741)) (node (lf 13798700558169410289718) (lf 100062001266742) (lf 13798700558169410289718) (lf 13798700558169410289718)) (node (lf 112161125400643) (lf 1130533262130511942) (lf 112161125400643) (lf 112161125400643)))) (node (node (node (lf 25839664226311) (lf 16643547166) (lf 1107994367903711240) (lf 25839664226311)) (node (lf 97926681115943860034904130) (lf 131948911771664) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577798375) (lf 94563637559340) (lf 16577798375) (lf 16577798375)) (node (lf 3219847) (lf 9372081006510169096264) (lf 3219847) (lf 3219847))) (node (node (lf 127005875364007) (lf 918841538044854318) (lf 1107963581578018830) (lf 127005875364007)) (node (lf 1663115) (lf 109957605818384) (lf 1663115) (lf 1663115)) (node (lf 132507057873101) (lf 963865983540789294) (lf 132507057873101) (lf 132507057873101)) (node (lf 3178809) (lf 138002668584968) (lf 3178809) (lf 3178809))) (node (node (lf 11142328850567594852390) (lf 112163272884288) (lf 891802892078989348) (lf 11142328850567594852390)) (node (lf 12544200349672429731908) (lf 100059182432286) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 141303419347121) (lf 1144024264971190324) (lf 141303419347121) (lf 141303419347121)) (node (lf 3162467) (lf 1130538757541249062) (lf 3162467) (lf 3162467))) (node (node (lf 31339772813353) (lf 6443139139) (lf 114355115524152) (lf 31339772813353)) (node (lf 12986944728738600517712) (lf 7379472340983537303592) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372063017957968363734) (lf 1135043457754038326) (lf 9372063017957968363734) (lf 9372063017957968363734)) (node (lf 100066497314832) (lf 17181925464) (lf 100066497314832) (lf 100066497314832)))))) (node (node (node (node (node (lf 155653) (lf 109962102112272) (lf 140754334580840) (lf 155653)) (node (lf 516157) (lf 16644333652) (lf 17180590136) (lf 516157)) (node (lf 843877) (lf 783718699776720936) (lf 843877) (lf 843877)) (node (lf 9372058511608756486326) (lf 963880277192015936) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 11745222795) (lf 139648916504606) (lf 127550328864776) (lf 11745222795)) (node (lf 1026932878649893058) (lf 92365419511824) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040911015) (lf 1135001672419278892) (lf 16040911015) (lf 16040911015)) (node (lf 3375365) (lf 1135019264605585484) (lf 3375365) (lf 3375365))) (node (node (lf 8486285992611741450374) (lf 95668451147822) (lf 1153049057485979662) (lf 8486285992611741450374)) (node (lf 59928820162629) (lf 112155823800336) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091621) (lf 1144009971319963694) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391803) (lf 138004547862536) (lf 3391803) (lf 3391803))) (node (node (lf 105015240155303) (lf 117653516058659) (lf 9002947946860493013028) (lf 105015240155303)) (node (lf 65426915254343) (lf 117653515960350) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303419117745) (lf 1135019264605519924) (lf 141303419117745) (lf 141303419117745)) (node (lf 3342691) (lf 138001998282822) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2483134469) (lf 131952334995472) (lf 108856348950536) (lf 2483134469)) (node (lf 4362575925) (lf 136353804738646) (lf 1044942872669519940) (lf 4362575925)) (node (lf 1892547) (lf 92364614402088) (lf 1892547) (lf 1892547)) (node (lf 2056435) (lf 16643686464) (lf 2056435) (lf 2056435))) (node (node (lf 10256777044238822162438) (lf 92365419733032) (lf 1062939679260966924) (lf 10256777044238822162438)) (node (lf 14430036103) (lf 1144008871808172048) (lf 14430036103) (lf 14430036103)) (node (lf 132506789404841) (lf 918828887621337132) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375377) (lf 9372081008709192351820) (lf 3375377) (lf 3375377))) (node (node (lf 97318121824421) (lf 112161125400628) (lf 5906038806) (lf 97318121824421)) (node (lf 16040730827) (lf 1135024762163740688) (lf 16040730827) (lf 16040730827)) (node (lf 1957999) (lf 1135002771931168814) (lf 1957999) (lf 1957999)) (node (lf 3342661) (lf 1130511268139532302) (lf 3342661) (lf 3342661))) (node (node (lf 97318524526761) (lf 139648916504640) (lf 891803991590617126) (lf 97318524526761)) (node (lf 1108007568553951430) (lf 112155286831134) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329415253) (lf 1135039055815114804) (lf 68727329415253) (lf 68727329415253)) (node (lf 3482023) (lf 138004547862584) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13356032135) (lf 95668450738206) (lf 1044926379994693640) (lf 13356032135)) (node (lf 8523341855) (lf 138551552344160) (lf 1153051260938453072) (lf 8523341855)) (node (lf 7852564517) (lf 1117004869048827944) (lf 7852564517) (lf 7852564517)) (node (lf 14093884496544365527102) (lf 139654620758080) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 29140078370853) (lf 94568939257900) (lf 140751447654412) (lf 29140078370853)) (node (lf 44535120437257) (lf 117653515960336) (lf 44535120437257) (lf 44535120437257)) (node (lf 9150666052579047833768) (lf 9298122878036193493036) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3326245) (lf 1135024762163822678) (lf 3326245) (lf 3326245))) (node (node (lf 15772000427) (lf 139651063988276) (lf 140753326931990) (lf 15772000427)) (node (lf 1071978770662473870) (lf 1134999473395925022) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114718439) (lf 9372080992216517935150) (lf 17114718439) (lf 17114718439)) (node (lf 3244369) (lf 138005084798998) (lf 3244369) (lf 3244369))) (node (node (lf 64325255864371) (lf 1135017070347386952) (lf 140750643134532) (lf 64325255864371)) (node (lf 680011) (lf 963882476215304222) (lf 680011) (lf 680011)) (node (lf 136355885498596) (lf 8855337975369133785142) (lf 136355885498596) (lf 136355885498596)) (node (lf 3416479) (lf 1130533261996294212) (lf 3416479) (lf 3416479)))) (node (node (node (lf 24740152582155) (lf 5637693470) (lf 891820483057057800) (lf 24740152582155)) (node (lf 1614019) (lf 92361661333520) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 783720897457799212) (lf 7986815079) (lf 7986815079)) (node (lf 141304358969585) (lf 9298122893429356281928) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 30239724216359) (lf 95661001654307) (lf 7674584203072756809742) (lf 30239724216359)) (node (lf 127556839325892) (lf 112155286831120) (lf 127556839325892) (lf 127556839325892)) (node (lf 62129722662989) (lf 1080959575597154350) (lf 62129722662989) (lf 62129722662989)) (node (lf 3522861) (lf 9372081028500401651824) (lf 3522861) (lf 3522861))) (node (node (lf 96768634470564) (lf 136351656992822) (lf 882795691481956388) (lf 96768634470564)) (node (lf 16174948553) (lf 819750793317302302) (lf 16174948553) (lf 16174948553)) (node (lf 132507192107217) (lf 131948912050228) (lf 132507192107217) (lf 132507192107217)) (node (lf 3440987) (lf 140754334023716) (lf 3440987) (lf 3440987))) (node (node (lf 93696104730989123407855638) (lf 136353133387852) (lf 140753327489132) (lf 93696104730989123407855638)) (node (lf 1826911) (lf 1144031961552699422) (lf 1826911) (lf 1826911)) (node (lf 140204444672215) (lf 963870382258569270) (lf 140204444672215) (lf 140204444672215)) (node (lf 4496539664) (lf 138002668650576) (lf 4496539664) (lf 4496539664))))) (node (node (node (node (lf 286739) (lf 112155286855696) (lf 1130537662861443182) (lf 286739)) (node (lf 516139) (lf 138546787287107) (lf 140753326932024) (lf 516139)) (node (lf 942183) (lf 963862685005807656) (lf 942183) (lf 942183)) (node (lf 141303956283625) (lf 1135017065582231616) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 44531361898509) (lf 783718705078321192) (lf 1062977062656868360) (lf 44531361898509)) (node (lf 125358017388738) (lf 783720896249823248) (lf 125358017388738) (lf 125358017388738)) (node (lf 9076870068535266164902) (lf 819749696624312364) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3482023) (lf 1117010369022967884) (lf 3482023) (lf 3482023))) (node (node (lf 31338833174565) (lf 136351120121902) (lf 891802890870751254) (lf 31338833174565)) (node (lf 100344827939109294114947140) (lf 136353132675088) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091565) (lf 9371846805035894243374) (lf 139104396091565) (lf 139104396091565)) (node (lf 3375425) (lf 17181925384) (lf 3375425) (lf 3375425))) (node (node (lf 131404458762415) (lf 10939531328) (lf 8707908128071660404772) (lf 131404458762415)) (node (lf 65426781003799) (lf 138546787024926) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445818464107209818288) (lf 131948912214068) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3211625) (lf 138004548419692) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1105927) (lf 16643547152) (lf 96768029392904) (lf 1105927)) (node (lf 8389107765) (lf 1135024766928781398) (lf 140750642413636) (lf 8389107765)) (node (lf 1925283) (lf 1134999473396121640) (lf 1925283) (lf 1925283)) (node (lf 14020088513050675347516) (lf 1080981565829988416) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10551960982613777399830) (lf 1080956277062393896) (lf 1062940778772611084) (lf 10551960982613777399830)) (node (lf 44535120453701) (lf 95663149137936) (lf 44535120453701) (lf 44535120453701)) (node (lf 136905372803301) (lf 1117004869317263404) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277079) (lf 1144031961552699476) (lf 3277079) (lf 3277079))) (node (node (lf 96768366002340) (lf 5637693492) (lf 936857579513495574) (lf 96768366002340)) (node (lf 16040845521) (lf 138546787385360) (lf 16040845521) (lf 16040845521)) (node (lf 69826438324271) (lf 1117010367009701934) (lf 69826438324271) (lf 69826438324271)) (node (lf 3260743) (lf 140754333843470) (lf 3260743) (lf 3260743))) (node (node (lf 97318457409704) (lf 918844288233209928) (lf 107763951239224) (lf 97318457409704)) (node (lf 53332287332425) (lf 131948912050206) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727329169461) (lf 1144052852273938484) (lf 68727329169461) (lf 68727329169461)) (node (lf 3228021) (lf 17180327963) (lf 3228021) (lf 3228021)))) (node (node (node (lf 40133315338245) (lf 13086654494) (lf 114361021104136) (lf 40133315338245)) (node (lf 139650796011694) (lf 136355549306992) (lf 140753998102616) (lf 139650796011694)) (node (lf 16443580645) (lf 1134999473396285480) (lf 16443580645) (lf 16443580645)) (node (lf 141304358887615) (lf 918844281589432392) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 55528894341157) (lf 94568939421740) (lf 140753326931980) (lf 55528894341157)) (node (lf 57730333810761) (lf 138546787024912) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449960523) (lf 1135001672419639340) (lf 7449960523) (lf 7449960523)) (node (lf 3309863) (lf 9372026971011221946454) (lf 3309863) (lf 3309863))) (node (node (lf 8633859947400709554314) (lf 900827140072210486) (lf 747687701855387684) (lf 8633859947400709554314)) (node (lf 44535388905489) (lf 819749693805658142) (lf 44535388905489) (lf 44535388905489)) (node (lf 9372026984762366017710) (lf 100061195714612) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3473749) (lf 138000521789476) (lf 3473749) (lf 3473749))) (node (node (lf 93091568025198314593337380) (lf 1144024269602144328) (lf 114361021169744) (lf 93091568025198314593337380)) (node (lf 1827019) (lf 1135019264605519902) (lf 1827019) (lf 1827019)) (node (lf 69826975260759) (lf 918834385179476022) (lf 69826975260759) (lf 69826975260759)) (node (lf 3539325) (lf 140750642249755) (lf 3539325) (lf 3539325)))) (node (node (node (lf 42334217674757) (lf 117660831105054) (lf 1098986069003108360) (lf 42334217674757)) (node (lf 1613893) (lf 100059182252048) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 7895990184446622285868) (lf 7449927751) (lf 7449927751)) (node (lf 141304291885304) (lf 1135017065582428232) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 100617059377319) (lf 95661806960675) (lf 7674593210272011567118) (lf 100617059377319)) (node (lf 7181279307) (lf 131948912050192) (lf 7181279307) (lf 7181279307)) (node (lf 68726792429645) (lf 7379517380278345973806) (lf 68726792429645) (lf 68726792429645)) (node (lf 3506479) (lf 16844505096) (lf 3506479) (lf 3506479))) (node (node (lf 129754184655012) (lf 1144014371850010678) (lf 1062939679261130788) (lf 129754184655012)) (node (lf 5839167571) (lf 95663149137950) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363537) (lf 918844280247222324) (lf 141303419363537) (lf 141303419363537)) (node (lf 3375457) (lf 1130512369261789222) (lf 3375457) (lf 3375457))) (node (node (lf 104465887019174) (lf 1144026466477916236) (lf 936856480001851448) (lf 104465887019174)) (node (lf 8523604055) (lf 139646433230878) (lf 8523604055) (lf 8523604055)) (node (lf 136905775308983) (lf 1080963973644025910) (lf 136905775308983) (lf 136905775308983)) (node (lf 94562496643088) (lf 1130537660848177232) (lf 94562496643088) (lf 94562496643088))))) (node (node (node (node (lf 1335431) (lf 13086916624) (lf 140754334679156) (lf 1335431)) (node (lf 94905178124558540946620442) (lf 117654187327523) (lf 891820484265033796) (lf 94905178124558540946620442)) (node (lf 106994141370981130044981282) (lf 819747496795750440) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905708437736) (lf 112156629106752) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1225023080250851336) (lf 92369916002344) (lf 96766552817676) (lf 1225023080250851336)) (node (lf 98531217821732469624815622) (lf 900814488306286608) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960349040712) (lf 963864884029161516) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3211529) (lf 136353132838988) (lf 3211529) (lf 3211529))) (node (node (lf 57728185999399) (lf 1144009973803499566) (lf 891803990382395414) (lf 57728185999399)) (node (lf 100344827939107644646129676) (lf 6443139088) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307497500845) (lf 8855355985369596788782) (lf 130307497500845) (lf 130307497500845)) (node (lf 3506497) (lf 138001863180300) (lf 3506497) (lf 3506497))) (node (node (lf 131404458746023) (lf 131948912074816) (lf 1098975077242667046) (lf 131404458746023)) (node (lf 103367511432038939215151126) (lf 100061195714590) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896691) (lf 117654187327540) (lf 16577896691) (lf 16577896691)) (node (lf 3244397) (lf 17181311003) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4764803079) (lf 138551552344080) (lf 936838887815544840) (lf 4764803079)) (node (lf 4362592303) (lf 131952334995552) (lf 1044943972181147718) (lf 4362592303)) (node (lf 7315726437) (lf 7896107275837910876200) (lf 7315726437) (lf 7315726437)) (node (lf 141304224719085) (lf 131948912312384) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 319523) (lf 1134999476013858856) (lf 11811880972) (lf 319523)) (node (lf 48933703852103) (lf 136351119163408) (lf 48933703852103) (lf 48933703852103)) (node (lf 136905372803273) (lf 94564443127852) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440927) (lf 136355548889172) (lf 3440927) (lf 3440927))) (node (node (lf 127555161366692) (lf 10939531316) (lf 140750776483862) (lf 127555161366692)) (node (lf 16040681615) (lf 1144046255204073488) (lf 16040681615) (lf 16040681615)) (node (lf 140203907735783) (lf 136351119573038) (lf 140203907735783) (lf 140203907735783)) (node (lf 3244363) (lf 16844783638) (lf 3244363) (lf 3244363))) (node (node (lf 1466419) (lf 963880284506996808) (lf 129754184122424) (lf 1466419)) (node (lf 778333) (lf 918844280247222302) (lf 778333) (lf 778333)) (node (lf 13724936101522781667380) (lf 963870381587300406) (lf 13724936101522781667380) (lf 13724936101522781667380)) (node (lf 3252619) (lf 891820486613844036) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760605864921497911300) (lf 4496818206) (lf 17181310984) (lf 79791760605864921497911300)) (node (lf 175926223028284) (lf 1144046255204073539) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906676933) (lf 1080956277062631464) (lf 15906676933) (lf 15906676933)) (node (lf 140203773386943) (lf 963880277192114248) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88255274414891845003001860) (lf 94568939520044) (lf 96766552883214) (lf 88255274414891845003001860)) (node (lf 99135754527527676485877768) (lf 918834384642424848) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726059) (lf 1144050656337707052) (lf 15906726059) (lf 15906726059)) (node (lf 3244331) (lf 136355548889184) (lf 3244331) (lf 3244331))) (node (node (lf 59926403915789) (lf 107214598209590) (lf 96768029556772) (lf 59926403915789)) (node (lf 62128917192777) (lf 94563637493790) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 136351656099892) (lf 62129856913489) (lf 62129856913489)) (node (lf 3424599) (lf 936838890701586468) (lf 3424599) (lf 3424599))) (node (node (lf 31339772698647) (lf 112163272949836) (lf 1107999869354557520) (lf 31339772698647)) (node (lf 2056395) (lf 131948912214046) (lf 2056395) (lf 2056395)) (node (lf 69826975031351) (lf 9298077847537477845046) (lf 69826975031351) (lf 69826975031351)) (node (lf 3441023) (lf 1130517868967493702) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1171471) (lf 131952334995486) (lf 108857557303304) (lf 1171471)) (node (lf 46734412128261) (lf 5637390352) (lf 46734412128261) (lf 46734412128261)) (node (lf 6912794663) (lf 94562295382060) (lf 6912794663) (lf 6912794663)) (node (lf 3162371) (lf 9372026963314640552008) (lf 3162371) (lf 3162371))) (node (node (lf 127005875314855) (lf 900815593925050414) (lf 1107982274886811662) (lf 127005875314855)) (node (lf 15772262603) (lf 918844280247222288) (lf 15772262603) (lf 15772262603)) (node (lf 110016382146554406048989228) (lf 900815587818078254) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3359031) (lf 16844783624) (lf 3359031) (lf 3359031))) (node (node (lf 61026049810447) (lf 109964249595968) (lf 882795692824231972) (lf 61026049810447)) (node (lf 64327672078421) (lf 136351119163422) (lf 64327672078421) (lf 64327672078421)) (node (lf 132507057856721) (lf 1080973869248479284) (lf 132507057856721) (lf 132507057856721)) (node (lf 3490145) (lf 1130533259983028262) (lf 3490145) (lf 3490145))) (node (node (lf 135252682399910) (lf 117653516222531) (lf 140750642249784) (lf 135252682399910)) (node (lf 17114587351) (lf 138555109113886) (lf 17114587351) (lf 17114587351)) (node (lf 140204310323415) (lf 1117024661197946934) (lf 140204310323415) (lf 140204310323415)) (node (lf 10939170832) (lf 138004682096728) (lf 10939170832) (lf 10939170832))))) (node (node (node (node (lf 106663500660870) (lf 117660831105040) (lf 17179967496) (lf 106663500660870)) (node (lf 1466539) (lf 1080981569252753494) (lf 8560226106682844512324) (lf 1466539)) (node (lf 1876163) (lf 1116992774420742184) (lf 1876163) (lf 1876163)) (node (lf 1024123) (lf 1144026463994478656) (lf 1024123) (lf 1024123))) (node (node (lf 47830836371475) (lf 107213658685480) (lf 17180049420) (lf 47830836371475)) (node (lf 13490512007) (lf 94564442800144) (lf 13490512007) (lf 13490512007)) (node (lf 13282160193960348811304) (lf 1135001672419377196) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3293453) (lf 9298239989218691383372) (lf 3293453) (lf 3293453))) (node (node (lf 57727112224777) (lf 4496818228) (lf 114361021104150) (lf 57727112224777)) (node (lf 114362968260804) (lf 139646433132560) (lf 114362968260804) (lf 114362968260804)) (node (lf 8855504637150434525356) (lf 963865983540953134) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3195205) (lf 138004547862540) (lf 3195205) (lf 3195205))) (node (node (lf 8781442908838841073806) (lf 138546787123235) (lf 1044926379994841126) (lf 8781442908838841073806)) (node (lf 122060220809414) (lf 136351656099870) (lf 122060220809414) (lf 122060220809414)) (node (lf 16577880243) (lf 131948912312372) (lf 16577880243) (lf 16577880243)) (node (lf 3309935) (lf 138001997414456) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4764917767) (lf 92369915805726) (lf 96768163627016) (lf 4764917767)) (node (lf 4228309023) (lf 16643784771) (lf 140750776631366) (lf 4228309023)) (node (lf 7852630117) (lf 9298059825442386935848) (lf 7852630117) (lf 7852630117)) (node (lf 139105000128748) (lf 136355548889152) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1368227) (lf 783720904101576748) (lf 17180327948) (lf 1368227)) (node (lf 48933166964745) (lf 4295393296) (lf 48933166964745) (lf 48933166964745)) (node (lf 9150666052579048063176) (lf 1144008871808499756) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178789) (lf 139654620758100) (lf 3178789) (lf 3178789))) (node (node (lf 7181017131) (lf 16644333620) (lf 1098992666072973334) (lf 7181017131)) (node (lf 999913480043151502) (lf 92363272028190) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16175194287) (lf 9298239972726016966702) (lf 16175194287) (lf 16175194287)) (node (lf 3440973) (lf 16845045782) (lf 3440973) (lf 3440973))) (node (node (lf 92487031301390908245950482) (lf 1080973874818842696) (lf 17181311032) (lf 92487031301390908245950482)) (node (lf 778323) (lf 136352864206878) (lf 778323) (lf 778323)) (node (lf 139104933028069) (lf 1135007169977516086) (lf 139104933028069) (lf 139104933028069)) (node (lf 3187075) (lf 107758045659163) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2885787659) (lf 112161125400606) (lf 127550328602632) (lf 2885787659)) (node (lf 565315) (lf 139654620758083) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 1117024660258422824) (lf 15369543845) (lf 15369543845)) (node (lf 9445881521099197104318) (lf 1144024264971288648) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1026915284316102818) (lf 1080971124496269356) (lf 1062927584632946702) (lf 1026915284316102818)) (node (lf 128107132035269) (lf 1080963973643681808) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727060930667) (lf 918829986595897390) (lf 68727060930667) (lf 68727060930667)) (node (lf 3391789) (lf 139654620758112) (lf 3391789) (lf 3391789))) (node (node (lf 11068532865973856010252) (lf 100066497658934) (lf 1044931881579905060) (lf 11068532865973856010252)) (node (lf 12396716473473078755400) (lf 136350984929310) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1657386792662171728) (lf 112155286831156) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3293529) (lf 1130533259848810532) (lf 3293529) (lf 3293529))) (node (node (lf 65424633258023) (lf 112156629106755) (lf 17181311064) (lf 65424633258023)) (node (lf 8389402717) (lf 117654187327518) (lf 8389402717) (lf 8389402717)) (node (lf 140204444672243) (lf 1080963973643927606) (lf 140204444672243) (lf 140204444672243)) (node (lf 117660831105059) (lf 1130534361642156102) (lf 117660831105059) (lf 117660831105059)))) (node (node (node (lf 25840603766799) (lf 16644595742) (lf 140750776483848) (lf 25840603766799)) (node (lf 97926681079912863791333380) (lf 16643244048) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 963864884029063212) (lf 15638257863) (lf 15638257863)) (node (lf 3285391) (lf 963882476215369804) (lf 3285391) (lf 3285391))) (node (node (lf 127005338427527) (lf 95663149137955) (lf 140747018272782) (lf 127005338427527)) (node (lf 15772246155) (lf 1080973869248479248) (lf 15772246155) (lf 15772246155)) (node (lf 132507057873069) (lf 95663954591790) (lf 132507057873069) (lf 132507057873069)) (node (lf 3211577) (lf 5905801224) (lf 3211577) (lf 3211577))) (node (node (lf 11142328850567594852366) (lf 5637668899) (lf 936838888352776228) (lf 11142328850567594852366)) (node (lf 12544308438262711230546) (lf 4295393310) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 132507057660081) (lf 112155823800372) (lf 132507057660081) (lf 132507057660081)) (node (lf 3195235) (lf 140754334040102) (lf 3195235) (lf 3195235))) (node (node (lf 35737953558569) (lf 13087014996) (lf 140751447654456) (lf 35737953558569)) (node (lf 1585320401457348696) (lf 774711500521963560) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9372063017957968363702) (lf 1144050657008795702) (lf 9372063017957968363702) (lf 9372063017957968363702)) (node (lf 100060054863888) (lf 1130533264412213352) (lf 100060054863888) (lf 100060054863888)))))) (node (node (node (node (node (lf 90119) (lf 109955995164688) (lf 1130534364192292972) (lf 90119)) (node (lf 499755) (lf 16643686467) (lf 1062977062656868408) (lf 499755)) (node (lf 942181) (lf 783718700582027304) (lf 942181) (lf 942181)) (node (lf 141303956300021) (lf 109957605818432) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 11745222791) (lf 139646432993310) (lf 134148203937800) (lf 11745222791)) (node (lf 112163609419970) (lf 1080956277062172688) (lf 112163609419970) (lf 112163609419970)) (node (lf 16577781959) (lf 1144008871808237612) (lf 16577781959) (lf 16577781959)) (node (lf 3416479) (lf 1144026463994544204) (lf 3416479) (lf 3416479))) (node (node (lf 8486322021408760414342) (lf 95663954616366) (lf 1153051256509267982) (lf 8486322021408760414342)) (node (lf 44535388872717) (lf 963882476215304208) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057823949) (lf 900815589428756526) (lf 132507057823949) (lf 132507057823949)) (node (lf 3506491) (lf 138004682096648) (lf 3506491) (lf 3506491))) (node (node (lf 97318524477583) (lf 117658683621440) (lf 9076734923155465437220) (lf 97318524477583)) (node (lf 48934106488855) (lf 6442876958) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445818464107210014928) (lf 1144026463994478644) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3457381) (lf 138002669371472) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630618117) (lf 131948912074768) (lf 5905760264) (lf 4630618117)) (node (lf 4362575917) (lf 1135024762163740707) (lf 1062957271447437380) (lf 4362575917)) (node (lf 1892515) (lf 92365419708456) (lf 1892515) (lf 1892515)) (node (lf 2056427) (lf 138546787287104) (lf 2056427) (lf 2056427))) (node (node (lf 10256777044239291965446) (lf 107213658783784) (lf 96768163627020) (lf 10256777044239291965446)) (node (lf 15503777927) (lf 95661001654288) (lf 15503777927) (lf 15503777927)) (node (lf 136904835915977) (lf 7896125292435443646508) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408145) (lf 117654187327572) (lf 3408145) (lf 3408145))) (node (node (lf 128104447402149) (lf 112155286855732) (lf 17180327958) (lf 128104447402149)) (node (lf 14966988999) (lf 1144031961552699408) (lf 14966988999) (lf 14966988999)) (node (lf 69826572574827) (lf 1144009971320127534) (lf 69826572574827) (lf 69826572574827)) (node (lf 3162439) (lf 1130512367651176462) (lf 3162439) (lf 3162439))) (node (node (lf 132503030849709) (lf 139646432993344) (lf 1153035864956862502) (lf 132503030849709)) (node (lf 53332287348821) (lf 5637668894) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329415221) (lf 1144046255204073524) (lf 68727329415221) (lf 68727329415221)) (node (lf 3539313) (lf 138004682096696) (lf 3539313) (lf 3539313)))) (node (node (node (lf 108862792384647) (lf 95662008287262) (lf 140748628738056) (lf 108862792384647)) (node (lf 12819292335) (lf 139648916504672) (lf 1153055658985029712) (lf 12819292335)) (node (lf 6778560549) (lf 963862685006069800) (lf 6778560549) (lf 6778560549)) (node (lf 115457101795695841518534718) (lf 1144052852273938496) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 55528357437477) (lf 900827139401121836) (lf 129749620555788) (lf 55528357437477)) (node (lf 57730333745221) (lf 6442876944) (lf 57730333745221) (lf 57730333745221)) (node (lf 9150666052578913616040) (lf 9371909854331165917228) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3162407) (lf 1144031961552781398) (lf 3162407) (lf 3162407))) (node (node (lf 11745452171) (lf 100059853537315) (lf 140753461166102) (lf 11745452171)) (node (lf 1712209) (lf 1144006672784883742) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 100059853537332) (lf 140203773452463) (lf 140203773452463)) (node (lf 3375445) (lf 138005219033110) (lf 3375445) (lf 3375445))) (node (node (lf 64324987412517) (lf 1144024264971190307) (lf 936857585956028486) (lf 64324987412517)) (node (lf 614427) (lf 112156629106718) (lf 614427) (lf 614427)) (node (lf 138554908754148) (lf 1117002670965063734) (lf 138554908754148) (lf 138554908754148)) (node (lf 3441021) (lf 1130534361507938372) (lf 3441021) (lf 3441021)))) (node (node (node (lf 24740152582149) (lf 13086916638) (lf 936856480001851400) (lf 24740152582149)) (node (lf 1630403) (lf 94560953024528) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 7379481350381815316524) (lf 7047274567) (lf 7047274567)) (node (lf 141304224751857) (lf 9371909869724328706120) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 56628003282983) (lf 95668450787374) (lf 1153011674090078222) (lf 56628003282983)) (node (lf 127557309112518) (lf 5637668880) (lf 127557309112518) (lf 127557309112518)) (node (lf 68727060930637) (lf 136351119212590) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359023) (lf 1144052860461236348) (lf 3359023) (lf 3359023))) (node (node (lf 1062946280693907620) (lf 136352529563702) (lf 936838887815708708) (lf 1062946280693907620)) (node (lf 132505178579145) (lf 95661806960670) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107185) (lf 16643522612) (lf 132507192107185) (lf 132507192107185)) (node (lf 3490139) (lf 138000521805862) (lf 3490139) (lf 3490139))) (node (node (lf 93696104730988573316399126) (lf 1135019267223158860) (lf 140753864360052) (lf 93696104730988573316399126)) (node (lf 6510338135) (lf 131948912312350) (lf 6510338135) (lf 6510338135)) (node (lf 140204444672183) (lf 8855401025763917086774) (lf 140204444672183) (lf 140204444672183)) (node (lf 13086474256) (lf 1130531063778312272) (lf 13086474256) (lf 13086474256))))) (node (node (node (node (lf 548883) (lf 112163272884240) (lf 1130538762373087342) (lf 548883)) (node (lf 516123) (lf 139648916504660) (lf 140753461166136) (lf 516123)) (node (lf 843843) (lf 92365419610152) (lf 843843) (lf 843843)) (node (lf 1153058410315284712) (lf 1144024264971190336) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 44531361898505) (lf 92369915904040) (lf 140753058463752) (lf 44531361898505)) (node (lf 1630279) (lf 94561490010128) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 8855256905078282829868) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 9298122895628379537484) (lf 3547567) (lf 3547567))) (node (node (lf 22542605918217) (lf 1135002774548742190) (lf 936838887815544854) (lf 22542605918217)) (node (lf 100344237589254090412032012) (lf 1135019264605519888) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057627309) (lf 918829987132964910) (lf 132507057627309) (lf 132507057627309)) (node (lf 3408193) (lf 137999849668620) (lf 3408193) (lf 3408193))) (node (node (lf 131403519221903) (lf 6442999872) (lf 96768163774502) (lf 131403519221903)) (node (lf 65426780905495) (lf 139646432870430) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445818464106941382832) (lf 16643686452) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3260777) (lf 138004682637422) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1006706695) (lf 16644595728) (lf 90163711868936) (lf 1006706695)) (node (lf 8389107757) (lf 1144031964036055126) (lf 1153051260133146692) (lf 8389107757)) (node (lf 1990819) (lf 1144006672785080360) (lf 1990819) (lf 1990819)) (node (lf 14020088513050675216444) (lf 136353803845696) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10551960982613777399822) (lf 1080971124227833896) (lf 140748628738060) (lf 10551960982613777399822)) (node (lf 48933166964805) (lf 963865983540641808) (lf 48933166964805) (lf 48933166964805)) (node (lf 132506789388457) (lf 9298077842039919706156) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326231) (lf 131948912312404) (lf 3326231) (lf 3326231))) (node (node (lf 1044931881915957412) (lf 13086916660) (lf 1044943972181000214) (lf 1044931881915957412)) (node (lf 16040730767) (lf 139646433230864) (lf 16040730767) (lf 16040730767)) (node (lf 69826438291503) (lf 9298122879135705120814) (lf 69826438291503) (lf 69826438291503)) (node (lf 3293511) (lf 137999715434518) (lf 3293511) (lf 3293511))) (node (node (lf 131953275027628) (lf 109956800512067) (lf 114361021104184) (lf 131953275027628)) (node (lf 1549287205854937160) (lf 16643522590) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 64328208916533) (lf 900819985864589366) (lf 64328208916533) (lf 64328208916533)) (node (lf 3277173) (lf 17180876856) (lf 3277173) (lf 3277173)))) (node (node (node (lf 40134926016521) (lf 100066497314846) (lf 11811880968) (lf 40134926016521)) (node (lf 1441187619047702584) (lf 136355548889155) (lf 1153055660595642472) (lf 1441187619047702584)) (node (lf 15638241477) (lf 1144006672785244200) (lf 15638241477) (lf 15638241477)) (node (lf 141304358756543) (lf 8855355999663247949896) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 55528357404677) (lf 94563637682220) (lf 140753863868428) (lf 55528357404677)) (node (lf 48933703852041) (lf 139646432870416) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449960491) (lf 1144008871808598060) (lf 7449960491) (lf 7449960491)) (node (lf 3326247) (lf 1135043459901522006) (lf 3326247) (lf 3326247))) (node (node (lf 1417261) (lf 918834390481076278) (lf 7674593222366639472676) (lf 1417261)) (node (lf 62128917192781) (lf 94562295316510) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 963870381587218484) (lf 1974385) (lf 1974385)) (node (lf 3539285) (lf 137999715598372) (lf 3539285) (lf 3539285))) (node (node (lf 11363716799950966136882) (lf 112155823800355) (lf 1044949474571255888) (lf 11363716799950966136882)) (node (lf 2056415) (lf 1144026463994478622) (lf 2056415) (lf 2056415)) (node (lf 69826975260727) (lf 918834385984782390) (lf 69826975260727) (lf 69826975260727)) (node (lf 3359103) (lf 140750642700356) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9887797121270329483274) (lf 10939531294) (lf 1107993268392067080) (lf 9887797121270329483274)) (node (lf 46734412161093) (lf 4295213072) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 783720899605282860) (lf 7449927719) (lf 7449927719)) (node (lf 141304291885296) (lf 1144024264971386952) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 96218610196615) (lf 95668450885678) (lf 1153012773601722382) (lf 96218610196615)) (node (lf 5167996939) (lf 16643522576) (lf 5167996939) (lf 5167996939)) (node (lf 68726792429613) (lf 7896026214343152943150) (lf 68726792429613) (lf 68726792429613)) (node (lf 3195187) (lf 137999715434504) (lf 3195187) (lf 3195187))) (node (node (lf 1433647) (lf 1144014369366499382) (lf 1098968476816965668) (lf 1433647)) (node (lf 16309215443) (lf 963865983540641822) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363505) (lf 109956800512052) (lf 141303419363505) (lf 141303419363505)) (node (lf 3408225) (lf 1130517866820010022) (lf 3408225) (lf 3408225))) (node (node (lf 1107989974220161190) (lf 1144026463994478659) (lf 107758045659192) (lf 1107989974220161190)) (node (lf 6376054815) (lf 136355548889118) (lf 6376054815) (lf 6376054815)) (node (lf 140204310421719) (lf 136351656443958) (lf 140204310421719) (lf 140204310421719)) (node (lf 107213926793232) (lf 140754334384208) (lf 107213926793232) (lf 107213926793232))))) (node (node (node (node (lf 1597575) (lf 117653515821072) (lf 140754334695542) (lf 1597575)) (node (lf 1564851) (lf 117658683703382) (lf 8560181070686570725444) (lf 1564851)) (node (lf 1892581) (lf 7896026211044618059816) (lf 1892581) (lf 1892581)) (node (lf 140754200477928) (lf 1080976068271767616) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1225023080250834952) (lf 900827139132686376) (lf 140747017928716) (lf 1225023080250834952)) (node (lf 12027736550504384708614) (lf 918828887084204048) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282160193960349040680) (lf 94564442964012) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260681) (lf 1135019264605683788) (lf 3260681) (lf 3260681))) (node (node (lf 57727112241161) (lf 100059182432291) (lf 936839987327189014) (lf 57727112241161)) (node (lf 100344827939109294114897932) (lf 131948912214032) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127393965) (lf 1117004869451481134) (lf 139104127393965) (lf 139104127393965)) (node (lf 3522881) (lf 138001997414412) (lf 3522881) (lf 3522881))) (node (node (lf 131403384938639) (lf 131954482479168) (lf 1107982276497424422) (lf 131403384938639)) (node (lf 135804116164807) (lf 963870381587218462) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662547) (lf 1080981565829988404) (lf 16443662547) (lf 16443662547)) (node (lf 3211631) (lf 17181311099) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1543626759) (lf 139648916504592) (lf 1044925280483049480) (lf 1543626759)) (node (lf 4362592287) (lf 131948912312387) (lf 1062958370959065158) (lf 4362592287)) (node (lf 7852597349) (lf 900812290893873192) (lf 7852597349) (lf 7852597349)) (node (lf 1153060609606975724) (lf 16643784768) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 352291) (lf 1135014319756378152) (lf 17181310988) (lf 352291)) (node (lf 57729796874311) (lf 1135002771930857488) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803241) (lf 1080958476085788716) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473695) (lf 1135039055815114836) (lf 3473695) (lf 3473695))) (node (node (lf 1400875) (lf 6442999860) (lf 1044949469739221014) (lf 1400875)) (node (lf 14966907023) (lf 138555109113872) (lf 14966907023) (lf 14966907023)) (node (lf 16175194343) (lf 1135002771931267118) (lf 16175194343) (lf 16175194343)) (node (lf 3293515) (lf 138001863180310) (lf 3293515) (lf 3293515))) (node (node (lf 3691421747) (lf 109964249792584) (lf 130853695766584) (lf 3691421747)) (node (lf 761931) (lf 109956800512030) (lf 761931) (lf 761931)) (node (lf 13724904574675183108148) (lf 100062001102902) (lf 13724904574675183108148) (lf 13724904574675183108148)) (node (lf 3277175) (lf 1130512371275055172) (lf 3277175) (lf 3277175)))) (node (node (node (lf 9740205152082650513412) (lf 13086752798) (lf 107756703383560) (lf 9740205152082650513412)) (node (lf 175926223028280) (lf 138555109433468) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906676901) (lf 136350716919848) (lf 15906676901) (lf 15906676901)) (node (lf 9445881521099734106334) (lf 1080973869248577608) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88255274414894044026257412) (lf 94564442988588) (lf 891790796242731022) (lf 88255274414894044026257412)) (node (lf 114912455614661) (lf 100061195714576) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943787) (lf 9372080991117006307372) (lf 16040943787) (lf 16040943787)) (node (lf 3309867) (lf 1135039055815114848) (lf 3309867) (lf 3309867))) (node (node (lf 11068532865973856059428) (lf 963870386754863158) (lf 891809494249029668) (lf 11068532865973856059428)) (node (lf 53331750363153) (lf 963864884028997662) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722695761) (lf 1135007169977434164) (lf 62129722695761) (lf 62129722695761)) (node (lf 3539287) (lf 1130517866685792292) (lf 3539287) (lf 3539287))) (node (node (lf 65424767508519) (lf 963882476215304227) (lf 140751448440912) (lf 65424767508519)) (node (lf 137453853360330) (lf 16643686430) (lf 137453853360330) (lf 137453853360330)) (node (lf 13798732086116386390070) (lf 9371864823832450269238) (lf 13798732086116386390070) (lf 13798732086116386390070)) (node (lf 3506559) (lf 138001997561926) (lf 3506559) (lf 3506559)))) (node (node (node (lf 17043571204107) (lf 131948912074782) (lf 1044943972181000200) (lf 17043571204107)) (node (lf 55530505150469) (lf 117653515780112) (lf 55530505150469) (lf 55530505150469)) (node (lf 108203214782563847118569510) (lf 900814488306352172) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3187075) (lf 1135043458961997896) (lf 3187075) (lf 3187075))) (node (node (lf 127004935774343) (lf 900827139535339566) (lf 140749300678670) (lf 127004935774343)) (node (lf 13758980235) (lf 109956800512016) (lf 13758980235) (lf 13758980235)) (node (lf 110016824868412175078228012) (lf 918829986595995694) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3408183) (lf 138001863180296) (lf 3408183) (lf 3408183))) (node (node (lf 61026049777679) (lf 112155286831139) (lf 1153029267752779812) (lf 61026049777679)) (node (lf 64327403610181) (lf 1135002771930857502) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507057856689) (lf 136352864206900) (lf 132507057856689) (lf 132507057856689)) (node (lf 3514795) (lf 1130534359494672422) (lf 3514795) (lf 3514795))) (node (node (lf 1107989974220161190) (lf 117660831105108) (lf 108857557303352) (lf 1107989974220161190)) (node (lf 2089183) (lf 139654620758046) (lf 2089183) (lf 2089183)) (node (lf 140204310323383) (lf 9298239977124063477814) (lf 140204310323383) (lf 140204310323383)) (node (lf 4496719888) (lf 138005084799064) (lf 4496719888) (lf 4496719888))))) (node (node (node (node (lf 872488965) (lf 10939531280) (lf 96766552817672) (lf 872488965)) (node (lf 2056371) (lf 1080981565829988419) (lf 8707800059272789360708) (lf 2056371)) (node (lf 1876131) (lf 9297978760649094119464) (lf 1876131) (lf 1876131)) (node (lf 1040507) (lf 117653516222528) (lf 1040507) (lf 1040507))) (node (node (lf 30238650327047) (lf 963862690173468712) (lf 96768029392908) (lf 30238650327047)) (node (lf 127008023060679) (lf 1080958476085461008) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282160193960214593576) (lf 1144008871808335916) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3326221) (lf 9372026965513663807564) (lf 3326221) (lf 3326221))) (node (node (lf 57728185999369) (lf 13086752820) (lf 135251742343190) (lf 57728185999369)) (node (lf 129756332400842) (lf 117654187327504) (lf 129756332400842) (lf 129756332400842)) (node (lf 9298240007368015970476) (lf 95663954755630) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3227973) (lf 138005084798988) (lf 3227973) (lf 3227973))) (node (node (lf 8781505959783715651726) (lf 138549404860480) (lf 140748628885542) (lf 8781505959783715651726)) (node (lf 135254830145746) (lf 1135007169977434142) (lf 135254830145746) (lf 135254830145746)) (node (lf 16309182643) (lf 16643784756) (lf 16309182643) (lf 16309182643)) (node (lf 3375473) (lf 138002668585016) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4765048839) (lf 94568939094046) (lf 91263223513096) (lf 4765048839)) (node (lf 8523341879) (lf 16644595808) (lf 1044949469739286608) (lf 8523341879)) (node (lf 7315693637) (lf 9371846801737359360040) (lf 7315693637) (lf 7315693637)) (node (lf 2089087) (lf 1135039055815114816) (lf 2089087) (lf 2089087))) (node (node (lf 1400995) (lf 878297596391964716) (lf 107758045659148) (lf 1400995)) (node (lf 57729259986953) (lf 109955995041808) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579048063144) (lf 963864884700430380) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195173) (lf 1144052852273938516) (lf 3195173) (lf 3195173))) (node (node (lf 90068884478223274941366282) (lf 16644595764) (lf 140751447654422) (lf 90068884478223274941366282)) (node (lf 1071971074081079438) (lf 900812289282998302) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17114718443) (lf 9372026949020989390894) (lf 17114718443) (lf 17114718443)) (node (lf 3457357) (lf 138004279394326) (lf 3457357) (lf 3457357))) (node (node (lf 16308953267) (lf 136352865214536) (lf 936856486444400708) (lf 16308953267)) (node (lf 778315) (lf 1135017065582231582) (lf 778315) (lf 778315)) (node (lf 1135043461982863588) (lf 1144014369366474806) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3219847) (lf 107760394633284) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2885804043) (lf 112155286855710) (lf 129749620293640) (lf 2885804043)) (node (lf 581699) (lf 1144052854756982908) (lf 581699) (lf 581699)) (node (lf 9003074085041038983332) (lf 9298239969427482083368) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 9408965512754617893054) (lf 963880277863219272) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125355601207458) (lf 136350985904172) (lf 1071934784021905422) (lf 125355601207458)) (node (lf 1044949476249747652) (lf 136351656099856) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68726792478797) (lf 95663149187118) (lf 68726792478797) (lf 68726792478797)) (node (lf 3440941) (lf 1144052852273938528) (lf 3440941) (lf 3440941))) (node (node (lf 130304007577771) (lf 100062001127478) (lf 1098975077108449316) (lf 130304007577771)) (node (lf 12396716465226405969936) (lf 1135001672419213342) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1657386792527921232) (lf 5637668916) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 3342681) (lf 1130534359360454692) (lf 3342681) (lf 3342681))) (node (node (lf 65424633258007) (lf 112163273048140) (lf 1062977067220303976) (lf 65424633258007)) (node (lf 6241820749) (lf 1080981565829988382) (lf 6241820749) (lf 6241820749)) (node (lf 136905775538391) (lf 136351656345654) (lf 136905775538391) (lf 136905775538391)) (node (lf 10939531331) (lf 1130537660177088582) (lf 10939531331) (lf 10939531331)))) (node (node (node (lf 25840603750411) (lf 138549404860446) (lf 114355115524104) (lf 25840603750411)) (node (lf 97926681115941660810297348) (lf 138546786844688) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 94564442865708) (lf 15638257831) (lf 15638257831)) (node (lf 3293443) (lf 112156629172300) (lf 3293443) (lf 3293443))) (node (node (lf 127005875298439) (lf 95663149309998) (lf 1153030365788028942) (lf 127005875298439)) (node (lf 1679437) (lf 136352864206864) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 1080959575597252654) (lf 139104127639757) (lf 139104127639757)) (node (lf 3277113) (lf 8255111176) (lf 3277113) (lf 3277113))) (node (node (lf 11142328850567594819598) (lf 10939433024) (lf 8560226089090658467876) (lf 11142328850567594819598)) (node (lf 12544308438262509879364) (lf 109955995041822) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303419314385) (lf 112156629106740) (lf 141303419314385) (lf 141303419314385)) (node (lf 3228003) (lf 11812167736) (lf 3228003) (lf 3228003))) (node (node (lf 35737953542185) (lf 131948912214051) (lf 127550328864824) (lf 35737953542185)) (node (lf 1585320401457348688) (lf 774711501327269928) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372063017957968232630) (lf 9372080996614564446262) (lf 9372063017957968232630) (lf 9372063017957968232630)) (node (lf 10939269136) (lf 1130534363923857512) (lf 10939269136) (lf 10939269136)))))))
set_option maxRecDepth 524288 in
private def p35514 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8c13e830b21414cfe16c8afea67b008c98d9185089a180a99dc47f0252160425f5339816a11d407553378f8a1dbc1fd533388fe02f499952c1816a07549608058a5a745f401a918725a64cc299ac69b0e161cc49664291a2f200d48be80590d361c2c3988291221d4cce98b8106a663097c238838505294cbe30591888523097c1c38290a65b062495c532b85a645f2994c7bd0d26015a993c76b0d994c96214854ca64710d424d532189364c7e965931da26a1e2a98dc25d08864c661bb827ea62f04a48ac53158c924622989c25f05210e8e12f872d05210e861d083cb07454c462ca8459086149a61329268a61f00c4052800500ad4c360118056a5fb078497e530b8042007c850530988e20e3c14a5307a5e200d4982c79100ae07d63b5869883e707cc10b81f4a5fb02d497e5303816a075c08a80eb25761272980c0b5022603a497fd2bf00ad4bf6234803b01d54bee3cd86aca5f30fcc14c839aa51f011494752f787ee14e432b529984964a62642c229044a089c642404b8bce012a2e4c23707d644322e1c2f30679148e2e4841b0b85147e29184190a3d4bd630e83e300d6436c279815b25e71f24370c7a50dc11b9638c86e4a5e3119c24d52ef8c0e4622976c13902f94bae22e80e0a5d3091c0f640d3816600940aa80d2a5b7165496d52e78c46188433646038b2a17122ffc5ff0846180a972c0bd25c7122408452e18fb21c2610a87190e114b7e0f292dd8faa1be63dd86f8a5b7120432485fca5b30e742fd47ab8f7e1eaa96bc0bf0286007296ac6490a994b4e958805880ab00d402a52d183ae03aa967c01508614b3623a92cb84be0a4a964c18d0c9a1532963c25f007e0a52962c6c10f5f1e6c3d752c3817a121421852c181d64afe93286928d7f1afc95ec7bf0d294aee932878a80ab097c149805525631c9c3de8692856f0b4415b8ef8a54f0de4931c7c70e971eec3a5513d886218942cd83d6a27711e425f513981664a2406b47c3846a0942343c7c30d0e1dbc1fe513784ba09f289ac7bd0e4d44ce0eb8c12a26302cc069462d8c3a18b2897c61d045a18b2894c625225144b612e8439058609f2894c59707ad448e21c82c70935447610086c70f7a1bea88dc14100c2022288bc351012544361db83fca1bf188c1fa85f90cb5437611a92b2a1b708bc2798630a1b308a41ee83e721af0ffc1dbc255062f1dd43bb871486230c441db8316a1ab0f641d683f88d170f8c2739262872b0e5434586b4a1a70be431383f70a7e197410c84d88c77188431c863b0b2a114c218467b8d2a19e6008867b0cf143461ff86450d8b49543b641818496197a024c44f050900260488031006a00bc0c0912d21ae00241979132801300c40c08035005a00cc88a911b005e435c0c392b9225e118c048912d0012012489a404b84921962024c585036100260188181006a00b40199115223600bc86b8187257244bc048912d0092012c0048001024a443421d849b0f1a19ec35f80d3029e05540d7857d226106060488049009600c4019802f005a060488e90d9222e4a9c05e848b252e4ae40828125221e1b1419c913a8d8b44dc231843b2246099c00480010d8a126c894878d0cf61afc06a80d30392053c0aa913d227206bc22c857b051a142c2e485c70bc2185a0c0c031006600bc8698181006200bc195832921bd060686a802d017a122c0c08105024a4ae4024804b006200bc00480010656436c86884630876126c3c6867b0d7e034c0a78155035e15f486e4181a1aa061c0c080bd04ce00b419192b0a1ab00c401a802f21a94ae605e847f025204120c8c0610322022295bc5db080e126a954c00b00024aa295ac1bf04454ace11482548eb74ab437e467d8cfa1d6c1d7465f8c46197a37fc79b0dfd4ac6031801ca55f4ab43c6428988ba0a22391c76b0e45434e19590d2a55b1efc35f528787020eba362c463087200240009287093601ac3c980d30d071a0c36252ab830a060411152a98872126c941827e8eab1e6c3ad46b18eaa1ac2953d0d9030e445a950c32b25414a7694e86b0a54b14940cf46918d621a44951c76d07fd435688d832b21a94a86194819ea53f02f4084529d8fa21db294dd28b07fd4a6631183f70a96197294bc0bd09160422943c463250d4a5621c843f0abd1e563da8794a527188431d52918f7e1c72947c48b020d4a363ca87b50e3d1d463e887508dbb1f1436e528ba4be1dba3aac7d10f811a2e3458754a5131c8c3b586c28eb31c743df87588cb3188c32c52878016000421c827d250b126c941c71d0f7e1e323d1c7a30ab91f3e37987bb0f8d131e0a0819a898b131420b84c68f431f0c27486870f42157a3d1c7cf0fa21e7a346c68d0f454a0692a87c083ef07dc93fc21d034549f605f80c1044549ee0a08168a4f301d40d152778c42145c31e526b846649aa93ac68d0d52024a939d26d04a149c638786f18f8a1bc2937c26904d60f5a930d2610abd49b692f870ea4d706dc0f2526988b20a2a933c6bd24cb1ef4363477b8fb21c5e128868f8d1e1c5a33bc6770ef61052375c7a50dd51b9e3e886e6a4c7157431892618f42497e3e287c2a4bb02a411b8255015e496e38692598fa21ac292bc7d70d731ddc35c52558fa21f3a12cc25504af1f3c3e8870c840b09641028256880702a41f582370159100620183b50801) (ReplayFast.packedGroup 6 0x1df62a581808bb3176402b4399873209f219bc33707ad1c0e264828b8a6210543cb87bf0ef9001681a917f0e06099c00282ab22fa0b248b9844f05154346089803308e64cba850c3e921a10036235800c86870bcc1eb433f867e0f341a14f558226075c88e875e8f331ed43cc4703a2f200148be82bd20690a463e887030429003626485db0f661ee43df870b0efa1abc20a800d014900168bf8005267601148a7804321ca40d4887802d22ce0a4499990a08e3b12cc2184291a29e459c089910f03aa4564850847308de461c8c1856b22fa0a448b9802300ae1a5434c87bf0ed61c74366931b230a462422685951ea90a4623e8290a143044c85092c0a6774cec00253538b2a17ea98cc38726314d2638586aea687112c26885610a394cf634d870b0e624c4a02ac07d00a94cee81a916722f200b4887933b22fa0e1c98c933d229d4c6612f9318a67b40d402090e52143022c850533ba2f2443c81a802d22fa0e1c98987270f7a1a4c9858052a633044c23a9319266b075499c4005800a40d2947c0bd251d4cbe3af85910bb64d54367532d8bda07ca380c03f0e014ca62f683a0a64f0994145531988da0a52395c3d1079a0e6a355c71d0f7e00fc39540598f7a1aaa002d17f00b24c2c002916721420024994914f0226015c34c876b0d9a102c887531783b2176a205c40b080a4b460ea80eaa50f05bc2984701a66211b43af4005a6320012356c2f3068100168ac86ad000a459a356c033005e4c5c8a740058d5a45e4985800500ae1a643b586cd0e02461c3af932d229d1d7e05a92d08e031a6c385875f0d2a1efc38e930b0c1245f48c2870126364a1a356c005265e461c996914f0066075c3569338800b001498cd0a126524c6297fc4c909e91ab6367870b0e621ab2002c005006600bc993914e800b00148c3932d229e4c2c8878473016a078497f80eaa65b4284994c08b264f456498bd0e525a7061c95c46ad806a4b32351c25f03c24c2499c846da64e1cba1d1c03300ad041e0188056800b041c8a7800522f24c2c8ac916722fa00cc02b86950d321efc3b5871d0d9a4af401980b508f603ac2379183267a15ac8b98291889e4d2213ec39707ad0016083914f006645f499a91670066015c002910f006607541c380a50d5a1e6c1d141eba59a4ca43934107820e45e48be931726a645cc88780230062015c34a87bf0e3a4cf2083c0bd08f600d498b810703a2443c13e8057000a45f41c380a50d5a1e6c39681ea84fb00d434d870b0e6207ae8ac932d2306053623692ca814f1efc38e931a80b345fc05381eb00b245f48b38113229e11fc351829122f101860c1815f00c205320f5c05926324cec02cc40b080a4d648c38059268646040f592d322f209f423f8433262e130416c918922e618342219184a5a74b4c9acd32f03d54d462ee8430a68707ac21e9350881300d49984059a29e00cc02c86990ed61b349ac42938b32088a0f5c40503d6453c019934322cd07ae149847d081210cc8ac81290aee12fa0f4c1e903d6088a204c40b080a460421e843f230a45cc14993530812461c9ad8033262e453a9adc0590d321dac3669317229e4d6607581d722cd102623e826505b20aa41f98f57072e443c0188409229e4b048b3440984ca02f498882f907ad0a4e8bc803522fa000420484050d361c2c3988295070e443a053d17f0526029a9abc2d909814d5638587b8a69f1efc3be8414a69702f40834293a6320a4c9a5917d0d4711f405e810b020a45640c390e5005e4d3c8b982d9089e1a8a9a7c02300a61a543df871d26364d42351c47d0d4613029a5c29308fa042c8be935322e6008c99d914f00664d2c25f844d269e461299dc29322fa11f499d535388fa0b6422784c2a67702f4085810522b2061c872802f2676113c2269173230a008c9a7d31b0bb2014a99dd33b23114d2e3519158a633453c0899166852300d412f810b0226453c8ac80bd05210a4e1499166a50f113c8b9472b8e524b32351c58123110a4e8bc803504be042c089914f22b202f423f8291820a4cb40c3816f2306439423682930e4e1cac3de87b50d261a8c041800300a5029e8bf80a70522459c9a5917d0896000434a869b0d321efc385876b0e3a1d7c366934f229e02d40198701230a182496891868e0311f438082d922e6097401193188e03099c1548701250d4d468c2860d23114d3e8be934b00021a543df871d08fa112c13e931709820b648b980232312097413f83770c1a46129a6c0b500664b4623992d0a69745f49a5800080b7134428e400180b2000402d534b8d2a1efc38e827d08fa112c25e82d922e6008c98d9185231218d4291534985b212f29a3c031221d4d1612e802304fd4d0e960910ea683165431a85be84fb15cc8c440a7a2fe460414880a7229e459c01980590d321dac366827d257a02d4075933388e64cbc8c3427d8066016434a87bf0e3a09f295ec1d5221d3d5605a847d01d611bc8c185690c9212f414c85fa814f459c05391808e030ddc1459172814f4ccc053910e8bb34af438e40a783a245f401880590d2a1a6c34c86930f7e1c2c3b587bd0e3a1d7c3dc87010d56080c13e9341230e0e241d783b1014e0f641f5823723123d5430691850b22176c2ec846b21a14d0623e82670bda1824154918505b245cc99fc023263509f699f917304ba)) (q (ReplayFast.packedGroup 6 0x44560188033006a4452958c033057a11d402b92b105294d5e22793568eb74d6c0e4875aa6ef00a49ad92892635065e02081968013002402b537580464dce2ec931a8f7b01043de5371885217129b7c2910db6056a9b6c44f264d4dae16c9326a6d31c3412a53678b3207029b2c45b01bd1d4e3a98390a6c70dc41eb4419885210642e24009801200029b0c45d264d0cde093932a86670ccc19b535b83924d6a9afc44d0c1a12f29aec447226d4d6e22280d485bb160c16e84c085eb0bd426c535988fa13023adc75b04014d560b7879aa68f075460953418916041299dd1372506126299cc03b03aa4b4299ac0290562035495792f0a65f114406e5159a2b21af28c3c479230d4cae22880dea643117406f472da3020e1c33ec67d0e594c7e1f986aca6330fcc1cd531583aa4ada37bc6f703c94c465918b2b074e2c620cbc197090a4a7a3dec1970f79460601e9180a61716ec218530987fa4c1e377876ea60712240825301829210c297bc3cb07a20d0297ad28309394bbe1c485daa5d71e3424a52e388ce10e499052d9a5061252896c30522594b4e179831aa5934cc41c292c8a59b10d42ab8494a5931cb495ec7550761135601d84d49eaf10e47ab4011813a00428acd13522b14aee21a855709311d663ac827aa56f10e4075406d80da19e294bc43709351f4601387d0a2c3456c1c49160a4d71a84041518983aa3d528c3c5690979461623d860926a5460e179831c893f1d1438f449d893e101424e517d88aa1e4a8bcc2f700c5436e7a983d683ef091c0fb50d1887212627aad15908db11b48b947d1860e44b23e2c6190b2a185a074c0e922b11b3e1e583d1067903a639886cf01d11efe0c487bd890a04123ddc48b05511ede23e82a88f6b122496c47a588d24c0a3cdc03326011e2615f93068d171874345472788d21c9a3c3c0331ea91e1601f93188f0708bc97a478185764c7a3bfc1d721a1102e01d840a8eef099498846a3807e1a8a3bac25f26111dae01f93348ed315bc96447678c3a436a055c0a9015502be05480ae8c67187431940d18166034206bc0b301ad035605980d484f7097413d428184ba0a023b2c1f924d502b605480ac852b097c14a40e9816a03a2320c61f0c81191e30f86468c87187c321462f8c3a18ba14bc25f052d18c630e86308c8b187c32247198c0e4cea35dc7190d751c163bb87048e831ddc3ba470b8eee1d02342c70b0d091a0638586808d3f1c2c34f469b8e161a6a36bc76b0dad19fe3b5867e8ebb1dac3ae472f8ed61cba34ec76b0d3911263d284488e7f1e9439f47338f4a1cca368c7a50da11aa63d286a888ef1eec23b402b8f7600aa379c7bb0de51bbe3e286ee8dab1f1436a473b8f8a1cea383c7d10e0d1bd63e886f48ec71e6c3db46d98f6a1b62369c7b50da51d163da8744837b1efc0de46898f7e1a22008c7bd002111de3c4847688931e1c22444158f0a10523b0c78308291ce63c084148e6f1dfc20a43c98ed20f2239ac76507911c1e3b083c88e0b1d9c1e446ef8ec60f22178c73905e11b6639a82f08daf1cdc17842158e0e085236ac705042906f637781bc827f1b5c09f46d38daa04fa344c6d3027d1a1636c813e80571a2401546758d0a00aa008c675002119fe33f80108d031a04008414d807205328b9c03f2671102615e8408888302ec97540d38882034a8b3c62325ed456601f92cc809309940244191808206422d0c6250b41195e31186568cb7188c32d465d8c461972082c0bd0209040e05e810281c302ec07040df8176037a06ec0bb01b9040605e8100850f0994143428d84ca0a3226cc62709b118e631086388c6f188431b42a984ce0aa20e0c0c103810dc6135837081b702ec06d463d8c4218f2142c26505091df61fb877c80c302fc030514f80824b4a86fc24921bd443e02292968513099414446c7843a08640f740eb88d202d436380ea87674c6c3ac83b2a06b154424a4f5788ca1b1c97e46cf8e161b3a26ac11509a922c617b831e8f270bcc18f474987ea0602357c0a50bb64d543574727822a1d7c363d2bb093504261e883a4800b001481a8109023e459a084d035000a4cac084469986f216fe3b784d78f8a1d22084d035268e459c393800522fa1b1c81a848f221e45e48c38109054201148a78131257a30ec2f68c1282131b1c002917d22ce1c9c81a910f22f2461c458848704ce45647ab86990b7e10142318469093e460c8a7854f031204242fc84d68b7f00143c985bf22e51a6681a87910ed61a6498548b1a2ce001424780bd229e04c495e88b10bda224a8c0c25f23111e4e011930522451b1e8be903522ce0014887803122f2461c3c9914f09aa4d04363517987124ada3c9d0350f26443c018930a8f271a6c3858793000a123c393804504ce122c15482e9017a45647ab85bf080a118c24f91830a9e0624971931509af153426b81e88b7f001424d9323086610dc8c091850b2a4c4414684ff25de16fa393d10f22f245f41c38726a56f07649978465256d09fe12e827ea5a302d407544d5816a11a4968406189aa0182393c00508ce097c81a8035052a1c9c9a0c7bd0d264c2e9858056a677114c9a0533788ce4b2a999c469016a03ac367870b256f1e4c3dc92b6a65f1c2c34d86af261d4c7e21b92f0a583021400e5189870e0a528bfc37b266e1d22872c467263d) (q (ReplayFast.packedGroup 6 0x2aaa54c5f7295153261e8833aa98f066ca5f819ea98b188c0c083d7090e166c1cb8600a987092c31185f70be24c0693e93010445530611b8233173152fe020934aa97b04dc0b554bb84ca099c16f54b987c6276aa5bc07d015d52d605180aaa96734d403e8be8a963166c21854af87ee195aa56c3e109d218c2a55c547086152a62f88430a94f13cca4154a58cca4a62a51c14505e952862f3877ca93f08cc939549d87de02baa4dc237015d52661b087928e731d8c39c54978a76069c2c4478384521bcc3c187cd041a52563478254a927051426c549181460fbc056526189ce0d4c93093c789ce4f1aa47c28308bd52362d2934ea9171f343478255291308dc5f6548782da05ac0a081b0a90b17842f58430a90701ac0ad54818a6614dc218547f85320b7aa3ec3f3068151ee0a08166a8630a641d0502584824092850c61f21414b6616992d8a84311a4a18540984525022a0ec0332839505615e9420a66b0094a0a4447888e4cd295bc2c7256d4b8e15892e2a73f090c9cf517d85e645f281ac463206951e621b942285bb113c16e41bd817206f209fc0b7027d1a1605b86848da702dc3694689816e1a2236cc2610db10bc613082f08daf098436b546f834a51baa33c3f128cd4e0611f9380a8a70fdca29535d80524d72a15c12928554e861f093a0a6af11f49ab547785924cfa3b3c22f0ecd1dd601e8774a25f49cc897547588b20a323ddc0450f7551ce310863d0a2213fc1eb836f086151c692a83f128ce172c1cf546f8496151c07884c6a8db49a49f8546b87b60d3c1ff54698f9a1a3c86e5467848a190a974c0ed25d14e061f69380a8cb17842f584faa8c7089c127546187e2496492a80ad03b2190aa2fc3e907f945f68be831ca8bb4f8ca2dc67325310e561ca80ac83bb4954322864107860774148502383fa081204ac0af20460252a2cc075015d515e1fe94558d8a190a88ac2472229514e2a285e30cad514610c81ab270f143c0b446a786a6024a352c0930d4a1a9c92c873b270e02baa27c04125c951267038ae328920d1c1a88e0123070bcc8c1939b063d513628b9292a8932e8c118824b19ea2b8c03e83eb015e49643b6944907fd512e29f8430a8930f6470154478d2202baa22c3630f25510e125853b0cb14d462f193508f13008c21c8788a883008421d8788a5b310e496c933ea06b10d481a52b7822a4ada2e1c3610b8503ae0ea80ea86330c6428c543f888e50fa074c03f01d150fe014943ea59f00a42239130802f005c967543fa26e4a2489840e988ea03a216bc439226d0a1616b8284a87b4a6c318543b85b60d02a15c57708fe50aaa1cc577089614729acc57708964d62a1bc163277550d6228858302561302a19c3f1015d50c621a8117093150be24a92830fa150b692d8252a68301149a0542b88961302a14c5e507351e1615e8784a5630e1c95854278bda07c29c5c53d033516862dd85a0903b0fc49c54815903a0e9c40a4009803e0022a12c4d125850a1622a8284a847119424d428586320a12a10c035283f046402b541d8226015aa0dc1d7181150661c292b0a82b50540695139a27244daa0bc30b059644daa0ac6c303ea0022a09c32b000950461f58206a81f08dc129467d870a19f4998540d81da04ca283c3ad15fd13ee27d85070861502e1358267073950261ee8250a80f199c94954058cce18e494985bb28011c4612986f98df21c42a01c147033d500628284f908614ffe1f383e91c65108e21184170b894ff60278096a7f7128c14f82de879b0f441e6839e840f02bc0aed29d07f905660ae820702b14fbe0d493eea7f3495492c8245279a02bc29293f780ea0d12084c3f302120d129fac3630d594fce1f483eb17654fc61798320a7df03b40ce53ed844e4ec2214c4530a3610a42e353eb88b603829f4c0f903e54f9e1f982a5068906862f283f50cb506760d0821903394f9633285e522cd4f8e2f2877ca7c3142c18d53df81da07ca9e9c53b27a54f766bb81f91b8d4f6e29191e6a7b303b49ebc6c703354f560f48130a7a7092c32e53d184ae190a081c48902054eb609c87828f8f4eb43e353cf8a564f3612283f10c894f2e2758e52a36b46d431a91b8a7930bec031537188a64dc428e532588464c929e3c3e30c614f1609c936ea787166c1b853c18b3a0702952c07525494efe14886db02ad1bb6376817ca77b458c8f293bb88ae03729dcc5e70cb51bb635c86eca76f0c4c1df83f8a76b03140ab821303994ece22d84570c794ec609c815a8ecf13cc1f186328de70f8c3b346df8de61b7a9d7c6650a76012a02dc45300b54eb63a5837ca7570f7c2ae83130622149c29482ef04ea09cc9d4c67f0ec14e9e28484fd08614e9611c8642a7470d4c2ae53a1845a16b4317539f8a5619129cec3cd063d4e6e22a9326a733172c0f9425184a24e5e9368630a5bb4b7432147cf845a1f3c31746b58df21ad29cad2550c894e4e0879192a7230a941d0468b86a61a2a9c7c50d25254e363e5874107f11e8e3d18644a71709143219257015d4e2689485c48f9f1f3c0e75387877e0c4a9c2c7050fad4e0e3a58378a7031754321537f836e0a429bec70b0f954dee22d80dca6f31f2439f8312a22f172c0f8511581da0662812c06b00fa02bc88b90238d521ada01dd115007600fc01e902280774454821803b2049) (ReplayFast.packedGroup 6 0x1c243e6862cac2f168c308561583d21df2b09c48f0c2d584692c9255222e087495254918bda4cb49a083a08ecb51942bb86168e231c443b252a5848a4a9235ac23d2921079605183ef03ca1ad40565271849e49c40e6560f889a1702b06d60d1aa207fc6db560d83f607f46b1560b9b4616e6ac18d9c8b6b16e420385b4ac130da4b03c52528f958161138156a9571504a555603868a0a641b45601844e056aaffc6671c6d426685381d5213157f61799499264e0c82859d01f216557ee1f88245015957e61229460a8670914a1955f786ca128c14d82e2abeb0c449be86f2a98b152ca6255f3847a08bca30870d0f821bd471094ad1c6957c629e93f4abdf13cc74955ed86a601ac04b55eb853e0b9aaf4c14722f1579e119824eabcb0a64ab255e386b2157aab2c3f32ac9578629280750339577e29e819cabbb19bc8de55db891218023bdc77b0c8957660a393c8abaf02fc05e819a893f4b0424f52f3a5e618b2a01c4570a3542ce078819ca03f150c2a48430893f0674a0180f90039077e11f83f128ce077c056435d893e0d72046c08d203e022c04790b2abab095cae9c22704a957461f99594ab9f0d843dd55cd80d61a92353c06b0d4d277e4ed89df003957263e695c90d1e1bd46db55cb8262228aae4c7c10f9a495434793810dea38aaabcd0452af15466a8c8edca22f495488b53b984924ee2ae3c5cb074956ce1798363068214ccad955c582721acc35b86dd0d521bac049817d068e14942c684db02b64fb41178e38842b0854a5b46ed80fa1bb4a5b55b5ab6a31ba10ac6b90429570e292858eab8301f440e55bf82b64dbc37183c70e160c4aadec50b0c7953be03e86a483bb090c37381dc8deb08e412a41738476495437a8173052116362c694ef0b0d56ee182935c9cd304c425d8e68ab73121c2fe5531a4b254c4a5b8df2ab6f12242fe467b8cf6015aabccedf2af22faaadacccf16b2560c664553d8b96185a822c24104862fb281fc3652a7940ae81f902b02364112ad9c363068214dc21884fb08b20c6aad8c5eb0c2d564623c9590a7ef1cec354831301260bac9fb55ab828206940b35393891e04c28aed5ab22ba4e4c82855abab56045c08e914aab5f4f242a4801d01fa068aad6d0552332043c8b155aba05a044481e55a9848655d45a04485890a1532ad3d18f02ee46daad2c3f70cba196c29f94a8a87750ec1a255a385360cfaad0c4a10c2d567e9d394cb08615676179958eab3718343345503848a0fc4a8193cc833309140cc559986720e82879c26f243542563e092552701407e80f9095012243caacbcef31f02047c7c5408da03e4064046904cab2b0bcc1a255939f023d9c0898ef2ab2311ec32f558f853256361f9833aaac3558482354c987e65322082c48900820412aa0d541217944ee25f913b08f61962ac5c47b0bf95616ac28cf0ab130fdca29944b0cb9561e1f782452702028ca8155859bda2e646f99583848255d2ac0d0fd03aa43828a9d19f208e04648a9557f897604c2abec4bb1c0d55ee2e5864682ff01f4a5b852b02fe1ada92bd0f10322088a0ccc1410332131c03a852524ae50caabcd5751dad55de35a81e6aaeb14aca5b9257a4ae4f32ab9d4db0862521407a81eeaae30ddc8fa556f89b6157aab6c3ed273d55ae29c94f2aad30fcc12485f92ab1559e1249522aacb1b3c1ce55638206443c1d05561a0760444847555f8cca548aaaec2290c5d556e2fc865eaab314e432f55578cce18e2aaac6e10d6d1bb629586ecaaa70f0c321555196b252dc637554f8e1a0812aa6c5cb1039520e09c9482aa97172ca3354fb869a53eaa8dc5252a35552685b808b21ed05ce0b98640aa8f0fcc3dd55458b9614943235543a9c652daaa0c08b20c554fe3309298aa7b12d4173553b89b6056aa9cc2f3064252649b05501a7da089c36e9500aa6f0d4c74455358292532a9fec34d27f95326a64839c8d4b0d4c1ef86a4aa670a641705531a4b201f40bc83c1015d54be1f7925caa5b49bc31d552b8a2218f2a94c5cb0ef9549e0d891bcaa4b188c3108edeaa4714e4a7a55218cc64a62a8fc3f727e954762859292aa3701d49fa55199a6a52dc5f455179a0e01f45dc5515980e01f45a055138b96184aa88c4bb0c31543e14c833eaa1b4a3c1d0550b85420e82a84c34d2a0f09bc1885505a532199429d83632989540e92b80aca22f445ca3355018e1e0952a7fc1a70282092c29d9443298e122426354fd983251845a054f7847253da952d3cd254a50caa6dc62729b505e605492590dce05e414854fb84de1c2c18854f987e64fd2a5bc3f1296d07760ee817aa9ef1f043e68717a8c21c5aa6cc5e729b105fe375817ea9bb537469954f587ee1972a79c665009553c63c18bc6a4eb49d435b54ef896e06b2a76c24f24b602b2869d0d326a105ce109817303c55286a50945aa9d7090405754e9a4be18c2960c087258144fe8d3913f03aa47f2a4ec07d04825272a73ccf100fa2e62a72c5a30c5d4a360b5857b02c913d694684f4a98b0fdc17994c50675538e92d8254a9c312e4a06c1a92819537e11a823716e1537603e8be6a9b7051411154d987ee196aa6bc21d26015356077813091b3235446c8430a9a728d451c8430a9a313a465454cf8c625336a4a87cc8e9317943a454cb85f213620edc96103fa229a0bcc17903b6)))) (q (q (ReplayFast.packedGroup 6 0x497c126842126661624ac2821304524e8414881370446347c0b985cb26ce184a0b9d2550c3e554c0b94533a9ca184a1e3c21504720f1c31c92930b7a16ec26d853300e214dca2685010b1218cc12a822519c655d45c346338e1a1c4c3468633120a24245b89629086118ceaba852b27462f1a2c4c2391b3a34cc5f382252a8514de0e882392cee14dc2c496750b1f089412a4589a526136c386871324b24954373868d2aa201ec48289092616344c03590b680f704e403d4537947234cc51a929309b608e4b3b8cc926163a4c03593ed0db6142692c85088a6746f4038d2930c7218840d7816302be01c495c918527a90f1e10a8239078e136c21082290dea1c34387925524be18b431885a3076a544c32143c7842a0f1c8f2853308424ccc11486f50e1e497c9d08169026e2f4c75786ed1a3d14ce11c8c8504aa1c3492c84212b6a13a46998509a96e2f9a1e3c215266608e411282550e1a495403892b90b960f1a27ec2290c611086abc8d3680e359cc30b4025804a053c17f80710d3a073c361844522610f1eb22964a842b38dc0bf84fd04290e562ef836f07350c562ef85e9274d085625b898d132208540d483150842501218ac2150a7a358c25b8e392c3208540d4898d132238ec2c484db062a0504284850f1c2a2eac1f183950f824964a1995df01e21f14acf4315896e08540d4858f068e162426d8e392c32325c1b18e1500d61d9c3e483650e7e381c188826f1c41085625b8d631b6e06dc71d823f0c3e26344c88cfd042a4a4ca02951d09b614347108e15192e0f7c035822b02724dbc0ad95bf078e1b8c1a3834d0e16381c18a829b04da0b8a10accfd096e358c6db81b71c7608fc30f898d132238e41168215175602a4a5b86b324be10a436a8c97026e4e1c70a83e32c3218cc26d858902ce14dc29980d90f8a10c23b2c26f23d908566b18e39045a33f46db81b7047e187c0d58c9702722eac05482148c8f121c89e44fd9c6e05fc4c68991096e13f4ad8940489fb05fc27e858d896e503227ec17f1ac638e411684b7131a264471d8cfd208a1634b238e2b175601f4a5b86b30d6e1ae436e925f0dd61f5c3b294511c2a0f8c27e83ed0b1214943235451896e143c0b4816d28a2087406c87c52ae51d9667e8c970272529c0be87651c2913f626d84fd0a120e54a4296168ecb0d8cae1458d82fe33f40d58c97027241144c689911c762eac03e94b70d6e5714375806b02fa385429283630eca1632214c13904561b521cac22d0c6505fe2148e37175626344c88e3b252618e422985bb02fe0e5428081a52afb10c4254842181e204ca1cace3b17560914949863908a616ec0bf967f1b6e38841f88e3509b6325cb418e150a3a573421084d109a601d4b018e2b0c0a1754051836d072a0ea4abe8616ad0726344c896818c724c2c07884a927d604c2b3fce210c7216ec5d5898d13224a4c22980ed048e58bcb3f901f2cad59fe70a8e3509b6325c28e95cd09a249e60a49278ac5f4c2cb17967b8952185a0bfc2451c6a26344c88cfd0dda05fc09c80e3192e140421884a92cf5580e1f9960328f9084e10981b717321bb4678567598fe2e1cb3a8ce2acfb17a415183a0acf704ccb3cc163026159de25480f5026510a671d8d631c6a2eacac18cfd08520694b2e8db71c76091471c95dd28c257ce3e095e3a7423882214cbab2bc636dc71c8c972be638e471a8c9709d2358c9068e21085258ce2d69210abc7578c71b560b80ea58caaf1ce351c722eacac18cfd048e03b464b84e91ac608b4974821d2c621e7c3e0862d0b46544430c8e07091e578a999cb872c16338a320d25f0c5a05ee36e86d5038e055a03dc52b2ada19040bd817d0aba156c03d8359266559d609c86ecace704a40f955efa252171aa68d4d11d2e33342758ed6a9a357bc27394d0abdf57bc66446f9aa5e37920f1c1b70466579c37c81e2ace316ec31c542d83f250b2b37d25b2bcd59b619787928e2307e4388566b81b204bab34c1710521599e22b8518a97b030ca5e56658032005404456638bce197a2ebc7630bad4dfe11d937eacc30fdc21894a90a8a197a92bd25703d9167e2cf81c0ac7f38dcb1f8deeacbf06fc0f7565d834a03b41238198acb706dc0e6565997d61ad47625657834a03b412384c68ef708e43bd52a5a4b2495495256559b9e37b49e38df0aca737c4a9ed3a11bb5191ea9e8646aa7354e40b55271836e07e493856518b960e82b27c1f91be1593611693c6a5734cb4b2380f32571592e2e585ed0c860fb4694564981b2171ab23c5ed0c2d591612186430c820fb42958ec0ac87136c2ae5641815a0784a33563f83f2367ab1eced927023b02b1dc233047237cab1ccb872c6a368ab18d25924aa50cc9e680752c614e4e06193928f370af423a879aac6f07e46f655cf85e60624aca95cf0681577e03a95deac6b08e41f8925d04aa01d4386925528ce4f34b19c5cb0a4a07dab18c525034558be2f5930aa5c3054c970553b8dba54eab16c5112c5716f431b555b8492556a985d2930c7213fc288930a8ddb09043765629848a4954a3394610b9633c407a81f2ac4f11f421856258a165112b11c0ed03ed53a686e925d0e1e0ed4a745621970e07e45cc54d984925362b0fc153039958769d08eb2ac3732340fc8c96ac33168c30c52df847e175496f93808e13) (ReplayFast.packedGroup 6 0x28e611c822504aa1c3c92f87a9a7424f1c73f46ed8472089412a870f24be1ea49d08a4514821bb45f547a997a627f44fc86edac6a4b0407c86ec8e130f1c4c8898d1c722eacaf1822d048a0fc43e0925924aa02b4a199467279a01d42e585250e1257246db810903c20a9494782990dda0da47038359234d1c264c6899103ee03e43768e1524c2123c30b8e368ddb57a400e43c79c6a3b5c11c822504aa1c3c92f83c68d4f06c42c482150cee07fcaee46779756560c67e45898b1238d2316d46728664f3429bc5cb00ea14941a6c3cd2c050856ad48c06830b05049e4801d01fa085204acbab028226344c886390b7a4a4c280967108625134a3a8185012a013c70384a705ca121c30b4185931a264403a93c92b5e00740c28215854e011a0b9d36502c9031e12194b680f701c410a8239036601ec6ce8c0f18fe574c38986a9018e36840b991631b3e46f449a89390232046c08695ed23c246646bf847f2615031e11c8c7f2ba61c3c92f870d24aa089c6078937126613a49de86310c5a031c1da83e1274a19142c885270a5219dc3d485b680f70854112807104720954389868d0e1a06cc1a6929302e6458c353853709b606cc062807b180e2d048de94fd03bb091cb08407b8dce495430f852b0272077403d453798aa0314664434d844a08e412a870f24be06cc30f8537069a1a9e5ff850983fe46f21a6c34d18b2031406d9162869b497c7ca84e9277a18b40bd8151216d08566b18071184e06cc71a8c97018a4ef426d84e9252638e20bfc22b02a207240e1870882e74dec9dd863680e3042c0388edd021605fc03881732c7e0d3410a965d17d10856085817f00e208521a6d63f042a03b4b1f834d18fe089cb1c434dac7e08941a642159daa08e45f495751a6905ce0b98215034a46f210ac215047201c4102870d24b25462109c225039d05ce8de8213042a01c40b981af1b3e081438786dd0e1a495492c929309b618e42d182250a12332c0328225047228f451d8def17d249c41f89433279a519c05680cb019a01e429485270b9e1a9604d93a88a130894076834dac6a2fa2032c13b00ca056a109c0711da905ce0388d9f042a01c4102870f24be3b6c9d08eb080e308540b98da31496291c03881f91be6084c31c92930b7a16ec1a685010dda10c21a6ceb32526136c76c8a471496333c2848d39035e4114b3b930b1d3201ac1a64509999e3acc94984db0c7216f476c8a47149603b4123962f0a3a3a64268814900d6068c03a8bed046e1a92109cedf1b460894a45961c80e308540b9821300e246f21a6d4ef17d901c631c85bb0b7a4a4c76c8da3044a291c5258071034a333c1a6963b1be6093c386871324b21aa45f686b51d8e407c284930b08623a6426986a70f8b01d4b0145098bd259ea1a6d4891db201c412380ed034a333c31c85bb0b7a4a4c6d18225148e292c12787130d5258bc28e8e99203e1422038c6390b46368c1128d39208a093c38786f1039e06dc0388df2842705cc10a8da31dbe0814387925f2c3905ce10a8173069a1f1431c92930b7a16ec51c8213034a1404b1083f11cd224e449a957c9cd308940fc925d12c2257403a90b30861084e11c96210426354463f94610cf71c34ae942138c7216f42dd8239042658841f8822503f2586c12a925d12c22574386870f0e2601d403c8077203e496492a86dd0e761aa434680ad28ce172cb3d895d12b6257c4b0929309b618e42dd85bd261610c46e784d306a601acaf696030abe0c440ac80211bca0b2c04e867a94731f141a68173042a46f431c862104720814386925924aa39a41128a389cd335445c383f1015a519c0f093672556467a51cc639034a168c51c82050e1e1bc4389868d0e1a49542ad929309b625844ae8b9928ce172cb408dcf06a6584c2af4a39834a08e46ce8ded199208940db94630e1e1bc40e747c5869a08543e29621147208941148da0947308e412a870d0e1e518492f96531aa11f163e291bc946b059406181ca8f8b08541a68173047206941028c850e1a1c3c92c925524be1f1451a8a391b4231fc5c384e90c5a519c2d195129473467c73493a12ca628e45f54e69aca62f4c51cc3f12c8128d60c38909aa8243f23e2c2050e1e497c6ce85379dae0f1e9d08eae869b05cc10a80ed048e0f1c310863924fa16f42dd834d034a595c0cc8873203d0d361a685370d3b08941138c7e8a6f08e407682552c6a1c4c3548536869b18e42dd85bd048e188493e9293147258bc1a6869d0a02534c376d4852cf51a7612380ed2cee04cca6b934303350d3674984db048e03b40d28cc90a3a01ac2688149034601d45f394330d661adc36e86a902b2024c061834d1cd114de31c85bb0b7a091c310927d252603b44398b59203e58bc5e3851d0a1349e435343c782e603b410a83c71b4208a4b1c43c7842a05cc0768239044a0954b1a870f24be2fac9d08bd282e7085411c83c70a6e05cc31c85a3078e0854102870f0de214246718cf10d1708942adc1b7039d142610a81730a120814389868d0e1a495494984db0a5655b42ae855b091e46f41ac8353068e18e40d7944d28ea3a24a3f8e4c8a1308e46ce8d33044a093c284870c82e70f1c10a823902e614de10985370c67338c0fc8cf08a6f55d4b10442184521a2a109d6371b3905ce11c861f040a3ec47d6870d0e1e)) (q (ReplayFast.packedGroup 6 0x10820c8c19103d1108676a8e371db6108474a446f832e00941fb865d049258fc907944f233e11bc0d7814f0216188c2c4812b08f645c483180330042195430083812c1e484422291310d7a44d414b91f90d8f0e5c1994655804211ec20d8595097a4844155844500ae1afc8984589832e00941fb865d049258fc907920b1daa38dc5f48d351db6154411494e88037599400d8430832f009494c8196864b03b436391148373115c0704197864a042c8de858923d206e40cb90f729ce07648904197a3d200941fb8657032e0cbc19c919923ae472c0eb8f5506b237b22c4c589064a00948de85e70bca1954aa490548cab01d4a2786ed233207548904589804a0c9431c92930b7a16ec2c481b90c2e009437c83250c4612a4384865507ee1b7a384c0250c4643c487a83f70cae49bc29f9425086243a40eb895c8df3188cb3283f728a61b7e32b926f289516262dd85bd0bce178c304813527d604cc280801725c9156e22080e108ae0c6a192c02525320c92299c7090a650c962c486df0ab61954012853f28a60fdc0dc94e729ba188c9378617097604a4259951708620d6437c8325227d1956437807d1209156e36f85890a4a06e43d1865521fa442c30b8613097604a4877902103ae1e1c6f68db7173233c46f8822d0ab653a43d4c4db28d919560d780250c4651340dd8639252614042dd815f26ce185c11184bb095219541b494d3002e4f2493789df003a0d4c49a898d12ba07e487c47a38dbe162401283350a7e1e8c259802528a60fdcb32862324de1be421847a38dbe185a37cd1290c251b7e2c481af0372009431186530bba178c328927d0dbe49bc37c958909661e8c012853f29ba188c329927d0ca2178c2f285dd221e4f04111815f0c320dc43bb83d705ca0c94a8b850906b2022c86246f9804a06e40d785890c461774328926f1472194c93e87a92b1212cc88290e70262042c88786f9204128e6311865324fa17740cb87a92b1212cc0984589804a1624a574a35844a49722c4c1af0372009431185dd0bca178c2c4807529ba539c1fb8a35097604a4a8b8359227e1c441b44a358dbe1e8c05e910f2b2a0cfc1a2836905f254443bb82e48f5302ec06c816321a516260dc81af004a17742f186df0bca042c37685892b0243bc0948125221e441481090e70df3510487f4589804a17940dc81af0bba178c36f86ed0df21c24311944f07ee1c443d484bb06d244fc1a985888f5317743d1c6192c9204c2388c2f326c51c265f380a31d811be60dc80250bca06bc2ee85e30dbe172c8a390e1224e14cca2786f9097604ac3049111229245040e48d951ae60ea46c546f9a2861544b3c91448ddb36dc5cc8df104521be236fc1bb0c724a4c28080170c12058c97281308d4f583460c8c0f03f2309a33bd64f1b41162674b8d131c2a35fc03d8e7e8ab736dc6f884211b9d14ce6f68e351dae08a471a8d9d04661c42284d08f2106155c8484491a33246f4085810d022a458c8f0845122750f1e93794b107ad08560ff8e368037005c00d808883cb08740f641cf970e01f467141bb8a2658aa0dcd4d9004906d60629154830b06dc11e81e482e71b7c0ac407b845207e49d0926d0f8501c605192de804b01c40128c5b17da38ec11b807b036a18e40b98edd2526140431c8453148e292cb388431258206120b9cc5b1b4638ec0ff822517da08dc12786210e1a34e40d8807d02e604dc10e821924ae54c20dacda303fe0894127870f0de21b7466786392526168c26d93b480f700945f68e3b046e01c462d8da303fe0894127870f24be0176b0e8ede804b01c403d80251b3a303c5c382452aea338c02e8d631b3e4a4c289850107e224d449c9671086202546a895872046365438683f328e20a8c1e893f8812b521407d81f280bb2e1c1228da11ac608a412a870d0e1e495492f94670b96362c1f085331b3d009603d8071004a1884a2686392526168c280851300ba025411c822504aa1c34387871324b24954378873b0d1a08540da83c728664f3403c80770a4e14a428481ff0ab64a4c26d86390b46256c4af8dcf06a6157c24881cf037206ec6ed8415275601a4340450980e201ec012929300ba025411c822504aa18e42d1870f0de218842808513036a0f1c45388a31832315cac3967118a259f421843c7973206dc28441b58472089412a870f0de20504123822324fa06d40df85092c6a03ec21883c7114d14261128b41078f07fc0e7421580e201ec012929300ba025411c822504aa1c3492a92590282144c280862117ce50cca3393cd00ea172c29282151bda3b54b1e96712cfa534a10ac24703ee088c07d81bf29a50256a268c271c6a2eac70a824507e20d4c10a960d1c6e02548de4215a526136c5d58245289a38541a983f10f4614944c689910282144c2808621048e088c0df843101f6066c04a8e3680bb06c42c482150a1219da012c07100f6187c35383c70e1208e411282550e1a1c3c92c92550de2497c37680252caa1ea45f5862d2cb1009611281412ca606dc0fc8a3503963eb485e906301860a4402e808b004a43f4087818722a51bb611c822504aa1c3492a9259029e1bb451c8c591d2e2fac0ff835328664f3403b8527048e05bc92a93cd28ce4964a1983f1015a02a430f911723fa06d41b4829105561a14398814d23f20a6476283892409) (q (ReplayFast.packedGroup 6 0x58cc72b4c5387d231549d24c298c161824256844b09664a4c83691f3185231242d68c53183607e4a3f4c538bda529c62951f38c161824256844b252641b48f98e230b5a522c0fd8db90bda38b4a53c3a92495522e90283ad1c6947ce3058609095a112c227929320da47cc0ff920529130b24831547f8c16182490851f3a3e6388c0ff91f4a3e716b491691f3075207fc0fd8e2d0bda36e2836c4ad096241b475b8e73075a3b5a836c60b095a12cc71f8c5f240a07fc6d246c587d60ffc3629466a06741b40e49056a06340c41579032a8ab51548385457a8ae40ec0869062a8af454c83887bb055e41f2928d25115fa0d24585525186ae0d447275249a49249423acc759075d466e1f4919aa8ab45dc08c91f4a8a30d541ad8af4a897001492381c923f951063dd85ed251d0ece1bb83b2a51348148c5811921150a069448280a49349241bb922e8b6b4b142da512f844a13a4897543d87d208a41ff876d0ede495492f93a50c5e172c2d18614a72f08a427493972ba515762ae868d0ee511be330846ea84b092c32c42f589fe0bd23e3d3a10b5a1f1a8f0d1e1067d505608e9440a7f30084a0a53d5847a52d296dc60725b54ef604295d88a87150ca9a53bb87e24fe29dac22b27694eae1ee943ca7530e9c5e1519987d246641fe510784ce02f488353a3a0d20b0c8425395845e18ba9bdc3db07b227429b7cb9127022eca9b3d191136a0e9c4d85333936a25344e6958710b546461d583ad13ed18063009432a09b41340879190a5bf0fa41f583e717c91bb603e86eca5bb0fa41f58a80a57301f4a755281a06e130a93cc24d044549b61e783d50681495e1f9839c8a670f2c299502fa05e0ffa905c48b0861480e1ed83d91d0547a664495871929479611b95d2a3c351f415444d987b60f64620414b829613628ecd057056241628eac2cb2359413e8ec904f023e46c28e9d1d318660e9c61a51d3875a0eac62351cb88620514acf51a7a27644f28cec3e921ad44f6834913d2109315662a87d6a33751541ff5199a72a1db28c9c3e9274946168d7904d232247543bf91d2a2d70fa411c822721ad458e1f4823921ad45463288400a29308e48505147879e0f5419d51458596486a8a1c80f0692202289dd13b244a0acc91a513fa27641a489ec2b120e944ee15f82cb242944961ed83d91c2144861ed83d91a1d445e8d8904f0232456a37ac2290de944561d68810a22308d4ae9510b844e1bd2883c48b09f544161ed83d9160942d616493768dbf1b7c5334affa16a2bfa87fc3dd07b2389a87cc23f03cd43de2ea8e2e83cf4b740f350f584722d12874d125240607848cd49d587b60f644ea50e79da20e9c75e50e187d2515a869c0bb017a04c281bc0bb206d42d61a48b0ca1671ad44c3509996ae2f8c2798bc4a12f08dc12a508f87ba0f6c587505186a23802822c4d706f140f66de86b51c6140de05e812c8be309242f8965ea05f4a74056415d87d60574056502b87ce0ff2810d021206e40bc088811d205540de810811f022a40aa817d02f022e4532810d021206e043408c902aa06f4674087905ca04345ac8a88113206d3eb67d6918f2326047c81e4fad9f5a414408a90489f5b045c08991b29f2b16247174f55a13242c2749c3dd07b62f32734c227045223826edc3dd2ab9362e1ee83db1c3533261ab8e5298ab1d041ff45078a0e2c62607c50f28892d1611494cd2ab928ee5f083a717ad195611b82350ca928e68ed90b502aa456a3d1c3eb046e511a388c3eb24b91c2671283ad1c151be63c18b448ddb0904a0846df8de629fa32ac23316c919463bc868f040918461ee83db07b23a12301c237015e180692c954e8b130e9c712420787d608dc103453387a20d12284c741080112461ab83511ca111bea29930a884308e4a44405b8c72016c949433588a614720e7d2810c6100960308025039e0924353824b2a4d073e19a81cf2c1a00940308420839f0cd4012862300c24a641fb81b10cb64ee42488191237a43dc10a81ce866b01840128c27181e0cd460c81f908434a64a934335981e309c1128b4121be31441f792992a2a49720cbc44b08a618420afd3c104450186030819702be58fc8de415f804a4a64030819702be52cc87b415f80c200941fb82490cba196c0e8810b0c460cbc19c91d72396057c7aa81912331057e15a91dc80c301840cb802508424a6431c929308a6009431181af02be17142cc8223049258fc31c802507ee195c89483351211108603086392526114c0cb860280c3009494c81972966065c030802507ee195c32d8525049258fc87e832f1c6e2fa469a8edb084208a4a7481e589b61e4a030c06125320092030c1972966065c012806121fa58fc86f85f103ca04acb0790e7221207246d08d63170e3654114952e83cb00943118197035e01840f2865124de43f4b1f8025220a188c124927d2b4a03648738131021607a4810815f212e441c048933522020afc19490fe83cb009487e963f049253d2030c0250c460fdc237926f0a7e0cbc3299665032e06bc030812902560794b1f91fd217a024483141e5804a52a40f2844b02d50186012846f0a7e12040d7806121be17bca27801b01b204c2030c02508de0cbc3298525032e172c31185892c7e4f0437691fd217a088c299809100c214222c4c0250c460fdc0cb85f10e22) (ReplayFast.packedGroup 6 0x86c0f6813308a22fec31386250e4a253421849599ed23cd47ce86a31f552536133821f043607b40858c11129a12ec4ac8ef51ed23cd47d08f9d18523e6a4acc3cf07a6099c1d289671e623db47b88f7b070a07644ac496784ce30444b38f471e7a1c0479c496783aa259a614c023256125361e783d304ce0e9410f821b03da188c4a689b5139a17547d58f7b03aa3d1a608cc111e023f5c1598fc09823304477b82bd1f6d304615782c91df12fee3138625079e188c23d8605281610c2447c88f1f820b0c7f2488f858e0b347dd47ab86523eea01fcf9d007e3da2392c6270c4a02ec132845d08611bf623384691ed91bee7ec8fc305663c0a21bc439086e3f221aed5bb060a0d722d8c34f09ce4eaa27bc43905624bc2258c377088616da205c469093500f601e838f052d0e8e23c856909810c9e29590a084ff0d6c03e827e864708dc1f590d685b708bc27493aa84ff0fac1ee944684fb0fac9d540538c160e8c142805305b609fc13e812923520b248234285850a13dc83e427d85b6182c15583a300a612c413f83270b62411c78687bb064609f213fd1a302524712100c6bf26b5014e305860900a60b6c1d1840b02160aac23d82012462488c8e2943520e245dc010875b03aa44aa100c60b0c12014c16d83a308161bec16486fd04fe080237ec60b0c12014c16d83a308161bec16490928403182c304805305b60e8c20586fb06ee0b2408586fd0392080481446fd8c1640ea37dc10b055611ec916924b2486422c011914103aa16c43ad94352315102e1a384b084ff04ac82a420183aa080437d827f24ca102a13fc6fd0df61eac932827e8e3744748b945b5a2a6044c086903a85b7004423d82ab0982182c1d184b10b060b6c8e285b18592477227bd219059248f216dc01108f613042c182da896312c4838908b0582420a258c4b1059e0b2491144b1a45a0b1492143a380220aac99342dd80421d6a16dc60b20a90a16142908b056648b2142c2af057a41c20a6c893112a07e444740538c1648140a68053050a418c23d82cf05b90a16029814d0c16481408582ab08f6418c16782bd23fa47e4142832b217a0e8c90690fd003e00bc0288695255a034c16d40538c16418c0a6860b08f6449c01890bd003e12c402980090122042c16ed1fd05ba46f2258c60b240a449c25891f9070e00c499e44b1829a00449b543a3a17a2424048832b23f90b6e8b8943523790536305814d23790a061c383ae829b182c8fa92050c12484483194770e4a1a6c011814d050247f4893803100a6024485e42818c1647d490286092422418ca3b87250d36008c0a6801108f6160c14084c1021604a41d1919e8503182c8fa92050c12484483194770e421d540a68c2905b647e414083ae881b11d49634281870e449a13fc5b7081a4ce2008c44f0c160a04916860b0502422c30580110502481413f84b308a2182401182b32316492c3ad81d118a90a0613f8011182212cc227844b08a210cc304860b050212c427b90932076418c0148377039216d49ad44f78c1618242198451089e12cc608801104fe112c140907109630af41649177246247d401081c901aa1d6c35e86c103a249943d785b3081a486494791a3267244aa208d2c501a90a061409091059248ba140c281057a0b248fa9219246245dc010912b0eb607440ea928f23450a0627484e72076424c8388377259e00a4140427f802212cc2278451096211ec305827f28aa4a2416482af28ae40ec2f6810d22a641f4022934a84ff0044227814d8c164814a4491f481af00a406b40c9a3720ddc8d64011889612c4305801101924a4c70640c980223044259844f089612c4304860b019230f40dd962d18662fec0a68c308193182c30484b108a2112c2278c1100221c6c0ff91710c16182421984b108a212b4225844f1822004438d827f03fe4814064844f0c12182c90883b323e909fe0ff9205242247d49069171185200a4062827f0e3e1c843ca87af0b62104427b82ff069e0da4a25471b9af206ecb168d6f18ee35b40a6c4eb2491004660884b3089e112c22884b108661824305913900220534605906d03fa35220a6c0110c16182425884510896113c2598c112272053460981f923ea48348b884e709d250fa0a6c0111822182c23d860909621144225844f096644e40ff91bd23ea48348b884e726ba1c6c89a814d138e467a0a6d4bf251e040c87e91f90312053490749c7821e418a008c5e70bda182c30484b1089e12cc89c85cb002235ec72b8d70802312c42f385ed03a2182c30484510896113c2598c11227208a430e85cb1caa30fc73389cb138e2f040ff80a9046e0fbc10291f5242248348b8870d0e1e139c06481c724b24d7436a80ad015e1c6c02f80a10021395611c8e571caa47ce1f085ad168944e62e58d5b2272179c7078ba328ce1f4c92f93a11c0544e66118d5b1b5e07ec9028c291c0541b68fa920d22e2139c27480292271399e83685ed0bce399a836cdc10bca372a72bc23907da4f4437a4c55a47a4a3c8a081d5235130a6ab89210982312b42598c291822359430584b108a2113c6c68c551cae55c49024e579b1a35d40fe8d530bda365c1d4928898ab12b42588c291aea12cc6088d650c161824a3f81fd1aa617b4a538d969853182c30484b1095a112c259929320da30a461c8e0903fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1dd422b8f8c8eeb00f400f812501761bee7c284658c4e1894133920a880b101c01e801f024a049c313862501761184392840508ca3f647fe826708ae10c2232c01f024e049420384610e4a1014232803d003e049431383d5079e02ec7c28f931f1a099c22b8646880b10142ab8f8a880b042c7c1840500460c1489b92910f1a12747c54407803e0494779403d803e049401e8ef286330f74a1e403d803e04940938f8b003e049408586270c4a119c15f803d04ca11749618407264612742a786fb0c4e18847c683191f0d1bee2aa8f8e807b00f4351c01f024a3e0a2fdc6250c4612242fd45d98c4a188cadc457d9df60b34780440ba506102a206c6250c4617ec2fe838103a2103227bd3dd1c1511b62bf8fe2881b11b420644978c4e18941339626880f0afc01a90e4858715f427b40e98c4e0f541e78fcb1f6e099c32340b58bb24d1201ec10b0f1100ee31386230a9a05bc074401f821600f4095803b1dea3da47d1803308d2007c7d580b505863e6c20384390935101e3c881f50ed50b0e77a812b1f4602d4019862707aa0f3c05d826508ba191c7ce90e5079e02ec132862707aa11743238f9d1dea04ac7d180b508d2042c1618fa927d6058c9918fa485871e047d040b585960afc7cd8f9d090e1c9200fc03b1dea3da479a803d02563e8c08592fd24ca1e2c00f82c328f24fac7d4401f807a04ac01d8fa31ed2042c79a92fd24ca1e2c2348ef502c6007c7d282d12575007e01e812b00763e8c7b4810b1e6a4bf436492911dea058c7d28f13003e02d4161c2d31f4102d621a8f691e6a4bf4932878b0b9611a44ac84990bfe15447d3401f803e10d4a0b4059861644da01dc03d0256042c3138625017600ec2e582c300b23dcc019934d0d921b340fa84971f86097401180570df60b141338fe7016a03642038430816b11cc05a93eb01c2400421984570b223ff49a784c906523ffa24bc10b02563dcc9a686cd03ea172c392840782563dcc019810b1e36007c028808b01223ca47f3832b065e123202cc03d00760b0c0858407092e13dc3518f75086a154402c876385a63dc2351c49709ee149423282c30b96042c019934d0d9a49940fa878b19da1a8c3b58fc48d4713dc095810b0e4a123478e801f00120144168808b1fd20cac79544978586042c2a781ab092e127416882cb08823eec2c28fd0892f1e2c3c8926503ea4d3479880310ed611047b54407807600f4161810b092e101c302cf770ade3df2203c6a300661e9416982cb080d125e35184f7092e10d43028f74892f119424b878b24ca0164168934d0ec63dda02cc465092e0164019872680b31e440fa878b00b23cc40ec930f07123dc2351c4650a9e13dc3028f751e623ddc21a855700621d8c24d878b0f2244d40fa87750ed61a8a3b1c2cb057e1a8e2ff8f6c89ef189c31084f68c0b00cc3af92650f161b340fa84650c0a1c9c0049323086603840b18f1c8c0b00cc3af86cd03ea1dac1698407857e101a2ffc4830e4a1eaa203cfd71f823fd42418724858704ac0858f031de23bb416184070bfe3c1c2418ef90d460aec780440782164bf4932878b0d961d8c0eb8469092e101c2ed83891e0117fe31386210a9e154478284f782c6500a161c10b25fa49943c584690c4e189405d87251dee10e47ab84f7092e0b0c77c8efb04ce10c422b8f050aa20a561948f06807700f4095810b00760a547818ef11dda3c2c23484d5090e4994392878b1dee448c780429584ce189c1ea83cf01760a547b98f311ef600c424386470e4a116c7b58f790ed63dc43028694852b0a5424390031e8e135436681f50bfe0b4c7fc476b85964c3214ac03304ce189c31280bb0e4a10c4219845b052a1dac234803301d6126c79b8f451e7a18143c6476b852a3f0c800802300ae1a547f88605a52251da14ac2951f860e761648ff0852b0b4c1658fc0807700f4095821f043607b4085839d0e4a304401d82950c0a3c0c77893151ded181614a876b12990a5631286231e7e3d1c79c8f370dfa18141c08295263a13da3b5c1d517f61dac26a8fd897f7189431186cb0d9a4bec0fa930f00ae0e0401186051f9525367b98f6d0f123daa1cec03d0256042c230839d1ee63bc47988f6d057e2fec4a6869297f70afc0048f0e929b44d48c08f70873b00f4095810b073a12048018f0b1e8e3f8415f84d50d9a07d42ffc0091e410e76230803b007a04ac10f821b03da042c311848d129a07547768f3f1e720afc1ce85ff21ca2fea1cec3cf07a60e724a6c3cf07a60e74085846125a249943c5812b0c4617fc614894d034a3152676c4350aa2125a62ac41701c130a6230810b1fb230a494b8fe30c0e3f7a614cef905a63f5a4a6c6230bfe042c23092d124ca1e2c36681f50d961bfc97d841702562fec4a681ab01c12fee7768f3f057e4a5c7a486071e8925364a682ab23112536311862117f625347838fff057e4c3c1018dc91cae372a4a6c623185237ac4a68dca985314ac6e2894d1bcd2fee6768cef129b0e1c3c2cff1057e3c0201ec21f043607b408583cf07a602ec099845117f6253423084a9094a11e423e83a5007a3c2c7d58f7b1e8e3f843c28ff8807b00ec10d821f03da3e047c282210436066c311803d1e623ddc0ec838f19e637ac2958de6807b1d7c366872f007a3cca4b3cfd105663c324a6c0bb043e) (ReplayFast.packedGroup 6 0x508408f840b1ed110e60138435024a4bac77b8027086a049494880591dd5102e9439340858750847b34199804e00e47db8ef908c6154421a81251f3a047c868878d2522016478b40278072009c7ed82c31f09009e01e8c1d0652009c1618fc5200e118c782802303323f14092801f1fe60a049b2900885034c6c941912283330b0c6144027803e088410d802703323d9c08b87a4804f3e0c0138439024a3e3c231849a804f04943c692911f1a3c4401382d705fe03742bc8f9883334a849a0403b88ba066401d8fe883333eec01c8fd5007a3f9c21c812503323fac140903483333e7c01c8fd5007a3f9c7dd8439024a189c3118483033213d42a7854d1f0e062478c8f6f0816016227ac0391faa00f47f38f9f03323eec092849d0f2207d479d86a31df50a063c6929100b23c620ccc11f1df500e6140845d033200ec01c801f01b500ee0b18f868073053c01c8281033215ac7f38439024a3fa401d8feb0992154478c830b09ea016201dc199050215ac7f3803b051e007c1ea83cf0e5a3dbc08b8efa8ad70a04147914703320a04147856b0ad23fba2b5c62708f20f541e786230a9a0cf40c78f86833300e4140845d051e007c31383d50c4a0f3c31180bb0e421aac228847908624cbc3c0856b0a9a0cf43de818f1f1a086c311830513e20664430456b8ad615a47cc47818c4e18842b085188d571e0401c86ab112f0c1c788478180721aac1828307050211740b18f1c8d571c8401c828108ba1e0444b8f8b01ba3ff421f8125090a3dcc3558f1a912f1e04140845d051e049444b82df1c9d225e3908781112e1214140845d01ba00ec2ab8f75022e3c1244bc28108ba1e0406e828f024a3e3417185571c9d1e063c0872100760a04147801f07aa0f3c3968f1b1e1e045c77547818a9e1c8401c8281051e049400f83d5079e1e0444b872d11663ff47b9843f0d571aac02c48b3879e0f5400f828f05021c8439680390fa24a443c680390872119c0928c54912f153c092856f112e3e2a3c0c7210ac61e0244bc467087250ba3c0c28108ba058c7cc40dd8c4e1884b3340398502117414786270c4200e47e1845101ba31147e240dd80723f0c1408fbb051e189c1ea83cf0c4603742a785531f8e3e0c23c854d031e0cf206ec0dd0e430a3c140914681bb136c01c8fc308a20a047dd845d003e189c1108625017611e421880dd1e2a05a4184856b13c500e61408fbb08ba049423387211e4a00e439787911f06058c9668fc482c7189c310845702c61482390c03b05020a3c00f8ef7022e3dac3de914680771c8401d8f14807300e499b403b8e4200ec7e1801f05023eec22e828f1f0650dc7e283090aae310c7e8856f228d00ee390828108ba189c310845100763f143c085188e5b1ef419e403b8502049400f80bb08a200ec14786270c4a225c2188479228d00ee22882810e423eec092801f0c4e189405d87810e5a154c7e38f8308f2121401d8f6a8f030a3c7e88569228d1cb639688af0f023172396c4b5094622cc21847218e420a0422e872d1fd2007c9b28fed051e04943108fe506ee30cc6268c4118960b7c27384b51891016601380588e5b007c9b28fed08860494313862108ae146478c854f004e1cb47f3846709321e34948931b1fc91cb62b98fee8e431c8418283070e59311628c8561228d1cb600f8f1d286e3c42390c01f0502117444d812518620a3c313862501760b7c2288431094e311221bc4b529750a0600f93650e42119c1408e67024a10dc39689599e42126a396c7210502399c3c4872d06ee3c22396c7210502049423392a925c51c861408e6712b20a3c092801f1f861dd4800837705ca30ca140c01f26ca25643968fc31e06399c092900106ee51dc390875505023cfa396c4671cce04943968ef7022e3dac7c1857105863f1c7e290351e431e2c89a91811e6d1cb6396846712b2399cacb8ef50586045c6148f690eea3ea496c854f0aa212147d3472d88ce399c092801f023e4d9477b8f0906ee1cb477648a99152523462445718ae2121262acc5509313c4e61e8c330b5a302a733ce671f1216147fd4e679ff6395631086230cdd37ae0f781132265372e7b985cb0436087c7d181ef0226075c60d44858c4e188c0c484848f4b1e947824c559e1a045c7be4c299f4a047c7824c1d9ffa0b0c7c54bfb82264d324acc01f265525367e88ffb267e40523d5cc3f187214ac60147a585863bca3c0c4a708611dd600f93648e4b11741ea82c30641049609282ab26c2304222ec3d5063910162028ef91faa0b3c7eb4405880a3bec15a8f00880b0ae415e8fe4856f0adc77d82bf1fa90496202845d007a04947e182ab26c1117609282d31f82007c990440783ae3072202c125003e4c8477b4125880a04921cec2cb1e0104961ce803d8176114424b401f803e049c01e87a509161c940928405073b0e74781440585960b1c78041259dee3f0c1698fc0814f15b47f1403d807a1e0422e8405080e007c0928127021602ec232845708b6029a351c0310ed5029e7c580a71f1a1a8c7c340a780463e4424e8f89014e1e32351c55106523e3a22ec6a3007a007c09280bb08b91016203801f024a049c08580bb080a1dd43d2848b08ca1c942198f8b0aae12643c692910df63e0a3d2c03d0f03007c0928f848df7008c896445d88ba1bea3bac01f024a)) (q (ReplayFast.packedGroup 6 0x42c13591c9025250d48d2917b05c62fea1b9c26504ce001c09382ab084a10741b984bd00a618141d4437384ca099c003826b024e0ab62bf8284824f44ec15e82d30592485a003c26b000e0ad42bf82ad024d0ad6132826705090abe1fa83d6855b099c13285ff052f0abc15d906a84d70ad4156412784ce099489e4007855610941338265000e049c89f86ab2109049e1338265000e1094155846d055e0b1c3559076800f001c1c083a904ca099c14282ab083a10941328267227e421425e80070c16099c83a9089071e409a003c26504ce3044093908704d627dc003825b87ee49ba003c46d06e609bc50d83d914421f7420e842505560994133913f210a12f422182ad068e41d477e8eff04b628cc1f4805321aa42243b6877308e21644383868d000e13342658558800f4d3c3b087290dae001c14b426b824e0994133913f210a107421282ab097a099c13583f30df5049e1d4826708da0abc09390788df7014c1cd4127883a1094155826708da0abc1639077097a13041bb932920b225544c1810b04ce0abc163907704ca07e4029907b0b22075c0b19043024e40c21d4d19114360ea44fe46aba6be0a12302c26704d64c62236c26520960aac20e842504ca41a41339065057641ac26082b5025250d4820846d2061115e1fb845680c30184411446d84ca415c155841d084a41a41339065057641ac260810b097a0a14029935f20de40cc23645ffa0ca15ae1639076855b099c132856b20d241d4156907e8ad7099c132856b05720b1490a456b84ce099490d82b3246513d61f5823d205d126625a82de85c7499c9ad42b585c6099c13282b488f314948f0446d83ae1c6a15ac46d20ca0ad4833446d85820abc83942e385920b8a234c76f0801117605b80b90da909fe120827e88af099c135942888a3099c135886d2852222221fc26704ca10e625d82e4886b1cfc1864411886a10445104435874e280c208c35b10290d7e3f3835110c10b8e1338265059e0af490942c380a612f20b1c44500521044258412580620084a0f4117a06e225202cc22f09d20f74318403d98ae3b542498e6a80773f7480783851fe900e67c28f93070a3e22013c3511d35007e00f9321003e009c1a3803900764d0402284390072007c02c803d004e0d1c22e81251f060c14acb84348077045c7c1802700b2049401d8039007a045c7c585570df64a443c682c2822f016401c803d0076009c09281171f86008c21f8305226e1c7c3a281630c42188c1af854f0cde40120b1c039007a00ec01380911e35045e02c803b004e058c7b5811705c60c2478a42e3807200f4013834708ba049400f843482c7009c02c85570076049437d92910f1a50840b1811f1ed1058e092803b00b2009c2ab86fb25221e34a108305068e117400f8c4321a2118c3024059804e01640b18fc5060e3c720b1c059004e0d1c22e8163112e009c1a3845d08d1016601c803d004e0d1c1748039007a00ec013834708ba049400f83d5186201640b18ffd022e3dd49a0848b008a1efc0c391e080b300e401e803b01763e2c7c6811708ae11947b34039804e0d1c22e803900b211b47ed405980723edc02c8fd9004e0d1c01d82e308ba049400f83d5079e0c1437d8c312522045c3c68f6d0e5a037681a8fdc80b300ec01c8fb70046009c1a3845d024a189c31280bb08a201647ed843f060a44dc38f879501ba053c24a8fdd08f210c417089ac892b154c97f40dd803e4cba02cc039007a009c1a3845d01ba15cc7f1403b80b200e401d40598072016477c446d82c63e1202cc027068e117402c8f0502c63bca234c1631f0510e63df80a7830e49b202cc059004e049400f8f031e0e3bdc0538eea886b0ba461840a78aae10d43e892910f1a12542348ef1008a1efc7794059804e04947818ef708c63bac3e892910f1a4b32013c03900b2009c781803b807a3be2013c059007600e40538fd90072007c10d821f1f3a10e4013847b08fe129c7f08f6d03de044c2034027807210e47ce8451004e007c31386250c4202ec2188499116e11b445784e706c2226a24cc0bb0c4a189c228843100723edc0898f851eda1c948a78f271e2e0c2c045880e8873049400f840b286a3e12205cf9d0436087c23d847f1fc237ac7b641998b0a3952053c0a700b200f401d86210c464014074c5850cdd029e01e8f8b00b300e402c80a71f6e17fc7e340a780b200ec0748295014e153c01c8e551fc5029e01c801f052a3f747ce8fd703324d947ef8377014e31220ccc115087103a602c803b007203a47ee8199081510e67c285711ed9102e01c8fdd091e049400f8f9d023e0b940538c388333008c01384350072049431386230a9e3e142b88f6d0dfa00cc7ce87271fc212049aa854c81d3016401d83291f4e047c310862301d2153c337901081d3049400f93651fea403497a947680b300ec013855108c601647c18ef31f124b643ba8f9080b300ec0cc8463004e154421c840b252213d401384350072049405d856b023e12643c5926500b23f2422d846501d22fec7b54059886a049402c87751e3d15ae00f93651f5113d601d802703321544231843908164a442648125003e13d47cd94771f4113d62d18435091e188408f84f518be31842c2861889eb168c948894d0b0a22b4454440b88c615442648435024a007c3c687970932) (q (ReplayFast.packedGroup 6 0x9a41fe840107ca0d1c19d482f86b6100216ed25505b9208e2f693de8fdf01841338269068e56320f3c1b703cd1d161f4939e8baf0d6c2b3c243064d15761f4838a886f0f749ca435f94120e9c51242e1803e3d647a883771ec10ace343863085630884170426ba09a0012030c2ad00c20ac4135852513aa4524850824510ad0186159826b00c215741af8437105d0d7e15883e904d6018429283510a7a23ec12186450fae1ae4063835e8abb450c1a8835713590ac603082b304b609ac4f885670ad215bc12d826704ca157413382650692473c8df82b1238d159e12d826b13e2159c1a8883a8acf0acc8eb806104b609ac4f882b304ca159c2eb92448567018412d82b306ca159600389cc856709ac030856d0aca1d141a3852522920aca3a2d2930e8917fe0ed89a28ac70d1c29291488ac308fc850426b84d6018413482650ac20c6c2b1856723ad15861b1806084d709a4132834704d60c6a28cc2570de909ae03085610a1e136c1a3826b04b6099c132851910760d5c2aec2df1399146603085190fae1ae42ae8883106a031c29e89128abb14643eb86b90fa6497c03083dd0c6208bc42187ef018e14f445f451987d2018429293cd0c8a090c29e8848839f073c9e6442b846a0952196c55d08010b8600f816680c30b84196926f055a0b84411832d0bfe1494003842b10b61d1420e8519068e088400f866f201621b40b5806090db268c8a48a6290c30fa41f5888890b717fc1a38361138a27341ee90a1047225d2411c62305c20cb493742e18a4a001c407885b12ea26f411b82e10eda0ab442d83eb28d626b440ac26904ca0c72170d25524b20ab4003826704d209941f580af279a01d419e83f705c22732407c26704ca0b823fcc229278d1f9e114910c8fbb07e4112966f0d691f461ee822906451efe1ee82290b911ebe928834f28a11e9639f877284b7188c12d46fd84961bf23c0c075068e1e8a3bfc31704a51dd633195668e8b0f741ed89ea8e5b4a741fd47298c7215ec31e47278a1a501a22bc50b280d0ab651f845704ce099400382ad136d1c9638794628e430fcc2ff471b848e588c0d9961088af1c6c49c899108ae07fc453843f000e26da22bc82313221c6c012893904ce0814386870f24b2495492f8457149619bc11c85ff07ca0fcc9d28873143602b41c4838f23ed115e330845714891c6e41180250ce61b041fb85fe8dfb14ec0cf46fb8a1a51ea365d1d9057e0b2c8f546c18ce20092355c22d24e64e822ffc62124dd175e911830b218916ce1219198899708e4870445192721fe41ec837386b6099c13283ff0ee61a342af848f05c9076e0ed845113220f74265899713064e843e5874110060dcc2acc35b07fd132e00381db058625d224cc7c1274111460ed891e8587099c13282ac83b708a41348265058624e41ee81db12620f9c212876f24be18c426d8451127616c4190892888a30b0c003892312720f74114826704ca12d416f834706462132161c451000e26dc0ed83dd058626c4239c76f08db497c9d044518452114423683dd03b610fc23888a1113a0f9c9d0928b084911c60ff820488db001c4db8939087e229c0ff940f10e51146387925f08a224e422bd3a113f9114638a87410e1e497c0ed83dd084a0f9c4fb93a1126110961fe83ff08234d9c1338265068e126420843a986a2435a1b9c3e507d20fac1f38450858726d49b3902a83b708a413384572652076c4b8823904aa099c994896106e61c320edc2672652115c114800703b60b0c4e6843f1176284c0fe95e70e1e497c9d0894483b708a400389b7087e076c4fe95e70e1e497c9d089388587001c16181f903fa248c21f889085870fa411482c287170d441ff42b5a4aa0fa415a4373a4aa099c994845712e20cde1f482ddaca24e92161d5e70e1a495415ad3a50b961812159c53d2142090c47942ad896a0d9416f426b84d209949f0406180c2278c27988dc80c3139c27488ca800f0aac212841d04ce09941358007024e018415684c080c309ac1328267000e049c156826504ce001c093841d084a0aac25e82c3056a4d7c30580610c7e0acc09482dc85c714243e542dd86e6001c133826505c64702159c373000e099c13282b3247648e48d2859117f6075c23982dc85670acc9159229234211c42c88bfb03ae0b762eb86ca80c309941338007024e107421282ab097a0ad4305935f0586018408583730cde18a416e8337056648ec91c8591075245ec09591c8866f0dcc1328267000e049c1358347242a48ac9148591075245d419b91a103ae1dfc4aa83e707160f6486a85bf06f50ea6010935b088a072436087af0b650b761328267000e049c20e8425055612f415a860b26be0b0c085837303a211b491483a905ba45d2236c1d104ca099c0038127083a109415584bd056a182c9af82c302160dcc01182b324721d6c8bd83a9866e07ca171c2b32391018603082c386e6001c133826523ee0acc8f7406182160dcc1328267000e049c13582ab084a0b8c15982c324560ea40949435234245d45fd80210d924ab49ad922926be01821d4c373000e0b8c159826523810b0e003841d084a0994133812705560b0a171c41d04ca099c0038127084a0aac25e805304ca099c0038127084a0aac1b982e30d5648e2171c26706e648ec0038265242a008c21281270556) (ReplayFast.packedGroup 6 0x10c423f80eb025a1312075c4a501d50c2e21392808613007c7c08f4d03923e42161c60d2c1d0ae622585730a350ade254871c8333182c16140f79f16001c00f8f5b1f4600b431382210c4a086c311821f1e060464010819902623dcc01982b901ee0c2480181ef03ae1d7c4498c210d924ab49ad9001061610c42418fff056e3f9c2c28dcb0a56300419581a28617188460f801f1eb60084219845908a644c47e18ffd058a13a47f3858518350c267b9801f1eb600847d181190c4a086c311821f090e3cfc0f681d50bfa181c3ad9000857300b40cc8f73003e04c47d18f5b1e06046410d821f1e7e07b49a34199800e007c7ad8f0300423e8c08c86270c4a188431180bd1e7e00c40cc81250d2a1a4c94892ad226a03a49ad8fe720020ae423284311fb2118496542b9803e3d6c22c84531f8656ec7fe41999e0606647f382b7859e3fc207bc6210c4603a407b4203806a0af4964416388521c3a07fc57d05a20b4c7f240f7856e3f9c78182b91fb1029e053934081d713142b4857f228d035e0b783d5079e188c3d58583067502ce2c884450962363c3d884ad0d06363427480d680ab1164232402d803e3d947d88f0d023200b402a80b3200a10ec07b80ff1fc617647fd8f4905a600c409280eb03ea3df43c892e52882126c09a84630312404207fc01f282a3d9207bc0b3202e185c059900500aa3c3400f8f6501ee50547f180ff017a1194947910f1ff6114c09a818903520b4c80590110aa239c207fcfb1003e3d9478681191efa04c420340f7816640147d8801f1eca3c3480a81c91aee0b4c7fd40b39f62007c7b28f0d02323fec059901701ee405430981c90b2235dc49e878702c60af47be8fd11fc6113c23240f7800e02cc80b8f0d1f623fec00f8f65023200843138625089a03dc218849708fe3f8ca0c8f7c81ef02cc80b8f0d1f623fec02a80bd1efa075c4a582c924d23f42059c00700aa3ec400f8f650c4e189423d82c3002218240298431202a072449040559e1a03dc8028055017a02cc7f18465003e3d947d88021023207443ad901508b23f4416587bb0702086c3108623043e3d240f881250bda1a5c7fd8e791cee1bfc3aa820307620f7487a40f780aa02f40598fe308ca3ec400f8f651e1a0464010844d089e40547e8935b0d861c8ca3b8ffa8167001c02a80bd0c4e189407b900508fe10c405981291f3103de00f8f65282a3c3202ac21b043e07b2016c21b043e00b40f6802d1f62007c7b28f0d023200843138625008203cc02280ff01f23cb47f180170166401415f84671806015459f40b39f62007c7b28f0d02321134227901512ce01460e48c0a805b3ec400f8f651e1a04643138625079e0f4c01680451fc63d240289017074a07641c78c171b8203dc4b382bf002e113c8024051808a3f8c786801f1eca189c31286230912005c2fe8011282a4012016c007005a00547d8862707aa0f3c7be8051202e02cc7f185d90c8e3d247fd80110c3211640ea9005256e3f42059cf7d1f62007c7b28f0d023211d405986cd26723d22059cfb1003e3d9478681f527f23fea028cfb1003e3d94786811900423df4016875f0d9a1cbc0fa81d700a20c247f182a501650c2678684091ff502ce7a48f7d005a007c7b280210166088410d80431e5a023c7f783292022068c0bb88eb16ca33bc04e80770cfd0b0e31286232b150ad623d840c855b437492d80c684d30d6c86b426785460422132c4c508f60044260425b818a05620edc1db04b6430c18290be84b70c24185921a83b749048638307244d018611b815c800f096c0ed8061000e26fa030c1db04ca0dcc11c806104ce09a41b2833f00ea0ad4a1992590e1a0954112893e84d30b0c13489d505590b0e156826506e62184407834707fe1db492a91930b96181415681db06be09941b982ad10c2203c1a383ff0eda496492a9193056a100c0ed867104ce48f41c78a24856b21f40edc2b5055a076c4ea826986c220520edc2b503b61db4156886100c209a41fe83ff068e563c20842b583b61db400382ad10c226c41ec83ff0fde10920edc1db0586076c1338265055a0dcc92a91930b96496415a83a110c2001c99989b107b210943bc868f1012031c2b288f7118e069c0ee41db84ce0994156837324aa464c2e59259056a100c1d0823910c2001c0ed89b5071226c41ec8923083b089488641db84ce0994156837324aa464c2e59259056a100c1d081db083a099c3378a2d07120e3c91e441d84ce0994156837324aa464c2e59259056a100c1d0823910c202bc03a864500c20cfc1b089d5084a1de4347843f07120e3c20e443f84ca08e412a82251261107621f841d04ce48f48bd91f708a2183431a9235246e046c2a888ae88a3099c15688610c7a48e426d81c9125e114449d441d883a037a15ac26506e608e4156886110ce0f6415a84250ef21a3c12a822510990ad613282ad056a0dca2b2d10b04c90dce2b28265111208dc1568a1307b20dcc51983a7106a1de43478255044a25121b9c2ad04ca0184133826907e6563c3c0834486031d2c39e42659336099439085fe84cb0ab44c183d910ae096c4d482450c3e0fac054880300c2099c132898b074e0db4a08815d21c24c2403a838f067e001c4ba836506c248544cb897b06020dca41dc35b22a11f9e11c83e907ba1f9a41ac06104ce)))) (q (q (ReplayFast.packedGroup 6 0x1e3494892ad26ba4b3c2e3852308a6181c782839b1e1613cc1c28e64814f1e34a118fe10c0e1ed202bc01f07aa0f3c1e98f4f1ea2436c777811f0f11015601f803b002e007c02a8f511e9a007c7a787bb070202f423284331dde047c0118057093a1e343c7879125221d540fa913707621dac000802f06a2504c7914057803e153c2428f5f08c615441408f5d08a63d8202ac03b017a119401f8017005a1884311805500ae029c2a7848501663f1c2aa80e91f7502ce08d802926ee02cc96786c3255a07d43c6912308c63c1c3518f428167153c2198621029e02cc229851f201a0bfc231928505ad02ce1ea862101660cac18d80d3200e15547f440d389d24f2a059c3d5079e188431180e90681029e05e846500ae046c21987bb091e007c1e7862107a612743c6879125224ab40fa80a71ce2034c0149137259e0bfc0a7851f08be181c1cf40a7817a119402287bb0916007c2bd85850ade117c05381a901664a7a069cef7024a3cda059c21b0c42087ca13852280af10cc7cd8ef50052047402b80b30af616142b78fa51f3e3e9c1828463267502ce01480570866188473984851f4e118c14090d126763ea43c68453255a3e9427992ce80af153c2428fa708c615441408fa508a63ea202acf8100761eec01f8017091e007c1e786210c460f4c08d8135187a30fc59f94710f82302c9d08c32807f005c01f805505a60b1c77b4055873a3f0201fc017007602cc01f80bd00aa015c23284551fe6007c7ac811b01fe3c0419480211fea4d6c23192af19d9015e24787851fad015616982bb1df20b4c02a829501fd015605e846508aa0b4c782846305a602cc00f8eef023633b43c692ad01a63baa01fc03f017a0b4c15f82cb1fee3f5c02a8fc0807f02f47808f0905760b1c77c80551ded00ee00b803f00ae02cc01d80d71e023c2416392691ded035e16982cb1fee49a47e040b39f420b4c77a40578ec63bc201dc01f043e123c098803b0436015c77781c903da3bb40ea8c0880af007c01d82d31eb200849ad86bd24ca135479e403f802e123c00f8131007630ec00b848f003e04c401d8621187a30dc61183dd007e302a028c3e121e900fe00b848f003e04c4311803b187e188461e821b043e00fc60981ef0bda172c72b8c34807f005c247801f026200ec3108c3d036e07e478987ce8077007c01f803b1e9d00fe00f811b022a3d2a01dc11b02223da201ccfa103923fda019cfdf03923e7200bc0f7005a00e42c0801f0c42005c77a8eef1e0200cc26282650c1a3c2c78481c9007611fca1584c11e0a113c77b83770166364201dcf0b003e3bbc77a821b043e3bc40f7810d283500ce3128621025200cc1618f0880673bc400f8eef1dea189c312821b043e072401981991e1500ce00385cb03ae07bc48c82b71aa9005e07b8039005a00ec094810b003e005c7ac803f00a200cc7b0403f803e3d2c7a782210436087c16782c9057a00147a88f5306560ca42278199092e3c8c0d18f5f03de3d8c0bb81d711d100ce00f8f4b00663d3c1ea83cf07a64dd47a8844f007e436c38080d71ec500fe00f8f4b1e9e086c10f8199092e07bc7b181d71295005e07b8039005a00ec094810b0042005c028819903d600fc7d582031ef500fe010803f033207ac10f821b03de015c7d08f710392075c6a4405788fa015c07581c90f0d07ae7d48f792026507495f8bfa8333086c10f81ed033103ae7bc81c926ee24847b5844f092d015e01085811f523da401980eb0d2a015a075c007088a189c312862125224ab498d91311f36053c22782b908623e944dc84e9138100fe01082b501d63e747b4803f03d50ad60108fa11fee3f5c7b8915926b503ae01080eb1fbe3db4101d35b0d7e5072075c021006a4fe434a8693255a44d49ad93311ef2404c06bc60b0569014607b8039005a160431086232b35005e01c802d0c42188c06b80f7007200b42c086210c4619ac23e803b0c4e18941e783d30c1612cc00b839f0f6d00ee2c084c504ca183401d834701d6014420282cf058a4d5c7e0405187aa0144101935726b20c6c1708119021e3da424280a685c3188461c8c3d1e2630c4273900880a33e847fb811900a1080e1e983cf0736080c1e983cf07360b847d58f9d006a19f2170c2031f520ddc9b68f9a8407188408c8f1323a6404c1018fde81d7007c1ea83cf0c420f4c7ac8f611ec60b3c075839b21b600d41c2867d1ae216b473240eb868e007c1ea935726b23d44170831b1eba0c14724403b803e1884311803b01d2001201dc58104ca0084075844f26ae0e8c260847f061200ec08c810f1ed10c26310862301af03a4202403b843e086c23f81ef07a60f3c1cd8623187e102c61a8c130baa00ec7fc8fab1ef6035c3cd40eb81d61884311811901d23e7a075c581098a18343108623061603a47f28fed216a3eea01cc0f70c42189401682c301d600e42278f891f220c247798f8306ee0b246b7430b8c423ea41858f1280731894313835f0c16086c10f8039017a07bc05e8f812b26053201cc0070c4a189c1af860b0c420b0c1e783d3092e10c41cd847f061200e4ac98c0c86bf001c81b82b681d71884016862301d60d7c257866886bf188431282c301d6113c262857f1f123e447c383091f063bcc1bb82cf1add0c2e7d08f9b05923bd2075c007003e189c312830b092e) (ReplayFast.packedGroup 6 0x5720a6c1ff02991a8e11a93968d2b07e4349c229293e18ba343c3a722191a0e34786f48cfb02f4060866b849207ba334d4332bc24f32323c3dd07f918ee1128227118118ae1f486448c4f0d6c86c461b87ba2d12302c235221917f612585fc8bff054414845fd817a02fc9c542b7845e16c20ebc5fd056e075c88c42b783c20adc8c745fda3760adc88f45d9845e13a41aa93aa8b8719142a983fe882302f405d84108227044c816457d817a02ec8539019021e427a27dc4fb14ad15c605d911689f713ec49e4565a2be465408790528227044c8a5451ba2aa4124087918e89f716b450244d592960d5c4ae44b192d2230c3c1894e894b07e4102449f8712240224ec2370472221224dc3290741125e0279560890f07ec0ff8948890b42cc4a4447d834e1bea23ac62124f9111e310844724f911be05e80bb025a04c425c81ae88cf27044e489731cae26ca232ca5714b621e4156890c88c70fc417a44618bf21df2228c07d0c01111e12381ae887f091c0d1418583f2061221dc4f9252510ce2fa82c2886314ec32f4425852e4192208c12f22ba222a206c3f30532170a205c51702d1102630e83e10ddd0f1618783c506f50bd611b94e3257105260a482f4868b2b745cd84091bee36e46a982251bda0d142028dd0881336e411b8ded04520f743e88373080a0d1c26d87931ba1101e1d58357080110161ed835106450f3e1ed8237076313cc1b943afa8e20f449dd43a387ce087a1cec5f50bde00ea1c2c3eb25710dce11494ce868b37741af8345191d0d7e179851724ee52649348320868b0f6411383450b922e6a1a2c2f312c60e9c1d68de71bea371410183612b1e37e429283e904725754322434187d20f6434393a0866b0a6492b431b8bca16ec15d82c2862b0e9c1b683fb061716fc1be4309828202149e442e184de0c3216bd47128664f341e880752c0d0b0e1fa8656857f4a4c31c82b106690aee2a2853f007505860b08222857311ec2ce803a856f07640ea919683af447c0eb9112856b009440f42b38d9e4be2158d67103764a4c280803a852b120494984d1007d0a062688483007509961149096843f0f641fe421ba40a49340eb91a8800f001c8e54203800e11ba04ac007012907d6003966083db001c18a41eb800e4c2a0f3c007093d0666003901e822b001ca55410d800e56ca083c0072901041600395a48203001c96040ff800e4c0207bc00729ad03d600394a881d7001ca6140dd800e4d4206bc00728c9035600393a681a7001ca3940d1800e5212059c0072809029e003940080af001c27d4055800e4b5a01fc0070c7500ee0038430803b001c00e403387ea179432b402d87ba0fa4159402986da005e1f087c6802700b408580290076005c247801324d21854a20810b07aa0f3c01987bd067a15c4acb403382160f541e78345020a061cacb4013807e087c6bb86231cf200b41e7821b07a6004c1cf81f11cc6371c2ea81fb1f55004e00383cf0026188c01d80bd0c4a0f4c3da80450039004e10f802d021600ec10d8013277a4c0c0f88100805b00ec019802d07a61eec1e7839e805b005c014803b017a00cc232801f08aa1eec016803f079e188431183d30b9601546058d791aee35ec2f6910f2b562dfc63b9471103a08bc3e080750de635b4af88d6f295a35d202ac7bb017a119422c845500aa029c3c881f500ae02cc77a81c91e1102ce0108106814f02f4232843309361274231854f014e07247d384851f01029e2a7900d090a3e4202ac01f070218847a78f5d1ec201541d7875d0f2240d424e8f5f0a9e12147a640558b5a39dc2f68dc903f23832019c007005a00a401f803b017a005c247801f0c4e0f5431283cf07a600cc86d846700aa1224218843325e21e2c89a91811e5d01561e983d5003e0f3c86d80550c4a18841cd8e630c2a11642e34055803e0e1c7974033805249a40038017087600ec0168029007e02f4071848f0c4e18941e7862307a6015422a843108c2122424d839b0c2a1e2c7318c3b1cf235dc89a83ed01ea00cc8c08dc7070a08fc0f34055802e10ec016803f00aa3f6c23392f10f1644d48c08f4080ab005c21d802d007e0154019846725e21e2c89a918100af3cd40e48f4480ab005c21d803b007e123c6058d770c2a172c02a80d118ee4ab415881ab0f1a121497880dc80ab188c01f8d7b1ae6356c1f48039847257549d2402d805200fc00b801f1eb23e8421d811b005a3f5c978878d255a49a47fb935b00423c02016c017003e3d647d0811b1dd200a401f803b017a123c30d86210c4611943dd845508b23fcc7fb80391af6302c6bc8d770c5618542f685cb221e352479e95ab047e074c5bf8c7725c2519a014c03f007602f400b802d003e01547ac8fa11f82029c23280290d2a3cf40928f008053007c7ac80291f42046c21d862125224ab49ae92cf01aa015c01c40a7803e3d640148fa1023610ec31286211fae111c97880390f1a4a44956935d259e171c02bc4531fe644b427584f31f12034c7f24055807e00ec00b802d00aa015c21d80a71f363edc08d846712b1029e0538f9d0166047477a40b38f123bd2053c43b0c4a0f3c31183d302364ddc05987891fbe029c01486250c424a44956935d259e171c2298fdb225a13ac2798f851faa034e2c28e72816710ec31283cf0c420f4c77c8f0925e2)) (q (ReplayFast.packedGroup 6 0x1d8e0d3927a8ebf00c49829422816b008c05a475b80460b249b940a583b202923aac0750e970d1caf2471d862e574a0f1c22503c50af6112871c83cf091c0f34161803e058214bc2bd052d19f62f3867c8877198c21d42b981820ae2218c24b086103de10c80f68e47140ca51417f803e3d9204ac417012905ee115817a82ab05540bf4179847605e2390c6212a59078e0fc81e28e3b08cc93841e7abae079a388c2352a01001e08380068a93061cae741f5849207d2110c06b27f90416124810481ef088407b418187ea06040a4839c89b315241ec8c4709b2312a28bd2770a2e4d94a4346c387e657c226cc6a509b2115c1ec86a509b2309411b83b518921b0c330871d189e55d4602835f17fa06ccae9870d24b2495416e928f0cd11b0e1ec86a509b2309411b8065076a513436181eb17fa313cae9870d05460b722a4c4d90d4a01941ec8711189e0914ac38c1518961c74a26951d03d631242f59575180a152412380fb03664f5a38ecc4f048a199c6249575180a0d7c5fe854f189e30940d991e503ba1c32388c6a507b20ed4361866118951b0ea268bfd184a089c17a929918091afe331951c8d4b0f641ee8c4c8d1705049c3463b8efe0ff20f7c0c1017a07ba305c62104451826318822d123517fe12582228033005400c84fd07ba0f8c4ef45a9836e01c2055c2050e1a496430180ab07d607844ae457d846e50b435a43278b960612109c1f90d15053638e875511dd019623a8231029a01942168427017a02ec109832708fa091c2be8935131a291c437895d004a08940fc83f12b0e49741028a1700ea1c341f9925924aa51c433483d10ed2580a2bec14d00ca02ec23e82130d8615f44bc89a510a64fcc4a4899307b651acac386c521421db44c385cb0a4a4964057834d80ea0d322bec065042602ec23e86c3029a15f4442885d07d20f6c86b8225109515f60328213017611f4361814d0afa0194109937a8afb0fac1ff87790d1e1db486b8205044a250ca308918864f019411880bf01760c9c286816a87370d441cd4485926a2634523875b10dd0c9e0a6842d084e107c217871d064e2414523886f2aea534a193c06504260534361937b090a0c9c2b8c07d0f450c9e43a83271109121642288f91216239c1f5844787b611161128268829b0194310841f017e030405d82230492092cb328213088a18e4949850d056a1b0c223828d02ca06c486984bb06d20534880808b21050e6e11290d686630cc41cd4447883e10bc2e24445817e1884060822304960924327864d0cc619843258065042602fcb328427083e005405d801902ca05ac0d884db21a6123c25e943b079a2934222855f0d860d4c4ef44458f3e1e9c92c868f0772121442943b98e960812109c0bf0176145c0b54151817a02ecad6411787d6032611382f480cb032420f842f022e0194ade86670b89019608b8475046203242168427083e10bc0a888d5126a263443789f929a6089c12a870f0dba57f426d80650426257412382490e41084e118898d11aa089c12a870f0de21c3492a9259084e10bc20f842d29a61f7c05e80b1077206dc0fc8a47042618040e583f10c8a57ec2d4844500f2032c29485270d49054608b84750462032417f80bd0176111c1dc8151118a214c4bf891b13264fcc4d280a907b208ac0db835b0c3e1b1427a83ff03c207643b690a90bfe45321dcc24b0c9606bc0eb4151846218ec12a870f0e1a0744126815107720fac1f48884877308c412a870d24aa496405e826921ae294c43a8357270219a44dc8a1d03161bea0a8c6f124aa496431d80bd07720eec1ec8863119a283c49594610806077ca3381cb0daa07840a890a8888f11d4118821b0c760954386871524aa1d042b88249088e19c22b8c345109e25441ad83eb09ab0f641ff4447817a02ec22381f3265a40dc2e5860b25be4e94391421b8462252412382490e39045e06480bd017618e4a8e8025043640dc26a95ad022d135605e80bb0c7642dcad69055107a022c388421b804a107c21785c508ea08c405e81b3088e06bc869818b049612ec304890909aa086c2be81f90ae2250a2bec97f075a25ca2b8c63b04aa07e43869461109513564a4896d1186254426a81d5844e0f648b1414d817a42f484e90af203a430486481d50592252a064c14d019215c4869414d819206b42be80bd017611d4118824b0ae2408444c8351029915f606480bd017615c481095ca8ae310b420f842f28724a4c31e860d0b89121e1f590248823121c48d81fd1231032620880c8829b228c44a888b113222e411383db2339032681b80bd0192224c445889900d63d52064c41f017a02ec2be915d0ae20a34064806b12f224940a681b4819302f446288cd1182230c0a680c903ae182446f4411a06e02f423a824704925994046834703e61d7c208860b0c1218e2208c0bd0176457420888a3107a223444c806b0d7d1d7e20f842f0b8a18e431e85790ce10ace14c82b28ebb569c878475b844a118a3aac24110a51d2e4b281f912791cf611c8235122910fe05e80bf087d1cbe1ad83268e47457445c4721920a55d4523471d91de1ffc4c988532aea2692380c3eb1062209411487d10b620d1c356880a8dff089420246fb87d6103414c82dd13d91b3614c85328d930d1c35686c386a20d6c4f046bf870a01f493a46bd874e) (q (ReplayFast.packedGroup 6 0x2c4a1995fb28ce4f340ef807900ee078404d846b0b9e0a4426785310f2e1a243c187db0cf24d3c4e8828d00ce09e485540ff90ba1bcc41f40ab80a61bd438692550032005429e83630156043c0c580c110d2395c9c085cb03de213a060c2f3084e107c21780c12b1e004c07f410f85e610fca3e886f109e21a42ea9192815700641b182f300a61bd4386925524b208e403d80150a7a069c0d480bd017e0fc4b1880ad28ce091c0c5947d021e561c05588d0821f25744ab83890fcd02ae37a870d24aa519c11c83f124b202b4a1980a90e2a1d0438986d104521874afc958703be078450b889f05220f741ff857702a6023c090407b8032005429e80e500a6069c05e80bf106e1fac37a870d0e1e497c379880b05e60d8c3f19631048e062c3fd947d2b0e2062029c015084e107c21780c100a600e452f80391482005400c8039133e08e40d388e12ba61c3405e80bf00f658c443f407b802a006401c899f0472069c47095d30e1a49541f486450a4a39a44188247031621fc4b484052b0e279ca7c8a288033005401c8427083e02f405d807b015620c4528899f021e069445a80e514be19bc00c927d048e21fc4b4818d1382130424b4019817a0062087c99f10fe39a41ad832307b2282a055c0ab0ffe043c03d80e501560f7420f835b27e60ffc3b7925f0c12136c27395fd12f1043e0558992803305fc00c8f7c81cb005412580e4815701ec00a816f084e107c21780c10156014e3118052815708a41ee849d015620dc529888507d609a2055c22904aa1c3492a83dd06e62d1421e80b107d2458c32291930992154c23585910fc20a2a03dc2b50182109c01c866f0c46107c217801500a7092c07f4019821e3c3200ac01500a6006401c807b129225b44b488e912c64374386895d24aa1d1203dc0390032005433782b5015601ec418890f14be2944ac1887e80f71cf41ee82290aee2d1412a85a30e1a495403d83e92326458c32285cb0aa6184c526407b922a250c03d8a0e8157006400a89a50156264c3ff88ef04860f7439740ab8072267a00ac62324fa08c4217841f085a109c00d8053003200e405e80150ed2192c3278177103e24144c6886f12ba24d403e81f921d602ac87d4177885e107c21684270036119c0bb84650fa21b24380446790fe2114429884f109601ec4314015802a188c93e8231003200e415a867d09b6119c43f857710a5119e0bb857708cb264c3ff827f11dd05de1f58831133e243c4a0814d80fa28d2029c21b03a2006401c841f085e59940d8866f029a05dc2e3821b0cde544405e932d21a607cc02985cb08cd05de21684270436153427d841f085e170405e91ab2212494c0bb84650fe5086e311850e829b053410d80e58c4649f200cc0150356127c44a88ef0ffe0064311842d084e107c217801b10a601f424280e51292143e124927c890b1ffc05e90ef0b0a43b44c68351090a25e224fc039002a06ac00c862324fa09240fe862324fa08c4242849f02f907f6418890f116a21fc4b4807d03fa180c1f58a408033005401c8019134a297c39e848513da0f8c0be446f86a2436200cc039002a00644cf848512f20f8c242897911de1ffc42980c724b21db42ae898c803300e400a873d08de0064520848513ce0f6c2ae876d24b21e4200cc6f50e1e497c00c8014893f0f74a5c4019890a19f426d8018890b143c33e446f802a00e4418881f07ba05f61b984db0cf90056217841f085a109c00d8039035a11bc242849f10a6267c46288ef07d6090403e83dd0272121c1c289790d6e4964375876d02fa0ffc29283470029127e01c846f090a39a437d849f117a1e6c41f46fb921e1e6c43f449f807212143c1846f07ba00e473481af090a10bc20f842d084e006c3c4884511f208dc3e885c90f4e09541ab89150e1a23d492c92550df6100c24f94668f1300e40d681af08de1214217841f085a109c00d90dd046a1c3492c9255070a1eac42e83e90c8a0d8c2928014890b20c43ff87e3046e1e24408446f903e1ec40d78039120a11bc3c584848f6306bc2c090d303591eb61a891628f5700e43f1885310fe10bc20f842d084e006c0d7883f110a1e0c42e87a78a72547a3cdc3eb05e911be2168427083e10bc40f8a41120a23649d689da802b0bcc213801508de47823c8c831121e031c43f478f86b60b6a3c6c3dd271a4e823c5c42d084e107c2178363253214e41fb801b0d590ee61ee83f707721c3c92f84fd11be13cc4f294c52cca4fd20c6c3f1017a02fc0fe90232b0e180c3868a2900ea4954b1883f305324e940c685332b8d1e2611482550e1e497c9d087f48cfb02fc05d816a8aef0f741b9403980721e2223ad2552732519a01cc06508ea1ffc2bb87f5044a207c3f183eb046202f412a870d0e2a496492a8741015e01d433e87fb0afa07e440c878b0352069412588250fd620dca3580390df6172c402911521d119f605e81f30cfa172c8c988368f1701943f987ff0fea08943f180a9046202f43fd824d036e19847d79669233d15de03287e9103e1f8c1f587ff046e02f405d87890fea07fc112824f0e2a1d043c594070aee40823c5c0650366209428b946b10151e26032882a8a3702f405d851a8f0f0364ad5420181de021c0ce4125824a046410047858f2a1eb23c0c5e1037e07c23bfc4f32be91dae30980530c31) (ReplayFast.packedGroup 6 0x2c433384db051a0a542d1846706f21d3439f830d087e28642178a4888cf27d42178a10887f0d1c1a4843f28a628c221fc42f27f6272a217c53500650ac61f5850e841f083c1588821052a10fc92c887101520fbca4e842f120d10fe3a3825d04c60dec4fd442f84c6097c3a88467072254a452442b1841e0ac41f3842f04ba0a54146843f20d2024485f443f84ba098c13083fb1f7e3ef498342b187ce10bc40682b107b60974131917f10250ac61ed834f104e0f9c3f284b10562187c3fe8775107110be217843f090b27ec27d8936887f121420f83e70a1e21941f3825d04c60dec26b876f087e0fe41a887f6890b274c27d8926885f0974131883313d2290c1a883e707b645fc506441f87ba0f8c4ee4295842227ec1ef89dc84230f641ed89d2841f084414a83e7083e22041ee861d04c6098442a82292612083c886441f852a0f9c20f8a0d10660ac44b583d901520f9c24285cb085e187c53085e714b112161ec80a907ce121430f8a6107fa1db492c83850efa2442242c3d90909107e05483e7083d143e054841f84c2098c30e83dd0dde1dbc32342959486107c43880a913f60a5449b44fb87c210fa20fc3ef10e10a5630e825d04c609841f085ad052908461088821131e107c52483ed147a115c1af88d7044e21c4ac382f523ca257c48384cf8e1a13060ee8475093f03b40d9441f90421afc012866114790846108880113020f6420f89a71332127c22b8994893f0f9c1ad83f90eda119c0548854883f0f641f3825d04c61afc4ca835b07f21dbc26b83790b4618e4330899884230f9c10884cf09820f9c12e8263140229541ec821f093e1dbc33084d7083e18e2267c3e70c3e130450083d9096221da260c25d04c65474ade86670b46281c1ec869907f9084626083e7099e098c130820f042208dc98483d910c9133e1f3825d04c6133c41c882d102619841ec821f0c721dbc2d19044899f0f9c131826106b610043b687790d1e09541058209044a1c1c1ec892c898308e41f384c106b60d7c40987ed07b2089c88644c186be08e430f83e708021de434795d3119e0f642588840890b0f9c24244b184c609840549308893f297435f8a4e893b097413182611f9e3f349844497a1ba241a22ac66f00490a36a3a828d08aa18f2242c26304c24c22233c26304c2187c1f68706885f098c12f842e86030c3c180837a88cb0ee4227c38928cd10fe12e8263274216b4953442f84061d4a216c15322cd109e1f88706883f168c1bc441189b618f21e4c68f23c90f1ea99844f05cd0ee6054826304c20f2435d80ac873b1cacac743938452503a18dc3891cad0afe11b8413081e1f4c359870f28ce02b498b940e857717e41d042b58c3a098c130868307910ac6131825f01460e4c3ab86bb0d690a569c1873485270fdcaac428183560364257813484d7497c6ed421b99923a5a10bc50d0cc64a4a101c26104c61bba0fec24727b107d66cf8eb10b5a3b6a0f7c3e907d62f6a0f6c3ff07d20fac5fb41eb87b615720f0c21724fd066638a87410e1a495411c83e907ba170c2bb418d8452458a0c5d56f0c7900e6273803883031644977417f88a6134c01d4015802a06020bec015050105de00a82ba82a700541ce4151802a0a5208ac0150561044e00a82be8223005418d4007802a001a087c015078d043600a8720820f00541014095802a0252082c01503e9040600a81ec81ff00540f540f5802a0662072c0150229037600a810c81af005408340d5802a0412069c0150201034600a80f48183005406e40bf802a035a05ec01501a902ee00a80d28167005406840b1802a02ca053c015014d015e00a805680cb00543bb403f802a00fa01dc0150075007600a801c80330a4c31c40158162005405e80190176457405f860d0182019407240c1802a02f400c80bb22ba02c405f860d0182039607287f4818302c4060866f0c46005400c80bd043649f4208824b0c9a193cb3281770eba2412060c015017a006405d915d016202fc306857f096a09ac072893506ae248205fc82b00ca005405d80bf017a00648ae80b1084e042c20f84bf0ae6059c2b492e724fa19b42fe82490822030448296650eb903061248015084e02f400c80bb22ba042c20f84bf0bfa019405885690afe03041dc81fc81cb006400a80bd0176146c2b281c90225030600a80bd003202ec06088c51236031408991548183005405d80bf02c902c600c801502a1006600a9037003102ae1ed807b844a458a00cc01900ca1fa200cc83d116a225445182370d4a05f4445939711560fac1148015017a0954386925924aa02bc03a87e905ea223400c819c80a716d48cf89c722e100e61f183728033149429c93cd1171005600a801901ca14f403d8853134a00e4179836300a601d40c59433103a1ae42e587d70182261c9c081ef1291014e429843f28fa2524ac389868073005400c81a700f623140d488950ffe014c01c842d083e02f405d852112f213cc03590a5219a42b42c08111219501ee0728015003214f424e807b00a608a40d3803904aa1c3492c80b1015622140608a2f07de1ad4057896d00ea10fa060c01906c60bcc00a853d0182062ca3e40b18452127412a870f24be1c3405e80bf01fe043cb188247016212c2087c8e30f0627b2058c0a924aa496424e82290c3a153c0b7841f017a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc641f4861f073a0ccc10883d9074e120c22682be89070d6c1a88a1f08ae2762108c9f507d2187c2418211056a0afa241c33308ae28044fa898110ca08e4ac3958312a623fc1af88cf099e574a234c49f03b90e760d080a501ae082418c839d07b20a54234898110ca08e41f9829906be0bcc9dd867b119d11a6503845714020fa44c084690472560c47f835f119e574c113870d24ba0b7403a8467854a1196af4801c873b068405280d704120c641f4861f073a11942338469089b02a4226446990ca0eb442c446786b60d441ab89ab08ae26ea232c3e90c7e187c43d80a904061f4c359876f28ce4f34a1981ed0b96149403a834708970f34a3e439d81ae0e7443d829907d2187c05482030fa6552c1d0439d8532068406b80a506320e74994840901ae08241f4861f04c60984225835b068a21dc11f80a9270a0cda225c3e90c3e097c7e9844c873b0fa430f825d04be0d1c14c8361051a3ecc2264319941a0f641d683a713862964515839d068e0fa430f831908990e761f4861f04c6098414c932912d608fc19b87d306321bba19bc2990c8a190c29285cb07390c660548880841320040d082090632204c1d68299100d082606b81a106320fa430f88130fca0f6405482030fa60cda06bc0a50342035c1048a11075a0e9c4e58a5d14620a64994896f14220f644d38839110e08cc05483eb08ca0b7c52a826907fe082c22542df88ae12d41b2828d05bd11961ad835114aa115c4f742098342029410480d68227198401992930906198401980ff01621344089444d87fe112e101876e84130fdc088833304120bcc20f844d06c2112cac7444d87ee04441998209083e0bcc12e825f07920e8490c83210bea1c6405d441f8c420bcc1eb836f05320a8c05d92690642114c2e2420982220ccc43d80a907ee266411b83eb0c420844146841f07a2113414c83990a0e082424886570cc61f143d1420984ba098c130853906521ebc7dc8208889b0974131825f04c23ecc7da86ef0d6602bc03a853308970e840a8c64902a110d60a982e5085f1134225863c883f0444199862107ee0f5c17d817f803a0a9492b411187ee188433086392526514c2dd85bd02fe04449b140d794c228341d683a7138629641dc8a2a814b02940d083dd0c3a098c130841f01520fac383870d085e099406b442f87d618741ee80a904c2098c383870d085e0994400442f87d618741ee80a904061acc13082630e0e1c341c28265134e23c49f18998883f221c15f8865075a216443d83b98bca50c21bcd26306fd0cce51183a7140d0ad6131826101524e1419940a5814a0ad40d04333848a119215ac2bf01520ad406b431990360e9c40942bf90d60e9c43240d793120e9c4c040a583420e0405280d713022154054833281af0fa41ee825d04be08e41148269056a02a44328877075a216443d84b506320d1c1a8885f07e60a64179958f1f660e5406b42b587d20f7415a40a587d20f7430e800f0016098c13088130fca2004054824507720de411482bf0dde1ee43e99349014a464a199c3e907ba187413182610e0e1f049d082b512390afe131826101521bbc15f420f872a0b7c06bc28301ad082638392a28343068419982090fce083a1e4d269273618f2104c20903420ccc107c61f10aa10bc1ec898084130ccc0d0861f041e08244fa892d10ca204c112842f07920a52104c23907d2187c131826107b212c4984886b11021f94104826910ee102443d43c984720fa412a870d0e2a49543a08645080214941a383572b3a26ba199c1a1041e28641e48333147a102633380b10bd25682199ca37104224dc199863f131e1b0443881f903fe560c4af88a51046241a1e4c63f14860f244c78871045208e4204807529c650ca204c229047228649b483f1015208e430f826304c249543838645083e1494a7c43c988aa20821bcc3f10152098c130839308121c3a199c98f104224dc1128871048a094c85c870d24b2416c045943285630ccc1d241a183420ac451e43318bf20cc4aad42b183420ac41bc8a5914ba2664503887b0792293c216c663252613e4282842c879308dc1f583d90962082c134882c86f3083c0d08a22856328f4158887a861b196c32f85390ce50686107830d06f206844d0898f07ba18741318261079221520d0c1a1148622041f58a0d07b212c410585c88343068441082b10fc9068624282b110d60ac41ee82290342199443b882f0ede1de492f868f09fa016486e825509b6210442382330e9249ec0c4932d10a1068615881a10496211c86e871527ca1d04417887686f3083c186837914c110be1318261079302a41f5930886f329241588886861b0c343308667085e29544438a11149208dc1f583d90962082c1348838861b0c3412e8263252618e42d183c9149227bc50883d90a160de452a84d70ede29244178838879318e42d1830d04ba098c21a8467143227d44ec886b07b20de4a26874f0792234a233c639087f10fc94944358c724a4c2298111131110be33089a6861b10bc21a8661149229541a78a1107b60974131826108ce0c3426d863d0b460de42df840088cf1cec2344435885e0bfc949863909b6168ca3a8295086a10fc4358a1907d6127221ac2ff052a097413182611492284452a8379069e10d43a6443f88a60442217c2ff04ba098c13094072aae) (ReplayFast.packedGroup 6 0x18c409183fe86670ccc60785ae8b6f06acb3545b584be1b4c28b45af80da38ac67d8e1307ba0d445d485a187d61a441c24333866601b22c9c35b2a6d0cce71583331751161e1f8823700720f8c1148373168a095427684df0e1a49549d293cd08d616442b2c5310f32145a2aace910f06331a2a9c6252569106e1258623028205a40d2855302d6106c06f45538382088a2a6c239046e2f921cec237073914d626d8710893b13a424e45218f2a145a28dc2f517a1002e0058680801b002c006451780161cda287c00b0ec113ee005934e882b002c20a44b1801619fa24fc00b0cf11276114807d29d1125e11b823516dd0eee93a943282f708a411a824f0e1e18749cb84e9027244bc1dd817a890b069c3454483846a34c222fd3a11c3d113626d9444889338cc67d85d71c59109e061845e88270d6c1a88e8a881f08b42d8440b998e31b42b38cc0879f0fdc356439d84662e5a145c00b07ba08dc37a8373168a1c3421e84e124aa464c9e6859108d60a2a1bfd2ff0f0a16da1bac00b045e09141ee83ff21421db43b7925524be519c9ca86310b2211ac21e84e10515026611b83eb044e574c202870d01323a3a130c66504c10d3626d8b6f046a2d5c84c9397288a2f7a199ccfb04fe38b214ac2290f35096696f8be31c6234bc76982f5070a09641139259052a3312186cb6f0bae2f7a15ac76d03d50a563b681eb04f3303c747425997c634bcac18eca83cb4954aa541cd87860f0414894bd0399066611c8259273d06060cc90dc80db01b453b410d846a435a036c06d03ca060408681e500da2c8c131d453022909868b385390bba514c05e8007095a161a0f2cb1f164a2ba411b8ac51626074e2d6861a82eb02f43b14123868e0792086cb1f02462c94036810d02ea06063308b2282eb2ba411b8a9b2ba61c3492c840300da05d494c8aae82eb048c59286392526114c57482371536574c386822700da02a40b78139035e3e5c06a829115b2074c8de410d82462c9454d8ae9044e01b4331951d0c724a4c58384f907b60c8c1a48af928ea0fdc8b395f70219048e09183eb163d048e58f8a9b15d208dc03683dd272e2c8409186651645048e0918aaf253201b2091cae9046e2a6c1ee93971642048c1e78b06824708dc03690dd0e1a026692c8081a8b21e9a036cb2707e2048c557806d01022c849e787d70e820264592835f04c502660408b21164e048c55793cf0fb21a3c86e8ae8810301b40408b250e4e2c8a040c00b00da2c9c0918aaf07e2091430f80a9102e2ba437a946904521c34387925924aa50cc321864508d605d4296825f0daa164c6078b0707c613f4aae843d269e1ecc2ed406d964e048c5578a9b02722ba411382450152187cae9870d0522097c92c95fb013250cc040807f07e24954322864308d6164c29693cf164206045928b230016205ca0384570bb6136c58387b300da1c420c0c00b2ba61c3c92f8817163e10dc3f38577030213bc39c425f848a187c054925924aa077c1484123963e2c9c574825f164a09841f88245158a089412a87150e820a54590946b160e048c09dc1410a2e06942054123801609145628ae9044a09541f8870d24aa1c4c32192592bf650cc03a86450a4a097c5928261052a2c84293846b0b9600dc0b7861f0152205c54d81230366588c56c81b70136173c148813b1626020c1ec86a122c64d3c33c85530aaa16bc06682790891048e54d8245158a2ba411282550e2a1d041f8870d24aa1c3c36e86f10e261b4492c864504be2c941308295164251ac583866901c60ad454181ff018a048c2a88555276a435c200837516250ad61228ae9044a0954386925924aa19a4a1980752bd203bc00e42958cce2c8a131cb0728d62c7a130c3f1048a2b1411282550e1a4954322852524b250cc03a87150e822c7c1128261164251ac5838b2301fe2c4c1ec821f075a458c57c83472b450986949850b160e0f6c8b1834706922be4ad180b11645097e5628ae902de205c58f821180160fc4122822504aa1c3492a86450c8611ac30d85770332169c2d58702813f066437a405f87e2187c11b80a9044a06dc3bd940f29da149c386809f24b20a44a19805f0421097612485f901490846344926a841306fc2d042038bd2177c01d41a18a2618f20bec29905e60d84ac640d78ce60092052c3f70619002e052800b1479003e92a8336801702944fd80d7143221c4054826104c6002c52183e10c3a0fbc383800e81af02944fd800b14860f84438817d01ae29220bec17d014a27ec0058a430cca263c49b93a10f9a1a3ca2e849682fb02940be8a4927ca0094410417d814a27ec0058a4307c221c406bc211001f1f049d089368017029406b845710e227ec0d08413001e002c2078821004a1984524898f048a0d7c49b88d72ba61c34387925924aa084437895fb28ce0dd41c482130d5d035e0528871015227ec12e826304be098414a828d040628641f780d71492198431c9293041216ec2de92590e0e3ed40be804b0d6a257a06bc0a50342080c50c887107de0a5406b4203852a029443880a904c6098415a86670cc2292430f83f10e0a080c3eb86b30c590c6629285cb057f0d34a1942b5852a029443889fb041208440888a48842302a413182610c3e109a104c6390b460974131874706fd035e30f82b4814b068405280d70412)) (q (ReplayFast.packedGroup 6 0x9e40ef83d91966089cae9925d0e1a1c3c03a807700f2496492a86f12bd202b48c993cd0a4e36242e589f3019e00749f48dd884f3331c756822704f903f61ad80fd069a077e8b59163044a31f20e5c06d03760a2c04a802306b62f945ab81d517a103f6663844d1d21008e71993ff192a008c709835b1c3e0f641ff876d0ede496492a86f11752091436280ad015e4f3401b807500ee149caf48d610b96261400e80cf27d236d2067c22b24aa4f3423592590b9e57e40ef809b019b072c065c0cb019a0cca011c35b07b601ac275946b0eda1dbc3b992590dba1cec354868d02b20c4404b855f17524a541658023023a0914362875f01590256145808100da04ec04a841b1c590256036808103760a2c09d809504f201b42a692df01fa033c1a6c3d907b639f2067c06d0a9a4b7c13483ff044a1db43bc8d9b0d1e0c2436282050b96033c153d3e9003903f65c28447178902560dd828b25be020409d806d04f238cc5d48e13048a0f6ca3590a10d8a1db43b9852524b21a3405780751c5e01b45d4808101fa4a4c08a8501012a36d4afc890881fb172c184818b003a0d3431e85430b7616f401d82a701fa12321a6c18b0b960c3631a86148317123c306818a851706ec03684490516178c22492df06b60c3420583d9044e146c68e428b80da02040dd8449051601b40408279037616741af834c8b3b11241ed830c869b3a445e295831a210c3696f834d04d20ffc112876d24b20c341c28ce0861b0c345f2454988b605aa209c549034506ee040806d03760d6c20981071d9106ee2ed81bb0b3a16fc0368081253219841ce45db8376167404081110bb5178e6608bdf022e34aa2edc06d17c20fac24183d91966089c17a8d2c89071e8c191807d044e31b2064cca7019234420ddc0810bb6120c33081bb022a59c407285e32849176e2ce808100da176c1af8be11d1a0f6c3d1807d1a59176e13180808b3b02045d4806d1c5e0fac3308e1f07b20ffc3b69259070a155694c8cfa8907092c310814104461df42a5809901a6068a131c66104c5102e20583d919650e76661822707391136113835b07b601ac275848328d60efc18987430d1e1b942264483844e1dbc3bc86dd0d1e11360ad820d2ba5112622483d91c3d056e03584eb02b5106e5ef8e8b0dfe365a1cec60917c10af6289850100750a2e1a682791d9a365c1f4822521ae0f6c1af8e8a84f30d7c2094259a8de14ec12584b70cca525c32c85dd0179033e5c28d4f2bf2366a04cc1e90b3a576a040c0811d8a09e4662806d1c620a2c04c8ed304b23b3c76282392ba61c3492c8be3286601d41f492550c8a149438a874103d63a3c1b1833f2be205bc15480cf1bd10aa612384750f02441c9ce40cf9d8a08e4ae9870d24b250cc1f492550c8a01dc20180370e1e4e9423586dd0a9e089c513809b0b9e097c09e85310f2e13ec24f8067019e056421e82bd1b3102660408279198a01b404c8be284f30a2c0408ec500da38c413c8141034e2f8c1548ed3073a07ac2428e8e873b0fac3b6877924b24954952868f08064e94123820503b237a2154c0811d8a0a2c718827917c60fac11b81a702821bf403a80af24b21db45f183eb034e01b434582a91d1d09e6040806d1d8a0a2c6978be304f20e2e1c292590eda0fac154c3db07150a2e0408ec500da3b2c1ad8e3117c63664755822504fb0f64191408184fa02045ee8d95046e120a040c3dd010205bc036827d04520aa496f854d21ae15dc1a884db073a1d8c226822907ba153496f82692132155465389d705150e762a6857709b608a41ee92df21ae0d1c3c985da855309f4040806d083614ec2fe82a9046e0e74a798be0855315dc26d853b294a1df41fb85430c4a5414af882f306c617dc06892d3010e0cec14182a88c4b08a484c8609880a3a322fec53b0496188c0a081a7098e17f4b0a839c8bfb15dc26d8762883709f4040806d083617f411483dd04aa176c38692590c121f441f58347015e01d41e7c54b079d18265ef939716ad106e13e8081083617f6a50839c883709f4040857709b6528420d4497895e5032040c27d010234a46ca8235090708a412a870f24be4e84753434d8472120a040c27d00da0f741148609092e15dc12a84db0e1a49642fe808125be435c1a894450c4902060368229092e095438692590aee0f741a6840507d6020431245fd80da303c114849704aa1c3492c861b0c4a10142fe4625978a0e14688460984fa01b411484970c36095438692590bfa1f441c2835b1a5517f65c285ad17a1176e1ee822908260c8c5ef8039178916fe31182f30efa0fdc9e183d688bf1b5c28743338962143a13ec27d1c5d0a261f58ba884fb38ac199806d04fa0a24242816f17520fac4c2854f192a529471983750a7a0d5c70283471ac2117c3e09259286601d4af4829d867e0a7400e42899c560f740368e2d06b62ea41f583ff0ede497c2df427d9c560ccc0368e1306a209f45d483eb051232542e1c3dd07fe4a2c37942899c5601b47098ba907d60d441ee83ff0eda5294719925924aa519cafd81a70cd205040ee8db503b246f48d7857f0af20d948d981671c0a1eec14486ca8b7f117c6b0427d80da38ac70983511c5a139c5d4827d045a35822d7c6b127410cce0368cfb1c562ea41c292590eda1acc92f83eb0b5e0ccc64a822f07ba) (q (ReplayFast.packedGroup 6 0xeb413787e7171a1c9c146836924350d3611c83e9044a09a41a683a906a2106a145c28b021208e41f4829d088a2d8a145c16f0bae0a72084c10907ba0f64892835f1c4d04261458baf048a0ebc870941100fa172c8cc852500ea042415285db1a010ebe384839d853216d215ac141048e154c15a86710c724a4c28985c4856b143423e863d08b61712145c28b048a0e7415a941121c2466403a807d0b9614941e683af0a3612341ce824523321494a08807d00ea0d041af93e70bb6340a1d7c28b073a091487085cb079a4664292941100fa01d429a83af091b123467c4535879a146e66c848da7ce176a1d7c39d048a43842e583cd23321494a08807d00ea0fa41fe876d06820fcc133960328e21c9c1b781751a050e761ee83d9224a389c393813b1c46560c67c42b5856a0e746af83ad0bba356a1cec3e906be303c2ee866f073a389c7118e03045a0d6c3b587a927550e761d68e0d1c124e841ad929a856b0a2c15a8d5f1aba0eb42ae83f31ab60ebc3b642b585160ad412283f3073a0c242468e1106a21574850876d0a4a4964a38943307a201d49f3801c891b0a2c1f9814f075a12343b6876f24b24954a38925f28664f341e893a100ea149429a87272c0512361f481eb07fe38041ad82991c2e1024994851b1c350e761f98cf719f215741d6876d075e33d215ac3e925720ad4393848c85172df41f48ba705162e8c1ab90d5075a1db41a09255073a2ec43a2854f07922d9c09d81de85170a2c2eec3f302fa0a64206836129320e841ca80d322fa13442f4801a85172e9c1ec83e9174a0a2c1a8855d073a1db42b3925516ce177411f8b910bc70a6499445dd8c86172ca8585db86120072218c3d9086116d61f983a124ae172c1e8881d277601d43b69565068e07b22ceceb9075a39d22c9c2450c3608442d689ce8aab0fac8a483ff0f461db43b7877900f2497c3478393a4aa519c92c84031bb613f41c98591087a57e4006454d87d601f415682f50f4608941a88d84856b0facac192b91c2e496415a45358c22091470d8e2706a215741d683f321421db470685250d9a51c228dc48d286601dc1c286110a3638446ae83f3075a4e8470087c1075f0a641d7451b848a0d442ae90a10eda1dbc92a925f28ce172c23583a10a36357c1d682991ab5146e11693a10c5e18c44be8db30b56169c26f85b4891b1acc92c925f0eda07ac243ce1b1c224e846ae44838c7218f4286867088e708945c644499766153c5fc866f00724984119848f2c8e2e82223c3d907b62f0a218c3db1d0d106e03d8b89027e2e3220ac47307fd0a7614e839d07520d441ed840b22c608945c487271719102e5fc872717e50ea65e6872717910e765d6872717610a761ee829d073a2ecc5bc8bdb046a074a1cec28b069b08e41f4822d07ba435c87a835105bf16b45e1429d96fa2e045c782290f590a2e1ee8ba7174a4e84945855c84fb369c3938dac84f307e42d68692849f16b45c541df974a2e8c068c36901a1072e0d3814107ea092c29d84312ab617bc2fa94c7017a1e1c00341bb8a761d2208bcb0d069e2cc2089c29905c9037602a822281a30eb487940cf8bca044c1d04017877a005a061c365066d025606894428047008c04080c3012a115c76140c3812a3a24715806d1b2a008c0408bdd019e32fc03580dd1a52548429e8ec7022e3b0c04a8e8900da32fc0358023010202c4a0384db0185045e11b82250db61b7492c870f2866093c03a81f903fe37949f78c50818712840ac825b01863144078c1a901e204ba06ecec3019e32fc09c8667280e029c26d8ec72c02555406340cf8e4e3b0a064c2f322520372053d16728a610ec2ee80c1014e58aa055c3db075a09bc1fd87a50621025604080232c4a025401180cf022e020403680c9069a14f411c83e901560d1c1a88357194e2f1472595d30e1a496405780752b4602c41ce40aba2d602aa064c3e901920f6c1a881ba819303245e241bb890645ac5ab41178046033c040806d022e020409fc50d0ec5045e1a68727022e0d4474641178e4e0fa41ff876d24b22f840638d2c819f025401180cf010201b408b95211d22331c96f854d07b6089c1d44117827e0d4408b413f827e045e6538bc5022e344209fc3db09062f945ab8b6f0cc601ac29a9292819f020410b87271da102ae65380ab18f902560118081012a115c7174095810201b47098351012a325403580cf1c6607ac3b7873b1c5e02c4a038e1f09b60c441378e0501fb0a6c16f40cf8cc62ea42438554812b1c9c7174069a77a0072011c0231c5601b46ca82251d82285404a8ec704720954386925924aa03f45ee9433279a519c03a807700f2149429385cb00d232fc067871b1bc9033e112823904aa1c3492a946724b257ec38786f1019d01a60118e2b00da36541128ec1012a3b1c11c82550e1a495407e8bdd28ce172c9e685270a524964afd943300f201dc0b787130d1a1c3c39d8a150102053c09d83091d12164c1538de504be026c2e7813f0d0a12c420a8069252a139418840fd9d8e01b47608d292b062f7204ac081004601b401286611d85008e011806d03763b347168239012a3304ae987150e8207ac745828b0e1a49641f48bdf015e01d4af492550c8a149475483d9043e45ac1d68347053a3982011c06d03760a2c04a802306b6072c11b83eb01fa) (ReplayFast.packedGroup 6 0x4e8458c40efa5ba0ff43b6925914fa081ca198af280a72bcc5768af1157a2b941f4840e80370d7c00d815f054a006c0af83a1008e122402993290bbe4f040b280ef0026061c126956302c2536c33782810075061e955927a82c312242ef816527820934a6d803b002251b430c40ef874212242ef816526524f04077956302c212ec337836705cd03be0a080ef078605aa0b2c5150a0600ea0b0d32909120934ab194db2a2212ec03282e480a70e842e5801700864b74029850707fa1db492a8b3928ce29f20afc34d0039043ea3493a080a7006c206404387ba0f6458d401b86be006c0218053181e19bc00e82f70532004c1cc861324d20cac18e4053803601d400b829902bd006e03a80170036004c1d085cb02be303c337805326c20a14581881d14e1014e99483a102ca513c1d09329278217a403a816500a6093409883f305e6536c259810e82bf141c5778b3714fa0f74103401b80ea005c1d0801b028212143378165003e0f0c06c81a502d2140c10181610322064c0af416189b6069406c85cb25ba04cc15c816104622c641d783d90f822bbc27e8b3682cb050403a83a9030e05921e1d32b26420b921d7d25924aa02bc3218a80830f061c02943a9828206940b24053802e014c1d08a652a9a2a2a00dcc0f06c205f4a4c917d264a1204281801a8737177c303827c869b01548bc42b586ae414213ec2bd0c790606299925682771f5c0614109a4aa030a00bc109002e0f641ee83b508623afc7148bdb1b26089417a8d2701a3121409d40178212060400b93f3176635ac71480d11a0a4ae4359925924be1db49d083ff1c8e0d6c3938e4081a338a49f980d1090a390409d835b082a391a068ce2927e638741a883ff0ede1dcc92f868d2742391c393828d1c820d3470e80d11c1d065614c8438802f04240c0801707d6065415a8ceb00fa0bd43d1822906b609f215ac23707d6089417a82691a4e34fc393829d1a89065600b823707d604240ca848502760ad41cacda7075236b215ac23707d608941348eb91dca0a7613293a0832b005c0848181053a361c1a887a300ea06543e88dac832b0c240a0801d02fe0a941b793290a66011c0e081950c150a76112828b0e4e0a7413293a1080a3a1a132c7cd0d1e099214ec225080a3a92145c23707d6089413484051d3d005e084818117b62e3c112828b002e2de411a82550e1e497c9d0835f17f1005e2428bf3027617741ad8bf917820ad41d68016851704245c7822517b606045e7835105160a745bc8449046a043412a83e507820f0c38787150e8210041d68bc105324ca41ca8ba1049a06dc36a81370382182a145cbcf044a2f6c0a0828b0c5216b4224869517e62e8499482470aa60a8c0ba428b979e0d445ed840b17f20a34112839b051609521cdc7130e2a1a343a08401075a2f041a6c299286217a408a818b05c90ad611283ff0ede1de492f868f2742102c134828b840a08cc0ff8ba110462d1a0c0c1811c8907661b792f883032fdc1f58181075e07620c0cbf707d606040eccdab029a350a0c0cbf707d608dc7518dab1d7a0d4411281ed04d21dbc771925f027e4e84773410982120f641ee828b0302480c1af8c0f075e3adcac18d2483030f641ee847d088d042614583f30302042417985b5075e0a9414c82a3003a0154009806307ae0ce4195836f0e4645f400d41098302042414581d9056a360c67383510ae10ad61f4822505ea101468b41d983020e04084828b03b2360c1a8855d0aaa1db43bc8da90d1e0ad46aa8253abf208120ecc14103020a2c084823907d20e04112834d04d20e6c7508ee10aba069c3b6877924b24954952868f0806519c123825303b237ea1cdc1090516060409f823907d20894134848d1d350606084828b07360d7c60783af16ea2fd40c08bee875f050418480d3003a103415280130742495c02381e906de56da1cdc109051608e41f48bcb07362e2a145c10905160f741ec83af06be0fcc60782f30bba19bc0098e5b07ae1dac1b785c724d2114c9f8447d86be2f621d7c3db07b208e41f484470c2235f4393822524ba01d412a870d07e6495416e9471279a0a9414c82a307a214941b491e08517042414583af08fa0bcc18480d3003a0a949f385632ac911f611c83e907020d7c60785dd08fa146c1128ce92b06369228dc2f504d234f223ec23907d20ab4114855504d20d5c68443af875e146c29a847d091a106c2a6c35b1b0111f6184872708fa361229ac23907d20e04114855504d20d1c1ab83511ada3604a1884b50a7a069c080858a8a370e04112834d0a361c9c146841b068e54cc3d7441b87e60fa48a487a308360ffa246c3f30919146e1f9823907d209a428d848d1d39146e184853d08fa0c8c1a3821b0a270a64a64447d87d215743b682dd054a00721d7c38107e60ebc289851b19ba33a41a8855d0e4e11f228dd58300fa15343d1872706a23602289c2ad0aaa0d4466e43af870208941a685130e4e0eba289c23907d209a417a83f31a2a12361a8855d08fb45243d1841b8eda149403a947107a2580a1d7c3e905ea101468c434d87d2089417a855506a2164a145c109069a0a2a1d4c22904d10d361af8c0f0bba0d345c6809f17110d3611c83e9044a09a45ea8bf117760eb41a0428b82120a2c1a68b8117060d442ae876d24aa464c2e5943116fe)))) (q (q (ReplayFast.packedGroup 6 0x1e403b84b088730d1caf287ae837f088c0bac1bf01f605d2219d3410576558a157c623055d0a7e14f847b07410cf61fa955a83e30fccaad85f92b3107661f9955b0bf2126a0a2c21d028a07c42f9803a82ef0fccaad85f903b205da150c2a1008d0be61f9833f067a1cac17c848125a9106e11183c327820e7a20ad10f25ca0e821f2c3eb0e5a0e121e3c0f926590f0e1e9859f0445004e1ea958f00250ebe1b7859f29b600ea1cec35b06a23452101c2032782536a1cdc4b70b6d0b1e16982c720cd0d061d68e7a86770e14681433599fe0e145d6432f869e159a194c3f527a50b0e11c823317410396072801484f301941e6420f87ea19849dc41e385e60d8c19d4007800e02f40d584af0b15077e1a885a083430d8c1f98299096a083c0be4193a4b249540bfd4332a364f320a1c5bd034103662de803a814b4d849cd816a806b08940864017802e00d412485f907ea556c06c853f02fe0292095c623028217fa01ac0d9002e00d40a182170a72077c021812b07d6064c1fe41df8586141a0e5c29903be563a0a1c1cb0532036400b83a103c6017c0a141e3806a072c00b833505320e849e0827906c244141a385cb07a20364311812b07d60ffc3b7925f030e1e8c03a96030ca6088c02a804701c62b7c0f18aca84f30cd41b782992992077e1e38176839700d406c850703960d1c1b4840106be064e3b7925f0325072e8c18017006a036428387af08021dbc92f81cb032504ae537827914fd036606c801680c7018c00e4035802e00d406cc5e507ea0e049f293e302220e84a18839f05460a941b7801d00aa4f2403a832b0672460caad80330cbe1ebc1438611221e08c406c935f0662077c8c28231066206c4095816b09b60ca41978577075a2e345cf81f923f50cc61f59446865308c4a2487a30651077e3d781df174d0cbe5d3857717b10ca65d18577177d036630a85c708a6036218ed10f026206c201ac035002e072e02f817f87ea050c1cf83a106de0a8c15282bd007601542a4863c828717e42f785f502a2054c9e082bd007e18f4325845b0c16072c0a1805500820114299817e81b3116c06c42bf87ea0cc20e5c2170bde17d40a982bd085e0366098948680bf140420c863c806b005c01a805f01b218440e585392ad20b0c3848491057e13dc32883ff07d62ef2161c3650a250afe1d68ebb1a46059614a8bd681b3303c02fc035002e19cc86f945d01b218440b2805f0caa0afc3d187d1064601f41128ce8857f2fd430d824f17ad05965d7801b07d60ffc3b69259070a340206cc01721be0fd431182f307ae0dbc06c854502ee05948be966d29320ca4484815f0e1213dc1d08047075a172c0718ddf03c6363a06cc3f50cba086439182c30866054c2f7816502d605a406c81b0804f0d6c0134035802e0c7401a81cb057e184419795690682081c03e8cf303f2339a1a0c34108020d361a88bca86831de43478b75046a43742398254865f1844680832f08020ff41a883eb17490cbe3b69259070a2eba15fcc0f006b005c3398341065e517401a805f86b60d4415f4035802e19cc197945d0702490c1b48299247a017c155810b211600d498987310d360024864432f87ea4324845808b0122440c921832f058610cc32e85ef02ca0864a9c43418ce6148c029924a863b0c741a08c0f0ca2184420083fd06a20fac5e543418ce6481218ec52300a6480215fce9d1a2a0a545e4405f83624772029cd671c8616b4712401b86b60d4470b4017802e006c02f8b1107b62bcc0298b390e4e2b3c59a8a81044a03be1a7832280bf03bc029801b002e0afc393805f021250c488282f70f5e106a084c5e90736045202fc053057e1c9c00d828d002e4414077814f0996172c1f9805f265259f41cf829906de0da43d782bd0836076c539405f84724664a2f83e9021214ac02f834f083629ac536822503f218ea02fcac115aa29cc0fc805e82130d1453d810915910afe00d8017220a0afc283839d14f90afe00b801b220a03bc5658a7d044a1722084c225072503be00b801b15ca0f6c1f4805314de0914077872715da51ac1a786c50eda42842e592590a4a0afa077c01715dd014e00d801700a603bc5888b0306922b3c59d8b1d075a4b743c640ef80a603bc00b801b075e423c0848b0f159a2c041a4807a8213004c18e85ed26524cb41e69547008a122c1eb836f00aa00749e4808500ea524408482f70f461ebc1408006821308e4a2f94110ede497c084431d84f20d0418e834d04520fa4a7b839307fe0d2457b93a1157d0e4e11c876d0e2e1de21a0c22904720fa4a2f863b07262b5c1a08aba875f0fa402980170036423c5718ae506920ffc3b7925f030d0e4eafc876c869b2b5c1d68ad2863b2c141d68af485ef29c41d68a7480a7005c00d908f00a62bcc59d8b1d25ba2a0411b8acf27421f043e592590e8202bc3aa83fe80a703bc00b801b00a60bdca18427994ea29b413c8a6a85ef172c2f691930fb21a3c17b8acd094a2b8217bc5192325042653a93a114d5014e1f48a6f00a6061c12281090f810ae62d182858c2a184c25a866e830f2b9c57893a1157903be0c380170036423c1c0850725ba03bc1fe876d0ede1de492c925f0d1e29f459c95fb006e49549e68aef07262cda0c3c01700360a640c38b388327058459b418794fa423c2da41619596) (ReplayFast.packedGroup 6 0x1c4672080591c8d1c2e1ee83d919751c0e64983a719291c068f48c9e8dff2f541d38bde8ca3194464a433796162cd457e8361048a0cda37ece13074e384237dc7090aaa391237bc1a11c1d1bae3758bac8deb0b0c12a46eb974606845d246e599860e9c65c46db80861722369c78314f91b3e1ec8eba8a7f028c29f46cda7022b7a34cc3d907460db434c45798c7215e431e4571a3324384b059410838b1bd40e295f90e1915ae1ad8355160110961a38570852f0f9c011418f881a063c0be4127a34e109409382970ad50d0e31183f706851b2e5ea805916a91b265cd8059169913965d68ba709ca2eca35dc3db03da0d4453e46b7a4be14021a0c3411d7d1abe1f981e30546015e02b94448d271e8402c468181862ed209dc24115ca4ae42d086b902760ad232ac3a50e1916ce74183ad1ca1169675e83ad1cf114a65aa83ad16a1143ea2f840115020d5c5e044e587b21202270c3dd07b23ada23fc3ff28d61952224c3dd07b22f6215bc2b715e109d6274822f08fd082e1ad85a080c333645b184e119ce2a9c0308ce50e4e33a41148c0f080a3372030caa719be2d8c1ad87d119d2169411b84e119ce0fac05488e507b20e9c1d1836d04d21e8c030876d0ede082c03c8077013a495439d84d704c60d7c3838ceb19ba0bb418193cd28ce14a42e6827504e6112418884e50a1d16962a484e199b2318c2708ce916c61694670839319bd16962d28cdd0f062a9a2d2cb63046e0f749cb8ce519ce2a9c5b186810fa113866318ce7154e089c5b1823707d6101466e845719ca1a0c66f427584ea0dea1fdc3ad07f50e762d9839c89971a4c556439384520f743524207846e08a41f583dd0c8e081c0ae802d099646643b78393006e13bc92f800d0b4a376a22fc3dd07d617cc12280a90c3a0e9c1b6802d21c2504498484ef09c217342e8807708bd1a961d385c88d2709a46904691846e0eda055c34901551a2e8b5870d0d0b0d1c1d24317862e4792341c3d904d11a061ab81a119b519fe1fa865c83ab0d6c0ea467d814613d233dc3dd07b2349233cc3d90b9115361a8854c837306e40974641866e008a1fdc35707f518961d38d8e8b8f0eb431240c9819256f221eccb9075a328a1bfc23907ba1f9c0c683a706a208a41f38255168a15dc3869255087a395c32285cd06fd0fc60d08022879708a42e342cf874e3a1a11dc3cb0a4a4bb20e2c3e9046608a41ee94092bce1a4c3bd843d0e1a132492a91930b22174c2b2411f8456090408f41c387e2028c2ea90f882af06dc11d84290ded0556116861d0c81047e09c84e90c3a047c0e181552789047e30e93bf038a4bcc0ab411b858e19e208cc11f059e046408d908c859f417c08e9206823f45b48c6811f20710b1e16782c70cb10b3e16082cd059e41aa33cd3a320fd179e2f38b58864b091492c9255286601d49f79545064913460a484d10a8518de05195770d69183e8d9932f22a9179e0628b408a8f136cb0245418412367a06ac6392526114c06a42e186960b82070d3b301c110fe211935283cb370c0518e5e817319c405c41bf83ca06fa025c66100950f2e1249662842b07d49ed4209842a315a0cbc34b2a0d02e694993710c71012e9dc85e700960f2c2a38541041200ec2de81970c6d00ce2f28033087e183c9a18636816f02dc05c82908cd34254379447f8a56073a23dc47f08f5197633293b88cb7096c0ff86dd0e4906162ea818489370d940024163846a07e40db816309350ec61f183b08cb3487491f82c9210110968d3812708490c1e8d691af060e42c21d8c23507610e761ce8aaa89fb0f7427e465586b629ca329c53d03cd025621d8663012a1414949410d869e043212cc6650a760964a7994fe8ca31ad4644464f844e0894643464d96c244445bc430386060dea325c06b09d6157c9c981588c5b43dc6dd462586aa100230cc239046e2f3a309c233046e2e4a304c4eb1c7d17fe1138225151d17f611485b08beb089c20245f386a2170a2f7c5430075178607681308bbf01d429296028bbb0e943d741bfa4aa4964a868668803f007c0df45c7844e335a194c663065116de275834f0b6e1b8c9d845b787b61d0438593b68b6b0eb43c645b3869e0d44559459f86920d4454a459386920d4458045718fae0cda2b1c0750e76149418982eb2c0512c61ed84b0822f0a6408b455d97e21bcc5ad455585320bf692a83f32776519c1e895c6822f149417e406380aa018a013c027022d0c561f38314857f0f4415f43a3874e0e8a092c02102490b0e11b82c2814f198c0534549802e008a104c5e10411055630e8154862b0f6418a453f846e53b216ec3e905b910fe330843e8a6b143431e451b846a08dc5b54519846a08dc5ba4515846a08e411b8b788a27089c2e44503846a08dc5b945018fa61acca3393cd2866172c292807508950e96122829907e6496492a80af00ea543c36785252af60e92199c3db07b23a02101c5ed040509ce13a8273066513de3479110897f139c2bb44bd8cc200ca258c5c30de613cc1df93788937089c3e142fd8ede4fdc3b9418d87ba06320a5c2fd029512361f993888913564423d41bf828206fa1e1c3c3055d0cbe1ed832e890314ac2d940dda782037223ecb3314fe4f3c59d447b885e12f2239cb35069e2c4200cc62100324a4a14fc29f097d006600c82bc8893)) (q (ReplayFast.packedGroup 6 0x568c01d42b39a4a378475f824708ea1e0426080fb00ad07be0f78337001e08dc0ea82b307ba4e5c9f28ac903a62c5a19bc00f046e07540f782b307ba4e5c0118393162e2b0c33287dd29b22b5a159c207004617949f28043046e0fac11391e516661c3492c8323015e0d1c2b5807505650c8629f8ae0840f089c17341ef83de0754007822705fe010c190802308b21ddc11b8043272e008c1f5874f162e081c9d083ad0f82495419b445987e6010c1f58b1b08b206840c98b010eda0eb41fe4459844e4794599870d05fa0c8c14c856a8643075402181ef001e08dc11382e7272e1ddc3a78029162d0b9e02186a5163507be58e81d516762b3c007823703a50756007823707d6038408381d523ca1c3492c80af00ea0bcc173802301b2103427f81ee85cf0fac11b91e50e1a496405780750e2a1d04389868d24aa089c17a84570d6a0e8c173844f232620bc2e58d21068a57a415342e7844e0fac17a8457046e364c6938de31d7257a41ad882f04d20eac72e8361000a031415384d90bd603b43c542c3889e20ba0eac1d50046093e17983f301b259f405d84ff01fe181ca1881ef87920c820eac457001e0fac11391e50e1a1c5492c87410d6a0e8c56b8b17163a066423a84691559063e1d38512801f003c0ea818f0686093c29c81ef00460ae61b786ae849f003c0ea818f044e19cc94c81af0892148c8f38bf50d96093c3e684f716d9063e3368a7d05721124291879506ae2f5c5fa824f21ea186c8f38bc1031e145215cc02303df2f5c0ecc79b074507560ec82e303b20754173800f058607bc011945d08922f645ea86a316d907be1f381d905ce003c0f783dd0f1e43641ff850329421b220f7c1d5001e2f620ecc1d505ce003c0ec8bd917b607bc3c7818d17aa0d5c0d08bb683b30754173800f00464b7c0ec879306ae2f641ee8bb717b6395c87a85cb057107660ec82c386b62f520ecc1d9031a2f620eccbf305b62fe20eac1d505ce003c0ec82c305c70d0c9f286652786459a161c3d9044e0a5c0d082c306ae2f041f88bbe85870f648b58bf917824e841d682e2852f0f6401192df07460e9c886876f0472497c9d08bf883b30f640ea82e7001e0a5c161802328ba06bc1dc845906ae0eb40ec445997762efc3518b6883b310048e681d90d910b0e1ec822707ce0e8c1d3876f0d92181492f94a10d962dda14bc3d90cde0a5c161835b17e22fcc1f8c5ad21e90b0e8b58bf317f24e5c34982c3091e591a14bc3d9044e008c96f83a3074e1dbc886925f04721e220eac2e7001e2e0c5c683dd03aa0a5c5c793e5294a008c03083e7074e181214bc18d0fce0d5c1d383f116fd07565c683dd171207543c7876b27c60a5a173c00f14d629fc53a83dd0b5a4e8434a87cb0f9a29b43a0868f07464444238802314d2208c532400f801e29f4173834706b62f5c5f782f30a1656f496985a304da1164246802314761a62173cb8b14fa2f5c113879906861afc1798bef05ce28ec1d6836f177a072e1b081ca85cf100441d877903f21a3c5ce851908c216fa007c227020e115c0ea82f709760f64173834706b60d5c5f98bbb07d208e4ae9910d0e1a003c37f44bb820e115c1138bd503de2f6c11c81992ba62db43869255232618ac2e58525029203640118257172a01a69f4806881b3188417983f32cfa0f5c05d836f01b10b9e083845703aa03841ec916b0a8e2f041b08005018a2d1c25d82e7026204d414c81af004603b438e83a28a8f041c22b82f707b245ac5f981d5044e171c1d6876f0ef220ec36e868f03fe574c32686f5168e08340768547265a0c5401142f7844e4b745408a7504720f64ae9910d22d61c3417b83a7068e495432041d597122e0c53581d5171d1e6e3b7925f17164e845fa463b847218ea3ccc3d90f2b45ac5fb479388ae11248b58bda8a8f168c0e485470c7907ee0fd965a8f2312eca6a478d897617823c5c0ff031604c2365c0590c5e1b2c2d68b888f132fcc02c8bf88f0f09141208d048f0b31d402c8d688883110417445198a3209523a2cb89171e1d14030477b8fa61acc3b7844f07f9012e119804b0a051dde11b85c904aa1c3492c92550326100c8c983f3071201b23bac4f30f821d84016476b969601843518b8c8ed308943484761a4b24954227c44f2bf51d7ea6c8dcc8ebb07fc0da453f83f214fa025cbef17e2012c5cd475780962e4a248c49115fd086e2c9821b161d1d56578825715c11d4e1a7807a8e9f2af45678ac9013e2b32214cc91085233da3a6c7491559181664286048e9331ac68785f31a491d1e2fc93de84af4e0412b84a48e8719c431c929308a6123239fc78127be07cc3de80fb029200ec2de952a8e7b391c7198029874e00a239cc357069229ca39bce472b0e36f239ace81273e3a1a398c6bd1b651ac6358949c8e5f32745498c9907ba1562396c233173d1c76161871c8d931dbc3bc925f0d1e574c11986c9173d1cae35e8dbe8e4b19949e9445f8d7a36f46d9894715a236fc117845e8d7b08f4ac380a30d7a38a2391caf31c8e17cc70e42b587d60ad44bb83748797089c9cb826916350c661e58aa504d2334a15bc3eb06322b9415b8aec86330fac00d83ff0eda1dbc92c925524be1c4412286450632466a390c227046e0fac13484051d351c6e90185128e3338f4721878f15dd1c5e1ee83d91d7d) (q (ReplayFast.packedGroup 6 0xe341c7817f005608ac22e402b8eda496495c817f24aa4f34293946708d6172ca19807900ee187c1ad877101c202a400780cb000a00ac26081f3035e0d843dd915680570bfc6d983d906c24c246d782f10016019c138804d005505fe00780610982351a0b0c76d24b21ad46df8e2906b605842d1831482c31dcc3468160829303240078bad175e4fcc3c78bb106b62ecc5d383d90bae2d9c0bf8023029208c411f8b910bda1cfc1e3846482932e9c1ec90a10a4a052406c417fa7e62e9c1ec83ff0ee61a343b784d70eda49541b683a726de05842d1837c82c318e431e818b0a2213fc05986148193003c9f98a6f15e605840648aee82c32af41158aed15e20b6c2ec805909d20d1c57187c1005a0e9492c9255089e008a064c00f15da2b9c17980c90eda0e8c2e3802315c60fccb3e943101fe181c05d40c9801e29bc5798aed15ce0f6412292550c564f3c2928aa90292130456886bd01b2008a007c00f02c203240bf821f03de0fac641822505ea08dc84b870d0e1e496492f80af00ea07140f681810dc907be10f82e3046e0fac0838c850e1607bc1348cb7053a334210fc17f16aa0e8c0118b5d07724f945a885c716b505fe311876d0ef24964347817f07d608dc1c280af00ea425c1798343044a01842a5877d0a66166c1cc8370838b321438582690f4e320466893a1196d05fe3bc868f0ede497c5a58b55044a4e842158b5f169254fc5ae40c982c2003c0bf81c507d608dc12980c90e160b0c66a83fd07fe1ae4372842508790326007817f04a60cdc0b081c5046e0fac10f90970e1a4964057807501920fcc01183a31971087e19b8671212e4a4c31c870d0a22087a19bc2251905087e92c9255043e0c6e011831985e61232129c00f02c205fc0e2823704a63214a7182c387d61c2c1fe8c8505ea08dc05480af00ea0954386870f24aa497c161831b0c3a02dc18c8211274232f218ccc7b00c20e8c18c431b99ae31c422783198d86008a161c23707d63214385826905ea0c6466881ef11b60842129c00f02c205fc0e283eb08ae094c92c870d212e08946408c7b06b61352129c457001e05840bf81c5046e0fac95c80af00ea094c01183a3043e31ec3ec82252929094e20680d9079213fc9698543068e319c86a8c6a843f0e8c65b82c3197907be11b83eb19021a0c63d41c596962d545b0822507b20e8c1f4823928be09a4011852916ba06845ad417f82c2003c3b687790d1e05fc0f7800f038a320c1129096838b115c0e241ef846e1de43478c8504a9071600781c5094a094c64341c5a4b20e140079097044a193c63984c100c105fe3b7925f16962d545b08b5d044a0f649d083e9047209a45af845716b505860078a6715320fac11b817f154a05841d1821f00462a841d683b9152905fe54c83d907d62a3c2ff817f28be0e8c55083ad00462a540e283f11545071622b8a9f033210340698a8c82ff08dc0b0c5ff076d003e00783eb046e05fc8f2870d24b202bc03a87150e82089c17a8161038a0c6c1ee93970c8e1f440f78357004610343d38e708637003c1f5823702fe47943869259015e01d438a8741044e0bd40b081c503da07bc01187a7030251746a0418187ea107c1d08151030107be1d383ab1cb2348c1a183610a964bda0f6c82f043e10041a387a7079e34820bfc1c5001e0c5c0bf81ed0a0e08dc1f591e50e1a4964a2c840c83db0fac10f8b1882ff008c1d18b1882c30714007817f02c20fac11b91e50e1a4964057807508061c543a087bf044e0bd40f68381001a0d020f6c0230636439a0b0c1d507ba0fac0b087c10f961d0419b864682ff003c0e2817f03de0fac11b91e50e1a496405780750e2a1d0492a822705ea0d04315852505ba0fcc98f841f068e1b3c0f64341868210342d24341905e087c75c86c31a4d07be01191e50e2a1d041d1870d24b21ad41f58237015e01d438986d124aa089c17a81ef089e464c315882f0802363c6918eb51bbe172c292808f27de07dc62580e3018a07fc09041ef87463af20bfc1c5001e089c0ea81ef23ca1c3492c925506822c6c58e82f307e605fc3a1434187d60f6410f833783da141c3428b3883df08dc1f5876d24b202bc59c807505fa10341f9841f0a0e1b6a0eac227262219e458c41c5801e08dc1f5822703aa07bc8f282f50e1a1c5492c8741038a0cdc3e88577068e136c1ee8341004617941e6831e86830fac11b80af00ea0e8c1fb87a70d5a152c265433787d60bd419b802327c60ee4692867b07f6342a19bc6b50746378469282b3a75e52820e2c00f07d608dc0f791e50e1a49640578075044e0bd41598023066e1e3c3e88357001a10341f98e752be23432006c2370aee13bc054822723ca1c3430e80b70c360fac3c79259015e01e4201925505ea464c31581c50b22003219bc2b30046003c1f5823703de47943869259015e01d492a822705ea075419b83f30d8605fc6a243378566008c00783eb046e07bc8f2870d24b202bc03a87150e820754206833709c23adc1fd8e72866f0acc011800f07d608dc0f791e50e1a49640578075081a1c543a0822705ea07544178269068219ec23382dc8567003c0f791e50e2a1d041d1870d24b21ad41f58237015e01d4201822705ea0754159878f21b21efc2bb834706ae0c6c26d8e5d1bc6349c75c92d30a86091c29e82830f02) (ReplayFast.packedGroup 6 0x18749cb8e810cca013468781630ebd013633293af28860c9c6e6404b9b0a0e4c6be402b8046003c02c804d179628ec22383e707fa1dbc3bc925f0d1e00ac02581d917b1012e5c584a5222229f45ba8b9d2ba6113404a804a809b003c02c804d0046003c22383e7022203fc1a88a6b029329d40148a7e81ff0ffc2e1876f0ef229fc92f868f2ba611342ae82312abd03365f88bd500522e22026cb81178a2f0c02683a30ef21a3c88884a50eae2daa02cc05900464b7c113800f019a08dc8f282f5080a1c3438a925924aa1d0405786b50746101c03a8dcd1a1e3a1c4e78d7d1c921d849e682111d0610042928e8509820d1cad180b0819b008c96f844701fe2f3c06683510f2903fe2238227047245ac886835127510336223802325be089c5e78b8f17b601ac226835107460a5c5f990d70ede501c106953a817f133c8f2405980b2075453e405980464b7c113800f019a016407f8149017e0b9a0a4cb1d07262cea07fcb0f07262c1202cc227019a003c882805901de03fcac386a515ae2c5c083c66701621284ad840ff844e1a9458e4059a20a0162066c00f220a2a0453a82390d0d02fe3ba86f280b30c5c1fe83a31d0e47943b0870c809b2e045e18029179900ae3798ddb05be2e02007c00f0056013405f802300b24f9464d4059817e008c026800f00b232745a78a930056326413f945d18c902fe026800f00b2327463a802919250166007804d0056041c64d404d8056016405f802b00b201340078023074638941fb83430a7219949e1865680b3003c01580590292054402682f306860dbc0e590ff02c20fac06683fb01fd05865d68ba70b8e2e8a0a8caed14de2bc41f585d915de0ee45714149805601641fa804d001e033c577841f1c7a0d6c2008709074205440be4059809a003c01183e7074601640668ae681ff38243c78e0c819b43fc2ac8e2280b3013401183a30056003c02c81071c463e54417405987462b9a026c02b009a016405fc3430a720ae202cc04d0eda1d4492c802b001e008c1f3805907ee0d0c3d3853903c60dac03a828f015e08c4a9182930cca172c7ca839080b300ac02686bf001e014e5be8bb100522e9a026c76f24be1db492c802b001e014c02680bf28ba0cd402c833b176102fe02680530056003c05f876d24b20fac95c83f5019e107c15d83eb0eda49646808dbb0a9608f4a2c95d0817f014c015800f019e2eba029c76d24b200ac007802307ce013402980bf25721ad4066878f066a52846dc40d9a1fe18bc2d68e22819b340ca508dbc819300a471f40bf975a1e3c5d84053809a00ac0078053020e008c3b6925907ce4ae42df8d0080a7003c0158107175d01363b7925f0056003c576805915e2041c577402b801e00ac63a80530f82019c05f802300a61db4026800f00562a4c9f980d8817f014c3b6800f00560e8c6494053809a003c0158b4f193e091454993f324b2495495c80af279a319403a852506c6064c361833f0e020aa464d404d801e00ac64f8a93169e4fcc64c835b2b063194029872f0802013438140538056003c5498c9f169e3264ac18c6518ea1db43b7925f00a60134033cc9327423272029c02b001e2a4c64f8b4f1932560c63284c10e010136179804d0e8500ae05f800f27e600ac06480cd00ce03fc87f83ff07fa0d1c1ab81490df6014c72187c1086d052637b81a11c0638346ad86b7274102fe007802b019a019c01183a31c4a003c01580c9019a019c1d193f301fe43fc714845f1c4e0ffc1fe82f306c60d5c701855b0ec21f0421b85a3050a02fc2e595c119f102fe25a8285017e150ca4780b281ff153c17f8b7d17620f741ff8357174e2ebc01486eb0045019e064854f27e60bfc3b6876f24b2495407f861f029202a495c94332bf6519c9e6807500ee1494235814b21fe1bbc1c680668297133429886d70f3905263b7925f16fa2ec49d08ba681ff1dbc92f8d6b1c8e4e8471440d9ab7a142c22b84231c4a10641ec83fb07fe382c1a382990742019496940cdac4a00aa064d3f314de2bcc0648af107ba061c3e087cb24be496492a874107fe0ff41a3844f0a02008a064c45715dd019ea7c80228057003c9f9802b0e3200ac33880c9001e4a4c31c80671c7a14441ad84010b120c6a033c0c90292003c9f9876d24b24ae401586712526144431c8e4506364954a3383810c5a1304680402b8292003c9f9802b00ce03346b28e3f1c820f741ff834701b2008c280846d1c45036600783a31c450336033802b0192003c9f9835b21fe0ffa033c02b0292032400793f30eda1dbc378925f0e22019c6b28e3f2742388a033d255279a519c235800f24b250cc03c80772bf64ae43c2878f0a4e08ac4ce8d03098236f40db809b2bf2173c066402b8292032400793f301c200ac0338e2307b20fec1d18e0900460a641f9967d05e605f499483a101fe4b6c05d406786b610041ff83d91abe38a4ac18cf9009a008cac383ab1b66380c1b08005018a1e34612402b8292032400793f30eda496495c802b19fe388c72084c107b236e435e804d004500ae3b6925524b20524064800f0056008c033943328ce4f3403a85cb0a4a0f3406c93e709fe052c00e4067a7e61db492c92b91a0a013626880d8805703240a4800f27e61db492c92b924aa1dbc05483810d6a058430f82452bf6519c227809d0b9a))))) (q (q (q (ReplayFast.packedGroup 6 0x25e3958e32806700340078ba507d62b940198e1b1b161e3c70b80971b6202d42f6867f0e4604eca1882b4816b003400780331c36357470980291c2102be12294110712207204bc3eb15ca386c3c78e170c3a362c4bb8d5d012e008c9f2872302760dd415a8347074a1f042434097836e08f405486b52b0e1acc70e94a5085100ce006800f174a2b940198db1224a025c10785ed081238741e6801b048a0cc42ef90a0812f00340078e13174a2b948928e110dfa0e8c376876d19ee54fc0178e1c8067003c0068ba515ca00cc011823d03a2449414681111c3a102400d8097066215848cd819500ea14942e583690895025e57283eb1c2e006c0d9820b07fe33dc0df876c80671ad492c876d07463842015c22b018a07ea006c00f001a00cc656803300560fac00683db012e1da41ff83511541025e019800d190500ce01583eb001a003c019809707b602d40c78023015e03bc1ff83510b3e178c54840af87b608dc1f584a50e1a1c5492c8741015e0ffc03a83472bca167a0c7c00d005600cc007809707b60fac07783a307fe0d4454c41818ec24da2077c033190a03ba05acc85080a2a3a04bcc85046e0fac54b8c79119232bc14a83dd18d209a465594a5042232c2019c0b50046102404b8033044a00ac11b83eb001a0edc1ed946b07fe0d4454f40ef8d2200aa05ac033044a00ac04b800d016a101454c40b580660894015809707b61a9204bc0970046003c0068a9700660894015823707d6329420483d904d232aa04bc00d001e00ac1f58033044a2a5c17a8c692a7e32c411b853f19164da4017c4c1005e11d2019c02b046e0fac006800f18f22a3c1ed835103be1e8c1ff806100ea1db4a9f9255190e18ac8c985250b9600cc011804b84ce50c422580b106d100ce01583eb001e003463c83db151e0d441ff876d24b2100c0ef80612a7e321c92a82370146113c6398571098200be07d80b0805700345ae800d001e2d4c01583e907ce2d84011811127ca4f8c5af8b5b169208d401c402b801a003c5a98a6706a22d2c11283db07fe1de434784a508562d345a4807b16c254fc9d78b5f0b622d6a006c00d005e17d4019802b23ca1c3c92f86f3166d00ae019800d005e17d41ed822701de00ac598842d005e0fac00683db001e00ac2fa803323ca1c543a083ff0e1a0d1c1f58491074a2ce2019c00d005e08dc1f583db0056003c019804b0e1a1c3c38a925924be1d0405786f307fe01d43a585928097479401740338bea0f6c11380ef006610242fa83db044e03bc11b83eb00961c3438a92590e8202bc1ff80750871012e8888471094a2acc5438823068900ce2048ac8805f0034019818f006600341ed802b044e012c085818114fa01ac1a8916b03421c3c38987150e761aa43a08093012e10041ff802f077e0c4c18784db09e20b2494980b50cc61e620d0c51906522fda0c0ca7d089a2fba025c02b001a00cc5c583db009601ac1a8916b0302068438787150e761d041ff83bf0626136c94986630d75068611384710a320ca45a34181801a012c226803317dd012e53e8033801a00ac00780330302012c8888471094a06840da85ed27be2ddc3c18a68836b2e7c3c18a6c83431be4532404b8e1e1c5492f87410de61b7c02581eb27ca2fe20c0c00d0056060420480cf044e068437a87150e820bdc22681eb17e5068620480cf07b617b49ef85152ba61c543a082f7286211340f5859d0a1d0606015967d016200ac006800f0066068407081b3036a06020d0c1ff08120606532844d168500ce1ed8a6b089a0d440c08b8922d6199c0198b8e82c30fa431d415387b60d2413783ad02a61dbc1fc83bf077a0c020a9c73b09ae0f12006c00f0056054c0d0800d1b064794741870f039609ac750400d82a6003c308802b034208dc1f58381044e05847428b0507960bd40068e810e9206ec7434161801e00ac0a981a103aa08dc0ec81d30bca0fac11381c5037605820ecc00f0056054c0d0823703a60fac752916b23ca0d1c32a821a83ab08dc1f58381044e3614560939705ea00346c080610376361a0e5c5ad1d41071611b82270b920eb4a188e53272e393a0d0ce93179a2e045e185ad21ea186c5e7851b08c2184a0a9c1c5034200ac00781cb2406144c0ea8ea307ea10ec33192930c7214142e281530b2e0e7a0eac5b307d61a2c8f241cb838a068400792030e422c320e2c00f0056068420481c500b712f4330805a838b0fac0e583331d3e47948b581c50e19072e11b83eb044e4794386925924aa02bc03a81cb0862464c16e85cb05320f34b0493cc839708dc1f5826921ae2c440e2c3470bb90686015800f179604442238a73044e18645e795d307d245ac38682690e7249543408bc8831f1b4c5fa4181971a1e0c535417d846a2dda0b0cb0f05ea346202cc3211599012e5f8844d14fd00ae011800f00b21844025802b02c2144c1d393110f063aea0b0c611031e3a0a02cc02302c20f6c113802b01de012c02c817d02ff10ec3318639084600fc8b3417d8b92058e1d38eb482c3012c015800f1d1a003c38d8151874e3a0a025c02b00b2012c01183db044e0fac007811102a2063c3a682f50762081a0a8c151294a0f6c11380ef1d6e1e0c58b415187b6063a07fc3a71b21013658b82f51a41012e0158059004608dc054800f02221844025818f1d0a) (ReplayFast.packedGroup 6 0x89401381110c2204340148117046e14fc0be8ddd294201320bec22504d2103c582410d804e044430883e701b2089408694a102fa016602c8269019a14fc1a2405980b229fa086c61107ce05d408680cd16660bd469e410d84d22c3c0868ab681b30754013811101b2008c0b2800d181e16fc0648153a1fe054c0148ba7041633e20b2caf100522b9a06cc00d21fe07540c780d901ff075401183a307fe2b9c1a88e1081b30fdc0ea818f004643fc013876d0ede496492f8487030e0d4406c872504c219741b281df01fe00a42d08ba681b3063c87f81652942077c116840f01b1077e81e8bb082cb0cd4b2681539762082c681402783be0754011920302ca07cc00682171662009c5f781e902a507ce0ea80232406153c0e587790d1e07bc0f981e9001907ce112851883df075470c8aef175e00341c581e91a0107b62d18411062107a6095877d0a960c240ad80870039077e0b281d986be00320eac017001905f611b872c82eb08dc0be4165801a005c0b2812b28b600ce125853b027a00cc3be416583aa05d40068017004600a46918165163107560ba800d002e008c0148e2483a738641c58bae82eb00347218225002e008c1f38b3717ea14fc6fd86cf04920bd46a0812b046e09a4770854b02ea04f20e8c3d91a4a010c17a844883970f9c01383fe838b152400641b5870a1bb492c83dd0eda20bc6d241a189b6532a0bfc4db044e520a0b1c3db07b235f20adc03303c102ce25480b281fb03f405840b38166185a0a9cd3b02c60f920a7c35b06a22f220a2c1b7047a18da09ec1a7098d04ee1128198822f2f0c2d88bd481ff33d468185b519f103be324839e81870b1c82740b589ce07e412840ab894e04ea04dc3a70d3102661ef82e0806717ec0194093846e1e1a039c06119c501be0a7800c80cf0fcc158404b84320512019c21d0131000e039800300dd00be027849305a9003e07f8d98801b00340178c9b005e00340078033175e38641f587091f2a4494577835103be17cc1ff8d011c861db43b792550dba1cec025832901863912025cd67045638641a8806b1f2a449405c8e3d049613ac0ad8313026e0bac23083c280670034017806700662bbc03583510962390a019c09300ce00340079125005e026c01983fd0eda2ebc577806b02fe391417e82990095026e0498067001a003c01780b907ea44945d78aef004e389471e83eb00d60ffc27580ab065a045c705409380ce00340079125005e063c1fe876f24be1bcc721800d001e44940c783fd0eda49640118067005e038404d8093175e2bbc6b386b506a2077c6dd8d0129c230ac062849a8127003c006802f00ce188489280b9031e0ff43b986a90ede1b743b6925900462ebc5778d67004e38f435a806b03be08ac275815b1b7634041968093026e092429280750efa07a40d1409b95de3894705806b02a5019e006800f005e3862025ce2502a6382a019c42d27e500be006800f006632445a78c7507b60fac549835107fe1dbc92f8067001a00cc5a783eb001e32441ed8a9306a20ffc3b6925903be3194a9f8c9f048a42848cd9433005e14942e5807500961942019c00d0066026c37987c124aa02d4077834f06920d445768a6f15c60fac0d040ef8b8612c41f5806b14dd02d637987cb0e821f0492a9259045e0f6c011818f0be616c41fe8a6f15da113c35a8af32ad62b4204dc0b500660f6c006800f176235a44ce8af107d608ac1a881df07fe340c3b6876f0ee6496436e86f10d5203bc61681b51b7a08f435a84f50662008c01b809b00ee4f8c39182b72336097cafc85d3096e172c2e7813d019618542d1965a81df01ac6b48221018a383412d80ef096a0d942208004836b0fac1ed8af106a20ffc3b9868d0ede1b743b681df1a0603b43258e3f275e06a4192872283434f9457980c3848a030a0c7c3e7051103260648e2281df13cc30440b5816a008c20480ee827717a430b40ef801e003401980b50046044407793f307b60a340c7813b15ce388c714835109d651ac122876f0776158c850413b801e003401980b500460444077828d031e4fcc1ed81a106a20ffc3b6876f0de206d426d84eb0c7a3594720813b0b4608ac0db825f2bf2587a0dac00d001e04449f9803307b602d401180ef051a063c0d0835107fe1dbc39d86dd0eda495492c80ab06260bac0da94330bbe4f320dacd6b1c1e096c0ca8c2e83430f6c5768af309d60d3c36280ab0b9650c4571418fa7e60f6c5be8ba7175a13ac23f80ab0ede2e8c36e819504b62cf2077c3db00d629bc5768af3069e091436283310a6e428205ac03307b600341f380b50cce501c26d80ef031e2b9c1a881df07fe33e43b6953f1c5200bc398418faaae168c1ed812587460e9c1b6830a81df0f9c5378ba700d60d441d380ab17460d9492140b5801a044401983db016a03bc5738e290e62077c0f58cf909821db2077c0b507461db492c86b5001a00cc05480ef01c204ec27583a30ede1cec0cb84d706da0e9c1ed812506f904ee92c800d15da36e472084c106690496851901b2136049485c40ef87ce0f6c0358ae715da0e8c1d3836d069e0c543b6876f0b46135c31c83030cc21c1c30f8af2816b0384019800d16fa29bc5d38bad045601ac1a883a3074e13ac2db876d0ede1dcc5b392550dba1a34a9f825b0abe4dbc59e848f0bc1)) (q (ReplayFast.packedGroup 6 0x34057854880030034019802700021c9c5ba4027810201fc0198001004e00342a48c0f01260e8c3bc868f21ba00a45be4093978607ac3bc868f21ba2e9a013c00d181e00342238027179a0d445d8807b1719009e1218447002e0fa43938027147644341128b8a810300cc0078bdb001a1524019800f07461de434780a1001a00cc000854f001e102c5fb407f8066000453a800d0a9201fc53f802914d501fe3938a7c809b0fac3bd402d845a187c1f580a90eda1dbc92a8761016e497c3228643005a18bc2e885cd099216ac2b2403786a201ea019c001006600dc0268c0f001901360ea808100fe153c0308611009a09140498d0f11fa33e4692835104ca13f46ed90a1233613b426f85a708d61592049c06101060e9c01481231a0501fe0ea80810c220fac1c2838b0dda49641d3870d0eda3a1486e80fe809b1844007804d00c235140148d26809b003c1c582cf0dd900de019803703aa02041228043009a2b9c58d822903021722026c1d501020e8c1d3876f24be010c0c387bf0b920894566403783aa02040078b1d167600a4567403383b207540118001001e003439385350126168c0198037009a44840928d22809b0e2c03e81512406504201bc00f012607548829311282205748709199156a2c3458c8829006e02742e885cd0a5a01fc09d403383aa003c21890e700061bb46a14003801e2ce2000c0010066000c005c00d019a1522001c1d9000200cc0078bf31792000c0f587790d1e1db492c8b731712002c19a4033838a000c000804d006611242eb806116ee02be0148b6c80670764019404d87ce003c5bc8bdb171e0f641d3804d09c900ce00781d525be000c000844708fe1db43bc92550d1e00ca050d0dd176500ce0078745088e0134019939f16cd01360078515088900ce0078b791766002e112842a80070714000800f25ba29ec5348a81273e1f5c3a083a314e9000601980010006002c02681c505fe3484041c2450c3e0fac05483d9074e0db4870941123324c242e88077029501360e2800b00020914001806100660fac0ec867b088a054a005c003001e00cc0008d3f1a4e003c030835b07d60f641ff876f24be4e840ec8d44800700cc00080032b06002c0ec84e08017000400180330b420e1435c87d7279a14b4297807d103a560c92c876d0d66497c17f806f001a15241d185cd1b1a27fc1af8eb7045a0132001c001001e000c00583d91d71002e376800f1d7200341d3854880070004019820b04fe0f6400781d91d7d00060198001038a0184006835f156e00a4556400187d6020c0008ac9273e07143eb874107462b0a000c1c5010600cc17f81d9021a00a458b83dd005208b430f824107d602a49cf852b04ea159c24087d30faa1f5c92a9503039e0d541c483870706497c22e80a1013a02bc27184dd0aae1c14317807f05e21b642d3869b0d3e002c38f8517000609ec23b817101ce1b5400081c70ce90436007847d0fae1d041d18b1a810700cc0078acf03b22cec0e2800f006b00a458e4033806600d40418245021a345403083eb19ee4484222410d83aa008c0f5876d24b257ec1ce824507b60cc4850919b08d617341c6810c827709cc04d410d83d61db43b0807700f20184086812387b609141f5841c821b02a41ed83eb03d61db43b0861f26120bb492c95fb013a1dbc26b88ed19f20366139837a8107003c68d8d3f07b601841f5800f01261114682403583aa00d2026c62f0c6216ac2908494806b0e1435c87d724b21db41c583eb001e00d4ac18e8b07461cd201ac38b001e3a7c218820a8067075403683eb0152003c0198ab90fe22acc555839d0c3e0914a3583db0662466c850876d0ede17342e8852724b21d8426b95fb014202741c6930905de020c350849f09f609dc1bd8aac806700cc1f5800f006a2c44560813b161500d60ea806d07d60f6c01a832f159208943528b16806b003c5678473006900ce0078af315da2b941978aa8804f074c577400f804e00340078259002e00cc0954027801a04342a4800f004e018409180d9009a0b8c0ad404d801e009c0868acd07ba08a402640d9804e01840068549021a048c00780d9181e056e11a815b171a11bc5c0415b87160a546c24123801a003c0138abd21fe2df42d0834704c2359a086c217001f0034007812b021a1df4a5093c0822f2e042fe8b8c821b0034007953f03aa07a202cc77d0a96056a007c02700b2003c0068549022e0434006400f801a043400b8059004e01840918295001e06d2091c23515922b3425f85770fa2048c560410d84c6043208bc061046a29ac5c68627171104360138b8b004e018402c810d15960a546d4410d801a0d7c0138163001a15240e5802700c21db492c800d0a92527406cc0271595016602c802721fe2df4013806101b2082c6b240d9804e2af202cc111038a07bc013806100b2076472183dd157a18943764059804e2df2026c54907ce1994a91826104620162013c1d5004e0364112804d00460f9c00686652a4608c40888c0f04c2184402cc34721ad01360118059005204341a1802702220f9c06c822506e216fc08b8175009a03320bac02907ba0f9c112817514ea2db411a826882eb00a41ee83e7044a08dc29f826915ad0166011810d0686009c08883e701b208941b885bf02ea074402c811784921e02086c3e701b2) (q (ReplayFast.packedGroup 6 0x2740098d390ec24e942e885cd071a00046998d3924aa4f34293801b002e347a00dc001120606bc0708c6f0196456a00bc00109ae240c1af8d1307be0362009c001156200943308d34801f00040058225001e0fb4009819917cd004e00083ed044a0bd40cc8b28801f0004005800f17da29e4012866117d1003e000822507de0bd400787dd15b5003e11283ef05ea000459780d500021984595400b8016005c0008bab1c722bac67e80c70d721f5c00780132a3900660e09278802f00040058bab1c7238545758cfd018e1acc35c86dd0fae003c0099293271e136c64b822b2905004e00095fe801f00049e78e34801b00040128aea8017000471c8e3b022238da001c53d002500060018001001a005c00c800f00361214068844900160d6c013818d1719006e014800f038a006c1f3806f171a045c1bf4029801e0714006801b1d26095c0148037172500a6000801f029e01ea00dc447001a00cc393801b0052003c11c834d005900ce00d8029001e08e40a78447005b07148cd85d516f500a60078239038a0f9c000800d04ae006c5c983db027e11141a2401b801a000409f8056801f0714029800d00020344000800d027e006c0a78057001d006e1ed8ba4801f07141f3800f07fe1db492a936e8033005c000800d038a003c00c8bcf01a22f6c5c7802917f1006600b81c507ce00040068003001e0f6c1a883ff0ede497c5d9801917f213f43fc84db0ec62fca00cc00f002e003400c872717ed00660078017000207141ed83e700060d441ff8bb30ef21a3c5c7822500321bd200bc001001a0714001801b090a034400b8245006600b41ec83dd09c236441ad8225006a0952016c1c50002003424280d1002e561c0168345013e009c6ab402d85fe0714000816f005a020c6c68eb713fe0842019c1c52b0e003c87f8033005a351c39880290e6d00ce0648d64805b0914006800106b61b1419885cb00ea4fa40af4017801a005c0e2800f005a08dc38b83e7001e0e541f3800f088a3b940148eb8805b003c714873d1ad5006e0e2800300360f6c1ec802d2b0e3734001802d048a006c000800d0282091c0198043034e4a94386858f02c5010e00d802d048a0f741ed81c500ae3a741ad80350b1e361201ac70d0e2a1d8428440338006449400d402d8036003c218401b815207141f3800100de05bc019861f048a561c00d854f006a010c02680612292314c3d183ff005a11ac2e680770eda4964afd809d071a1c1c26685310f2e06f434482910452355a030c0350036153c0e280332b0e00040b7835101063732016c1c52b0e09141f3800102de0ffc3b6802d0ec2048c6ea404d808600d400d81c50066561c00687271ba607ac3b6876102463552021c035001a000400d854f038a00cc122958702de003c0218db10e6e07ac0168d4680871c9c6dd4035801a000400f801b838a00cc02684d70e76561c30f80a907ce006c01a834506b6027c01386c522921e8c1ff85d10b9a149c03c80770eda49643b095fb013a0e343838d57038a352c48b80431a9900d600d803300c215340008247038a187c05483e7001a05048a48c530f460ffc29280750eda068c92c80f900690186019801b000209140e283e702de111403d835101063a0202bc0190001006e0e28033009a135c39d9587048a187c05483e7001e006c1a2835b0d8a0ffc19890a10ba217344a38db10eda01e403b852724b21d84afd809d071a1c1c02b8737081e351a02bc1c5001e1cc4021c273060607b404d401b80020034019824500360cc403a8141048e07141f383ff0eda58c407c80a90c3e466c92c8035abf60e3438382eb00c500ce000800d038a003c01980350086007c02b8061014613d41a88d8680c3003c6ff8dd70452101202bc001001a00cc01a801f038a0f9c00782250a7e10146eb404380ae00d601a8033046e003c0218da71b0e00e46d64043801e0a2a01ac033038a000400c8035001e153433e8d58806b08dc1f3800f044a111429f8df8803300340368143003100ce0068001006600d400fc53d003d00d60e2800f1c3a36fc1a8867c803f069c0a082470aa604f407d801f017a059a019c033038a0f9c0078e1d1c82391c2078d6a8067003400780330e4e3912019c00d002e00040078033028601b404b4033838a000400781cb0eda496435a8dfd003300340a0800f048e01b420b86710031000e001803314d607140198abd006a010c5668ac304521a9201ac001001a00cc0e2800f02862b3c535958700da2aea019c035006601840e281490086071411c82250c3e00040b780a9009a117410881c5001a00043aa965d0086089458d8a89074e07fc0b04061806605940e24035806607140078035167500ce000800d027e050c068803300c20714006800101a200cc882825700da2b543a9834480db0c240a082470aa6182c00e80f501f2021c0f04061801a0004068813f038a2b945378aed07b6561c1a786c515a2172c18482a68067003c5798a8108e62c4411283db0645000e5658033000229f40b7800315de20a41088b3680270fcc00940338066015e000813f001900ce001800f0ce218e49498453006615240368319017100ce31c842316320e8c3b69255001a00040a08019048e1b32013c3e904721112009c1e306c60bcc00982a307ae0dbc02b40018066009c0008b7700c2) (ReplayFast.packedGroup 6 0x8dc8f98b14805b528422a402b800200ac02c800c80570004009862903ea002c016800d002618a4015800104122fa411b86ab1d6100ae0d480ed005619b48f3813325d2166425785c0805b00040168012801b0004026800b0026006c0178c97001a014c70a8bab000236dc0db853d2a0a0d8c71d800100e2070c35380e3035212dc0dc858a80a7000402980011b6e1d9c3e09255294a4e0471d404d8002002c00d800d17564ebc71d83ed009a1f04027c24524aa190c2e58068809b0004af18012801b0004017801b15d6004c11686290c3a002c22a800d009a36dc0db804f175657cc11e80a904960e0492c829127aa04dc03a854b07ee104c0cf404f8002325c71a862908aa385428f806b278e0d4c930877f0f92123c13686e10efa150c0408607084e0302026c00115d6004c31484552942002a017c0010036004c005802f04b2121471d8e1507c6013c6db804d00a716b4710404d845a0132027c00b0026007c017c00100162eac575862908aa00bc6db8e210b5e1ad2017c62900a500ae29d824b035203b40fe85f1033617dc24b80f680270004005804f0c7e01840098b2d08aa00ac6f8818517d500ae000823917d6007c666802b18b207fc2c7870d01b603143b09168805706a43294013800201840278013001601bc01780e100f601dc22b9557280e02c42d184db094201e40368b5917322f1c5a085e700d605cc015406d800208e40368c8d1b9e3064035865a80f312840784077800201fc000807b044a0fb4005853f12b632346f691e524ba1c34387871300ea01e403b925924aa1b7434695fb28ce4f3404e85cb0ba2173429380cb0102373caf48085010606cc8b04085800237b40408dcf004a370c1e4835903160c349f840838f220072040c06b09d60562017c00100de0184027802f00ff095c5cc402f8002004c005813f009e0184037807b004a03440a1822507da18fc1c0853f1bda373c1a986f50e1a1c4c92c92550ec21ccc34695fb28ce4f340c5838f0b96149403f83a90d4e306401781e50c2a47dc2dd8635053617ba03fc00b0612050c06f81a50402007203dc00114f2061456d406f8002013c030822507da004c005806f01c2041c03d8b59010208e4885870d24aa190c32285cb0a4a01fa040c00116b206cc3ae8b4080ff4fa4b118085003901ee11c84c126d101be0058057002501b600085d50b52051435380e3035204ba030c00100c236dc5d59587009d01860008e39009e004c005805701c2041c00580011756015c64b8aeb09821e7c03081b3184e031403680d321c501b6062806d011640b2036c0c5213d01860008e35004a03b4abf8e0706b2062c2f0404f8002004c005804f00c23b7c5f58001044a0fbc159853f1be10186000800b2a7e08942108bed07de018429f8df280c30004a9f8b2f00ae333c070806108ae199caab940701623a642de84db09f202cc035865b18b50186000953f165e089402b8ccf004a3b6492e91e500ea1c4c346806118b606cc3ae4061800203b497493df2afe07843038e6f0a4a18f41ac964280af050c036404f800238e4a9f8e3a802700040098061009e58fc5f485a91bdd013e000805701c20fb431f800b0036108401386c117d2332c1c08001009e08240d480ed0259013e000853d28c61c3438992590da2526c03a93ef18ae0314027812101c607dc0ce843f0e51013e000808f009e00141b28e6a80c3000476d40578002002c31f813f0d822caa009c0012a4a009c0098edd00ae006c000805997d2000411283ef0a7e37ba02bc0011db60384000801b17d2000400580951daa0004005877d046e0fbc1128095004a092c1c0925d04aa01d4386805901d6088c21781370bc200042a582370152089410481b3236e46cc7bf91550aa20a440e391b4802700040098edc80a7007ca50401380160e040f4400b8016004c039404da12a18ba009c053001600045638b871ac6527492c870d21ba00045c38ac71ac6527435986dd1b42004c6d1804d08ae1c9ca038d7f02fe31fa026c0010b71004e0008da11ac61984026800118fe2b1c5c382270025014e00580011b3d01360008ac71b42085c0124043a7422c52019c001046a08b45948b0915b6003e1f180b4801700cc007800b006f0004a6f8035a3e62f4a019c0010016003c019829d1a3d00ce007803307de002c11682f480670004007800b162a043c558402d8c5219cc014c0251655009e0008b2a8037000471b400f80022eac000800f19f9005e000822d0c52187471a84551c42325c9d0813909d205543e0937f0dd20fdc11d8db6801f002c00780011c421ac49d0400f80022baa005c0010036005c007800b16e234dca6f8d3508ae555ca03866701621c9c689845309b613e4637806b0fba196c67880b3180d006e0008ab1002f00040058225002e0004007800b0036009c1f6814d17d2115ca038727178e2f4c26d8b5900d64fb407e86e329f62ee2013c001004e2fb40538be8804f0894009401b8002003c0058a790152006c597861f1656555ca03866701621c9c2de84f901c22a740138adb014617540fc8156804f000454e80b3035a1d74542401b8cc600043ee80d515b5003e000800f1a6e002c00782250002005e5968beb00270fbc17a400f8016003c000822516e22ac4a6f83ef04aa4974386870f00f201dc92c9255015a)))) (q (q (ReplayFast.packedGroup 6 0xba401b8011058e00e40ed8d7e8007001c070800b0046000c14683c90506005428583672b7a57ac18f841904f100563388015035e007a00ac0e5002a0dbc00c401f800204d433884331f5a315a001c00701c2002c0118057007a198c00f857b0b0a016402280030352011a022c0011c0e2bec5dc8e6f08a2341a00fc057007a001c0708135008a007c2bc805982360b1c8ff82cb23dd007e000800700ae038409a8045024e00f431a801f00b20b1c0618a3917fd01662b6832b033a079c947401f826a007a01ec00701c2188400580230ce20fd401e81af0366092c2f0813103124aac9e0865e807b000409a803d008a47fc82e82c923e1015e005811300450156000869c80a741248d682c5235d007e02581ad003e41248ea8044809f07d48dc404b80021502023c001194235cc61b8e4d018a0464002830522c901160008e07194235cc3ae8c36808715cc217863d0846130a019c0012c7e153c31e85a3006500e6000822517d234d42318edc806f00047354033800246d48aa91af235a4124162835c803f00042a091b2803704b423d813480330fd40774013806e2faa008c0011c2a381c16381da800f000400580230026001c00885e50212010a008c00b00464e442ed80078002002c0118013000e17b400f944f0212179401c8455049a080c1cd86a70022303c00682870032049c363832b111e3e8a00cc0011cda381c6838e6f055a2ee2006c299207d001e000801f0016008c00993910112446c17d800d003600ac22a83f3074259f41cf833906560f4c1b78019000e5242015c001158e2ac45758b2d021e2c5200dc3f30c42050c1eb83a12cfa0dbc19c8115003609f2006c0010016008c009801f03e24f94088862328624e4488d80a501120bec1f980750742106cb3e839f082a0ce4195823106d60dbc8c1800d00561a9c0d8830703ae373a015c0330056123c2598045034200ea022c001008a18cc02590dd06e61c341da83e124b24ae45e9404580020814389868d00820dcc1da83e10c062f4a020c0011dae3a5c1a9855e80570114099400d8002358c71c8e151c42381c00683e304de16b41bc401f8002004c0058023003e013c01585ed007211540808763008e013c0058023002600ac2f6824d00810146000807d1206344c69c85871a6d011e00080130016008c015801f009e17b401c845502021d8c0058023054a000401580130016008c02785ed049a080c00f803908aa011c14081028057002c011802b00164e44011404f8016008c00985e5009e00aa019c001158e2ac457580331659013e0058023002617949c8404b800219da022c615063a116caf740438bda00e422a81010ec500e60008ac715d62cbc53c8adb044a53dc01c404180c60f5406e403980022b1c0218b2c80570f34031401f8016008c00981090286033c1d0801f00560a942ed402b8286042412683f32cfa0ebc1cf401f87424cb4022848b00964f2400e401b8b7618d4a49803a8027000400d802b0cda004c013800f003e58fc016c1f50a46484200dc0270002004c0a0801b0057004c0058023025611849e0877c80371b040d3850d02d1004e009800117d1004e0008d350002009c009802b003619b4007807d005a15040d5802f80020852016c0010c023b72015c00117d200040138013001e002c0119569003658fc01694df000201f410286030e1a1c3c1da86f124be07d4291955d242246e46d08df10af608940db81cc80270d7c000802b004e004c24185a300362fa4000963f005a01f410286010e1e368c6f986f1042500b60008d348027000410b802b2c7e002c0118027051a017c00983691d2a3b547588e6b06a61d92015c0010056120c21180270d8214340058023005a4d9422d81ab009605a2016c50d271e4a340b680550ade161415294c88057002c0118217067a437c2fc805f057e1514157836f057a09f4082845b02d6087402a866b2a160a94020836905f1004e14c84350741003e00080d6801b121c9d0964d1c45002e000800d00162e1c009800f00563544ac394a51b4500ae0008107275e2e1c6d08da31ac60fbc0158c7f00a24792015c001126605bc24285871afd004e000800d0016003c0098d511ac600041198b872b0e1ad46d192592a7e1c349598da0802700040068d63001e2b1c0058b870026368c22a8057017e31fa009d53f2941003e0008d9f001b0004016800d0026530401c80010016004c006802b005a00bc007804f090a08b41f7853f191a4794387925f2a79013e0278053294a00045cc8b59178e19a45f64053800208b41f7853f1b9e1e0c646404f80020964027807f17d9013e0008259045a05bc1f7853f12b6373c2c38df280732e640fc8052801f0004007800b0c5211541c085be801f000411694c100722f9c5cc800f178d00e6000822d07de14fc6f680391b9d00be016800d0026000456d822d0afa29e2016c0010056002c0068013005a4ebc210802f0b1a013c5a081ff00a71aac5e9404f87de014c8f2870d0e1e497c9d08001275e013c7594053800212149d78421199e163c028c04f0e1900be005802b001a00b4009802f003e4ebc026c001009a1e0c74c8e7f0b5a0142026c0011952333c65a83e307e100be000804d0002002c9d78b2f16120f8c87a402d8002002c00680130c5200b4017404d8b5a2c52017c00114f2) (q (ReplayFast.packedGroup 5 0xec2ba94ca8033000402e8da2802b000464283690a3e534422a93e3035e537c12a91d123b61c4c346801523be0b346508e6d0f06393200ac001004a123c30680490082478c8e1837308860b041bb83e30eb1002600080050006002c011800900232b1c5968b1507c216b4006c02b00022bac5968a79046e001c54e93971652000c0058023037643d45974009801a0022007cc7f199a4e8465a400980020ee422a40058002002c0118003000e0a34007800515d62c54204800115f62c241378a9d0016008c1b4805b16522cbc1a5910b24461c4c346818b00110016005802300061024000828d001e001c0708369004a004464b8d631c42381c71a8e1504de0d6427591ed000a487c0e48635244100460038003051a003c02a80010016008c02d842104aa1c3c39d870d24aa49641b4828d07e600440048bb91cde51c417e9433279a0f4415182a500ea11e2008c001004a016c306842f0c7a147426d934309a60044b0180752866526c76c8e991d6639bc1df8098802300045ac8bd317722f9c5e3806b032d003e003800b0046000c008800f0002009415585e30532065435382e50366123c306860f209246b48d891b900420eca007c001158e2bac53c8225001d004633380ab0161003e000823700b62cbc12a85550e19002608d82c700121964162922480130b448a240038002000c013800f0a4607d400490cf2496424c0489247005e160c1b2924f05a600da004c0010016008c004963f00060974336400980060024000802c80130004001867300121604291804e8013002c00180070002148c0fa90bb2402418490482d30012042c08e80db22dd0026000920100124af434b40038006004494984f90c72114c0058023084600fc1e6848c8023000401480038002002c0118003085e0044b1f8027009600548c3833d0ce215fc2b985810c7a002c011800701c21884096808d0b8a06441b78066802b10bc25c81770ce1004600a83c9002a000c00885730c7a16042b4857f0cc610bc00380e10b8a010c2ca801903fa16042b9857f006500660298044802b000c00885730c7a002c01184a3002a0b641d0841900c9005600580230022000c2bf95328023000c31080070016008c33883f5002206cc09481af049612243a3841b002a060c15040118016008c33883f50006001c07080190022006c217829e80370b6421784ab24ae0f441b7828d0b8a02ea00cc01b09890056310801d028e106a008c00b0046000c00380e122aa46b48d882ab085e4124858829f2232042c01893350eb646d2001c001000e0384001963f004e012c09a81310bc203cc0d7801d0cc615ec2c288b1051a) (ReplayFast.packedGroup 3 0xd8c642801d04a90026002800b0046093c0014005800200140048ac7165a2c5458485ad07be0032004c001001200140038015192e358c7108e071c7238542d6806b09e61d9c9be9508802b000400480050016008c0018007002a4f94210801900022d64a788bea80334f9400d801f0e1a1c3c00e925f27ca006417e83f328e20e5c92c943300a2008401285850c2d009617e83f328e20e5c0df861527d604d2010d64701d2077200fc0012ba631fc0268ccc803b0fcc386870f24b2495492f82d70031006e9f283f3190a128425682550e1a1c3c92c925524be0064a3393cd286651c42e5852500ea01441b7844b01ee))) (q (ReplayFast.packedGroup 2 0x349f293e329be0954387925f001e00540098b86801f0004007401580020954387925f002a0064039849d1b39006600080a92742347c757811f02f5005600082550e1a1b9c69b82f500fa04e41e092ed02f2149419e8df0801b00040048421001a2e1c01a8bea801b0004210800908aa00140058023000e) (q (ReplayFast.packedGroup 1 0x2471c8d63000e0014001800b0046003c9f293e319fa090403e8016801f00041f98e211c72115471d819309310036000800700123214001800b0046) (ReplayFast.packedGroup 0 0x8009002200040068bab0152)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35514 : (runProg 6 (evenMask 217) (s35514,get4 s35514 0) p35514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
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
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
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
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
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
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h60 h64 h74 h76 h78 h80 h103 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u78 (R u76 (R u74 Z486 74) 76) 78)
  have u66 := (R u78 (R u76 (R u74 Z496 74) 76) 78)
  have u90 := (R u78 (R u76 (R u74 Z497 74) 76) 78)
  have u106 := (R u78 (R u76 (R u74 Z498 74) 76) 78)
  have u12 := (R u76 Z565 76)
  have u75 := (R u80 (R u76 (R u74 Z592 74) 76) 80)
  have u68 := (R u80 (R u76 (R u74 Z602 74) 76) 80)
  have u92 := (R u80 (R u76 (R u74 Z603 74) 76) 80)
  have u70 := (R u80 (R u78 (R u74 Z708 74) 78) 80)
  have u94 := (R u80 (R u78 (R u74 Z709 74) 78) 80)
  have u110 := (R u80 (R u78 (R u74 Z710 74) 78) 80)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s35514 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4007 u72 72) u96 96),Z6664,(R u1 Z3 1)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z4659 u106 106),(R (R Z7715 u92 92) u108 108),(R (R Z1437 u12 12) u60 60)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5328,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3049,(R Z5708 u96 96),Z3049,Z3049⟩⟩,⟨⟨Z317,(R Z4247 u79 79),(R Z6857 u68 68),Z317⟩,⟨Z1737,(R (R Z4783 u72 72) u79 79),Z1737,Z1737⟩,⟨(R u113 Z2612 113),(R Z5439 u90 90),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3327,(R Z5798 u106 106),Z3327,Z3327⟩⟩,⟨⟨Z983,Z4398,(R Z7151 u64 64),Z983⟩,⟨Z1930,(R Z4866 u72 72),Z1930,Z1930⟩,⟨Z2769,(R (R Z5539 u60 60) u96 96),Z2769,Z2769⟩,⟨Z3586,(R (R Z6004 u68 68) u108 108),Z3586,Z3586⟩⟩,⟨⟨Z1175,(R (R Z4527 u96 96) u106 106),Z7541,Z1175⟩,⟨Z2189,(R (R Z5238 u79 79) u90 90),Z2189,Z2189⟩,⟨Z2884,(R Z5621 u90 90),Z2884,Z2884⟩,⟨Z3771,(R (R Z6452 u24 24) u92 92),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4031 u72 72) u112 112),(R (R Z6747 u64 64) u68 68),(R u1 Z38 1)⟩,⟨(R u93 Z1497 93),Z4680,Z7745,(R u93 Z1497 93)⟩,⟨(R u113 Z2511 113),Z5362,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z5733 u96 96) u106 106) u112 112),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z530,Z4292,(R Z6951 u70 70),Z530⟩,⟨Z1800,(R (R Z4810 u60 60) u72 72),Z1800,Z1800⟩,⟨Z2659,(R Z5468 u112 112),Z2659,Z2659⟩,⟨Z3384,(R Z5814 u60 60),Z3384,Z3384⟩⟩,⟨⟨(R Z1010 u24 24),(R Z4430 u90 90),(R (R (R Z7342 u24 24) u64 64) u75 75),(R Z1010 u24 24)⟩,⟨(R (R Z1975 u70 70) u110 110),(R Z4890 u72 72),(R (R Z1975 u70 70) u110 110),(R (R Z1975 u70 70) u110 110)⟩,⟨Z2785,(R Z5568 u106 106),Z2785,Z2785⟩,⟨Z3637,(R Z6096 u70 70),Z3637,Z3637⟩⟩,⟨⟨Z1199,(R Z4547 u96 96),(R Z7590 u108 108),Z1199⟩,⟨(R (R Z2239 u75 75) u108 108),(R Z5257 u79 79),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z2942,(R (R Z5645 u90 90) u112 112),Z2942,Z2942⟩,⟨Z3827,(R (R Z6508 u92 92) u108 108),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4195 u79 79),(R Z6808 u68 68),(R u65 Z126 65)⟩,⟨(R u29 Z1567 29),(R Z4702 u112 112),(R Z7798 u108 108),(R u29 Z1567 29)⟩,⟨(R u49 Z2529 49),(R Z5383 u106 106),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3233 u64 64),(R Z5749 u96 96),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4318 u90 90),(R (R Z7000 u64 64) u70 70),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1829,(R (R Z4829 u72 72) u90 90),Z1829,Z1829⟩,⟨Z2677,Z5495,Z2677,Z2677⟩,⟨Z3493,(R Z5853 u112 112),Z3493,Z3493⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4462 u90 90),(R (R (R Z7382 u64 64) u75 75) u108 108),(R u93 Z1070 93)⟩,⟨(R u103 Z2027 103),(R (R Z5203 u79 79) u112 112),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2828,(R Z5584 u60 60),Z2828,Z2828⟩,⟨Z3677,(R Z6276 u75 75),Z3677,Z3677⟩⟩,⟨⟨(R (R Z1304 u73 73) u90 90),Z4582,(R (R Z7645 u24 24) u108 108),(R (R Z1304 u73 73) u90 90)⟩,⟨(R u45 Z2304 45),(R Z5276 u79 79),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z2994 u90 90),Z5666,(R Z2994 u90 90),(R Z2994 u90 90)⟩,⟨Z3873,(R Z6544 u108 108),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4220 u79 79),(R (R Z6836 u68 68) u92 92),(R u65 Z232 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4731,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,(R Z5415 u60 60),Z2575,Z2575⟩,⟨Z3291,Z5775,Z3291,Z3291⟩⟩,⟨⟨(R (R Z934 u66 66) u90 90),Z4362,(R (R Z7067 u64 64) u75 75),(R (R Z934 u66 66) u90 90)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z4847 u72 72),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2743,(R Z5515 u90 90),Z2743,Z2743⟩,⟨Z3531,(R Z5869 u60 60),Z3531,Z3531⟩⟩,⟨⟨Z1128,(R Z4496 u112 112),(R Z7510 u24 24),Z1128⟩,⟨(R u103 Z2057 103),(R Z5221 u79 79),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2867,(R (R Z5602 u90 90) u96 96),Z2867,Z2867⟩,⟨Z3733,Z6392,Z3733,Z3733⟩⟩,⟨⟨Z1380,Z4606,(R (R Z7677 u24 24) u64 64),Z1380⟩,⟨(R u45 Z2335 45),(R (R Z5300 u60 60) u79 79),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3029,(R Z5691 u106 106),Z3029,Z3029⟩,⟨Z3959,Z6596,Z3959,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4012 u72 72),Z6680,(R u1 Z10 1)⟩,⟨(R u29 Z1471 29),(R (R Z4664 u60 60) u106 106),(R Z7720 u92 92),(R u29 Z1471 29)⟩,⟨(R u49 Z2493 49),(R Z5340 u90 90),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3080,(R Z5713 u96 96),Z3080,Z3080⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4252 u79 79),(R (R Z6867 u68 68) u108 108),(R (R Z347 u72 72) u79 79)⟩,⟨(R Z1761 u66 66),(R Z4797 u72 72),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u113 Z2616 113),(R Z5443 u96 96),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3332,(R Z5802 u112 112),Z3332,Z3332⟩⟩,⟨⟨Z988,(R Z4404 u112 112),(R Z7171 u64 64),Z988⟩,⟨Z1940,(R (R Z4871 u72 72) u112 112),Z1940,Z1940⟩,⟨Z2773,Z5547,Z2773,Z2773⟩,⟨Z3596,(R Z6020 u68 68),Z3596,Z3596⟩⟩,⟨⟨Z1181,(R Z4531 u96 96),(R Z7545 u64 64),Z1181⟩,⟨Z2199,(R (R Z5243 u79 79) u90 90),Z2199,Z2199⟩,⟨Z2888,(R (R Z5632 u90 90) u106 106),Z2888,Z2888⟩,⟨Z3787,(R (R Z6468 u24 24) u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4037 u60 60) u72 72),(R (R (R Z6778 u64 64) u68 68) u75 75),(R u1 Z45 1)⟩,⟨(R u29 Z1504 29),Z4686,(R Z7751 u108 108),(R u29 Z1504 29)⟩,⟨(R u113 Z2515 113),(R Z5369 u96 96),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3158,(R (R Z5737 u96 96) u106 106),Z3158,Z3158⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4297,(R (R Z6960 u70 70) u92 92),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1815,(R (R Z4815 u72 72) u96 96),Z1815,Z1815⟩,⟨Z2663,(R Z5476 u112 112),Z2663,Z2663⟩,⟨Z3395,(R Z5839 u106 106),Z3395,Z3395⟩⟩,⟨⟨Z1022,(R Z4436 u90 90),(R Z7354 u75 75),Z1022⟩,⟨(R u103 Z2009 103),(R (R Z4894 u72 72) u112 112),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2792,(R Z5572 u112 112),Z2792,Z2792⟩,⟨Z3644,Z6148,Z3644,Z3644⟩⟩,⟨⟨Z1234,(R Z4552 u96 96),(R (R Z7617 u64 64) u108 108),Z1234⟩,⟨Z2244,(R (R Z5262 u79 79) u96 96),Z2244,Z2244⟩,⟨Z2956,(R (R Z5650 u60 60) u90 90),Z2956,Z2956⟩,⟨Z3842,(R Z6524 u92 92),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z147,(R Z4200 u79 79),(R (R (R Z6818 u24 24) u68 68) u92 92),Z147⟩,⟨(R u93 Z1592 93),(R Z4707 u112 112),(R (R Z7826 u64 64) u108 108),(R u93 Z1592 93)⟩,⟨Z2548,(R Z5399 u106 106),Z2548,Z2548⟩,⟨Z3242,(R Z5754 u106 106),Z3242,Z3242⟩⟩,⟨⟨Z897,Z4333,(R (R (R Z7021 u64 64) u70 70) u108 108),Z897⟩,⟨Z1833,(R (R Z4834 u72 72) u90 90),Z1833,Z1833⟩,⟨(R u49 Z2682 49),(R Z5499 u112 112),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3500,(R Z5857 u60 60),Z3500,Z3500⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4470 u96 96),(R (R Z7396 u64 64) u75 75),(R u93 Z1083 93)⟩,⟨Z2041,(R Z5208 u79 79),Z2041,Z2041⟩,⟨(R u103 Z2832 103),(R Z5588 u90 90),(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3708,(R (R Z6292 u64 64) u75 75),Z3708,Z3708⟩⟩,⟨⟨Z1322,Z4586,(R (R Z7653 u24 24) u108 108),Z1322⟩,⟨(R u45 Z2312 45),(R Z5281 u79 79),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z2998 u90 90) u106 106),Z5670,(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩,⟨Z3877,Z6560,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z260,(R Z4230 u79 79),(R (R Z6841 u68 68) u108 108),Z260⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4770 u72 72) u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),Z5422,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3311 u112 112),(R Z5779 u112 112),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨Z959,Z4374,(R Z7095 u24 24),Z959⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R Z4853 u72 72) u96 96),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2749,(R Z5519 u90 90),Z2749,Z2749⟩,⟨Z3538,(R Z5926 u108 108),Z3538,Z3538⟩⟩,⟨⟨(R (R Z1145 u70 70) u94 94),Z4506,(R (R Z7515 u92 92) u108 108),(R (R Z1145 u70 70) u94 94)⟩,⟨(R (R Z2082 u72 72) u112 112),(R Z5225 u79 79),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2871,(R (R Z5606 u90 90) u96 96),Z2871,Z2871⟩,⟨Z3741,(R Z6408 u92 92),Z3741,Z3741⟩⟩,⟨⟨Z1401,Z4615,(R (R Z7687 u24 24) u64 64),Z1401⟩,⟨(R u45 Z2385 45),(R (R (R Z5304 u60 60) u79 79) u112 112),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3033,Z5696,Z3033,Z3033⟩,⟨(R Z3986 u72 72),Z6612,(R Z3986 u72 72),(R Z3986 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4022 u72 72) u106 106),(R Z6700 u64 64),(R u1 Z18 1)⟩,⟨(R u29 Z1476 29),(R Z4671 u106 106),(R (R Z7731 u64 64) u92 92),(R u29 Z1476 29)⟩,⟨(R u49 Z2499 49),(R Z5348 u90 90),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3100 u92 92),(R (R Z5718 u96 96) u106 106),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z366,(R Z4264 u90 90),(R (R Z6877 u64 64) u68 68),Z366⟩,⟨(R Z1787 u39 39),(R Z4801 u72 72),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2641,(R Z5455 u96 96),Z2641,Z2641⟩,⟨Z3341,Z5806,Z3341,Z3341⟩⟩,⟨⟨Z993,Z4415,(R (R Z7319 u64 64) u75 75),Z993⟩,⟨Z1947,(R Z4875 u72 72),Z1947,Z1947⟩,⟨Z2777,Z5553,Z2777,Z2777⟩,⟨Z3616,(R (R Z6056 u24 24) u70 70),Z3616,Z3616⟩⟩,⟨⟨Z1186,(R (R Z4536 u96 96) u112 112),(R Z7570 u24 24),Z1186⟩,⟨Z2210,(R (R Z5247 u79 79) u96 96),Z2210,Z2210⟩,⟨(R u49 Z2895 49),(R (R Z5636 u90 90) u106 106),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3799,(R Z6484 u24 24),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4042 u72 72),(R Z6796 u68 68),(R u1 Z90 1)⟩,⟨Z1553,Z4691,(R Z7767 u64 64),Z1553⟩,⟨(R u113 Z2521 113),Z5373,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3182 u64 64),(R Z5741 u96 96),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z830,(R Z4302 u60 60),(R (R (R Z6971 u24 24) u70 70) u92 92),Z830⟩,⟨Z1821,(R (R Z4821 u72 72) u112 112),Z1821,Z1821⟩,⟨Z2668,Z5480,Z2668,Z2668⟩,⟨Z3460,(R (R (R Z5844 u60 60) u106 106) u112 112),Z3460,Z3460⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z4448 u90 90),(R Z7365 u75 75),(R (R Z1039 u68 68) u92 92)⟩,⟨(R u103 Z2015 103),(R (R Z4898 u60 60) u72 72),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2810 u39 39),Z5576,(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3651,(R Z6244 u75 75),Z3651,Z3651⟩⟩,⟨⟨(R (R Z1252 u72 72) u96 96),(R Z4564 u106 106),(R (R (R Z7636 u24 24) u92 92) u108 108),(R (R Z1252 u72 72) u96 96)⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z5266 u79 79) u96 96),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R Z2967 u60 60),(R Z5654 u96 96),(R Z2967 u60 60),(R Z2967 u60 60)⟩,⟨Z3849,(R (R Z6532 u64 64) u92 92),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4207 u79 79),(R (R Z6823 u24 24) u68 68),(R Z162 u12 12)⟩,⟨(R (R Z1628 u24 24) u64 64),Z4714,(R Z7847 u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2552 113),(R Z5403 u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3254,(R Z5758 u60 60),Z3254,Z3254⟩⟩,⟨⟨Z905,Z4346,(R Z7054 u75 75),Z905⟩,⟨Z1837,(R (R Z4838 u72 72) u96 96),Z1837,Z1837⟩,⟨(R u113 Z2708 113),Z5504,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3512,(R Z5861 u60 60),Z3512,Z3512⟩⟩,⟨⟨Z1101,(R Z4486 u106 106),Z7495,Z1101⟩,⟨Z2045,(R Z5212 u79 79),Z2045,Z2045⟩,⟨Z2841,(R (R Z5593 u90 90) u112 112),Z2841,Z2841⟩,⟨Z3716,Z6364,Z3716,Z3716⟩⟩,⟨⟨Z1360,(R Z4594 u106 106),(R Z7662 u24 24),Z1360⟩,⟨(R u109 Z2322 109),(R (R Z5292 u79 79) u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3016,Z5676,Z3016,Z3016⟩,⟨Z3881,(R Z6568 u64 64),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z272 u14 14),(R (R Z4235 u79 79) u112 112),(R (R Z6847 u64 64) u68 68),(R Z272 u14 14)⟩,⟨Z1727,(R (R Z4774 u72 72) u79 79),Z1727,Z1727⟩,⟨(R u49 Z2589 49),Z5429,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R (R Z3315 u96 96) u112 112),(R Z5783 u60 60),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨Z969,(R Z4379 u96 96),(R (R Z7107 u24 24) u92 92),Z969⟩,⟨(R Z1894 u39 39),(R (R Z4857 u72 72) u96 96),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2753,(R Z5527 u112 112),Z2753,Z2753⟩,⟨Z3564,(R Z5980 u68 68),Z3564,Z3564⟩⟩,⟨⟨Z1160,Z4512,(R (R Z7521 u64 64) u92 92),Z1160⟩,⟨(R (R Z2133 u73 73) u106 106),(R (R Z5230 u79 79) u112 112),(R (R Z2133 u73 73) u106 106),(R (R Z2133 u73 73) u106 106)⟩,⟨Z2876,(R Z5611 u90 90),Z2876,Z2876⟩,⟨Z3760,(R Z6424 u108 108),Z3760,Z3760⟩⟩,⟨⟨(R (R Z1409 u75 75) u92 92),Z4620,(R Z7691 u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u45 Z2398 45),(R Z5308 u79 79),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3038,(R Z5700 u112 112),Z3038,Z3038⟩,⟨(R Z3993 u72 72),(R Z6632 u108 108),(R Z3993 u72 72),(R Z3993 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4026 u72 72),(R (R (R Z6719 u24 24) u68 68) u70 70),(R u65 Z29 65)⟩,⟨(R u93 Z1490 93),(R Z4675 u112 112),(R Z7740 u64 64),(R u93 Z1490 93)⟩,⟨(R u113 Z2507 113),(R Z5358 u112 112),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3104 u92 92) u108 108),(R (R Z5722 u60 60) u96 96),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u1 Z420 1),Z4278,(R (R (R Z6920 u24 24) u70 70) u75 75),(R u1 Z420 1)⟩,⟨(R u103 Z1796 103),(R (R Z4806 u72 72) u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2651,(R Z5460 u96 96),Z2651,Z2651⟩,⟨Z3357,(R Z5810 u112 112),Z3357,Z3357⟩⟩,⟨⟨Z1003,(R Z4422 u90 90),(R (R (R Z7332 u24 24) u75 75) u92 92),Z1003⟩,⟨Z1962,(R (R (R Z4886 u60 60) u72 72) u106 106),Z1962,Z1962⟩,⟨Z2781,Z5557,Z2781,Z2781⟩,⟨Z3620,(R Z6072 u70 70),Z3620,Z3620⟩⟩,⟨⟨Z1195,(R (R Z4543 u60 60) u96 96),(R (R Z7577 u24 24) u64 64),Z1195⟩,⟨Z2232,(R (R Z5253 u79 79) u112 112),Z2232,Z2232⟩,⟨(R u113 Z2928 113),(R Z5641 u90 90),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3821,(R (R Z6492 u24 24) u64 64),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4047 u72 72),(R Z6801 u68 68),(R u1 Z101 1)⟩,⟨(R u29 Z1557 29),(R Z4696 u112 112),(R Z7779 u108 108),(R u29 Z1557 29)⟩,⟨(R u49 Z2525 49),Z5378,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R Z3207 u94 94) u110 110),(R (R Z5745 u96 96) u112 112),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4310,(R (R (R Z6985 u70 70) u92 92) u108 108),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1825,(R Z4825 u72 72),Z1825,Z1825⟩,⟨Z2673,(R (R Z5491 u60 60) u106 106),Z2673,Z2673⟩,⟨Z3465,(R Z5849 u106 106),Z3465,Z3465⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4452 u90 90) u112 112),(R Z7372 u75 75),(R u29 Z1044 29)⟩,⟨(R u103 Z2022 103),(R (R Z4902 u60 60) u72 72),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2821 103),(R Z5580 u112 112),(R u103 Z2821 103),(R u103 Z2821 103)⟩,⟨Z3670,(R Z6260 u75 75),Z3670,Z3670⟩⟩,⟨⟨(R u29 Z1260 29),Z4574,(R (R Z7640 u24 24) u92 92),(R u29 Z1260 29)⟩,⟨(R u45 Z2300 45),(R (R Z5272 u79 79) u112 112),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2972 u60 60),(R Z5659 u96 96),(R Z2972 u60 60),(R Z2972 u60 60)⟩,⟨Z3857,Z6539,Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4215 u79 79),(R (R Z6830 u68 68) u92 92),(R Z166 u12 12)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z4723 u60 60),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2556 113),(R Z5410 u112 112),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3259,(R (R Z5771 u60 60) u106 106),Z3259,Z3259⟩⟩,⟨⟨Z922,(R Z4352 u112 112),(R Z7060 u75 75),Z922⟩,⟨Z1847,(R Z4843 u72 72),Z1847,Z1847⟩,⟨Z2731,(R (R Z5510 u90 90) u96 96),Z2731,Z2731⟩,⟨Z3525,(R Z5865 u112 112),Z3525,Z3525⟩⟩,⟨⟨(R Z1118 u24 24),Z4492,(R Z7504 u24 24),(R Z1118 u24 24)⟩,⟨Z2049,(R (R Z5217 u79 79) u112 112),Z2049,Z2049⟩,⟨(R Z2861 u64 64),(R Z5597 u90 90),(R Z2861 u64 64),(R Z2861 u64 64)⟩,⟨Z3726,(R Z6376 u108 108),Z3726,Z3726⟩⟩,⟨⟨Z1370,Z4599,(R (R Z7667 u24 24) u108 108),Z1370⟩,⟨(R u45 Z2330 45),(R (R Z5296 u79 79) u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3022 u60 60),(R Z5687 u106 106),(R Z3022 u60 60),(R Z3022 u60 60)⟩,⟨Z3886,Z6580,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z305,(R (R Z4242 u60 60) u79 79),(R Z6853 u68 68),Z305⟩,⟨Z1732,(R (R (R Z4779 u72 72) u79 79) u112 112),Z1732,Z1732⟩,⟨(R u113 Z2602 113),(R Z5434 u90 90),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3319,(R Z5787 u60 60),Z3319,Z3319⟩⟩,⟨⟨Z979,Z4386,(R Z7120 u92 92),Z979⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z4862 u72 72),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2762,(R (R Z5535 u96 96) u106 106),Z2762,Z2762⟩,⟨Z3575,(R Z5996 u68 68),Z3575,Z3575⟩⟩,⟨⟨(R Z1169 u24 24),(R Z4518 u96 96),Z7531,(R Z1169 u24 24)⟩,⟨Z2157,(R Z5234 u79 79),Z2157,Z2157⟩,⟨Z2880,(R Z5615 u90 90),Z2880,Z2880⟩,⟨Z3764,Z6440,Z3764,Z3764⟩⟩,⟨⟨Z1414,(R (R Z4654 u106 106) u112 112),(R (R Z7704 u64 64) u92 92),Z1414⟩,⟨(R Z2456 u64 64),(R Z5312 u79 79),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3044,Z5704,Z3044,Z3044⟩,⟨(R (R Z4000 u72 72) u90 90),(R Z6648 u108 108),(R (R Z4000 u72 72) u90 90),(R (R Z4000 u72 72) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4008 u72 72) u96 96),Z6668,(R u1 Z4 1)⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z4660 u106 106),(R (R Z7716 u92 92) u108 108),(R (R Z1438 u12 12) u60 60)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5330,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3050,(R (R Z5710 u96 96) u106 106),Z3050,Z3050⟩⟩,⟨⟨(R Z323 u39 39),(R Z4248 u79 79),(R (R Z6862 u64 64) u68 68),(R Z323 u39 39)⟩,⟨Z1750,(R Z4793 u72 72),Z1750,Z1750⟩,⟨(R u113 Z2613 113),(R (R Z5440 u60 60) u90 90),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3328,(R (R Z5799 u60 60) u106 106),Z3328,Z3328⟩⟩,⟨⟨Z984,(R Z4401 u112 112),(R (R Z7157 u64 64) u108 108),Z984⟩,⟨Z1931,(R Z4867 u72 72),Z1931,Z1931⟩,⟨Z2770,(R Z5540 u96 96),Z2770,Z2770⟩,⟨Z3589,(R Z6008 u68 68),Z3589,Z3589⟩⟩,⟨⟨Z1177,(R (R Z4528 u96 96) u106 106),Z7542,Z1177⟩,⟨Z2193,(R (R (R Z5240 u79 79) u90 90) u106 106),Z2193,Z2193⟩,⟨Z2885,(R (R Z5622 u60 60) u90 90),Z2885,Z2885⟩,⟨Z3773,(R Z6456 u24 24),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4032 u72 72) u112 112),(R (R Z6766 u68 68) u75 75),(R u1 Z39 1)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u94 94),(R Z4683 u60 60),(R Z7747 u64 64),(R (R u93 (R Z1499 u77 77) 93) u94 94)⟩,⟨(R u113 Z2512 113),(R Z5363 u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z5734 u96 96) u106 106),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z531,(R Z4294 u112 112),(R (R Z6952 u70 70) u108 108),Z531⟩,⟨(R u103 Z1808 103),(R Z4811 u72 72),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2660,(R Z5470 u60 60),Z2660,Z2660⟩,⟨Z3385,(R Z5815 u60 60),Z3385,Z3385⟩⟩,⟨⟨(R Z1011 u24 24),(R Z4432 u90 90),(R (R Z7345 u75 75) u92 92),(R Z1011 u24 24)⟩,⟨(R u103 Z2004 103),(R (R Z4891 u60 60) u72 72),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2786,(R (R Z5569 u60 60) u106 106),Z2786,Z2786⟩,⟨Z3639,Z6116,Z3639,Z3639⟩⟩,⟨⟨Z1200,(R Z4548 u96 96),(R Z7596 u64 64),Z1200⟩,⟨(R (R Z2240 u75 75) u108 108),(R (R Z5258 u79 79) u96 96),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z2946,(R (R Z5646 u90 90) u112 112),Z2946,Z2946⟩,⟨Z3829,(R Z6512 u92 92),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4196 u79 79),(R Z6809 u68 68),(R u65 Z127 65)⟩,⟨(R u29 Z1568 29),(R Z4703 u112 112),(R (R Z7802 u64 64) u108 108),(R u29 Z1568 29)⟩,⟨(R u49 Z2530 49),Z5386,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3234 u64 64),(R (R Z5750 u60 60) u96 96),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z883,Z4322,(R (R Z7009 u70 70) u108 108),Z883⟩,⟨Z1830,(R (R (R Z4831 u72 72) u90 90) u106 106),Z1830,Z1830⟩,⟨Z2678,(R Z5496 u60 60),Z2678,Z2678⟩,⟨Z3495,(R (R Z5854 u60 60) u112 112),Z3495,Z3495⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4466 u90 90),(R (R Z7387 u64 64) u75 75),(R u93 Z1076 93)⟩,⟨(R u103 Z2028 103),(R Z5204 u79 79),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u103 Z2829 103),(R Z5585 u60 60),(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3679,(R Z6280 u75 75),Z3679,Z3679⟩⟩,⟨⟨Z1309,Z4583,(R Z7647 u24 24),Z1309⟩,⟨(R u45 Z2305 45),(R (R Z5278 u79 79) u106 106),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R Z2995 u90 90) u106 106),(R Z5667 u112 112),(R (R Z2995 u90 90) u106 106),(R (R Z2995 u90 90) u106 106)⟩,⟨Z3874,Z6548,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u77 77),(R (R Z4226 u79 79) u106 106),(R (R (R Z6838 u64 64) u68 68) u92 92),(R (R Z244 u70 70) u77 77)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4732,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),(R Z5418 u90 90),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3292,(R Z5776 u60 60),Z3292,Z3292⟩⟩,⟨⟨Z936,Z4366,(R Z7083 u24 24),Z936⟩,⟨(R Z1867 u68 68),(R (R Z4849 u72 72) u96 96),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2745,(R (R Z5516 u90 90) u112 112),Z2745,Z2745⟩,⟨Z3533,(R Z5870 u60 60),Z3533,Z3533⟩⟩,⟨⟨Z1134,Z4498,(R (R Z7511 u24 24) u64 64),Z1134⟩,⟨(R u103 Z2059 103),(R (R Z5222 u79 79) u90 90),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2868,(R (R (R Z5603 u90 90) u96 96) u112 112),Z2868,Z2868⟩,⟨Z3735,Z6396,Z3735,Z3735⟩⟩,⟨⟨Z1382,Z4608,(R Z7679 u24 24),Z1382⟩,⟨(R u45 Z2337 45),(R Z5301 u79 79),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3030,(R Z5692 u106 106),Z3030,Z3030⟩,⟨(R (R Z3982 u72 72) u79 79),(R Z6600 u64 64),(R (R Z3982 u72 72) u79 79),(R (R Z3982 u72 72) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4014 u72 72),(R Z6688 u64 64),(R u1 Z11 1)⟩,⟨(R u29 Z1472 29),(R Z4666 u106 106),(R (R Z7722 u64 64) u92 92),(R u29 Z1472 29)⟩,⟨(R u49 Z2494 49),(R Z5342 u90 90),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3083,(R (R Z5714 u60 60) u96 96),Z3083,Z3083⟩⟩,⟨⟨Z354,Z4254,(R (R (R Z6868 u64 64) u68 68) u108 108),Z354⟩,⟨(R (R Z1762 u66 66) u106 106),(R Z4798 u72 72),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨(R u113 Z2617 113),Z5445,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3333,Z5803,Z3333,Z3333⟩⟩,⟨⟨Z989,Z4406,(R Z7172 u64 64),Z989⟩,⟨Z1943,(R Z4872 u72 72),Z1943,Z1943⟩,⟨Z2774,Z5549,Z2774,Z2774⟩,⟨Z3613,(R Z6024 u68 68),Z3613,Z3613⟩⟩,⟨⟨Z1182,(R Z4532 u96 96),(R (R Z7551 u64 64) u108 108),Z1182⟩,⟨Z2203,(R (R (R Z5244 u60 60) u79 79) u90 90),Z2203,Z2203⟩,⟨Z2889,(R (R (R Z5633 u90 90) u106 106) u112 112),Z2889,Z2889⟩,⟨Z3793,(R Z6472 u24 24),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R Z61 u10 10),(R (R Z4038 u60 60) u72 72),(R Z6793 u68 68),(R Z61 u10 10)⟩,⟨(R u29 Z1505 29),Z4687,(R Z7752 u108 108),(R u29 Z1505 29)⟩,⟨(R u113 Z2516 113),(R (R Z5370 u60 60) u96 96),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3176,(R (R Z5738 u96 96) u112 112),Z3176,Z3176⟩⟩,⟨⟨(R Z745 u16 16),Z4298,(R Z6961 u70 70),(R Z745 u16 16)⟩,⟨Z1818,(R Z4817 u72 72),Z1818,Z1818⟩,⟨Z2664,Z5477,Z2664,Z2664⟩,⟨Z3422,(R Z5841 u106 106),Z3422,Z3422⟩⟩,⟨⟨Z1028,(R (R Z4442 u90 90) u106 106),(R (R Z7361 u64 64) u75 75),Z1028⟩,⟨(R u103 Z2010 103),(R (R (R Z4895 u60 60) u72 72) u112 112),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2796,Z5573,Z2796,Z2796⟩,⟨Z3645,Z6152,Z3645,Z3645⟩⟩,⟨⟨Z1240,Z4555,(R Z7631 u64 64),Z1240⟩,⟨Z2247,(R (R (R Z5263 u79 79) u96 96) u112 112),Z2247,Z2247⟩,⟨Z2964,(R (R Z5651 u60 60) u90 90),Z2964,Z2964⟩,⟨Z3843,(R Z6528 u92 92),Z3843,Z3843⟩⟩⟩,⟨⟨⟨Z148,(R (R Z4202 u79 79) u90 90),(R (R Z6819 u24 24) u68 68),Z148⟩,⟨(R u93 Z1594 93),(R Z4708 u112 112),(R (R Z7831 u64 64) u108 108),(R u93 Z1594 93)⟩,⟨(R u113 Z2549 113),(R (R Z5400 u60 60) u106 106),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3244,Z5755,Z3244,Z3244⟩⟩,⟨⟨Z900,Z4336,(R Z7022 u70 70),Z900⟩,⟨Z1834,(R (R (R Z4835 u60 60) u72 72) u90 90),Z1834,Z1834⟩,⟨(R u49 Z2687 49),(R (R Z5500 u60 60) u112 112),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3503,Z5858,Z3503,Z3503⟩⟩,⟨⟨(R u93 Z1088 93),Z4474,(R Z7489 u24 24),(R u93 Z1088 93)⟩,⟨Z2042,(R (R Z5209 u79 79) u90 90),Z2042,Z2042⟩,⟨(R u103 Z2833 103),(R Z5589 u90 90),(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3710,Z6352,Z3710,Z3710⟩⟩,⟨⟨(R Z1328 u10 10),Z4587,(R (R Z7659 u24 24) u64 64),(R Z1328 u10 10)⟩,⟨(R u109 Z2318 109),(R (R Z5282 u60 60) u79 79),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2999,Z5671,Z2999,Z2999⟩,⟨Z3878,Z6564,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z263,(R Z4231 u79 79),(R Z6842 u68 68),Z263⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z4771 u72 72) u79 79) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2586 49),(R Z5424 u106 106),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R Z3312 u96 96),(R (R Z5780 u60 60) u112 112),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨Z960,Z4375,(R Z7096 u92 92),Z960⟩,⟨Z1871,(R (R (R Z4854 u72 72) u96 96) u112 112),Z1871,Z1871⟩,⟨Z2750,(R Z5520 u90 90),Z2750,Z2750⟩,⟨Z3540,(R (R Z5956 u68 68) u70 70),Z3540,Z3540⟩⟩,⟨⟨(R (R Z1146 u70 70) u94 94),Z4507,(R Z7516 u92 92),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2083,(R Z5226 u79 79),Z2083,Z2083⟩,⟨Z2873,(R (R Z5607 u90 90) u96 96),Z2873,Z2873⟩,⟨Z3756,Z6412,Z3756,Z3756⟩⟩,⟨⟨Z1404,Z4616,(R Z7688 u92 92),Z1404⟩,⟨(R u45 Z2386 45),(R (R Z5305 u79 79) u112 112),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3034,Z5697,Z3034,Z3034⟩,⟨(R Z3990 u72 72),Z6616,(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4023 u72 72) u106 106),Z6704,(R u65 Z24 65)⟩,⟨(R u29 Z1477 29),(R Z4672 u106 106),Z7733,(R u29 Z1477 29)⟩,⟨(R u49 Z2502 49),Z5353,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z5719 u96 96),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4266,(R (R Z6882 u64 64) u68 68),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1788 u39 39),(R (R Z4802 u72 72) u96 96),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2647,(R (R Z5457 u96 96) u106 106),Z2647,Z2647⟩,⟨Z3351,(R Z5807 u112 112),Z3351,Z3351⟩⟩,⟨⟨Z997,Z4416,(R (R Z7320 u24 24) u75 75),Z997⟩,⟨Z1948,(R (R Z4883 u72 72) u106 106),Z1948,Z1948⟩,⟨Z2778,(R Z5554 u112 112),Z2778,Z2778⟩,⟨Z3617,(R (R Z6060 u70 70) u92 92),Z3617,Z3617⟩⟩,⟨⟨Z1191,(R Z4538 u96 96),(R Z7572 u24 24),Z1191⟩,⟨Z2211,(R Z5249 u79 79),Z2211,Z2211⟩,⟨(R u49 Z2908 49),(R (R Z5637 u90 90) u106 106),(R u49 Z2908 49),(R u49 Z2908 49)⟩,⟨Z3800,(R Z6488 u24 24),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4043 u72 72),(R Z6797 u68 68),(R u1 Z91 1)⟩,⟨(R u29 Z1554 29),Z4692,(R Z7769 u108 108),(R u29 Z1554 29)⟩,⟨Z2522,(R Z5375 u106 106),Z2522,Z2522⟩,⟨Z3183,(R Z5742 u96 96),Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4304 u60 60),(R (R Z6974 u24 24) u70 70),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1822,(R Z4822 u72 72),Z1822,Z1822⟩,⟨Z2669,(R Z5488 u106 106),Z2669,Z2669⟩,⟨Z3462,(R (R Z5846 u106 106) u112 112),Z3462,Z3462⟩⟩,⟨⟨(R (R Z1040 u68 68) u92 92),(R (R Z4449 u90 90) u112 112),(R Z7366 u75 75),(R (R Z1040 u68 68) u92 92)⟩,⟨(R u103 Z2016 103),(R Z4899 u72 72),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2816 103),(R Z5577 u112 112),(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3656,(R (R Z6248 u24 24) u75 75),Z3656,Z3656⟩⟩,⟨⟨(R (R Z1253 u72 72) u96 96),Z4566,(R (R Z7637 u24 24) u92 92),(R (R Z1253 u72 72) u96 96)⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R Z5267 u79 79) u96 96),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R Z2968 u60 60),(R (R Z5656 u96 96) u106 106),(R Z2968 u60 60),(R Z2968 u60 60)⟩,⟨Z3852,Z6533,Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4210 u79 79) u96 96),(R (R Z6826 u24 24) u68 68),(R Z163 u12 12)⟩,⟨(R (R Z1629 u16 16) u64 64),Z4718,(R Z7850 u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),Z5404,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3255,Z5759,Z3255,Z3255⟩⟩,⟨⟨Z906,Z4347,(R Z7055 u75 75),Z906⟩,⟨Z1838,(R Z4839 u72 72),Z1838,Z1838⟩,⟨(R u113 Z2713 113),Z5505,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3519,Z5862,Z3519,Z3519⟩⟩,⟨⟨Z1102,(R Z4487 u106 106),(R Z7500 u64 64),Z1102⟩,⟨Z2046,(R Z5213 u79 79),Z2046,Z2046⟩,⟨Z2843,(R Z5594 u90 90),Z2843,Z2843⟩,⟨Z3718,Z6368,Z3718,Z3718⟩⟩,⟨⟨Z1363,(R Z4595 u106 106),(R Z7664 u24 24),Z1363⟩,⟨(R u109 Z2323 109),(R (R (R Z5293 u79 79) u106 106) u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3017,(R Z5677 u60 60),Z3017,Z3017⟩,⟨Z3882,Z6569,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R Z273 u14 14),(R (R Z4236 u79 79) u112 112),(R Z6848 u68 68),(R Z273 u14 14)⟩,⟨Z1729,(R (R Z4775 u72 72) u79 79),Z1729,Z1729⟩,⟨(R u49 Z2590 49),(R Z5431 u90 90),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R (R Z3316 u96 96) u112 112),Z5784,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨Z970,(R Z4380 u96 96),(R Z7110 u24 24),Z970⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z4858 u72 72) u96 96),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2754,(R Z5529 u60 60),Z2754,Z2754⟩,⟨Z3566,(R (R Z5984 u24 24) u68 68),Z3566,Z3566⟩⟩,⟨⟨Z1161,(R Z4514 u96 96),Z7523,Z1161⟩,⟨Z2144,(R Z5231 u79 79),Z2144,Z2144⟩,⟨Z2877,(R (R Z5612 u90 90) u112 112),Z2877,Z2877⟩,⟨Z3761,Z6428,Z3761,Z3761⟩⟩,⟨⟨(R (R Z1410 u75 75) u92 92),(R Z4649 u106 106),(R Z7694 u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5309 u79 79),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3041,(R Z5701 u112 112),Z3041,Z3041⟩,⟨(R Z3994 u72 72),(R Z6636 u108 108),(R Z3994 u72 72),(R Z3994 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4027 u72 72),(R (R (R Z6724 u68 68) u70 70) u108 108),(R u65 Z30 65)⟩,⟨(R u93 Z1492 93),(R Z4676 u112 112),(R Z7741 u108 108),(R u93 Z1492 93)⟩,⟨(R u113 Z2508 113),Z5359,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3105,(R Z5723 u96 96),Z3105,Z3105⟩⟩,⟨⟨Z524,Z4280,(R (R (R Z6925 u70 70) u75 75) u108 108),Z524⟩,⟨(R u103 Z1797 103),(R Z4807 u72 72),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2652 u60 60),(R (R Z5461 u60 60) u96 96),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3359,(R Z5811 u60 60),Z3359,Z3359⟩⟩,⟨⟨Z1004,(R (R Z4426 u90 90) u96 96),(R (R Z7334 u24 24) u75 75),Z1004⟩,⟨(R Z1971 u110 110),(R (R Z4887 u72 72) u106 106),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2782,Z5558,Z2782,Z2782⟩,⟨Z3632,(R Z6080 u70 70),Z3632,Z3632⟩⟩,⟨⟨Z1196,(R (R Z4544 u60 60) u96 96),(R (R Z7581 u92 92) u108 108),Z1196⟩,⟨(R Z2236 u108 108),(R Z5254 u79 79),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2933 113),(R Z5642 u90 90),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3823,(R Z6496 u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4048 u72 72),(R (R Z6805 u64 64) u68 68),(R u1 Z102 1)⟩,⟨(R u29 Z1564 29),(R (R Z4697 u60 60) u112 112),(R Z7780 u108 108),(R u29 Z1564 29)⟩,⟨(R u49 Z2526 49),(R Z5379 u60 60),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R Z3208 u94 94) u110 110),(R (R Z5746 u96 96) u112 112),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4312,(R (R Z6989 u70 70) u92 92),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1826,(R (R Z4826 u72 72) u90 90),Z1826,Z1826⟩,⟨Z2674,(R Z5492 u106 106),Z2674,Z2674⟩,⟨Z3467,(R (R Z5850 u60 60) u106 106),Z3467,Z3467⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4456 u90 90),(R Z7373 u75 75),(R u29 Z1050 29)⟩,⟨(R u103 Z2024 103),(R Z4903 u72 72),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2822,(R Z5581 u60 60),Z2822,Z2822⟩,⟨Z3672,(R Z6264 u75 75),Z3672,Z3672⟩⟩,⟨⟨(R u29 Z1261 29),Z4575,(R (R Z7641 u24 24) u92 92),(R u29 Z1261 29)⟩,⟨(R u45 Z2301 45),(R Z5273 u79 79),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2973,(R (R Z5660 u60 60) u96 96),Z2973,Z2973⟩,⟨Z3861,Z6540,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4216 u79 79),(R (R (R Z6832 u68 68) u92 92) u108 108),(R Z167 u12 12)⟩,⟨Z1659,(R Z4726 u60 60),Z1659,Z1659⟩,⟨(R u113 Z2557 113),(R Z5411 u112 112),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3260,(R Z5772 u106 106),Z3260,Z3260⟩⟩,⟨⟨(R (R Z930 u66 66) u90 90),Z4353,(R Z7062 u75 75),(R (R Z930 u66 66) u90 90)⟩,⟨Z1850,(R (R Z4844 u72 72) u112 112),Z1850,Z1850⟩,⟨Z2734,(R Z5511 u90 90),Z2734,Z2734⟩,⟨Z3527,(R (R Z5866 u60 60) u112 112),Z3527,Z3527⟩⟩,⟨⟨(R Z1119 u24 24),(R Z4493 u112 112),(R (R Z7505 u24 24) u108 108),(R Z1119 u24 24)⟩,⟨Z2050,(R Z5218 u79 79),Z2050,Z2050⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z5598 u90 90) u96 96),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,⟨Z3729,Z6380,Z3729,Z3729⟩⟩,⟨⟨Z1374,(R Z4602 u112 112),(R (R Z7668 u24 24) u108 108),Z1374⟩,⟨(R u45 Z2331 45),(R (R Z5297 u79 79) u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3023 u60 60),(R (R Z5688 u106 106) u112 112),(R Z3023 u60 60),(R Z3023 u60 60)⟩,⟨Z3939,Z6584,Z3939,Z3939⟩⟩⟩,⟨⟨⟨Z306,(R (R Z4243 u60 60) u79 79),(R Z6854 u68 68),Z306⟩,⟨Z1733,(R (R Z4780 u72 72) u79 79),Z1733,Z1733⟩,⟨(R u113 Z2603 113),(R (R Z5436 u90 90) u106 106),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3320,Z5788,Z3320,Z3320⟩⟩,⟨⟨Z980,Z4388,(R Z7126 u92 92),Z980⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z4863 u72 72) u112 112),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2763,(R Z5536 u96 96),Z2763,Z2763⟩,⟨Z3581,(R Z6000 u68 68),Z3581,Z3581⟩⟩,⟨⟨(R Z1170 u24 24),(R Z4520 u96 96),(R Z7532 u108 108),(R Z1170 u24 24)⟩,⟨(R Z2158 u10 10),(R (R Z5235 u79 79) u90 90),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2881,(R Z5616 u90 90),Z2881,Z2881⟩,⟨Z3765,Z6444,Z3765,Z3765⟩⟩,⟨⟨Z1415,(R (R Z4655 u106 106) u112 112),(R (R Z7705 u92 92) u108 108),Z1415⟩,⟨(R Z2457 u16 16),Z5317,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3046,(R Z5705 u60 60),Z3046,Z3046⟩,⟨(R Z4002 u72 72),(R (R Z6652 u64 64) u108 108),(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4010 u72 72),(R Z6672 u64 64),(R u1 Z5 1)⟩,⟨(R u29 Z1468 29),(R (R Z4662 u60 60) u106 106),(R (R (R Z7717 u64 64) u92 92) u108 108),(R u29 Z1468 29)⟩,⟨(R u49 Z2490 49),(R Z5333 u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3051,(R Z5711 u96 96),Z3051,Z3051⟩⟩,⟨⟨(R u103 Z342 103),(R Z4250 u79 79),(R (R Z6863 u68 68) u108 108),(R u103 Z342 103)⟩,⟨(R Z1759 u106 106),(R (R Z4794 u72 72) u112 112),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2614 113),(R Z5441 u90 90),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3329,(R Z5800 u106 106),Z3329,Z3329⟩⟩,⟨⟨Z985,(R Z4402 u112 112),(R Z7162 u64 64),Z985⟩,⟨Z1936,(R (R Z4869 u72 72) u106 106),Z1936,Z1936⟩,⟨Z2771,(R Z5541 u96 96),Z2771,Z2771⟩,⟨Z3591,(R Z6012 u68 68),Z3591,Z3591⟩⟩,⟨⟨Z1179,(R Z4529 u96 96),Z7543,Z1179⟩,⟨Z2197,(R (R Z5241 u79 79) u90 90),Z2197,Z2197⟩,⟨Z2886,(R Z5623 u90 90),Z2886,Z2886⟩,⟨Z3774,(R Z6460 u24 24),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4034 u72 72),(R (R Z6770 u68 68) u75 75),(R u1 Z41 1)⟩,⟨(R u29 Z1501 29),(R Z4684 u60 60),(R Z7748 u108 108),(R u29 Z1501 29)⟩,⟨(R u113 Z2513 113),(R (R Z5366 u96 96) u106 106),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z5735 u60 60) u96 96) u106 106),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4295 u112 112),(R Z6954 u70 70),(R Z536 u12 12)⟩,⟨(R u103 Z1809 103),(R Z4812 u72 72),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2661,(R Z5474 u106 106),Z2661,Z2661⟩,⟨Z3392,Z5816,Z3392,Z3392⟩⟩,⟨⟨Z1016,(R Z4434 u90 90),(R (R (R Z7346 u75 75) u92 92) u108 108),Z1016⟩,⟨(R u103 Z2006 103),(R Z4892 u72 72),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2787,(R Z5570 u106 106),Z2787,Z2787⟩,⟨Z3641,Z6132,Z3641,Z3641⟩⟩,⟨⟨Z1228,(R Z4550 u96 96),(R Z7598 u108 108),Z1228⟩,⟨(R Z2241 u75 75),(R (R Z5259 u79 79) u96 96),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2952,(R Z5648 u90 90),Z2952,Z2952⟩,⟨Z3830,(R Z6516 u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4198 u79 79),(R Z6812 u68 68),(R u65 Z130 65)⟩,⟨(R u29 Z1569 29),(R Z4704 u112 112),(R Z7811 u64 64),(R u29 Z1569 29)⟩,⟨(R u49 Z2531 49),(R Z5387 u60 60),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3235 u64 64),(R (R Z5751 u60 60) u96 96),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z894,(R Z4326 u96 96),(R (R Z7015 u64 64) u70 70),Z894⟩,⟨Z1831,(R (R Z4832 u72 72) u90 90),Z1831,Z1831⟩,⟨Z2679,Z5497,Z2679,Z2679⟩,⟨Z3496,(R Z5855 u112 112),Z3496,Z3496⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4468 u90 90),(R (R Z7391 u64 64) u75 75),(R u93 Z1077 93)⟩,⟨(R u103 Z2029 103),(R Z5206 u79 79),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2830 103),Z5586,(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3691,(R Z6284 u75 75),Z3691,Z3691⟩⟩,⟨⟨Z1311,Z4584,(R (R Z7651 u24 24) u64 64),Z1311⟩,⟨(R u45 Z2306 45),(R Z5279 u79 79),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z2996 u90 90) u106 106),Z5668,(R (R Z2996 u90 90) u106 106),(R (R Z2996 u90 90) u106 106)⟩,⟨Z3875,Z6552,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z250,(R (R Z4227 u79 79) u106 106),(R Z6839 u68 68),Z250⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4768 u72 72) u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2577 49),(R Z5420 u96 96),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3295,Z5777,Z3295,Z3295⟩⟩,⟨⟨Z941,(R Z4369 u90 90),Z7087,Z941⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z4850 u72 72) u96 96),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2746,(R Z5517 u90 90),Z2746,Z2746⟩,⟨Z3534,Z5871,Z3534,Z3534⟩⟩,⟨⟨(R (R Z1142 u70 70) u94 94),(R Z4502 u60 60),(R Z7512 u92 92),(R (R Z1142 u70 70) u94 94)⟩,⟨(R u103 Z2062 103),(R Z5223 u79 79),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2869,(R (R Z5604 u90 90) u96 96),Z2869,Z2869⟩,⟨Z3737,(R Z6400 u64 64),Z3737,Z3737⟩⟩,⟨⟨Z1383,(R Z4610 u60 60),(R (R Z7681 u24 24) u64 64),Z1383⟩,⟨Z2382,(R Z5302 u79 79),Z2382,Z2382⟩,⟨Z3031,(R Z5693 u112 112),Z3031,Z3031⟩,⟨(R (R Z3983 u72 72) u79 79),(R Z6604 u108 108),(R (R Z3983 u72 72) u79 79),(R (R Z3983 u72 72) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4015 u72 72),Z6692,(R u1 Z15 1)⟩,⟨(R u29 Z1474 29),(R Z4667 u106 106),(R (R Z7726 u64 64) u92 92),(R u29 Z1474 29)⟩,⟨(R u49 Z2496 49),(R Z5346 u90 90),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3089,(R Z5715 u96 96),Z3089,Z3089⟩⟩,⟨⟨Z357,Z4258,(R Z6869 u68 68),Z357⟩,⟨(R (R Z1763 u66 66) u106 106),(R Z4799 u72 72),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨Z2626,(R Z5449 u112 112),Z2626,Z2626⟩,⟨Z3335,(R Z5804 u60 60),Z3335,Z3335⟩⟩,⟨⟨Z991,(R Z4410 u60 60),(R Z7311 u75 75),Z991⟩,⟨Z1945,(R (R Z4873 u60 60) u72 72),Z1945,Z1945⟩,⟨Z2775,Z5550,Z2775,Z2775⟩,⟨Z3614,(R (R Z6028 u64 64) u68 68),Z3614,Z3614⟩⟩,⟨⟨Z1183,(R (R Z4534 u96 96) u112 112),Z7552,Z1183⟩,⟨Z2205,(R (R Z5245 u79 79) u90 90),Z2205,Z2205⟩,⟨Z2890,(R (R Z5634 u90 90) u106 106),Z2890,Z2890⟩,⟨Z3794,(R Z6476 u24 24),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4039 u60 60) u72 72),(R (R Z6794 u24 24) u68 68),Z88⟩,⟨(R u29 Z1507 29),Z4688,(R (R Z7753 u64 64) u108 108),(R u29 Z1507 29)⟩,⟨(R u113 Z2517 113),(R Z5371 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3180 u64 64),(R Z5739 u96 96),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4299,(R Z6966 u70 70),(R Z747 u16 16)⟩,⟨Z1819,(R (R Z4819 u72 72) u106 106),Z1819,Z1819⟩,⟨Z2665,(R Z5478 u60 60),Z2665,Z2665⟩,⟨Z3427,(R Z5842 u106 106),Z3427,Z3427⟩⟩,⟨⟨(R (R Z1036 u68 68) u92 92),(R (R Z4443 u90 90) u106 106),(R Z7362 u75 75),(R (R Z1036 u68 68) u92 92)⟩,⟨(R u103 Z2011 103),(R (R Z4896 u72 72) u112 112),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2802,(R Z5574 u60 60),Z2802,Z2802⟩,⟨Z3647,(R Z6168 u64 64),Z3647,Z3647⟩⟩,⟨⟨(R (R Z1248 u72 72) u96 96),Z4556,(R (R Z7633 u24 24) u92 92),(R (R Z1248 u72 72) u96 96)⟩,⟨Z2253,(R (R Z5264 u79 79) u96 96),Z2253,Z2253⟩,⟨Z2965,(R Z5652 u90 90),Z2965,Z2965⟩,⟨Z3845,(R (R Z6529 u64 64) u92 92),Z3845,Z3845⟩⟩⟩,⟨⟨⟨Z154,(R (R Z4204 u79 79) u90 90),(R (R Z6821 u24 24) u68 68),Z154⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z4710 u60 60),(R (R Z7832 u64 64) u108 108),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u113 Z2550 113),(R Z5401 u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3246,(R Z5756 u112 112),Z3246,Z3246⟩⟩,⟨⟨Z901,(R Z4342 u106 106),(R (R Z7030 u64 64) u70 70),Z901⟩,⟨Z1835,(R (R Z4836 u72 72) u90 90),Z1835,Z1835⟩,⟨(R u49 Z2693 49),(R Z5501 u112 112),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3505,Z5859,Z3505,Z3505⟩⟩,⟨⟨Z1091,Z4476,(R Z7490 u92 92),Z1091⟩,⟨Z2043,(R Z5210 u79 79),Z2043,Z2043⟩,⟨Z2835,(R (R Z5591 u90 90) u106 106),Z2835,Z2835⟩,⟨Z3712,(R Z6356 u24 24),Z3712,Z3712⟩⟩,⟨⟨Z1329,Z4588,(R (R Z7660 u24 24) u108 108),Z1329⟩,⟨(R u109 Z2319 109),(R Z5283 u79 79),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3011,(R Z5673 u106 106),Z3011,Z3011⟩,⟨Z3879,(R Z6565 u64 64),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z266,(R Z4232 u79 79),(R Z6845 u68 68),Z266⟩,⟨Z1712,(R (R Z4772 u72 72) u79 79),Z1712,Z1712⟩,⟨(R u49 Z2587 49),Z5425,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z5781 u112 112),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z967,(R Z4377 u96 96),Z7099,Z967⟩,⟨(R u45 Z1879 45),(R (R Z4855 u72 72) u96 96),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2751,Z5522,Z2751,Z2751⟩,⟨Z3542,(R (R Z5968 u68 68) u75 75),Z3542,Z3542⟩⟩,⟨⟨(R (R Z1147 u70 70) u94 94),Z4510,(R Z7517 u92 92),(R (R Z1147 u70 70) u94 94)⟩,⟨(R u45 Z2084 45),(R (R Z5228 u79 79) u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2874,(R Z5608 u90 90),Z2874,Z2874⟩,⟨Z3758,Z6416,Z3758,Z3758⟩⟩,⟨⟨(R (R Z1407 u75 75) u92 92),Z4618,(R Z7689 u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u45 Z2394 45),(R (R Z5306 u79 79) u112 112),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3035,(R Z5698 u112 112),Z3035,Z3035⟩,⟨(R Z3991 u72 72),Z6620,(R Z3991 u72 72),(R Z3991 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4024 u72 72) u106 106),(R Z6708 u64 64),(R u65 Z26 65)⟩,⟨(R u29 Z1483 29),(R Z4673 u112 112),(R Z7734 u108 108),(R u29 Z1483 29)⟩,⟨(R u49 Z2505 49),(R Z5356 u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R Z5720 u96 96) u112 112),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4270 u96 96),(R (R Z6889 u24 24) u70 70),(R (R Z378 u16 16) u24 24)⟩,⟨Z1789,(R Z4803 u72 72),Z1789,Z1789⟩,⟨(R Z2649 u60 60),(R Z5458 u96 96),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3352,(R (R Z5808 u60 60) u112 112),Z3352,Z3352⟩⟩,⟨⟨Z998,Z4418,(R Z7323 u75 75),Z998⟩,⟨Z1949,(R (R (R Z4884 u72 72) u106 106) u112 112),Z1949,Z1949⟩,⟨Z2779,Z5555,Z2779,Z2779⟩,⟨Z3618,(R Z6064 u70 70),Z3618,Z3618⟩⟩,⟨⟨Z1192,(R Z4539 u96 96),(R Z7575 u24 24),Z1192⟩,⟨Z2212,(R (R Z5251 u79 79) u106 106),Z2212,Z2212⟩,⟨(R u113 Z2921 113),(R (R Z5638 u90 90) u112 112),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3813,(R (R Z6489 u24 24) u64 64),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4044 u72 72),(R Z6798 u68 68),(R u1 Z92 1)⟩,⟨(R u29 Z1555 29),(R Z4694 u112 112),(R Z7776 u108 108),(R u29 Z1555 29)⟩,⟨(R u49 Z2523 49),Z5376,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3195,(R (R Z5743 u96 96) u112 112),Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4306,(R (R (R Z6975 u24 24) u70 70) u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1823,(R (R Z4823 u60 60) u72 72),Z1823,Z1823⟩,⟨Z2671,(R (R Z5489 u106 106) u112 112),Z2671,Z2671⟩,⟨Z3463,(R (R Z5847 u60 60) u106 106),Z3463,Z3463⟩⟩,⟨⟨(R (R Z1041 u68 68) u92 92),(R (R Z4450 u90 90) u112 112),(R (R Z7369 u64 64) u75 75),(R (R Z1041 u68 68) u92 92)⟩,⟨(R u103 Z2019 103),(R Z4900 u72 72),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2818,(R (R Z5578 u60 60) u112 112),Z2818,Z2818⟩,⟨Z3665,(R (R Z6252 u75 75) u92 92),Z3665,Z3665⟩⟩,⟨⟨Z1254,Z4568,(R (R Z7638 u24 24) u92 92),Z1254⟩,⟨(R u45 Z2297 45),(R Z5268 u79 79),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2969 u60 60),(R Z5657 u96 96),(R Z2969 u60 60),(R Z2969 u60 60)⟩,⟨Z3854,Z6535,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4211 u79 79) u96 96),(R (R (R Z6828 u24 24) u64 64) u68 68),Z164⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z4719,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2554 113),(R Z5408 u112 112),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3257,(R Z5768 u106 106),Z3257,Z3257⟩⟩,⟨⟨Z907,(R Z4350 u112 112),(R (R Z7056 u24 24) u75 75),Z907⟩,⟨Z1843,(R Z4840 u72 72),Z1843,Z1843⟩,⟨(R u113 Z2714 113),(R Z5507 u60 60),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3521,(R (R Z5863 u60 60) u112 112),Z3521,Z3521⟩⟩,⟨⟨Z1114,(R Z4488 u106 106),(R (R Z7501 u24 24) u92 92),Z1114⟩,⟨Z2047,(R (R Z5215 u79 79) u106 106),Z2047,Z2047⟩,⟨Z2846,(R (R Z5595 u60 60) u90 90),Z2846,Z2846⟩,⟨Z3719,Z6371,Z3719,Z3719⟩⟩,⟨⟨Z1368,(R Z4596 u106 106),(R Z7665 u24 24),Z1368⟩,⟨(R u109 Z2325 109),(R (R Z5294 u79 79) u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3018,Z5678,Z3018,Z3018⟩,⟨Z3883,Z6572,Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z300,(R Z4238 u79 79),(R (R Z6849 u68 68) u108 108),Z300⟩,⟨Z1730,(R (R (R Z4777 u72 72) u79 79) u106 106),Z1730,Z1730⟩,⟨(R u49 Z2591 49),(R (R Z5432 u90 90) u96 96),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3317,Z5785,Z3317,Z3317⟩⟩,⟨⟨Z971,Z4382,(R Z7116 u24 24),Z971⟩,⟨(R u109 Z1905 109),(R Z4859 u72 72),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2757,(R Z5532 u96 96),Z2757,Z2757⟩,⟨Z3572,(R (R Z5988 u68 68) u92 92),Z3572,Z3572⟩⟩,⟨⟨Z1164,(R Z4516 u96 96),(R Z7524 u108 108),Z1164⟩,⟨Z2148,(R (R Z5232 u60 60) u79 79),Z2148,Z2148⟩,⟨Z2878,(R Z5613 u90 90),Z2878,Z2878⟩,⟨Z3762,Z6432,Z3762,Z3762⟩⟩,⟨⟨(R (R Z1411 u75 75) u92 92),(R Z4651 u106 106),(R (R Z7696 u64 64) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 Z2420 109),(R (R Z5310 u60 60) u79 79),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3042,(R Z5702 u60 60),Z3042,Z3042⟩,⟨(R (R Z3998 u72 72) u90 90),(R Z6640 u108 108),(R (R Z3998 u72 72) u90 90),(R (R Z3998 u72 72) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z4028 u72 72),(R (R (R Z6730 u64 64) u68 68) u70 70),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u93 Z1493 93),Z4678,Z7742,(R u93 Z1493 93)⟩,⟨(R u113 Z2509 113),(R Z5360 u60 60),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z5724 u96 96),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z525,(R Z4288 u106 106),(R (R (R Z6931 u64 64) u70 70) u75 75),Z525⟩,⟨(R u103 Z1798 103),(R (R Z4808 u72 72) u112 112),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2653 u60 60),(R Z5462 u96 96),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3378,Z5812,Z3378,Z3378⟩⟩,⟨⟨Z1005,(R (R Z4427 u90 90) u96 96),(R (R Z7335 u24 24) u75 75),Z1005⟩,⟨(R (R Z1972 u70 70) u110 110),(R (R Z4888 u72 72) u106 106),(R (R Z1972 u70 70) u110 110),(R (R Z1972 u70 70) u110 110)⟩,⟨Z2783,(R Z5566 u106 106),Z2783,Z2783⟩,⟨Z3633,(R Z6084 u70 70),Z3633,Z3633⟩⟩,⟨⟨Z1197,(R Z4545 u96 96),(R Z7582 u92 92),Z1197⟩,⟨(R (R Z2237 u75 75) u108 108),(R (R Z5255 u60 60) u79 79),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨(R u113 Z2934 113),(R (R Z5643 u90 90) u112 112),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3824,(R Z6500 u92 92),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4190 u79 79),(R (R Z6806 u24 24) u68 68),(R u1 Z103 1)⟩,⟨(R u29 Z1565 29),(R (R Z4699 u60 60) u112 112),(R (R Z7781 u64 64) u108 108),(R u29 Z1565 29)⟩,⟨(R u49 Z2527 49),Z5380,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R Z3209 u94 94) u110 110),(R (R Z5747 u60 60) u96 96),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4314,(R (R (R Z6991 u64 64) u70 70) u92 92),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1827,(R (R (R Z4827 u72 72) u90 90) u96 96),Z1827,Z1827⟩,⟨Z2675,(R Z5493 u106 106),Z2675,Z2675⟩,⟨Z3488,(R (R Z5851 u60 60) u106 106),Z3488,Z3488⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z4458 u60 60) u90 90),(R Z7374 u75 75),(R u29 Z1051 29)⟩,⟨(R u103 Z2025 103),(R (R Z5197 u79 79) u96 96),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u103 Z2823 103),Z5582,(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3674,(R (R Z6268 u75 75) u108 108),Z3674,Z3674⟩⟩,⟨⟨Z1278,Z4576,(R (R (R Z7642 u24 24) u64 64) u92 92),Z1278⟩,⟨(R u45 Z2302 45),(R (R Z5274 u60 60) u79 79),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2983,(R Z5661 u96 96),Z2983,Z2983⟩,⟨Z3866,(R Z6541 u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4218 u79 79),(R (R Z6833 u68 68) u92 92),(R u1 Z200 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4727 u60 60),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),(R Z5412 u60 60),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3261,(R Z5773 u106 106),Z3261,Z3261⟩⟩,⟨⟨(R Z932 u66 66),Z4356,(R Z7063 u75 75),(R Z932 u66 66)⟩,⟨Z1856,(R Z4845 u72 72),Z1856,Z1856⟩,⟨Z2736,(R Z5512 u90 90),Z2736,Z2736⟩,⟨Z3528,(R (R Z5867 u60 60) u112 112),Z3528,Z3528⟩⟩,⟨⟨(R Z1121 u24 24),(R Z4494 u112 112),(R Z7506 u24 24),(R Z1121 u24 24)⟩,⟨(R Z2051 u39 39),(R (R Z5219 u60 60) u79 79),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z5599 u90 90) u96 96),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,⟨Z3730,Z6384,Z3730,Z3730⟩⟩,⟨⟨Z1375,(R Z4603 u112 112),(R (R (R Z7672 u24 24) u64 64) u108 108),Z1375⟩,⟨(R u45 Z2332 45),(R (R Z5298 u79 79) u112 112),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3026,(R Z5689 u106 106),Z3026,Z3026⟩,⟨Z3950,Z6588,Z3950,Z3950⟩⟩⟩,⟨⟨⟨Z308,(R (R Z4244 u60 60) u79 79),(R (R Z6855 u64 64) u68 68),Z308⟩,⟨Z1735,(R (R (R Z4781 u60 60) u72 72) u79 79),Z1735,Z1735⟩,⟨(R u113 Z2604 113),(R Z5437 u90 90),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3324,(R Z5796 u106 106),Z3324,Z3324⟩⟩,⟨⟨Z981,(R Z4393 u106 106),(R (R Z7127 u64 64) u92 92),Z981⟩,⟨(R u109 Z1917 109),(R Z4864 u72 72),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2764,(R (R Z5537 u96 96) u112 112),Z2764,Z2764⟩,⟨Z3582,(R (R Z6001 u68 68) u108 108),Z3582,Z3582⟩⟩,⟨⟨(R Z1172 u24 24),(R (R Z4525 u96 96) u106 106),(R Z7539 u108 108),(R Z1172 u24 24)⟩,⟨(R Z2159 u10 10),(R (R (R Z5236 u79 79) u90 90) u96 96),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2882,(R (R Z5618 u90 90) u106 106),Z2882,Z2882⟩,⟨Z3767,(R Z6448 u64 64),Z3767,Z3767⟩⟩,⟨⟨Z1418,(R (R Z4656 u106 106) u112 112),(R (R Z7711 u64 64) u92 92),Z1418⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5320 u106 106),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3047,(R Z5706 u60 60),Z3047,Z3047⟩,⟨(R Z4003 u72 72),Z6656,(R Z4003 u72 72),(R Z4003 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4011 u72 72),Z6676,(R u1 Z8 1)⟩,⟨(R u29 Z1470 29),(R (R Z4663 u60 60) u106 106),(R Z7718 u92 92),(R u29 Z1470 29)⟩,⟨(R u49 Z2492 49),(R Z5335 u112 112),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3079,(R (R Z5712 u96 96) u112 112),Z3079,Z3079⟩⟩,⟨⟨(R u103 Z345 103),(R Z4251 u79 79),(R (R Z6866 u68 68) u108 108),(R u103 Z345 103)⟩,⟨(R (R Z1760 u66 66) u106 106),(R Z4795 u72 72),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,⟨(R u113 Z2615 113),(R Z5442 u90 90),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3331,(R Z5801 u106 106),Z3331,Z3331⟩⟩,⟨⟨Z986,(R Z4403 u112 112),(R Z7166 u64 64),Z986⟩,⟨Z1937,(R Z4870 u72 72),Z1937,Z1937⟩,⟨Z2772,(R Z5546 u112 112),Z2772,Z2772⟩,⟨Z3595,(R Z6016 u68 68),Z3595,Z3595⟩⟩,⟨⟨Z1180,(R Z4530 u96 96),Z7544,Z1180⟩,⟨Z2198,(R (R (R Z5242 u79 79) u90 90) u112 112),Z2198,Z2198⟩,⟨Z2887,(R Z5624 u90 90),Z2887,Z2887⟩,⟨Z3780,(R Z6464 u24 24),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4035 u72 72),(R (R (R Z6772 u68 68) u75 75) u108 108),(R u1 Z42 1)⟩,⟨(R u29 Z1502 29),Z4685,(R Z7749 u108 108),(R u29 Z1502 29)⟩,⟨(R u113 Z2514 113),(R (R Z5368 u96 96) u112 112),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z5736 u96 96) u106 106),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z537 u12 12),(R Z4296 u112 112),(R (R Z6959 u24 24) u70 70),(R Z537 u12 12)⟩,⟨(R u103 Z1810 103),(R (R Z4813 u72 72) u90 90),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2662,Z5475,Z2662,Z2662⟩,⟨Z3393,(R (R Z5838 u106 106) u112 112),Z3393,Z3393⟩⟩,⟨⟨Z1019,(R Z4435 u90 90),(R (R (R Z7352 u64 64) u75 75) u92 92),Z1019⟩,⟨(R u103 Z2008 103),(R Z4893 u72 72),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2789,(R Z5571 u106 106),Z2789,Z2789⟩,⟨Z3642,Z6136,Z3642,Z3642⟩⟩,⟨⟨Z1231,(R Z4551 u96 96),(R Z7611 u64 64),Z1231⟩,⟨Z2243,(R (R (R Z5261 u79 79) u96 96) u106 106),Z2243,Z2243⟩,⟨Z2953,(R Z5649 u90 90),Z2953,Z2953⟩,⟨Z3832,(R Z6520 u92 92),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R Z4199 u79 79),(R (R Z6817 u64 64) u68 68),(R (R Z139 u68 68) u75 75)⟩,⟨(R u93 Z1590 93),(R Z4706 u112 112),(R Z7816 u64 64),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),(R Z5397 u106 106),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3237,(R Z5752 u96 96),Z3237,Z3237⟩⟩,⟨⟨Z896,Z4332,(R (R Z7017 u70 70) u108 108),Z896⟩,⟨Z1832,(R (R (R Z4833 u72 72) u90 90) u112 112),Z1832,Z1832⟩,⟨Z2680,Z5498,Z2680,Z2680⟩,⟨Z3498,(R Z5856 u112 112),Z3498,Z3498⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4469 u96 96),(R (R Z7394 u64 64) u75 75),(R u93 Z1082 93)⟩,⟨Z2030,(R Z5207 u79 79),Z2030,Z2030⟩,⟨Z2831,(R (R Z5587 u90 90) u96 96),Z2831,Z2831⟩,⟨Z3707,(R Z6288 u75 75),Z3707,Z3707⟩⟩,⟨⟨Z1316,Z4585,(R Z7652 u24 24),Z1316⟩,⟨(R u45 Z2310 45),(R (R Z5280 u79 79) u112 112),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z2997 u90 90) u106 106),(R Z5669 u60 60),(R (R Z2997 u90 90) u106 106),(R (R Z2997 u90 90) u106 106)⟩,⟨Z3876,Z6556,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z259,(R (R Z4228 u79 79) u106 106),(R Z6840 u68 68),Z259⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4769 u72 72) u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),Z5421,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3301,Z5778,Z3301,Z3301⟩⟩,⟨⟨Z943,(R Z4370 u90 90),(R Z7094 u64 64),Z943⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R (R Z4852 u72 72) u96 96) u106 106),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2748,(R (R Z5518 u60 60) u90 90),Z2748,Z2748⟩,⟨Z3536,(R Z5872 u60 60),Z3536,Z3536⟩⟩,⟨⟨(R Z1143 u94 94),(R Z4504 u60 60),(R Z7514 u92 92),(R Z1143 u94 94)⟩,⟨Z2068,(R (R Z5224 u79 79) u96 96),Z2068,Z2068⟩,⟨Z2870,(R (R (R Z5605 u60 60) u90 90) u96 96),Z2870,Z2870⟩,⟨Z3739,(R Z6404 u24 24),Z3739,Z3739⟩⟩,⟨⟨Z1386,Z4614,(R (R Z7686 u24 24) u64 64),Z1386⟩,⟨(R u45 Z2383 45),(R (R Z5303 u79 79) u112 112),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3032,Z5694,Z3032,Z3032⟩,⟨(R (R Z3984 u72 72) u79 79),Z6608,(R (R Z3984 u72 72) u79 79),(R (R Z3984 u72 72) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4016 u72 72),Z6696,(R u1 Z16 1)⟩,⟨(R u29 Z1475 29),(R Z4670 u106 106),(R (R Z7729 u64 64) u92 92),(R u29 Z1475 29)⟩,⟨(R u49 Z2497 49),(R (R Z5347 u90 90) u112 112),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3099 u108 108),(R Z5716 u96 96),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z360,(R Z4262 u90 90),(R (R Z6873 u64 64) u68 68),Z360⟩,⟨Z1765,(R (R Z4800 u72 72) u90 90),Z1765,Z1765⟩,⟨Z2628,Z5450,Z2628,Z2628⟩,⟨Z3339,Z5805,Z3339,Z3339⟩⟩,⟨⟨Z992,Z4414,(R Z7312 u75 75),Z992⟩,⟨Z1946,(R Z4874 u72 72),Z1946,Z1946⟩,⟨Z2776,(R Z5552 u106 106),Z2776,Z2776⟩,⟨Z3615,(R Z6052 u70 70),Z3615,Z3615⟩⟩,⟨⟨Z1184,(R (R Z4535 u96 96) u112 112),(R (R Z7567 u24 24) u92 92),Z1184⟩,⟨Z2209,(R (R Z5246 u79 79) u90 90),Z2209,Z2209⟩,⟨Z2891,(R (R (R Z5635 u60 60) u90 90) u106 106),Z2891,Z2891⟩,⟨Z3797,(R Z6480 u24 24),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4040 u60 60) u72 72),(R (R Z6795 u68 68) u92 92),(R u1 Z89 1)⟩,⟨(R u29 Z1509 29),Z4690,(R Z7762 u64 64),(R u29 Z1509 29)⟩,⟨(R u113 Z2519 113),(R Z5372 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3181 u64 64),(R (R Z5740 u60 60) u96 96),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4300,(R (R Z6970 u64 64) u70 70),(R Z748 u16 16)⟩,⟨Z1820,(R Z4820 u72 72),Z1820,Z1820⟩,⟨Z2667,Z5479,Z2667,Z2667⟩,⟨Z3430,(R (R Z5843 u106 106) u112 112),Z3430,Z3430⟩⟩,⟨⟨(R Z1037 u92 92),(R (R Z4444 u90 90) u106 106),(R Z7364 u75 75),(R Z1037 u92 92)⟩,⟨(R u103 Z2013 103),(R (R Z4897 u72 72) u112 112),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2805,Z5575,Z2805,Z2805⟩,⟨Z3649,(R Z6240 u75 75),Z3649,Z3649⟩⟩,⟨⟨(R (R Z1251 u72 72) u96 96),(R Z4563 u106 106),(R (R Z7635 u24 24) u92 92),(R (R Z1251 u72 72) u96 96)⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R (R Z5265 u60 60) u79 79) u96 96),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z2966,(R Z5653 u96 96),Z2966,Z2966⟩,⟨Z3847,(R (R Z6531 u64 64) u92 92),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z160,(R Z4206 u79 79),(R (R (R Z6822 u24 24) u68 68) u108 108),Z160⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z4711 u60 60),(R Z7841 u64 64),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2551 113),(R Z5402 u106 106),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3247,Z5757,Z3247,Z3247⟩⟩,⟨⟨Z902,(R Z4343 u106 106),(R (R Z7035 u64 64) u70 70),Z902⟩,⟨Z1836,(R (R Z4837 u72 72) u90 90),Z1836,Z1836⟩,⟨(R u49 Z2694 49),(R Z5502 u112 112),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3506,(R Z5860 u60 60),Z3506,Z3506⟩⟩,⟨⟨Z1095,Z4478,Z7493,Z1095⟩,⟨Z2044,(R (R Z5211 u79 79) u96 96),Z2044,Z2044⟩,⟨Z2840,(R Z5592 u90 90),Z2840,Z2840⟩,⟨Z3715,(R Z6360 u92 92),Z3715,Z3715⟩⟩,⟨⟨(R Z1330 u10 10),(R Z4593 u106 106),(R Z7661 u24 24),(R Z1330 u10 10)⟩,⟨(R u109 Z2320 109),(R Z5284 u79 79),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3012,(R Z5675 u112 112),Z3012,Z3012⟩,⟨Z3880,(R Z6567 u64 64),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z271 u14 14),(R (R Z4234 u79 79) u112 112),(R Z6846 u68 68),(R Z271 u14 14)⟩,⟨Z1723,(R (R (R Z4773 u72 72) u79 79) u96 96),Z1723,Z1723⟩,⟨(R u49 Z2588 49),(R Z5426 u112 112),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z5782 u112 112),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z968,(R Z4378 u96 96),(R Z7106 u64 64),Z968⟩,⟨(R u45 Z1880 45),(R (R (R Z4856 u60 60) u72 72) u96 96),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2752,Z5526,Z2752,Z2752⟩,⟨Z3555,(R Z5976 u68 68),Z3555,Z3555⟩⟩,⟨⟨Z1148,Z4511,(R Z7519 u92 92),Z1148⟩,⟨(R u109 Z2121 109),(R Z5229 u79 79),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2875,(R (R Z5610 u90 90) u106 106),Z2875,Z2875⟩,⟨Z3759,Z6420,Z3759,Z3759⟩⟩,⟨⟨(R Z1408 u92 92),Z4619,(R (R Z7690 u92 92) u108 108),(R Z1408 u92 92)⟩,⟨(R u45 Z2395 45),(R (R Z5307 u60 60) u79 79),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3037,(R (R Z5699 u60 60) u112 112),Z3037,Z3037⟩,⟨(R Z3992 u72 72),(R Z6628 u64 64),(R Z3992 u72 72),(R Z3992 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4025 u72 72),(R Z6712 u64 64),(R u65 Z27 65)⟩,⟨(R u93 Z1489 93),(R Z4674 u112 112),Z7735,(R u93 Z1489 93)⟩,⟨(R u113 Z2506 113),Z5357,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z5721 u96 96),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4276,(R (R Z6900 u64 64) u70 70),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1791 u39 39),(R Z4804 u72 72),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2650 u60 60),(R (R Z5459 u96 96) u112 112),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3355,(R Z5809 u112 112),Z3355,Z3355⟩⟩,⟨⟨Z999,(R Z4421 u90 90),(R Z7324 u75 75),Z999⟩,⟨Z1950,(R (R Z4885 u72 72) u106 106),Z1950,Z1950⟩,⟨Z2780,(R Z5556 u60 60),Z2780,Z2780⟩,⟨Z3619,(R Z6068 u70 70),Z3619,Z3619⟩⟩,⟨⟨Z1193,(R Z4540 u96 96),(R Z7576 u24 24),Z1193⟩,⟨Z2229,(R Z5252 u79 79),Z2229,Z2229⟩,⟨(R u113 Z2927 113),(R Z5639 u90 90),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3820,(R (R Z6491 u24 24) u64 64),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4046 u72 72),(R Z6800 u68 68),(R u1 Z99 1)⟩,⟨(R u29 Z1556 29),(R Z4695 u112 112),(R Z7777 u108 108),(R u29 Z1556 29)⟩,⟨(R u49 Z2524 49),(R Z5377 u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3205 u110 110),(R (R (R Z5744 u60 60) u96 96) u112 112),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4308,(R (R (R Z6981 u24 24) u64 64) u70 70),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1824,(R Z4824 u72 72),Z1824,Z1824⟩,⟨Z2672,(R Z5490 u106 106),Z2672,Z2672⟩,⟨Z3464,(R Z5848 u106 106),Z3464,Z3464⟩⟩,⟨⟨Z1042,(R (R Z4451 u90 90) u112 112),(R Z7371 u75 75),Z1042⟩,⟨(R u103 Z2021 103),(R (R Z4901 u60 60) u72 72),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2819 103),(R Z5579 u112 112),(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3668,(R Z6256 u75 75),Z3668,Z3668⟩⟩,⟨⟨(R u29 Z1255 29),(R Z4572 u112 112),(R (R Z7639 u24 24) u92 92),(R u29 Z1255 29)⟩,⟨(R u45 Z2299 45),(R (R Z5270 u79 79) u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2970 u60 60),(R (R Z5658 u96 96) u112 112),(R Z2970 u60 60),(R Z2970 u60 60)⟩,⟨Z3855,Z6536,Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4212 u79 79) u96 96),(R (R Z6829 u68 68) u92 92),(R Z165 u12 12)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z4722 u60 60),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z5409 u60 60) u112 112),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3258,(R Z5770 u106 106),Z3258,Z3258⟩⟩,⟨⟨Z908,(R Z4351 u112 112),(R Z7059 u75 75),Z908⟩,⟨Z1845,(R (R Z4842 u72 72) u106 106),Z1845,Z1845⟩,⟨(R u113 Z2720 113),Z5508,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3524,(R Z5864 u112 112),Z3524,Z3524⟩⟩,⟨⟨(R Z1117 u24 24),Z4490,(R Z7503 u24 24),(R Z1117 u24 24)⟩,⟨Z2048,(R Z5216 u79 79),Z2048,Z2048⟩,⟨Z2852,(R Z5596 u90 90),Z2852,Z2852⟩,⟨Z3724,Z6372,Z3724,Z3724⟩⟩,⟨⟨Z1369,Z4597,(R (R Z7666 u24 24) u64 64),Z1369⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R (R Z5295 u60 60) u79 79) u106 106),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨(R Z3021 u60 60),Z5679,(R Z3021 u60 60),(R Z3021 u60 60)⟩,⟨Z3885,(R Z6576 u108 108),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z302,(R Z4239 u79 79),(R Z6850 u68 68),Z302⟩,⟨Z1731,(R (R Z4778 u72 72) u79 79),Z1731,Z1731⟩,⟨Z2600,(R Z5433 u90 90),Z2600,Z2600⟩,⟨Z3318,(R Z5786 u60 60),Z3318,Z3318⟩⟩,⟨⟨Z972,Z4384,(R (R Z7117 u24 24) u64 64),Z972⟩,⟨(R u109 Z1906 109),(R (R Z4861 u72 72) u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2759,(R Z5533 u96 96),Z2759,Z2759⟩,⟨Z3574,(R Z5992 u68 68),Z3574,Z3574⟩⟩,⟨⟨Z1167,(R Z4517 u96 96),(R Z7530 u64 64),Z1167⟩,⟨Z2150,(R Z5233 u79 79),Z2150,Z2150⟩,⟨Z2879,(R (R Z5614 u60 60) u90 90),Z2879,Z2879⟩,⟨Z3763,Z6436,Z3763,Z3763⟩⟩,⟨⟨(R Z1412 u75 75),(R Z4652 u106 106),(R (R Z7698 u92 92) u108 108),(R Z1412 u75 75)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5311 u60 60) u79 79),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3043,Z5703,Z3043,Z3043⟩,⟨(R (R Z3999 u72 72) u90 90),(R Z6644 u108 108),(R (R Z3999 u72 72) u90 90),(R (R Z3999 u72 72) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4030 u72 72) u112 112),(R (R Z6736 u24 24) u68 68),(R u1 Z36 1)⟩,⟨(R u93 Z1495 93),Z4679,Z7743,(R u93 Z1495 93)⟩,⟨(R u113 Z2510 113),Z5361,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z5732 u96 96) u106 106),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z529,Z4290,(R (R Z6947 u24 24) u70 70),Z529⟩,⟨Z1799,(R Z4809 u72 72),Z1799,Z1799⟩,⟨(R Z2654 u60 60),(R Z5463 u96 96),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3380,Z5813,Z3380,Z3380⟩⟩,⟨⟨Z1009,(R (R Z4428 u90 90) u96 96),(R (R Z7341 u24 24) u75 75),Z1009⟩,⟨(R (R Z1974 u70 70) u110 110),(R (R Z4889 u72 72) u112 112),(R (R Z1974 u70 70) u110 110),(R (R Z1974 u70 70) u110 110)⟩,⟨Z2784,(R (R Z5567 u106 106) u112 112),Z2784,Z2784⟩,⟨Z3635,(R Z6092 u70 70),Z3635,Z3635⟩⟩,⟨⟨Z1198,(R Z4546 u96 96),(R (R Z7587 u64 64) u92 92),Z1198⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z5256 u79 79),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨(R u113 Z2939 113),(R (R (R Z5644 u60 60) u90 90) u112 112),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3826,(R Z6504 u92 92),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4194 u79 79),(R (R Z6807 u68 68) u92 92),(R u1 Z104 1)⟩,⟨(R u29 Z1566 29),(R (R Z4700 u60 60) u112 112),(R Z7797 u108 108),(R u29 Z1566 29)⟩,⟨(R u49 Z2528 49),Z5381,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3211,(R Z5748 u96 96),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4316,(R (R Z6994 u70 70) u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1828,(R (R Z4828 u72 72) u90 90),Z1828,Z1828⟩,⟨Z2676,(R Z5494 u112 112),Z2676,Z2676⟩,⟨Z3489,(R Z5852 u106 106),Z3489,Z3489⟩⟩,⟨⟨Z1065,(R (R Z4460 u60 60) u90 90),(R (R Z7376 u64 64) u75 75),Z1065⟩,⟨(R u103 Z2026 103),(R Z5198 u79 79),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u103 Z2827 103),Z5583,(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3675,(R Z6272 u75 75),Z3675,Z3675⟩⟩,⟨⟨(R u93 Z1293 93),(R Z4580 u60 60),(R Z7644 u24 24),(R u93 Z1293 93)⟩,⟨(R u45 Z2303 45),(R Z5275 u79 79),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2993 u106 106),(R Z5662 u96 96),(R Z2993 u106 106),(R Z2993 u106 106)⟩,⟨Z3868,(R Z6543 u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4219 u79 79),(R (R Z6834 u68 68) u92 92),(R u1 Z206 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4730,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2574,Z5413,Z2574,Z2574⟩,⟨Z3263,(R Z5774 u112 112),Z3263,Z3263⟩⟩,⟨⟨(R (R Z933 u66 66) u90 90),(R Z4358 u60 60),(R Z7064 u75 75),(R (R Z933 u66 66) u90 90)⟩,⟨(R Z1865 u108 108),(R (R Z4846 u60 60) u72 72),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2742,(R (R Z5514 u90 90) u106 106),Z2742,Z2742⟩,⟨Z3530,(R Z5868 u112 112),Z3530,Z3530⟩⟩,⟨⟨Z1125,(R Z4495 u112 112),(R Z7509 u24 24),Z1125⟩,⟨(R Z2053 u39 39),(R Z5220 u79 79),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R (R Z5601 u90 90) u96 96) u106 106),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,⟨Z3732,Z6388,Z3732,Z3732⟩⟩,⟨⟨Z1376,(R Z4604 u112 112),(R Z7673 u24 24),Z1376⟩,⟨(R u45 Z2334 45),(R Z5299 u79 79),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3028,(R (R Z5690 u60 60) u106 106),Z3028,Z3028⟩,⟨(R Z3955 u112 112),Z6592,(R Z3955 u112 112),(R Z3955 u112 112)⟩⟩⟩,⟨⟨⟨Z314,(R Z4246 u79 79),(R (R Z6856 u68 68) u108 108),Z314⟩,⟨Z1736,(R (R Z4782 u72 72) u79 79),Z1736,Z1736⟩,⟨(R u113 Z2605 113),(R (R Z5438 u90 90) u112 112),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3325,(R (R Z5797 u106 106) u112 112),Z3325,Z3325⟩⟩,⟨⟨Z982,(R Z4395 u106 106),(R Z7144 u64 64),Z982⟩,⟨Z1924,(R (R Z4865 u60 60) u72 72),Z1924,Z1924⟩,⟨Z2768,(R Z5538 u96 96),Z2768,Z2768⟩,⟨Z3585,(R (R Z6003 u68 68) u108 108),Z3585,Z3585⟩⟩,⟨⟨(R Z1173 u24 24),(R (R Z4526 u96 96) u106 106),Z7540,(R Z1173 u24 24)⟩,⟨(R Z2161 u10 10),(R (R Z5237 u79 79) u90 90),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z2883,(R (R Z5620 u90 90) u112 112),Z2883,Z2883⟩,⟨Z3769,(R (R Z6451 u24 24) u92 92),Z3769,Z3769⟩⟩,⟨⟨Z1424,(R Z4657 u106 106),(R (R Z7712 u92 92) u108 108),Z1424⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5322 u112 112),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3048,Z5707,Z3048,Z3048⟩,⟨(R (R Z4006 u72 72) u96 96),Z6660,(R (R Z4006 u72 72) u96 96),(R (R Z4006 u72 72) u96 96)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35514 ok35514)
