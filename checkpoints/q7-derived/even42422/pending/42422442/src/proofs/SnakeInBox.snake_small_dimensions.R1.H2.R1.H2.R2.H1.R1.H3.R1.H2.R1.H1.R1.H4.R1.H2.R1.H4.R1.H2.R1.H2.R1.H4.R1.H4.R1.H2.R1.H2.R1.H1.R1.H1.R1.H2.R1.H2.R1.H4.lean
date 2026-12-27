import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s25632 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080976073842098252) (lf 57349) (lf 57349)) (node (lf 1071952929991475342) (lf 8265042165009354391606) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309215443) (lf 1130538762373087342) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363565) (lf 8781695115361749106744) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 112711552966797) (lf 105563585773596) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339772813353) (lf 117661166649416) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622493385) (lf 972859992280072214) (lf 123709622493385) (lf 123709622493385)) (lf 9445872513899808129212)) (node (node (lf 14564139157) (lf 1080950779504345118) (lf 14564139157) (lf 14564139157)) (node (lf 8523341855) (lf 9372081019704308629600) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 7305649324896429572116) (lf 1892581) (lf 1892581)) (lf 3326247)) (node (node (lf 100617059377319) (lf 117659287601196) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745223) (lf 11007123492) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789388457) (lf 101166210285606) (lf 132506789388457) (lf 132506789388457)) (lf 3506557))) (node (node (node (lf 2483200005) (lf 1080987066810892384) (lf 2483200005) (lf 2483200005)) (node (lf 64325255864341) (lf 9371909859828724056118) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206597) (lf 747687707224096804) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329415221) (lf 9002983994349209714758) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1543675923) (lf 123155772080156) (lf 1543675923) (lf 1543675923)) (node (lf 516139) (lf 1135019264605536332) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 16509927542) (lf 1728715) (lf 1728715)) (lf 70927023841393)) (node (node (lf 846763051944411276) (lf 9297933724652820332584) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115624304824) (lf 127553751810152) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315726437) (lf 9076843000750429503508) (lf 7315726437) (lf 7315726437)) (lf 3522875)) (node (node (lf 92919941079177) (lf 9371810776238875213870) (lf 92919941079177) (lf 92919941079177)) (node (lf 972888033719779464) (lf 1044926383417786406) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68727060930637) (lf 9003056034351061729318) (lf 68727060930637) (lf 68727060930637)) (lf 1008895937198424092))) (node (node (node (lf 9597689991) (lf 711654508266242076) (lf 9597689991) (lf 9597689991)) (node (lf 134702322458773) (lf 963875879145553984) (lf 134702322458773) (lf 134702322458773)) (node (lf 103366625961301253300994070) (lf 15973023854) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13798700558169410289718) (lf 9076897090125446414440) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14295474325) (lf 7527046288075924013086) (lf 14295474325) (lf 14295474325)) (node (lf 2056363) (lf 1080980466318344270) (lf 2056363) (lf 2056363)) (node (lf 15101304989) (lf 1153056753933353078) (lf 15101304989) (lf 15101304989)) (lf 141304224686305)) (node (node (lf 6510092319) (lf 918826688195428392) (lf 6510092319) (lf 6510092319)) (node (lf 97926681115941660810297348) (lf 1269902) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 8560181045397803286550) (lf 16443547845) (lf 16443547845)) (lf 3359063)) (node (node (lf 3154485291) (lf 9371954891426951331886) (lf 3154485291) (lf 3154485291)) (node (lf 130306960629957) (lf 1130512370469748792) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 118760544075846) (lf 130307497500845) (lf 130307497500845)) (lf 918841537910636588))) (node (node (node (lf 13490266249) (lf 783712102304301084) (lf 13490266249) (lf 13490266249)) (node (lf 105015777091751) (lf 131954281152576) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076770979996205891734) (lf 1153030365385850950) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2072827)) (node (node (lf 14429642887) (lf 100066161770526) (lf 14429642887) (lf 14429642887)) (node (lf 12685058221) (lf 117661971955796) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 17181032576) (lf 15101321375) (lf 15101321375)) (lf 3277079)) (node (node (lf 125905692598437) (lf 9371765739143089799212) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821735768226848834) (lf 16845537300) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911047) (lf 135250937036836) (lf 16040911047) (lf 16040911047)) (lf 3309929)) (node (node (lf 130304812884109) (lf 1008905279020580916) (lf 130304812884109) (lf 130304812884109)) (node (lf 7583948873) (lf 1044943975603830854) (lf 7583948873) (lf 7583948873)) (node (lf 132507192058031) (lf 135255903092846) (lf 132507192058031) (lf 132507192058031)) (lf 12215148598)))) (node (node (node (node (lf 1138821) (lf 1135019269370642508) (lf 1138821) (lf 1138821)) (node (lf 1466419) (lf 918834384776822838) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1153059509691744372) (lf 1744981) (lf 1744981)) (node (lf 140753663541484) (lf 9076897063737167347768) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 918828892453707914) (lf 109961632350236) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1405158271937314856) (lf 123158724870216) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1008925627905638600) (lf 11141218342) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 115457138711704186097745982)) (node (node (lf 118759605059732) (lf 116558836432926) (lf 118759605059732) (lf 118759605059732)) (node (lf 17114341567) (lf 139654889193596) (lf 17114341567) (lf 17114341567)) (node (lf 1876131) (lf 101165002326036) (lf 1876131) (lf 1876131)) (lf 3359023)) (node (node (lf 127004935774343) (lf 131952938975276) (lf 127004935774343) (lf 127004935774343)) (node (lf 7047159881) (lf 1130512369127571492) (lf 7047159881) (lf 7047159881)) (node (lf 1080992019110461608) (lf 134151559610406) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3408255))) (node (node (node (lf 10000343173) (lf 1144037461594194016) (lf 10000343173) (lf 10000343173)) (node (lf 93091568025198314593337364) (lf 138550679928886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8117540287063797563540) (lf 1044925282631090212) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134706483601589) (lf 9076843028238220197958) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14161207443) (lf 9372026939125384740892) (lf 14161207443) (lf 14161207443)) (node (lf 1548467) (lf 116561923440716) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 972886380559138886) (lf 1663131) (lf 1663131)) (lf 70927023743041)) (node (node (lf 8117414155484147122316) (lf 8264952085320225423400) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140750441922744) (lf 140747891343488) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852630117) (lf 7969732112650693017622) (lf 7852630117) (lf 7852630117)) (lf 3522881)) (node (node (lf 128104447402121) (lf 9371846805035894243374) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044953874296242312) (lf 13154607172) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104396091627) (lf 118759604551736) (lf 139104396091627) (lf 139104396091627)) (lf 1134996726765027356))) (node (node (node (lf 10134610055) (lf 86871887822876) (lf 10134610055) (lf 10134610055)) (node (lf 9002839869819446395028) (lf 1135012667535769664) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653084887) (lf 882806691161735224) (lf 135804653084887) (lf 135804653084887)) (lf 140204310323415)) (node (node (lf 99516339626117) (lf 94568603549726) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575917) (lf 14362001486) (lf 4362575917) (lf 4362575917)) (node (lf 16980353229) (lf 1153003977509437462) (lf 16980353229) (lf 16980353229)) (lf 1157564759124345056)) (node (node (lf 794689) (lf 9298077839840896450600) (lf 794689) (lf 794689)) (node (lf 125908377215173) (lf 118757658837080) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 9445840933719586553878) (lf 1892455) (lf 1892455)) (lf 3211609)) (node (node (lf 11745452171) (lf 7379517383576880857140) (lf 11745452171) (lf 11745452171)) (node (lf 1062970472097464516) (lf 1153059505665212472) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8855504637150434525356) (lf 140750776959046) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 900815593925050414))) (node (node (node (lf 11476770955) (lf 9371729701549977747484) (lf 11476770955) (lf 11476770955)) (node (lf 135801968418983) (lf 139650862661696) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287348821) (lf 1099005861554978920) (lf 53332287348821) (lf 53332287348821)) (lf 2072701)) (node (node (lf 100615985488007) (lf 7822284265248361283614) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980091053) (lf 9372081013107238862932) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 1044942875219787844) (lf 1843297) (lf 1843297)) (lf 3490077)) (node (node (lf 99517413499013) (lf 9298023798844391161900) (lf 99517413499013) (lf 99517413499013)) (node (lf 118210990497927) (lf 1130537656821645332) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 7305793448880598712356) (lf 15503777959) (lf 15503777959)) (lf 3195253)) (node (node (lf 1062952877763674252) (lf 117659824472116) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7583932489) (lf 1130538759688732742) (lf 7583932489) (lf 7583932489)) (node (lf 1144046262788374758) (lf 140753998184566) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 1080969474624847936)))) (node (node (node (node (lf 1138823) (lf 1008922877850550356) (lf 1138823) (lf 1138823)) (node (lf 16308936883) (lf 963870381587415094) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 118756652154968) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 9002902928456405270596) (lf 16577896691) (lf 16577896691))) (node (node (lf 96217938911367) (lf 9298077833243826683932) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953526455) (lf 9372026963314640552008) (lf 12953526455) (lf 12953526455)) (node (lf 1810643) (lf 12349177912) (lf 1810643) (lf 1810643)) (lf 141304358887647)) (node (node (lf 253979) (lf 131951999451166) (lf 253979) (lf 253979)) (node (lf 12819226783) (lf 137999850471462) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 135249863294996) (lf 1892515) (lf 1892515)) (lf 3424565)) (node (node (lf 8486285992611741450374) (lf 7379517380278345973806) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107668906183) (lf 11141341222) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040960235) (lf 8707691956389057855526) (lf 16040960235) (lf 16040960235)) (lf 3539327))) (node (node (node (lf 11074117765) (lf 1135039060579942512) (lf 11074117765) (lf 11074117765)) (node (lf 134702322573477) (lf 109964048269376) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834291348) (lf 1044926382142717990) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041812513980628) (lf 9445840960107865620550) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10182981059645083369476) (lf 6420223629252828135454) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564851) (lf 8855446073854818779212) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 1062968268711362648) (lf 6241820749) (lf 6241820749)) (lf 70926889394241)) (node (node (lf 999903581552459926) (lf 8264961092519480180776) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1614019) (lf 138001997987910) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 101165136543766) (lf 6778560549) (lf 6778560549)) (lf 3260741)) (node (node (lf 128105521160329) (lf 1008901980485697582) (lf 128105521160329) (lf 128105521160329)) (node (lf 13758980235) (lf 15570526312) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 134152767569976) (lf 130307900154029) (lf 130307900154029)) (lf 954870333990141982))) (node (node (node (lf 13355901063) (lf 7527028272577902870556) (lf 13355901063) (lf 13355901063)) (node (lf 31339772698647) (lf 9298113881832055013440) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164807) (lf 972885280779075652) (lf 135804116164807) (lf 135804116164807)) (lf 1144050111280365782)) (node (node (lf 10256777044238822162438) (lf 783713201815928862) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8389107765) (lf 1135030259721961550) (lf 8389107765) (lf 8389107765)) (node (lf 8523620447) (lf 1071946880798015524) (lf 8523620447) (lf 8523620447)) (lf 1157563658807279808)) (node (node (lf 1368227) (lf 123156577386536) (lf 1368227) (lf 1368227)) (node (lf 125907840311429) (lf 130851414065179) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986798663) (lf 8707610890496253411364) (lf 7986798663) (lf 7986798663)) (lf 3359067)) (node (node (lf 1417261) (lf 8265006135112823734324) (lf 1417261) (lf 1417261)) (node (lf 1062970472097415308) (lf 1130522266879852612) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1957999) (lf 129757942218856) (lf 1957999) (lf 1957999)) (lf 918833290969448500))) (node (node (node (lf 13624500363) (lf 7379517370382741323804) (lf 13624500363) (lf 13624500363)) (node (lf 7010591510958326464662) (lf 8855355999663247949896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549291054346977352) (lf 1108019657879502964) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 114852675792889672121417788)) (node (node (lf 10134659209) (lf 9371810767442782191646) (lf 10134659209) (lf 10134659209)) (node (lf 4362592311) (lf 9372026971011221946454) (lf 4362592311) (lf 4362592311)) (node (lf 141302345474265) (lf 1044953870336065624) (lf 141302345474265) (lf 141302345474265)) (lf 3490079)) (node (node (lf 8412490009117514285188) (lf 8265060173910305767468) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 1130493676490096662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282160193960349040680) (lf 8707755005684329529380) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3449251)) (node (node (lf 1360147563759878182) (lf 139650057355316) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 794697) (lf 1130534362850115672) (lf 794697) (lf 794697)) (node (lf 1144046262788341934) (lf 7969885253729721565240) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 1144019869408149568)))) (node (node (node (node (lf 1204363) (lf 1135023667417153620) (lf 1204363) (lf 1204363)) (node (lf 8929043885775664726162) (lf 116560447045686) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 117112149942421) (lf 130851414278254) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880243) (lf 9076843027138708570180) (lf 16577880243) (lf 16577880243))) (node (node (lf 95668115988618) (lf 1144000075715428380) (lf 95668115988618) (lf 95668115988618)) (node (lf 12416622761) (lf 954875276826361932) (lf 12416622761) (lf 12416622761)) (node (lf 1827027) (lf 15570403432) (lf 1827027) (lf 1827027)) (lf 9445881521099733975230)) (node (node (lf 1269899) (lf 139648580960286) (lf 1269899) (lf 1269899)) (node (lf 8657575993) (lf 138001863737412) (lf 8657575993) (lf 8657575993)) (node (lf 1990851) (lf 7969885233938512265236) (lf 1990851) (lf 1990851)) (lf 3211577)) (node (node (lf 31338833174565) (lf 100067235512366) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502109321) (lf 891803996086911014) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943787) (lf 8560181054193896308774) (lf 16040943787) (lf 16040943787)) (lf 864780749122306076))) (node (node (node (lf 13221798021) (lf 17046986878) (lf 13221798021) (lf 13221798021)) (node (lf 101716973625493) (lf 112163071557696) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254295) (lf 13288669254) (lf 65426915254295) (lf 65426915254295)) (node (lf 9298262528114529304756) (lf 9076843038133824847960) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 99516339626131) (lf 9297915704756752678942) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466539) (lf 9372026965513663807564) (lf 1466539) (lf 1466539)) (node (lf 8389369885) (lf 1062977064804384872) (lf 8389369885) (lf 8389369885)) (lf 141304359002305)) (node (node (lf 4362330141) (lf 105564391079976) (lf 4362330141) (lf 4362330141)) (node (lf 1613893) (lf 138004548124780) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 134150485868566) (lf 15638241445) (lf 15638241445)) (lf 3211591)) (node (node (lf 8560118005452542083208) (lf 117659421818926) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7315497029) (lf 16846274670) (lf 7315497029) (lf 7315497029)) (node (lf 139104396091597) (lf 118760409858116) (lf 139104396091597) (lf 139104396091597)) (lf 1080971123556745246))) (node (node (node (lf 13490004103) (lf 7527046286976412385308) (lf 13490004103) (lf 13490004103)) (node (lf 93696104730989123407855654) (lf 9371909865326282195008) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 1153029265874223172) (lf 135804116066455) (lf 135804116066455)) (lf 1144050110474928310)) (node (node (lf 10671546503) (lf 9371729702649489375262) (lf 10671546503) (lf 10671546503)) (node (lf 12953559221) (lf 1144046255204073550) (lf 12953559221) (lf 12953559221)) (node (lf 8523604047) (lf 15838855276) (lf 8523604047) (lf 8523604047)) (lf 3514795)) (node (node (lf 88255274378863047984037892) (lf 139649252048936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 140747018862715) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 108862657576996) (lf 16577798375) (lf 16577798375)) (lf 3514795)) (node (node (lf 1351139265865949220) (lf 8855337974269622157364) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 5302231113) (lf 1153029267149291588) (lf 5302231113) (lf 5302231113)) (node (lf 69826438094895) (lf 140753058660456) (lf 69826438094895) (lf 69826438094895)) (lf 1080971125033140276))) (node (node (node (lf 112711552835723) (lf 864776895597117468) (lf 112711552835723) (lf 112711552835723)) (node (lf 9076653869361651826838) (lf 1080973869248528456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384981) (lf 9933258772) (lf 14564384981) (lf 14564384981)) (lf 141304224653501)) (node (node (lf 14563860617) (lf 8855355976573503766558) (lf 14563860617) (lf 14563860617)) (node (lf 4228309039) (lf 9298240000213807661152) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668572) (lf 1099008060980887660) (lf 140752589668572) (lf 140752589668572)) (lf 3326245)) (node (node (lf 30239724216359) (lf 1135001672419491884) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964805) (lf 1130512368188047382) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282160193960214593576) (lf 9076770951952484466724) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3391869)) (node (node (lf 131403384971407) (lf 8265006136212335362102) (lf 131403384971407) (lf 131403384971407)) (node (lf 5839167571) (lf 1130534363923857512) (lf 5839167571) (lf 5839167571)) (node (lf 7584211049) (lf 9445624779629170049080) (lf 7584211049) (lf 7584211049)) (lf 13423370312))))) (node (node (node (node (node (lf 155655) (lf 13691543628) (lf 155655) (lf 155655)) (node (lf 1071961176664260750) (lf 109963377180726) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134419) (lf 1108019656671526939) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363561) (lf 9003056044246666379320) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 774704907278172292) (lf 7527172387765978988572) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737953558569) (lf 9298122893429356281928) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101272277) (lf 1044917586318131222) (lf 15101272277) (lf 15101272277)) (lf 9335178535360133824700)) (node (node (lf 14564139145) (lf 10603839518) (lf 14564139145) (lf 14564139145)) (node (lf 12953575607) (lf 138554572243056) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 8560027921910960783380) (lf 1925349) (lf 1925349)) (lf 3375405)) (node (node (lf 127005338443943) (lf 8855446056262632734764) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973286981) (lf 16845668388) (lf 5973286981) (lf 5973286981)) (node (lf 128108474212521) (lf 107763280150566) (lf 128108474212521) (lf 128108474212521)) (lf 3539325))) (node (node (node (lf 4630683653) (lf 1080987068958376032) (lf 4630683653) (lf 4630683653)) (node (lf 64324987297813) (lf 123157516910646) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330671253) (lf 11006967844) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329169461) (lf 9076770970644182138950) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10134659219) (lf 9371954881531346681884) (lf 10134659219) (lf 10134659219)) (node (lf 417835) (lf 1144026463994495052) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 882806691430170680) (lf 2056403) (lf 2056403)) (lf 70927023841377)) (node (node (lf 990878240020267148) (lf 6715425583125804515368) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620231151800) (lf 138004279656552) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 9445831925420820168724) (lf 7852597349) (lf 7852597349)) (lf 3350935)) (node (node (lf 128104447402149) (lf 7896107279136445759534) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044945627757707400) (lf 1130537658029604902) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930605) (lf 9076897053841562697766) (lf 68727060930605) (lf 68727060930605)) (lf 1080971123422527516))) (node (node (node (lf 10134560903) (lf 7822131141761518780444) (lf 10134560903) (lf 10134560903)) (node (lf 6936804533563976614036) (lf 1008911876090347584) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 16375677044) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310421719) (lf 9445831971600308535400) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12147925125) (lf 774706002561171486) (lf 12147925125) (lf 12147925125)) (node (lf 2056347) (lf 14227767374) (lf 2056347) (lf 2056347)) (node (lf 14832804045) (lf 1071938084704993300) (lf 14832804045) (lf 14832804045)) (lf 141304224686273)) (node (node (lf 532509) (lf 7822338313941447966760) (lf 532509) (lf 532509)) (node (lf 97926681115943859833552900) (lf 2056334) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 8560262110191096102934) (lf 16443547813) (lf 16443547813)) (lf 3424599)) (node (node (lf 11745468587) (lf 131953073193006) (lf 11745468587) (lf 11745468587)) (node (lf 121509793800333) (lf 1130522266074546232) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 127556637229126) (lf 139104127393965) (lf 139104127393965)) (lf 1080971124496269356))) (node (node (node (lf 900812293645844612) (lf 8264925057125391384604) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 101717107859607) (lf 9298239982621621616704) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 1044953869933412440) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2089211)) (node (node (lf 14429905047) (lf 9297978755151535980574) (lf 14429905047) (lf 14429905047)) (node (lf 12685058205) (lf 123159530176596) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 1071957875914293304) (lf 17114587351) (lf 17114587351)) (lf 3326231)) (node (node (lf 99517145063557) (lf 7822284272944942678060) (lf 99517145063557) (lf 99517145063557)) (node (lf 98531217785703672605851654) (lf 1130504671472320532) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 140748495257636) (lf 16040911015) (lf 16040911015)) (lf 3342697)) (node (node (lf 846771849111306380) (lf 12080234548) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 647241) (lf 1130531063107223622) (lf 647241) (lf 647241)) (node (lf 140203907735727) (lf 140753461313646) (lf 140203907735727) (lf 140203907735727)) (lf 13087719478)))) (node (node (node (node (lf 1204357) (lf 123156241842254) (lf 1204357) (lf 1204357)) (node (lf 3691421747) (lf 7822338321638029361206) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610181) (lf 1147016) (lf 64327403610181) (lf 64327403610181)) (node (lf 140753663541480) (lf 9445831945212029468728) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7527046286980775231620) (lf 9298059818845317169180) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106115288719541) (lf 9298167929425630068808) (lf 106115288719541) (lf 106115288719541)) (node (lf 761883) (lf 882796795825520678) (lf 761883) (lf 761883)) (lf 115457101795695841518534718)) (node (node (lf 118759605059720) (lf 117658348077086) (lf 118759605059720) (lf 118759605059720)) (node (lf 12819292335) (lf 16845471880) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 108861583835156) (lf 1925351) (lf 1925351)) (lf 3457327)) (node (node (lf 100617059360903) (lf 138550008840236) (lf 100617059360903) (lf 100617059360903)) (node (lf 119310502125765) (lf 1130537657895387172) (lf 119310502125765) (lf 119310502125765)) (node (lf 1049465172316979368) (lf 135251071254566) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3441023))) (node (node (node (lf 11074084997) (lf 16107462768) (lf 11074084997) (lf 11074084997)) (node (lf 101716973740197) (lf 139650191573046) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406036) (lf 1098968478159634468) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461525) (lf 9076870049835984470086) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7748434236364146507923) (lf 138548935098396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548459) (lf 9371900864724097204300) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 1044943974597197894) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 70927023611969)) (node (node (lf 10551960982613777399830) (lf 98967321215016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140750441906360) (lf 1269900) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315693637) (lf 8560027923010472411158) (lf 7315693637) (lf 7315693637)) (lf 3547567)) (node (node (lf 101716168319113) (lf 7822338317239982850094) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663051) (lf 16845930564) (lf 1663051) (lf 1663051)) (node (lf 132507057873101) (lf 127555697705016) (lf 132507057873101) (lf 132507057873101)) (lf 864780749256523806))) (node (node (node (lf 11208351879) (lf 9371657643955939688476) (lf 11208351879) (lf 11208351879)) (node (lf 9002857884217955877012) (lf 1144019866924728384) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 891813890416492600) (lf 135804250415303) (lf 135804250415303)) (lf 140204310323383)) (node (node (lf 7822230220957683957892) (lf 9297933719155262193694) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8389140541) (lf 1144031961552699470) (lf 8389140541) (lf 8389140541)) (node (lf 14832738461) (lf 11007016996) (lf 14832738461) (lf 14832738461)) (lf 1157564759124345024)) (node (node (lf 303139) (lf 11274928168) (lf 303139) (lf 303139)) (node (lf 117111478853765) (lf 127553751859304) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 91270471270436) (lf 7449944167) (lf 7449944167)) (lf 3277145)) (node (node (lf 15772016811) (lf 7896026217641687826484) (lf 15772016811) (lf 15772016811)) (node (lf 990904631520952460) (lf 891820488761327684) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298240007368015970476) (lf 127557845188696) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 1008901984982138926))) (node (node (node (lf 13624254603) (lf 7379508363183486566428) (lf 13624254603) (lf 13624254603)) (node (lf 135801968418967) (lf 918844280381472840) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106603593) (lf 1108013060809736296) (lf 48934106603593) (lf 48934106603593)) (lf 70926889558125)) (node (node (lf 118208171532423) (lf 8265006123018195828766) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091037) (lf 8855446079352376918102) (lf 16980091037) (lf 16980091037)) (node (lf 794713) (lf 972886380693356614) (lf 794713) (lf 794713)) (lf 3522845)) (node (node (lf 125906229502117) (lf 8265042159511796252716) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575462789314) (lf 1130538756333289492) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1908841) (lf 8560172045895129923620) (lf 1908841) (lf 1908841)) (lf 3342709)) (node (node (lf 1062952877763625100) (lf 123157382692916) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 630857) (lf 1044953871208480856) (lf 630857) (lf 630857)) (node (lf 9372026984762366017710) (lf 7305793459875714990136) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 1080971125838446656)))) (node (node (node (node (lf 1204359) (lf 1080980471888609364) (lf 1204359) (lf 1204359)) (node (lf 12282388627) (lf 12214452278) (lf 12282388627) (lf 12282388627)) (node (lf 102762089264516544363790356) (lf 135249326571638) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662547) (lf 9076689904751377694788) (lf 16443662547) (lf 16443662547))) (node (node (lf 783713206178758790) (lf 1008892084881047580) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12416639145) (lf 138551887888456) (lf 12416639145) (lf 12416639145)) (node (lf 1810635) (lf 13154484292) (lf 1810635) (lf 1810635)) (lf 141304358887615)) (node (node (lf 1286299) (lf 9298239963929923944478) (lf 1286299) (lf 1286299)) (node (lf 17114325167) (lf 1269896) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 140747421515796) (lf 1990891) (lf 1990891)) (lf 3359031)) (node (node (lf 8486322021408760414342) (lf 7527091332868290822190) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 119310502125705) (lf 16845684774) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726091) (lf 8781478932684030279718) (lf 15906726091) (lf 15906726091)) (lf 734173611149213724))) (node (node (node (lf 13221601413) (lf 1144046257687216240) (lf 13221601413) (lf 13221601413)) (node (lf 134702322573461) (lf 918839882334961728) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 1098969577671262246) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980596) (lf 8707908156658962727000) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10537312403) (lf 6715371534432717832222) (lf 10537312403) (lf 10537312403)) (node (lf 1564843) (lf 123158993305676) (lf 1564843) (lf 1564843)) (node (lf 8389369941) (lf 1098997065730392152) (lf 8389369941) (lf 8389369941)) (lf 70926084087873)) (node (node (lf 999903581552459918) (lf 100066832859176) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630403) (lf 118757658820696) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 108861718052886) (lf 15906709733) (lf 15906709733)) (lf 3293509)) (node (node (lf 828755251310133384) (lf 11677581358) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15772246155) (lf 16846225512) (lf 15772246155) (lf 15772246155)) (node (lf 139104396091621) (lf 135252279214136) (lf 139104396091621) (lf 139104396091621)) (lf 1008895937332641822))) (node (node (node (lf 13356032135) (lf 756690504540028956) (lf 13356032135) (lf 13356032135)) (node (lf 65424767508519) (lf 9371900858127027437632) (lf 65424767508519) (lf 65424767508519)) (node (lf 118211661586583) (lf 1044942874817134660) (lf 118211661586583) (lf 118211661586583)) (lf 1144050111280365750)) (node (node (lf 10671546515) (lf 8264925058224903012382) (lf 10671546515) (lf 10671546515)) (node (lf 4094009373) (lf 1144037459110920270) (lf 4094009373) (lf 4094009373)) (node (lf 6376054863) (lf 1153011674090831908) (lf 6376054863) (lf 6376054863)) (lf 3260675)) (node (node (lf 1400995) (lf 131952670539816) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 130852286742638) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798631) (lf 9445480653445977653284) (lf 7986798631) (lf 7986798631)) (lf 3391835)) (node (node (lf 59926403964965) (lf 105565196386356) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302214727) (lf 1044942876092203076) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574799) (lf 130857453863016) (lf 69826572574799) (lf 69826572574799)) (lf 98966985883700))) (node (node (node (lf 7453250302387237781643) (lf 7527091322972686172188) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653869361651925158) (lf 112163608428616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549291054346960968) (lf 1153055654153289844) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 114852565098911132447113276)) (node (node (lf 12416376981) (lf 900806792127774750) (lf 12416376981) (lf 12416376981)) (node (lf 4362592303) (lf 138552827412566) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942040) (lf 1108004265119367256) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3522847)) (node (node (lf 8412526037914533249156) (lf 112161729380396) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575395639430) (lf 1130494776001740822) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807456308923179341512744) (lf 9002902910864219226148) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3187075)) (node (node (lf 1360147564766552106) (lf 7379562420672666271798) (lf 1360147564766552106) (lf 1360147564766552106)) (node (lf 925769) (lf 1153040262265569368) (lf 925769) (lf 925769)) (node (lf 1144045712696983726) (lf 8560181064089500958776) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 1144021520621748288)))) (node (node (node (node (lf 1335435) (lf 14362632278) (lf 1335435) (lf 1335435)) (node (lf 1482805) (lf 8855401025763917086774) (lf 1482805) (lf 1482805)) (node (lf 134704738771141) (lf 135249460789366) (lf 134704738771141) (lf 134704738771141)) (node (lf 16309182643) (lf 8560262136579375169606) (lf 16309182643) (lf 16309182643))) (node (node (lf 95668115988614) (lf 8265096193911231774748) (lf 95668115988614) (lf 95668115988614)) (node (lf 12953526441) (lf 1008918473160114252) (lf 12953526441) (lf 12953526441)) (node (lf 1827019) (lf 15838838892) (lf 1827019) (lf 1827019)) (lf 9445881521099197104318)) (node (node (lf 1286173) (lf 9372080983420424912926) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705601592) (lf 108862054137926) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990819) (lf 8560181044298291658772) (lf 1990819) (lf 1990819)) (lf 3359035)) (node (node (lf 57727112241189) (lf 864786791201767470) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 1130512369261789222) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 8560262118987189125158) (lf 15772246187) (lf 15772246187)) (lf 878307490923020316))) (node (node (node (lf 2617434119) (lf 17047249022) (lf 2617434119) (lf 2617434119)) (node (lf 134702591025317) (lf 9298077853035035983936) (lf 134702591025317) (lf 134702591025317)) (node (lf 47834326425623) (lf 14496628824) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135041811574325428) (lf 9076897081329353392216) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 117110136283283) (lf 9371702681051725103134) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466523) (lf 138552156323916) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 1099005861823414376) (lf 15101305045) (lf 15101305045)) (lf 141304358904033)) (node (node (lf 6509813789) (lf 7896107275837910876200) (lf 6509813789) (lf 6509813789)) (node (lf 46734412161093) (lf 85222218645526) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 135249997512726) (lf 16443613413) (lf 16443613413)) (lf 3293511)) (node (node (lf 1044936279962468488) (lf 9371909855430677545006) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130305886871749) (lf 16846323828) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091565) (lf 127556503011396) (lf 139104396091565) (lf 139104396091565)) (lf 10940039198))) (node (node (node (lf 11342520453) (lf 8264916049926136627228) (lf 11342520453) (lf 11342520453)) (node (lf 93696104730989123407855638) (lf 123158187999296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 972886380290703430) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9372058511608756486326)) (node (node (lf 12282224791) (lf 8264952079822667284510) (lf 12282224791) (lf 12282224791)) (node (lf 12953559213) (lf 16912449614) (lf 12953559213) (lf 12953559213)) (node (lf 8523603999) (lf 15973073006) (lf 8523603999) (lf 8523603999)) (lf 3547567)) (node (node (lf 88255274414891845003001860) (lf 8264952087519248678956) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172895966150788) (lf 1130485979774369812) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 118758262374436) (lf 15638257863) (lf 15638257863)) (lf 3178857)) (node (node (lf 95119232770189) (lf 109963242962996) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510207053) (lf 1153059506470518852) (lf 6510207053) (lf 6510207053)) (node (lf 140203907735787) (lf 130857722298476) (lf 140203907735787) (lf 140203907735787)) (lf 12080930868))) (node (node (node (lf 95118293049477) (lf 7822284264148849655836) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653868811560468630) (lf 13422411848) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509769) (lf 10067476502) (lf 123709622509769) (lf 123709622509769)) (lf 9445872513900345131228)) (node (node (lf 14564139159) (lf 112160789856286) (lf 14564139159) (lf 14564139159)) (node (lf 4228309023) (lf 9372026976508780085344) (lf 4228309023) (lf 4228309023)) (node (lf 140752589668568) (lf 1153056754067570806) (lf 140752589668568) (lf 140752589668568)) (lf 3162407)) (node (node (lf 88859811120685952419553314) (lf 8265096202707324796972) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259987013) (lf 1130522263792844822) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789404873) (lf 8707908128071660404772) (lf 132506789404873) (lf 132506789404873)) (lf 3416479)) (node (node (lf 131403384938639) (lf 105565330604086) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 1099005862830047336) (lf 14430150867) (lf 14430150867)) (node (lf 7584194665) (lf 8560262128882793775160) (lf 7584194665) (lf 7584194665)) (lf 1135017070347386952))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13691805772) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071961176664227982) (lf 9298059833138968330294) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309182611) (lf 1130538762775740532) (lf 16309182611) (lf 16309182611)) (node (lf 141303419347177) (lf 9445777902016500924472) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 918820095354028164) (lf 900805692616146972) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 35737953542185) (lf 9371909869724328706120) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564368585) (lf 1107967981101432854) (lf 14564368585) (lf 14564368585)) (lf 2089087)) (node (node (lf 101165137297544) (lf 1134993975838097438) (lf 101165137297544) (lf 101165137297544)) (node (lf 12953575599) (lf 139654083887216) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 7305658332095684329492) (lf 1990885) (lf 1990885)) (lf 3440941)) (node (node (lf 100616656707719) (lf 123156845821996) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047028805) (lf 1130504672546062372) (lf 7047028805) (lf 7047028805)) (node (lf 132506789159081) (lf 108862791794726) (lf 132506789159081) (lf 132506789159081)) (lf 3359103))) (node (node (node (lf 4630814725) (lf 15033720928) (lf 4630814725) (lf 4630814725)) (node (lf 93089501971846011145191444) (lf 131953610063926) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470204565) (lf 828752500516913188) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724904574675183108148) (lf 8781695123058330501190) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12013707411) (lf 131951865233436) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558540946620442) (lf 8265096220299510841420) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728667) (lf 891820487754694724) (lf 1728667) (lf 1728667)) (lf 70927023841345)) (node (node (lf 990895282651873428) (lf 7379508369780556333096) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620231151800) (lf 138004548092012) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 90170020102166) (lf 7047258181) (lf 7047258181)) (lf 3375425)) (node (node (lf 101716168335497) (lf 8265042160611307880494) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262138234951729288) (lf 1130538757541249062) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722466349) (lf 107764488110136) (lf 62129722466349) (lf 62129722466349)) (lf 10940022812))) (node (node (node (lf 11208302727) (lf 8264852999531353325596) (lf 11208302727) (lf 11208302727)) (node (lf 9002857885867424759972) (lf 1080969471202017344) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415315) (lf 16509894774) (lf 135804250415315) (lf 135804250415315)) (lf 140204310421687)) (node (node (lf 14295408773) (lf 8264916051025648255006) (lf 14295408773) (lf 14295408773)) (node (lf 9224227824150015983770) (lf 1008923970718318670) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353237) (lf 10067492886) (lf 16980353237) (lf 16980353237)) (lf 141304224555201)) (node (node (lf 794653) (lf 8265060171711282511912) (lf 794653) (lf 794653)) (node (lf 117111747322053) (lf 108862054187078) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 9076843001849941131286) (lf 15369543845) (lf 15369543845)) (lf 3539287)) (node (node (lf 11611234443) (lf 138550143057966) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 1130537659237564472) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167116) (lf 134153707094086) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 11544059948))) (node (node (node (lf 1138699) (lf 8855220867485170778140) (lf 1138699) (lf 1138699)) (node (lf 135802102669479) (lf 9372026958916594040896) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 1098997065461956696) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056435)) (node (node (lf 100615985488019) (lf 7527136360068471586846) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091061) (lf 131955623329876) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 891820487888912452) (lf 14967038111) (lf 14967038111)) (lf 3375389)) (node (node (lf 125906229469349) (lf 8265006130714777223212) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821732469624815622) (lf 1130512368053829652) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 8707691955289546227748) (lf 16577781959) (lf 16577781959)) (lf 3285391)) (node (node (lf 1062952877763674276) (lf 116560312827956) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 794703) (lf 1130534361642156102) (lf 794703) (lf 794703)) (node (lf 140203773485231) (lf 135256305746036) (lf 140203773485231) (lf 140203773485231)) (lf 918841539252813888)))) (node (node (node (node (lf 1335429) (lf 1335374) (lf 1335429) (lf 1335429)) (node (lf 12282405043) (lf 112162400469046) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 101164466110520) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753663525096) (lf 9445840952411284226104) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 918828892453707908) (lf 8855355975473992138780) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416639157) (lf 9371954905720602493000) (lf 12416639157) (lf 12416639157)) (node (lf 104576584825608356753915930) (lf 1044926382411153446) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304358953199)) (node (node (lf 118759605043336) (lf 123155906297886) (lf 118759605043336) (lf 118759605043336)) (node (lf 12819292319) (lf 90170356465700) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 118757188632596) (lf 1990887) (lf 1990887)) (lf 3375413)) (node (node (lf 6715398561535624495238) (lf 139649520484396) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128106595147973) (lf 1130538757407031332) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110232232) (lf 140748629475366) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3473791))) (node (node (node (lf 13221568645) (lf 16107724912) (lf 13221568645) (lf 13221568645)) (node (lf 101716973740181) (lf 9372080996614564446262) (lf 101716973740181) (lf 101716973740181)) (node (lf 9002984002601856041108) (lf 11141185574) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664330421) (lf 9445804931310846591046) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1220629) (lf 139648446742556) (lf 1220629) (lf 1220629)) (node (lf 1548443) (lf 8855401037858544992332) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 1107994369380499526) (lf 1810525) (lf 1810525)) (lf 70926889525345)) (node (node (lf 855771350710796430) (lf 7084369471799921393704) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 565315) (lf 2056332) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 9076536757075279380502) (lf 7852564549) (lf 7852564549)) (lf 3178821)) (node (node (lf 128105521160357) (lf 8855355985369596788782) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302231115) (lf 16845946950) (lf 5302231115) (lf 5302231115)) (node (lf 132507057873069) (lf 129754720993336) (lf 132507057873069) (lf 132507057873069)) (lf 878307491057238046))) (node (node (node (lf 13355835527) (lf 6715371533333206204444) (lf 13355835527) (lf 13355835527)) (node (lf 9002857885867424645268) (lf 8265096213702441074752) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 1044936277747367992) (lf 119311441649815) (lf 119311441649815)) (lf 140204310192311)) (node (node (lf 1237015) (lf 9371720695450234617886) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 1080987063388209230) (lf 4094074925) (lf 4094074925)) (node (lf 16980353181) (lf 828752500919566372) (lf 16980353181) (lf 16980353181)) (lf 1157564759124213952)) (node (node (lf 319523) (lf 116559507521576) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 138004279705704) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274567) (lf 7305658340891777351716) (lf 7047274567) (lf 7047274567)) (lf 3293529)) (node (node (lf 15771984011) (lf 8264961099116549947444) (lf 15771984011) (lf 15771984011)) (node (lf 1062962225558880396) (lf 1130512371275055172) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9298226494919463764140) (lf 135254426697816) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 11678277678))) (node (node (node (lf 11476787339) (lf 8264952078723155656732) (lf 11476787339) (lf 11476787339)) (node (lf 135802505322663) (lf 7822338331533634011208) (lf 135802505322663) (lf 135802505322663)) (node (lf 12691792317210438565960) (lf 1153049057083523176) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 114852675792889672658419772)) (node (node (lf 118209782210711) (lf 8855301933377975222302) (lf 118209782210711) (lf 118209782210711)) (node (lf 9298023808193998979228) (lf 123159664394326) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1056865) (lf 1044943974731415622) (lf 1056865) (lf 1056865)) (lf 3359007)) (node (node (lf 6641602578041397330052) (lf 109962706092076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 963880284776317062) (lf 1153006726691160084) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129453998121) (lf 7969885242734605287460) (lf 62129453998121) (lf 62129453998121)) (lf 3277175)) (node (node (lf 1433647) (lf 131953475846196) (lf 1433647) (lf 1433647)) (node (lf 794701) (lf 1130531064315183192) (lf 794701) (lf 794701)) (node (lf 1080995317913796782) (lf 9002893914660080746552) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 12886237248)))) (node (node (node (node (lf 1335431) (lf 14228414548) (lf 1335431) (lf 1335431)) (node (lf 16308953267) (lf 1135007169977630774) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 1163400) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 8707908145663846449220) (lf 16443662515) (lf 16443662515))) (node (node (lf 86871016292486) (lf 1080949679992717340) (lf 86871016292486) (lf 86871016292486)) (node (lf 106115288703145) (lf 139651399532616) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056413) (lf 13288702022) (lf 2056413) (lf 2056413)) (lf 9445881521099734106334)) (node (node (lf 1302683) (lf 9372026940224896368670) (lf 1302683) (lf 1302683)) (node (lf 17114325151) (lf 2056328) (lf 17114325151) (lf 17114325151)) (node (lf 1925315) (lf 7305739396888977145876) (lf 1925315) (lf 1925315)) (lf 3424567)) (node (node (lf 8486322024707295297670) (lf 819750794927980590) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147913) (lf 1130504672680280102) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 7305793449980110340134) (lf 15906726059) (lf 15906726059)) (lf 878288799225069596))) (node (node (node (lf 11074183301) (lf 16912769148) (lf 11074183301) (lf 11074183301)) (node (lf 103916265447589) (lf 7896125303430559924288) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254343) (lf 12349145144) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513849524) (lf 8781695132953935151192) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12147925139) (lf 8264898036627138740254) (lf 12147925139) (lf 12147925139)) (node (lf 1564827) (lf 9298167931624653324364) (lf 1564827) (lf 1564827)) (node (lf 6241820701) (lf 1108004264985149528) (lf 6241820701) (lf 6241820701)) (lf 141304359002353)) (node (node (lf 8191210140077751713934) (lf 9371765736944066543656) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663171) (lf 138003205947480) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 118757322850326) (lf 16443580645) (lf 16443580645)) (lf 3342661)) (node (node (lf 1044936279962468516) (lf 116559910174766) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1053954476615417994) (lf 15838961772) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057823949) (lf 140749837434936) (lf 132507057823949) (lf 132507057823949)) (lf 1008913529518686238))) (node (node (node (lf 7305658333200028598407) (lf 8264898035527627112476) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 65424767508503) (lf 8855401031261475225664) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164759) (lf 1098986070345678916) (lf 135804116164759) (lf 135804116164759)) (lf 1144050111280234678)) (node (node (lf 12282159251) (lf 8855220868584682405918) (lf 12282159251) (lf 12282159251)) (node (lf 8389107757) (lf 16107044942) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 12349194296) (lf 8523604055) (lf 8523604055)) (lf 3350935)) (node (node (lf 1466531) (lf 9298239969427482083368) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 138004682358894) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912794663) (lf 101166076067876) (lf 6912794663) (lf 6912794663)) (lf 3440987)) (node (node (lf 1351139264859291684) (lf 7896107282434980642868) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 7449731147) (lf 1130531062973005892) (lf 7449731147) (lf 7449731147)) (node (lf 69826572574767) (lf 134155988795496) (lf 69826572574767) (lf 69826572574767)) (lf 954870335466537012))) (node (node (node (lf 95118293049483) (lf 100066027552796) (lf 95118293049483) (lf 95118293049483)) (node (lf 9076653869361651925142) (lf 963880277192065096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509781) (lf 1153056753664917622) (lf 123709622509781) (lf 123709622509781)) (lf 141304224719085)) (node (node (lf 14563860629) (lf 109961766567966) (lf 14563860629) (lf 14563860629)) (node (lf 4362592287) (lf 139652339056726) (lf 4362592287) (lf 4362592287)) (node (lf 123709958095064) (lf 1062977064938602600) (lf 123709958095064) (lf 123709958095064)) (lf 3195173)) (node (node (lf 8412526040113556504708) (lf 954857684640317484) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 16845553686) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 9076689887159191650340) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3219847)) (node (node (lf 1360147564766552102) (lf 864791189248278582) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 925793) (lf 1153059507812696152) (lf 925793) (lf 925793)) (node (lf 1974385) (lf 8707755016679445807160) (lf 1974385) (lf 1974385)) (lf 109962102161480)))) (node (node (node (node (lf 1597579) (lf 14362894422) (lf 1597579) (lf 1597579)) (node (lf 31339638464533) (lf 117659958689846) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307415701) (lf 891794099207192596) (lf 119311307415701) (lf 119311307415701)) (node (lf 9224480056519836713138) (lf 8707836089169320017990) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 783713206178758790) (lf 116558702215196) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 864792845495992488) (lf 1080976068271784012) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 2056415) (lf 15973056622) (lf 2056415) (lf 2056415)) (lf 9408965512754617893054)) (node (node (lf 10478164998020038606868) (lf 7527046293573482151976) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 141300197744825) (lf 138001997955142) (lf 141300197744825) (lf 141300197744825)) (node (lf 8929278100447367282850) (lf 9002902902068126203924) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391803)) (node (node (lf 57728185999399) (lf 8855301942174068244526) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906121) (lf 972868789379727398) (lf 128107668906121) (lf 128107668906121)) (node (lf 9224444023324234301610) (lf 8707908129171172032550) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 918841536836894748))) (node (node (node (lf 4764917767) (lf 7084261378811794538524) (lf 4764917767) (lf 4764917767)) (node (lf 103915996881045) (lf 9371864829330008408128) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426780905495) (lf 15570370664) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 9445831962804215513176) (lf 2023543) (lf 2023543))) (node (node (lf 10537312389) (lf 6420241643651337650206) (lf 10537312389) (lf 10537312389)) (node (lf 2056371) (lf 139651667968076) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 1108013061078171752) (lf 15101305037) (lf 15101305037)) (lf 141304358904001)) (node (node (lf 532511) (lf 8265042157312772997160) (lf 532511) (lf 532511)) (node (lf 97926681115943860034904130) (lf 90170356514852) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676933) (lf 140747555733526) (lf 15906676933) (lf 15906676933)) (lf 3178833)) (node (node (lf 1044936279962452104) (lf 8855446057362144362542) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 112713566560397) (lf 16846340214) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057627309) (lf 135253084520516) (lf 132507057627309) (lf 132507057627309)) (lf 13087522846))) (node (node (node (lf 13490004101) (lf 8855211860285916020764) (lf 13490004101) (lf 13490004101)) (node (lf 101717107957927) (lf 9298167925027583557696) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191327264458147414166) (lf 1098987169857306694) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1024123)) (node (node (lf 14429708439) (lf 98966650126366) (lf 14429708439) (lf 14429708439)) (node (lf 12953559197) (lf 17046683726) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 16375726196) (lf 15101321431) (lf 15101321431)) (lf 3195157)) (node (node (lf 99517413531813) (lf 98967589650476) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 1130493676355878932) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 127554355527716) (lf 15638257831) (lf 15638257831)) (lf 3211625)) (node (node (lf 130303739125901) (lf 9371846808334429126708) (lf 130303739125901) (lf 130303739125901)) (node (lf 7583948877) (lf 972886381565771846) (lf 7583948877) (lf 7583948877)) (node (lf 132507192090799) (lf 134156257230956) (lf 132507192090799) (lf 132507192090799)) (lf 13087703092))) (node (node (node (lf 112710479093893) (lf 8265006121918684200988) (lf 112710479093893) (lf 112710479093893)) (node (lf 1515577) (lf 8265096218100487585864) (lf 1515577) (lf 1515577)) (node (lf 15101272279) (lf 882787999732498454) (lf 15101272279) (lf 15101272279)) (lf 9445872513900345131196)) (node (node (lf 12416360585) (lf 9298077834343338311710) (lf 12416360585) (lf 12416360585)) (node (lf 8523341879) (lf 138553498501216) (lf 8523341879) (lf 8523341879)) (node (lf 140752589652184) (lf 9002686729286012026900) (lf 140752589652184) (lf 140752589652184)) (lf 3260711)) (node (node (lf 88859811084653856798556166) (lf 116559775957036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286983) (lf 1130537656955863062) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404841) (lf 9003056033251550101540) (lf 132506789404841) (lf 132506789404841)) (lf 3441021)) (node (node (lf 855780147877691534) (lf 900819986267308086) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309199059) (lf 1130537662458789992) (lf 16309199059) (lf 16309199059)) (node (lf 8657969261) (lf 9002983986652628320312) (lf 8657969261) (lf 8657969261)) (lf 1144024267454660680))))) (node (node (node (node (node (lf 1106053) (lf 1135019267223158860) (lf 1106053) (lf 1106053)) (node (lf 8781505959233624260750) (lf 9371846809433940754486) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 1153055655428358260) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507124990184) (lf 8781713129760258621496) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 918828891447050372) (lf 8855337961075482624028) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1405154423445291048) (lf 8855446071655795523656) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 15101272265) (lf 11007000612) (lf 15101272265) (lf 15101272265)) (lf 115457138711704186634616894)) (node (node (lf 118757323341960) (lf 1144001175227056158) (lf 118757323341960) (lf 118757323341960)) (node (lf 12953575583) (lf 9372081028500401651824) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 8560036929110215540756) (lf 1876163) (lf 1876163)) (lf 3457325)) (node (node (lf 127005875314855) (lf 9298167914032467279916) (lf 127005875314855) (lf 127005875314855)) (node (lf 57730333745221) (lf 891802896575283236) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080992019110461640) (lf 127554489745446) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3383707))) (node (node (node (lf 9463472261) (lf 15033983072) (lf 9463472261) (lf 9463472261)) (node (lf 93091568025198314593337380) (lf 9298239977124063477814) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406084) (lf 891802895300214820) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664576213) (lf 9003056051943247773766) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013723795) (lf 9298239962830412316700) (lf 12013723795) (lf 12013723795)) (node (lf 1564861) (lf 8855392030659290234956) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 972885281047511108) (lf 2056395) (lf 2056395)) (lf 70927023743073)) (node (node (lf 990895282651873420) (lf 7822230227550390878248) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 140750441922748) (lf 138005084962932) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258149) (lf 7305649325995941199894) (lf 7047258149) (lf 7047258149)) (lf 3408193)) (node (node (lf 128105521160359) (lf 109962840309806) (lf 128105521160359) (lf 128105521160359)) (node (lf 1044953874296258696) (lf 16845832248) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68726792233005) (lf 108863999754296) (lf 68726792233005) (lf 68726792233005)) (lf 13087506460))) (node (node (node (lf 13355786375) (lf 8855148809891132719132) (lf 13355786375) (lf 13355786375)) (node (lf 9002857885867424759956) (lf 12885540928) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 17180983424) (lf 119311441748119) (lf 119311441748119)) (lf 135805995245751)) (node (node (lf 14295670933) (lf 8855211861385427648542) (lf 14295670933) (lf 14295670933)) (node (lf 4362575925) (lf 1080981565829988430) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 1107967981235650582) (lf 14832803997) (lf 14832803997)) (lf 141303419248833)) (node (node (lf 6510092317) (lf 112161460944936) (lf 6510092317) (lf 6510092317)) (node (lf 112713432342661) (lf 138001998004294) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041038983332) (lf 9076897045045469675542) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3178841)) (node (node (lf 15772000427) (lf 139649654702126) (lf 15772000427) (lf 15772000427)) (node (lf 130306960629901) (lf 1130538758749208632) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007368016167084) (lf 135253218738246) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 1135014320024813612))) (node (node (node (lf 9597722763) (lf 95667980976156) (lf 9597722763) (lf 9597722763)) (node (lf 135802102669463) (lf 138551351017536) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 1071984263790706792) (lf 1777753) (lf 1777753)) (lf 2056427)) (node (node (lf 118208171532435) (lf 864777995108745246) (lf 118208171532435) (lf 118208171532435)) (node (lf 12684992669) (lf 139652204838996) (lf 12684992669) (lf 12684992669)) (node (lf 17114587295) (lf 972885281181728836) (lf 17114587295) (lf 17114587295)) (lf 3440925)) (node (node (lf 125905424130181) (lf 105564659515436) (lf 125905424130181) (lf 125905424130181)) (node (lf 127008023060679) (lf 1130533258775068692) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 9002839860469435924516) (lf 16577781927) (lf 16577781927)) (lf 3482023)) (node (node (lf 1062944631225090188) (lf 8265105214304626065460) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 925775) (lf 1130537660177088582) (lf 925775) (lf 925775)) (node (lf 140203773452463) (lf 140753863966836) (lf 140203773452463) (lf 140203773452463)) (lf 1008911880586788928)))) (node (node (node (node (lf 1597573) (lf 1597518) (lf 1597573) (lf 1597573)) (node (lf 12148170899) (lf 9298077847537477845046) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610133) (lf 108861047504966) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986913395) (lf 8560181070686570725444) (lf 7986913395) (lf 7986913395))) (node (node (lf 96217938911371) (lf 112160655638556) (lf 96217938911371) (lf 96217938911371)) (node (lf 106115288719529) (lf 131954818023496) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827037) (lf 1071947980175425574) (lf 1827037) (lf 1827037)) (lf 141304358953151)) (node (node (lf 237595) (lf 9298167906335885885470) (lf 237595) (lf 237595)) (node (lf 17114325175) (lf 91269868093478) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 134150351650836) (lf 1892547) (lf 1892547)) (lf 3391797)) (node (node (lf 8486322024707362447522) (lf 98967723868206) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 110514274869385) (lf 1153059504323035172) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992018976014504) (lf 7305739406784581795878) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3506559))) (node (node (node (lf 10000375941) (lf 1135039058432458864) (lf 10000375941) (lf 10000375941)) (node (lf 99517816152213) (lf 8265042170506912530496) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 828753600028540966) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134705544077493) (lf 9076897071433748742214) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46732801187861) (lf 6346436652957855711262) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056381) (lf 117661435084876) (lf 2056381) (lf 2056381)) (node (lf 8389402717) (lf 1044953870201847896) (lf 8389402717) (lf 8389402717)) (lf 70926889525313)) (node (node (lf 999886538786652302) (lf 7527091329569755938856) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 581699) (lf 138001058463800) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 91269531746326) (lf 7852564517) (lf 7852564517)) (lf 3195205)) (node (node (lf 128104447385737) (lf 963865983540903982) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772262603) (lf 16846094424) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 130854232637496) (lf 139104127639725) (lf 139104127639725)) (lf 918841536971112478))) (node (node (node (lf 11208417415) (lf 7084306414808068325404) (lf 11208417415) (lf 11208417415)) (node (lf 1499191) (lf 116561118134336) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 891820487486259268) (lf 135804250415255) (lf 135804250415255)) (lf 135805189939383)) (node (node (lf 47832447049751) (lf 6715398556030482104350) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 15033172046) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 891802895702868004) (lf 1826911) (lf 1826911)) (lf 1157564758318907584)) (node (node (lf 1351843) (lf 117659019165736) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 138004548141164) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 8560036937906308562980) (lf 7047274535) (lf 7047274535)) (lf 3342681)) (node (node (lf 8633859947400709554314) (lf 100067638165556) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062970472097464460) (lf 972885282054144068) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007367613317292) (lf 140751984918616) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 900818892459933748))) (node (node (node (lf 13624270987) (lf 98966515908636) (lf 13624270987) (lf 13624270987)) (node (lf 135801968320663) (lf 8265060189303468556360) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549287205854937160) (lf 1099008060578234476) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 114852675792889672658288700)) (node (node (lf 7896026205551422750854) (lf 105563719991326) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564735) (lf 131955757547606) (lf 1564735) (lf 1564735)) (node (lf 141302345490649) (lf 1107994369514717254) (lf 141302345490649) (lf 141302345490649)) (lf 3408159)) (node (node (lf 8412526040113757855906) (lf 7896125292435443646508) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035937878814244998) (lf 1153059503249293332) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282160193960349040712) (lf 8560181053094384680996) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3342711)) (node (node (lf 1360121175480811558) (lf 138550545711156) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 925773) (lf 1130533263338471512) (lf 925773) (lf 925773)) (node (lf 1144046262788374702) (lf 9445615772429915291704) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 13087801408)))) (node (node (node (node (lf 1597575) (lf 14228676692) (lf 1597575) (lf 1597575)) (node (lf 16308920467) (lf 1144014369366589494) (lf 16308920467) (lf 16308920467)) (node (lf 134704470319301) (lf 127552879394920) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880275) (lf 9003056050843736145988) (lf 16577880275) (lf 16577880275))) (node (node (lf 95667109314694) (lf 10469621788) (lf 95667109314694) (lf 95667109314694)) (node (lf 12953526453) (lf 9372081006510169096264) (lf 12953526453) (lf 12953526453)) (node (lf 1810587) (lf 14496661592) (lf 1810587) (lf 1810587)) (lf 9445881521099734106302)) (node (node (lf 1269907) (lf 138549069316126) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 107762542510148) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 8560117993903508357140) (lf 1925283) (lf 1925283)) (lf 3178809)) (node (node (lf 1384489) (lf 7896026214343152943150) (lf 1384489) (lf 1384489)) (node (lf 128107668906181) (lf 1130511269750145062) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943819) (lf 7969885243834116915238) (lf 16040943819) (lf 16040943819)) (lf 774708756574732316))) (node (node (node (lf 13221666949) (lf 16913031292) (lf 13221666949) (lf 13221666949)) (node (lf 103916265447573) (lf 8265060184905422045248) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 13154451524) (lf 48934106488855) (lf 48934106488855)) (node (lf 1103514964915290292) (lf 9003056061838852423768) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14295408787) (lf 92369580261406) (lf 14295408787) (lf 14295408787)) (node (lf 2056383) (lf 131955086458956) (lf 2056383) (lf 2056383)) (node (lf 8389369933) (lf 1153040261258936408) (lf 8389369933) (lf 8389369933)) (lf 141304359002337)) (node (node (lf 253981) (lf 8265006128515753967656) (lf 253981) (lf 253981)) (node (lf 1728707) (lf 138004279689320) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 130851950936086) (lf 15638241477) (lf 15638241477)) (lf 3162439)) (node (node (lf 1044928033423917192) (lf 8855401021365870575662) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1679437) (lf 16846258284) (lf 1679437) (lf 1679437)) (node (lf 132507057823917) (lf 108864805060676) (lf 132507057823917) (lf 132507057823917)) (lf 1080953531370700830))) (node (node (node (lf 11342520455) (lf 92369446043676) (lf 11342520455) (lf 11342520455)) (node (lf 65424633159703) (lf 117660629778496) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 1107993269600436292) (lf 122609976533143) (lf 122609976533143)) (lf 1112522164304265398)) (node (node (lf 14429642899) (lf 95668115193886) (lf 14429642899) (lf 14429642899)) (node (lf 8389107741) (lf 1135039055815114830) (lf 8389107741) (lf 8389107741)) (node (lf 6376054815) (lf 14496677976) (lf 6376054815) (lf 6376054815)) (lf 3449251)) (node (node (lf 29140078370853) (lf 138549740404776) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 135250333253750) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 107763145932836) (lf 16040927463) (lf 16040927463)) (lf 3318163)) (node (node (lf 1351139265865949226) (lf 8265042163909842763828) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 7449731143) (lf 1130538759554515012) (lf 7449731143) (lf 7449731143)) (node (lf 62129856700463) (lf 135255500439656) (lf 62129856700463) (lf 62129856700463)) (lf 1008905283517022260))) (node (node (node (lf 112710479093899) (lf 7527136358968959959068) (lf 112710479093899) (lf 112710479093899)) (node (lf 9076626847213796245654) (lf 1008916274136858696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441764553) (lf 1163404) (lf 119311441764553) (lf 119311441764553)) (lf 141304224719069)) (node (node (lf 12416376969) (lf 8265060166213724373022) (lf 12416376969) (lf 12416376969)) (node (lf 8523358271) (lf 131956428636256) (lf 8523358271) (lf 8523358271)) (node (lf 1153045214564942040) (lf 1071984264193359976) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3309861)) (node (node (lf 1368103) (lf 11543363628) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 1130504671606538262) (lf 4899528773) (lf 4899528773)) (node (lf 13282160193960348811304) (lf 8560262117887677497380) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3375485)) (node (node (lf 96218744414351) (lf 7822284278442500816950) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716473472877428808) (lf 1130533264412213352) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 7584211053) (lf 9002902921859335503928) (lf 7584211053) (lf 7584211053)) (lf 963880282359513160)))) (node (node (node (node (lf 7158066364012550996100) (lf 1135024766928781398) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 64325255864357) (lf 9298122883533751631926) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771093) (lf 1044916486538067988) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 8781623065464292442182) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 117658213859356) (lf 1204243) (lf 1204243)) (node (lf 499755) (lf 13690847308) (lf 499755) (lf 499755)) (node (lf 1826971) (lf 16375709812) (lf 1826971) (lf 1826971)) (lf 2105473)) (node (node (lf 121506572181645) (lf 8855211866882985787432) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197728441) (lf 138003205914712) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876069) (lf 9003056024455457079316) (lf 1876069) (lf 1876069)) (lf 3473723)) (node (node (lf 57728185999397) (lf 105564793733166) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044953874296258756) (lf 1130522264866586662) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1941613) (lf 8781695105466144456742) (lf 1941613) (lf 1941613)) (lf 954870333855924252))) (node (node (node (lf 4765048839) (lf 7526983236581629083676) (lf 4765048839) (lf 4765048839)) (node (lf 134702859460757) (lf 954868679756595264) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038939215151174) (lf 15838806124) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975031351) (lf 9445840970003470270552) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12147990677) (lf 6715389548831227346974) (lf 12147990677) (lf 12147990677)) (node (lf 1400987) (lf 9372081008709192351820) (lf 1400987) (lf 1400987)) (node (lf 16980386013) (lf 1099008060846669932) (lf 16980386013) (lf 16980386013)) (lf 141304358772929)) (node (node (lf 794655) (lf 109962437656616) (lf 794655) (lf 794655)) (node (lf 97926681079912863791333380) (lf 91269868142630) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 8560172038198548529174) (lf 15906676901) (lf 15906676901)) (lf 3424597)) (node (node (lf 1400875) (lf 123156980039726) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 17181925504) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590605) (lf 140750642741316) (lf 139104127590605) (lf 139104127590605)) (lf 11275624488))) (node (node (node (lf 110512261111941) (lf 94568469331996) (lf 110512261111941) (lf 110512261111941)) (node (lf 101717107957911) (lf 9371954901322555981888) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571222) (lf 1107994369112064070) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1040507)) (node (node (lf 12282159239) (lf 8264961087021922041886) (lf 12282159239) (lf 12282159239)) (node (lf 16980123837) (lf 1144052852273938510) (lf 16980123837) (lf 16980123837)) (node (lf 17114603743) (lf 16509943926) (lf 17114603743) (lf 17114603743)) (lf 3277077)) (node (node (lf 95119098552453) (lf 100067101294636) (lf 95119098552453) (lf 95119098552453)) (node (lf 47834058006599) (lf 1130494775867523092) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577847527) (lf 134151425392676) (lf 16577847527) (lf 16577847527)) (lf 3260777)) (node (node (lf 130303739076749) (lf 112162266251316) (lf 130303739076749) (lf 130303739076749)) (node (lf 647245) (lf 1130522267014070342) (lf 647245) (lf 647245)) (node (lf 140203907735783) (lf 135255768875116) (lf 140203907735783) (lf 140203907735783)) (lf 1008906383028650038))) (node (node (node (lf 112711552835717) (lf 8855301932278463594524) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737953558581) (lf 116561655005256) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564384969) (lf 891795198987255830) (lf 14564384969) (lf 14564384969)) (lf 9445872513900345000124)) (node (node (lf 14563844233) (lf 1008893184392675358) (lf 14563844233) (lf 14563844233)) (node (lf 8523341871) (lf 139653010145376) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 90169885884436) (lf 843877) (lf 843877)) (lf 3309863)) (node (node (lf 88859811120682653817520134) (lf 8855401020266358947884) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047028807) (lf 1130538756467507222) (lf 7047028807) (lf 7047028807)) (node (lf 132506789388489) (lf 9445831934216913190948) (lf 132506789388489) (lf 132506789388489)) (lf 3473789)) (node (node (lf 1071961176664260774) (lf 7822320307239519846454) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295916691) (lf 1130537662727225452) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107241) (lf 8707908139066776682552) (lf 132507192107241) (lf 132507192107241)) (lf 1080976071694614604))))))
set_option maxRecDepth 524288 in
private def p25632 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19d43184fb188ae12aa7d6c0371f593ebe0a6855502fd3eb61cb83588aa30cbc2a8843506c93eae32a8f87862a139c09847638ec61c02143c25104420a1c7c34fa98caa195c2af8f068dff1d5c37f4fa789360f227d2c55f0cb63e8e28985f29f4315d478e875a9f3f144c3184f9d865a14b420583409f3719e41624f258ca6179428e446386660e3c792446188c212642314f99806e04127cbc0531db93e5623c8f9387f6117a7c8c6110a8214727c7c40d06813e362a0841b1e4d17c619885f08ec71c8c3b1857084f31594023837084ef09dc15882789f17009c7aa4f898a6a162a38bc14b0e2d3e1e0a68f809f0b0c2472a4f83889a0dc27c0c54f007605fa1b5c33306d53dfe0a680a104a205fc06886e18dfa1d94370424d809a0dba124c24d055209227bec4bb1ef7137427a474180a61d027bcc0dd09ca117a7bbc0c1098e10aa7bac44b06d53dce0a7803102d93dc6311889c8c7712ec31ac48109e9173e31d85050c69172e2e785030b953dbe25f86c109f13db632e84b71e123dae2d381d70ecf1dfc383c7670e0d3da627a84df0d9613ea7b3c54d0ae93d962a28174883310642554f6380ce020a7b0c6110c653d7e30885410c653d762f9860682670ab415384e102650656186831103293d6e18582709ccf07cc32f8e669e9f18447a74f5980ce025a7abc06701253d5603380868cb3198c33086cc8cab195428686589d03045474084aa9da30c1476844fd866212ec25e835a89f713f424784fa9ea71e44390c2a50e561c827a8c25b0e2b1e2c3b887149e9f157c34686529e9b194c328826f08b93d2e133845c824f044c0934f4989c213d27a3c149028a22027a2c06701093d0e08c811301091da61fe861c8e731ce43ba87689e83019c04a4f3f82a6071400f4f3d84a605fa79dc30506413ce62aa8363865e0d8a79bc32f007e0d9279ac20d05893cce0a885630a39111e0548447080d3cc62f7875a8e7b3c7439e4f2f81320152796c01300320252795c37f16393ca65e2821d16d11cfe3b8873e9e4f0cc41cc8f25805a0d62791c51d0cca185c2554f218aae162278fc2f306350cfe196833e9e3b1dcc39b415982960562336c65d0cd93c6e2ab85869e2b199478a4f19865a14941c2833e9e2f17b40e182c49e2b184c2554717843a149c010815a8df714941c38574850f0a1c37d87730e2d3c4e09883150622026a788c0dd09ca04d2046c4e7062a1a6a044c08900120232735c30d1cd53c3e261834507953c3633184e30c9a1a62785c62b0c4e1472784c2d50b4e19c2098c11502613c1e26f86630d7e3c16184869a8d031324340432b8cc219fc34086110a76147211dc14f0056150c11d81ab02e50ca619582a706513c0e01b83549e03006400984e501293bfe2cb83b486e7014419984590aca0dca77ec3130d393bee29b83528d2f149c0ac4421861e1a5a20bc417084212aa77cc5350b113bde10a82c49deb130c1e747198dea1c6234ec6630d393bce198814f0072007a778c3fb09552d5629e83c106a51b7629e83c106b5000e00180010db92d4e5aa8b5309553bbe2a2803906ad1b7605886dd08dd3bb63a486f58eea1bd2775c6110cad1be62ad8ee48dab1b5437c4073823201ca774c75f0e971d943a54ee780de02521b6c33306d93b96199836e9dc715842b481fe9dbb0ccc76e4ee18b2217a276fc663032a158c2b3869c9dbb15a41b74edb8ace064a76cc15103291ba626086e89daf0b9c0924ed5816e031400f4ed38a2618ca768c1c30405049626381249d9f130c2144ecd8aca3b2e19983729d930a6c74a4ec7866615a41b94eb582263ad2762c1510ad20652761c2dd064d3b0616f83269d7f0a6c4ac473382261cca75ec7310dbf1d9436f4ebb8c2218c2757c4bd07951b7675786dc9d7319843404eb78eea1cba3a0c56903251c3638687408daf1b5c3a14ea782263a9a75ac4cb0e670b7409346f78e661d5c37b4eb385b63a3a758c72f1d5f1dd43a44e4f8996393a756c0dd02153a9e2668ea68d2f198c34b4eab8e5e1dd43ae4ea9822a046404a4ea785d6049a752c5910b8d3a8e38887710ef91c363c3870c9d43070c0ff4e9f8ab2161a2c7c5010ca516362c685010b1d3a7628685130bd13a6e28085030bd13a662af865291e704dc4794e978f0a1dda74ac2db06413a4e14d83209cab0a5c72a4e9182a605541624e8f838607a2746c3b109553a2e15581fe9cdf19747374e898082018c00480949d0f39d418d4e8582ba0b840f14e83812204ca740c0a9026139fe393870f8ef61c3a73ec335066e12aa73dc5a303ad39e61068e7783860b841624e758ef21c9a739c2e3017e3922738c293021539be25c866e9cdb031c0864e6b822a036c0984e698a6a161a2f8c54106b117be3b986fa813717bc28585f081330264008809a8e531e4418d86db8db61ca2733ce630d11399606f810a9cc71e34385c7670e15398618983050d951c263c387089cbf028c00f4e5d822a04ca72dc3fb08551de63bd87788ddb1e1c37647598f1e1bc63ac86f08f0b1e1c3c24e5986420aa41394e57852a395616c83209ca7070c728c2e103c9393e08980810dd30b9c09346d98db21ba2726c5130a060bac2668e49024a1a0c05f8636824b044c06081249c97144c28581150262037406d86569c93044c0924e4780c20432722c3af0791) (q (ReplayFast.packedGroup 6 0xb84747504f81ae02aa826c53902e1412e1828e56a0931bd43ae8f66a08f12ec2149045893213d27d8c0250a623ec410e87350daa056a7d8c40d06811c662298fb08513087438b87190511401e2ab9006a087157429c8723832606440b9872302e141062a28172a07f0acc0f4432d8a8a05c2058c02b02d90016011832d01420014058503d808e0e540314fcd808e3f3281dc02d0736018a81cc0bf05c60f462658e48879b0f3424983d09e4b1a3479250378b7a181a696c1fb0ac63b6236fc1fb0dbd34a669484371a5940d6202861901553f8601e8fe08b2b0a4419041dd83ba16546935033841a090a818c567032140be10a8768a05b02ac00f4425884a0d6a815c50b0b89349e03481ce8aef15dc6935029860e0c9a7a6c55f1e99409e2ab85330bfe1622812c4cb20113c661dc8f18a04714cc2c45021897e19ea397c5210bf615ba0bfc03b02fd1cae397872aa03f1584765501d897610a280dc3152033139c72e5017897a0f2280ac41d06b1404e6ad84391ac14046153827aa01f14dc1ab500d8a9e15546b7500b8ab2162a804c2dd1c9135e6183812c9a5b10f46bc4d299a5210d46964489885e1222803c6030b0d40162ac87729a97352c6aa50038996048a800c41114d935d621484a1079515e624d84f48aef10dc21c8d7489ff15e427f85769fff13840974ffd884a17c27fdc04706d93fe654080cf140539360238e4c9fef139c09a4f91876201ca5c4cb87171212aa7c7c8e1050223726b5cd6b1ade0e146b443638a9a0d8a6b5c37f06ee35aa7b6c53d06ad3d3674e86509e373a6c78d4f259d3a3cc2784c6c706513b7e2708e5c9d8f0b8c0934e838982048a6a5cd5d033a352a36fc5630321001636f80049cf715a41b84e4d8ab60dc23c3ce7d1d8d1dee2af8f248ee3159c7a6476d85aa3db23b2c1511dbd1d5e3338e4c8eab0b5473d469786623e420a5c14b0d2d19ce32e8f0886cb1974339415b8296056a08ec10f02390cf6196833c86870cb41a1412b822204aa197c32f06c905f60a6817c82f705340bd475386223a0a345c65f0d151a1e32f86868cdf197433746718cba19c2344c65f0d111cae1c38f8e8de71cac37946eb8e561baa3a6c7570e991c463b887108e3b1dec38e46d38ef61b4a38fc7870e3d1c4e3c387128ea31d943b6448d8eaa123238fc75109191c763a9848c854b1c7c15246d38e3a0a92002c6d300093fd628985c69f97044c7e54ff38ac20daa7f8c4c11e913df623a8f7c9f5f00fc7d7424d866609320cac15103293d960a78f648ed319943b44447866e111a79cc03f1e713c4608a8f109dff0cd477f46818cc21a0238bc19f0e2d3c0e1988f029d2b0c1474a4f058cc63c125aac33116a91b7619886dc9df70cc477d46e982261ba2055c11701551876332861c839f054c0e746958cc61a5234cc6630d311a6e331869a832305440c8418f82a2063a1dac3350769048608981208247044c0914129822604a20bac14f02e905ce0a7817282df053c0b74171829e05c20c6c15103190d56198835486b70cc41ad459d8cce167233fc6610cfd19f6330867c8cf7198433d437186660dc210cc1550431101e19b840682db053c0b6412f822a04ba09ac115026904b608a812c8d0719843414e6f85ae39ba1abc33106ad0d4e19883529db7013c76d4fdd8aca3f72786c30f1e190236331808c9d8b014c7624eef86623bba7d0c2b9056609ca1b0c54d065e3e841b04fef87f6116a371c0d3003d07ae1c386e283cf079c15581ea9f870e3c7724f81808e3b2a370c03b029a3f0c3708f809f1f008c7c74fed808e3fae2b08ee49dbb011c76e427987260ccc22582789cf316442e246ff8a7a1bfa391c30b1cf11c0639187009fd31a3432a417f833a05fa7f1c3b1079d097612e82c481a3183c21e825701a13cc62af8fe29d573cc42b9476f80de025a371c0230df63aac7c74287833a0a1a068c0d10c821dbc3714edb82a209bc76d4fe789421192132c15104c93dd62b28f749f1f0cb42928f8e9fc30cbc7f04ec79e2a12ac05484068847014c7634419884610621a0c32d06813f96291857482ff05342a7817e9fc71a343284fb38a763eca131c15104c53f8621b83648e873e5c13b4741891a1d0c3b8875484c7098c3a04fdf809a3b2a132c56704c93e0e0288f829fbb0ccc028845906e13dfe01d8f7e9fb7130c2154fd98ab60dbe199804706dd3f5e00c809c9f5b14dc7d6476b8e021894391876a9fab1aec7e9c4df09f13eb620e8fac8e371e1c38d82a49fa30c2435e832681630284206802301613f3e170824a8ee7184432847478442104405847378a2617b2237c7370ee61d1c2374fcd8666156c1ca836e886305443a0442d885a12442184553807e154a1acc33106b13f2e26381229f9315642c44fc7855607f27e0c30304e20aa41904f3d8aba06a43bac39b1e7905fe128817e8dff0cc40198fc0845b08dc11682c48aa7154437f814d0aa51cbe397840d0eea1d242394fc58a6e0e827e1c0a101a13e0e2ad833307223e0a39dc50f0a22007a12fc25f05891bfe37f873a9f830f141ab4fbf87860ef42554fbd81c6042a136c615058909a6134826d05891dbe391876e9f77175c582419382a2064a7dcc55b071a3cf629b858a8aa7154c79e426584ca064a7dbc5910bd93eb61988fac9f6b3e7c2e24fb38c22) (ReplayFast.packedGroup 6 0x4386175867ea1a71334885496d899a25b2868c54302e9269e26689a6840b0a4c0c281b28403081415982009f9703047e54ff985c644920f7c1ef1ff228c2864c18104ed42f635d89d98bc627627fcc13d11e93e86326912a9dbb173c6f34cc5818210a254bc30b03023e840ff4a9181c2042a543c53902e929be13b8edd08c12766189869a9353130473949a7817e25b24d2c4bf09be1adc27c496d85d63922435c5d903e50a962418f688547137423e84f483df23d415190d103de0b7416f82d9151e1b1c435829113b62a4c44484fb090611f408080fb0b9e29fc7fc82a490d723d41518a9721a107be47a82a321a207bc14b8a9685a70c2435f912e83df331447a82a3134a434443590bd0b2a2224547896d127e2a544ed8a0305a61b1c85b865f041607bc4d349a591ea0a8c86884c11c922a5c0808a8f13231b1c27d4887860a07fa0c7c567031d21ae4b6829b132226a44439113134a0b7416c886a934b0a6c194869f10e2276c86980bf1c92132c09f8a8b134a29bc3b6c1c10ed9221e4d4829b150e276409d82d91522221c8548685017e392426686c8952f3c245474991932226a685486c7151d264614d89910d3e0ca24c8ca8913220a6c8708a9113520bbc1904a9195220c2419049a990e20a6c8898fd10b2a2a5c4d490c9140d43865448991151e0c04438829b2226165454989a7140643260e0820b21c1281605989ff880602aa4c8c2dd21a50a8e47a82a321a121c61828e92854723d415190a721910a8e54a82a310e223ce16e8594910b00a4031487187ce2212339c2df0d8a4222151c8f5060233144b68673026e21c416e8125098239244ff80ad017e272416682a3140a1b14898859f11e60c144c881c10baa443c0f987090e0523ce36283250eab040427d42a3859a168c35084b30c4619c43be877f0e221c1c3aa910f05462644114830504fa0c82339d1330ce522164798884a267174c53d4673998a23d4339896ca2630b7c75c488b85be1b141934673826e446426d83010ce61e24377868b025618f40668a811107137423e845f092213d2339c7792262137423e84f5095a130425e84bf1116220c3508672a2632a0488cc4db060218fc88c512f85b20a5c192512d8096063220ac4150ef944ae0718274a2530c0426d8688a24f137c27b486b90d604ec4eb50d986124362892c0bf0241448e29f8170a2430c1472a511f85a642b431186eb0f06443288ec6c50cfe3ae4840c53b2102172225bc4b70ce1446e30b8406a233033c345875902551c1635f8fd2844b0b34105828102ae089438281d899fb14fc0b742a58c4633f20f7c1c102f20bec08882a50e1607ba88bc4bd1fa9429625d90a4a22b0b7419251138d860ca2888c5430a7e1a0a887c1c103ad44362d384b706c9442e1758eb8a21312dc339510785d60492382c7110e09166e311859a882b1cfc20a510583163d6a881c5b70b5a1472343c2f70d0d44061428f1ea1c7136487145958606165287fc2d10c4619ba662ccc511e9439617490e4a1fb12f427a50fb82ba090a87cc55d0b0d43de2ea8688a1eb126c1e750f38a7a0d62878ce870cdd41ae260906aa1df1aec27d506b8dd23924017807520d5166e168859b0cdd43b623e84faa1cb12fc87250eb8a820d5a67ec0af19f93316662813d146143a604c8cdca1cf0ffc05550e58d824312871c5d30d114386088865d095e0b4438d87770cde188c869812514fd437e0f1853f02e5437614d80570215436e18482db21b31ae41934cc5998a434286bc2db216d43561fd845ca1a72a2409d888893fb17644fe425982f20962868c13f1511433e26e847d09ed331666290c8a19b0ac412350cb8af20f3a864c1371111431e025801e998b33143638a8f07ce29ea662c4c105b639241938329060a0c0c079810109ee137404c8ff9198943162dd8eb8a187138473550b98cbe18fc10590b8a18315941b550bf8bb21a22751c63f15dd166e751822880e301c42cd83b4a17b0c2435f8326914f169c45350bb9d2e19ba85ccf530d1542de1828326a16b13641af863f08d60fe421f50b389824022858c63f0d0d42be24c8426a14b137485250ad859a12c4855c0af023942a614d8328a14f1afc1848ec2a14b11d427b50a38aca0dba850c54302dd427e1da84aaa13b078c0e385c4a13710ac2139099806e3db284bc53b0c66425628985c4a12700d40b650918a7205ba847c4c10e6542362608126a11701441b6508986060a4419250878a72419601581709c9b0e547264f9d804a419437b8f9c823f00bc0658113023e12aa72fc0491cbd42162aa817ca107029410c4d2d809634b27ebc0491fae03ba7f5c04d1fd51b7e02586de8df7153c37d50818a2618da83fc2dd06411cde2868736a0fb00c40b8506f8a8a41ba83dc1a302e5185630a82188e47151401c8722a0f300d42a1824102e541de0198354a02b0e2c80a445788ae3b2a83ac54500720d6a839c3031ca93bfe0358efe8b3316640e750718a26140c31b506f80720d627fec0371ff9410e0d19042a0db10cc765506b8166007a834c23902e5419610f9064a0cf014437c50658a5e056a831c3af0b3941861068274a0bf14dc1cb858aa0bb086c14e43918ab60e442c5505b8ad2064282cc023043a056a82bc44d1ff541562a18172a09300941bd904902b5414e247845ea0a3))) (q (q (ReplayFast.packedGroup 6 0x45961988333073d458e28285010cad438617090e0a2af04c472e8049012d4496019835aa21b185c28e4f8187523e041cf50ff808a063287bc3450791073e03681cea1c30794115c22b0589431e3578af6a163139c18a869ca10f179c28e50638c8a14720e3c1c720c542162f19084998b121466250858b0a181a824c5e520c512de2d084b682d70b840b581c303c917762ee85e10a392e661828b9897c314c4824472b870e1caa14fc541053d2cf617f90f68b83014c59e452f8a5e17023d7c7af17c13e861878fa0840b015c102507b87f64492835c4d922691bee0ce86fa97530bf45d45059807e421280ac4b321fd115e2b084569fef0b548864fd9806e40527dac53920f53dd61998f749ecb0c1c76f4753822a1d4a1e0c2dd024908ce29f83c0814b08cc05244258a8210927adc33322f50cb601c832c9e8713348704eab835e421a73dc0531cf53aa601c8f649c9b0c1c89b4beb89c2120c27b4bdd824e452c0434bcb83023d6a5d4c4d521610a7e1a984cb053d2cd6173906a96672cd459984aa97430acc15381e4973b0b8c0924b999d160c8a5c8c6c31d812e1e27086c709f12e0627383150d312d5e06d830d04e12d4e72e81ee969307fc1018067218d2d1601b841921e52d062e18680967f0c547fb43c18062077c0ba43bb87760f042554b3d8ad23b2c2728b21832a04c2052c0a50c29109601b842494230e6c7ec479b804a14c41a046f78a763ed22e0c22302b50cfe0038ee482fb3aac0be415996262cac8bb8bb50dee0cfc1ba8f43078a056219fcb2b22ee0cfc3cd873a867f2ed48bb81190dfe1bdc19f8117093e125c2e08b3d00c62c84199917b003e06d414d84f514212c865da86f7067e2c8259ed177176a1bdc19f804716431f940ac45c1976a45dc5908f430232044c04185c10b0d284659e8a10867f2c4c19f8047072645dc5ee4b3b80c6040c0da433f96760cfc5da811516561bfc3d781ee96772cec5d8433f967e0e648bb8b41176a044c08c833f16552d06595837502b32e045d4802502b12cfe59d8bb516560e8c29e8033078a12141ad4b3b96760e745894b3b976a14cc59d8b130f362cac013873b0b0d2cee5da8b2b1642009c5894b21822604640418b0f8b7a021237bc11302320cfe0ef808283a3012c7a0415989522ed40898119010a020c1db81d103be2e04298833f0dee0562586c53120b112a62548bb48f2b00c43ca44a989522c4a4cbc53322e51ed65908b0f03362c323d6c0e3021112a6254879b80822d023cac53f03be05c2254cb2b004e065c8ab82b509520ab4190811702321e5400f81511722018c1ce879a8f2b0ad425482ad0642044c08a87948f37045c089849f092e046408a84f5167a284400f879b0f6912a60cb849f094a045408180f70952265c0a8826522de117c59d87ad1cf62f2a3d6c151022e044c08c811500ba1cec00f819305221e563cd87ad02861e523cdc137027a1e6a59ec113022a20f259dc2bf056a04542ae8191204e2cac7a08202932f03dc0818197093e12944cb8b3b0a660e548b28e4c967712a44cb833322d62e42508c113022a1e8409b87b2932f12a475484a9032e265c508805d0e7614cc089811922c62caa508d17700c5265e2548103132e045c08c839f1de62cf24cbc1030952045c08c8115132e07bc3f28ef319962e1c1be8bea8953045402c81ef032e040c07b80590082011402384a9000e03f424b84a50fca2cf4879823b0855265e08a8ba117322e741c081ee8953127c252845d057e0ad415d8533204e402c103827b16762cfc5a282b5093e1a742548497094a2d4c5a48b57086e095c4cb8a110bb228828abc1df22ad2f868b68be0a30b0e541ce845aa2ef009c5954b4b822e04648bb4b3d967a2d2c0cd8b3e97d72fac0cd8b9ca2c716247a185bd01052e465d891631721460e2af85ec970f2f840cd8b86a3030afc156811302320214044803103c945fe0178082a2fb009c031517b822e04640a88053003d45e60818246a2d7045c08c916aa0b7121c23e836a97bb1cec7724bd389720b5c3384bcf80a6416a58bcb1716412f2e0f787e597961f941bd838717b92f2e5e58bd307022f3a3f2c7e517c145de2838509003d45d620588168fcb0de45f547af86fe0e145e5479d8f3a1ebc09c87e4a2af00ac8ab51738c0a16228b8c38f1fd545be08b8119066200b400f516d86ee2f4a8b5c14f0056007a8b4c2990365459e2ae8588a2cb402c22f4ed39da6171a868c03521a12c6e2ab85e88347068c2c44b1796360dec58b516383362e028b0c7b302721f9a39dc11702321cea8afc9ef22bb1a944f8515b86ea13fa8acc55d0321455e08b811902e2053c283801ea2ab1bd43ae857088df10d423785508e4715a40298722907b052441e51538b5616d428e51518a7a14ec213514f8cce45362cb84aaa2973a9c017896c81d7039c075801ea2930fec23b8428a1a3090486851478392080a8a2c331066a0f228a1c5b30b52147289ac1c12269450618684e501da04c289fc50d0a0218da89ec3a90742156c765513b861a036c096513989ca0374097513789ca0374098513585fe17647335133861a03a4096512b8af60d9c1cf429f8a823ff41ac807d02510766250849b08bd07560ec829f03a9449623c8cc4907b051409f883ca21f0ddc625510b870a31b20c2c18504ed) (ReplayFast.packedGroup 6 0x3baa83dc4c720f54ac614782950431273675481750a7e0f2249bc26b058924a64e68931125209fc49b471580f602f4090426b84d61c52957c0271e89482e004920aa55b03dc09852ab8012001c04a52a98032004c049510d9cfa443425552a7836a06cc0308586a54b21b40a189d0a547087c10e8d0e8e2b029c345c6190431096617e863f0d161c5412c50ab859e42aa949c96d01664a4c89d52a182ae24da855c4b521554a7e0c690ff009e041294ac8a1026e2432475c13d121921f626580bd2529166606a8598908b21f40a1813d108921f643e813711d539d63948ba89cc70b2c13f90151cea3c7a0f8ce6303e1234e469813710c54a6694c8af685f3070417c529d85220ca294dc0cf1ea14a661f38acea52f0384020810a99fb0a1452d467da14233f433e4229858e08a294ac07d02454a4e8a5918ca5233a9c8a58bdd1eaa451a947c40109554a3661d8c3d070230e2889c40301560af42554f238aca3c8a80cc49b20312be614d911295631bbc369c1c1059a1b4a4c1c2dd205125c64b88ab5130e169457c4971930616844b849839562260a5a0c2e916814a2e2428e46a51303e4098528782c206d2942c53f0b894a0e00d801501254a0600c8013012d49fe18492669d9f3b3c7af842aa4fb130c25583bd085d49ee3268f948c37186c2018218a4f316ec920867ca4cb296c9328a22a4ef085413942278416089a93ac18106163a82939d1370ca948e691c8a22a4e3006400580848d171354345526f82be016c0de525d829e05440da49bd937a49744e04acd82be01fc0f349bd959a26f44d8c5d313612b362ea8acca4db009c0424e93860e3a4a935c21304e949a6183926785b60c9a932c27f13d5498e15581d0a4c3184432951c9861e472292fc55b0a3949765698afaa4b716141a28485075103b618680eca4b3184489f86528b33084c5e541f983f2166217cc2f90baa135485c525781b63f028c1ce4b23053d4617e863f1ea22ea292ac6bd23613b4e29d8ed2985f44ec06d8c2f16ad494e0f181f58a7e07d2747c1c31d1e49460f28031249f14e40b941f5805605ca0f8c1f5054207c2926c5350b121434319524b897202bc2cd52498a0218ca923c0d30431491617e90e2a08300e482052438a6a18ca4fcc1bf0e35273692189cd050a27e2921c28105062742191c305064549060f481e50062415291fc01b001a021291ec6b5236148ee5118aff247318fc5765237860a2e4291ac2f721c5421e2f29086a4670b240eb5231805206ca0e8c20303a207fa917c011000e021a706c6551c1948b600e800f010546ee0b191ba85cb0b9431684c50d0548ae17180bf20fa3fe2914c50d0b11489e16c8f3a9f23011c0314ab18b4e2ac2336c1c900ee3e420e9c1d30cd9489629c85350491488e289850b0cad0d962d18364a20b0d1476740e981d24412910ca43243f0f7c51b521d82a605440ff521b89c61a7290cc24314ee05c2345c63f0d15485e28585c681cb03a4072801ea42b484402781fca2d719948b55213805e00c41245211840607f42b18192a41f139c8ce50c7a18e296a778c4c31de1483618a919ca417001c04b459980da1662904cafd15fe1a9452d52078c22163c31851c185c603248e0507d94ee41f4121520592ca297c901d06b148529de1218543048d1d9e1ef83eb14ed0d9616a81d70ece0d92900c1b5037a011476c4f6b9ed62aca8ffc4c90b721a0a7fbc0331ec521ae17f886a83e70bfc2ea81f29ed70b547b58ff681db13940768134a3fb159c32951dd860e3952618c19f1b0d30be8ee8274839f073c1624c21985e30840cf8c30a3bf155c8ef51f5a3ea30f28fdc57b0c0d47e6020804503f947de06f910484630ae411881e4a3eb308c0cd8c2ca3e7143c28a85e8a3e30c1c19251d98ab2476432951ef893601d403951ed836a18141944b0f961e078a8f5c131009239728f4c2e1019201ec09051e78eee47963c28ba8a3c73d6409644d985fe13628f0cf210b12477e2ac869ca3bb159c0258190a3b7156432951d98a0a1622566c5d915992b4e2eb8ad2a39f08bc16244d98bb213648e78e630d15475e01381e2a3ab011481851d3808a064a8e8c3750ae916de26a8b3c82d716dc0b551cf8bb207d28e6c18f1d8a06340278460a18f431c57e476589ce0c543b251cb841e028c12151c98c9a1a722b7c3750add471e06e8108a38b179c77e51c3817e25b457e51c182c6090a8dfc3130bce07fc8dec567216146ee06182428d0316e434051b98b7a079285fc4d9217d46de0208049020d46d607d8130a36703841b48460a363178c04650f5891e43d28d7c5bd1e891b8e06c86e2a35b010403151ab81a6439a8d4c10d0212010c03151a787d62aca8d2c47907f63dda73bc117041e39da8c6c0912319468e0b480c30491468603783cea33f25441418a229eaf3d5c0038f54a33b39740339156a337139c735519980da455a8cbc631048d02e605c80c9003d465626190f6a3270d141e6519185e60bd446950198762455a3b2c765009640628c7c2b9055609128c6c08f003d208e05a801e8c3b084430e48219042208c28e49718b4625c2831c06f00ce0f2a325c64b20c5462e0ff917b0405462601983a8a2e739248b9812691bf0bd417888dea30f00c47b1517b8096064a8b9c02f010d45b60938e49005e3d528b5c2110589)) (q (ReplayFast.packedGroup 6 0x2d3429f8be2969b028450f90410056493c3b5853f16d1287e3b58b7f0a7e287c15b8b5b0082127402181350cca0abc24a8661057a2d3408180ff0a720c841238e731e6e18c25bfc375055e0af483780c717360df45d7810316fd2e6e3b58b5b00822d1a5bfcf8d048d2de65f18b6986ee2f525adc37501424b3a50fca1f07060ddc5ef4a1f979a0df45e8476b86ea1dac58a49cb82062eba3b5c0a125a1107e0a78539083d0a1e33286630aca0a1a3a8c6670cca0ccc97d46fd8cca198c2b3826f0cb5188633286630c4119061c48b1e8c43159422586508143028458a441f8cce1994199925e8837156c0dd42c3883618c2143c44b0cb5093e129825716ed06ae15782b70cc2198c19086ca834309445bf417b8cca198c8ed40a1834206ac0bd8375049e0b0c05090a3050e0af415b8271093a198c251845d0ca90a1e1ba82790a7e41bc15e82b704e2198c23c865481a3107c31840a18586093c0bd8375035606840cb8f2317d214fc24e84a308ca41bc7c68409083a02845e38ba516fe2dac1438c0481430abc15e824726520adc1388621172a2ddc5e08b63178a02840684621a65218845b98b9b16be2e8c12a843d0442272a310c2530c422df45ad8b790a460884307876b1f5d18860bf86fd0ea2188421e8be7050e2d92310c2530cc23dfc50f89cb0c8218845b44be9893a128c23282bd056e09c41bf8bdf17822e6c5bc8be904a210e450e4f23858605ec1ba849d09463c8c22f8ffa9e470b0c127817b03560abc24e82b7092a0c840988385175615142318f231c923cde241883c9e4715147ec4a0788fa3fea422c13d026e220241ec83d10890b0e0bd83750586281c226c44d2115281e5d7817b0712093a161c24f058605ea4fec09900e514fe1bf838517990b0e07c837f07122f7a127c1af176505ee0d78bb31fca06ac0d0819702f507ae27a865882f717bc15b82bd17262e9c2a7817f16ea093c1398bbd04a63ebc0bd8bad168607ac1c9905683d7198c5d781eb17560e3c8b88a0713fa2ee20f5c1eb01e22d82127c5ef174e4c743ae8eb702fe2dd478e8667094e0b0c24e8495029e4cbc5d7824f175a0ccc2b28f230a5214fc2a18bab176e0cf45dd424f8cc641647d78f391e6e07b412784331f494cbe78e85ef0cc609e42278bad20b23ebc79c81ed049e3e967d283d717714c760bf8b750cc6053c9978bbd26662ebc13c844f175a4c7432a4fe5835606840d781970cc2053c396875b17662e4c5d3854f1fca2eec2a1932f177a4ccc5d78f8d17563aec29284090682107c0118b60a667153c7f28bbb0cce1bec5d584ff0d2e157c998c5f917714cbe2a78fe5177613fc2ba8525175614a47c68baf0aa617e45d6856117714cb628086508a53199c332814f0662151428e433d8a52102c1dc833ca65707b42f953298a9a153c5cd531185be4c42993c0450056068403153258a82396a991c2dd024108be117908282fb153c0be5321826207ba98fc4e1060e04c298ec24f1f5d348e10e821f1a45249e2078926a63706646c64f378aaa3cda98cc1af0f294c5e2508493084d4c5626e90d4a2fb4bf48be53138986109a0c8c045032124862d28920a6231b1433f4e5b897611d472d530f85b61652986c31109ce406c09880d323194c2e16f86c30d014c2613f831aa583156c1b552578b7e18ac3414f538cbe07047a98b3c882b4054311841482570c0409551f18522495a3b3c3ed0ecd33162638cc485f70bec9604599852616628d5c2dd23e1412605b91aa8397072c82450bf85fe42fa5f5c4bb17d514be010852e88af014422b5307857e05642cf82ad03d1447625f911c969348745a450b985fa42e2068c03f01a14bfe22692fe98c731441c28c62a60b0b543374793854e09d20a3c1470f25413e05a904ea60705e46c542318a6e08c2980c54106b54bfe0288370a5fb00440038082a5f715a428e5125878a449297ccedb08b54bde0e6859ca5eb31241bd8c4aa5d731449758c62987330f461b837b18714bce2808370a5e30ac41538244a5df00640058086a5db053c97651a3899a1a0a05dc00b041e02ec90c40b981723922118c03306b105a61708169234608c412152ed82a60792975c37b18b54ba69098f54a5cf167c0ac504f8806413a972ceef06a63c0c2a08248a5c71334753806717b93e7e29d8f9f0b994b8629a853904894b7e29b8358a5bb18fc52b423185c208c296dcaf508d22b9a064c2e3019200cc09052d989920f2296bc4cb079118be214842b0c5e0d5a945c299018e4a2a969c14f25a54b5628485170b99413e107904e9fbb0ac43b4484f829205144274799a1620c547ee81308c5318a421547938f5604ec3cc41478282051c3c94823805e208a969c151036549de29e8352a24b14f48924645861e191493b52d1808e4b3e0158062846b00ac8d6422b846a08aa614c1070472042a612c0f10261308661492cf184a066c61052cf985206746104c29985231340cc8c20a59b30b461e819d18694b2e10780b501554b2606e847f08b94b1e28685010c61465e020804b02ba45a253bc2470c2229dc8cb52c587e20fb453952c38026001c06552c189ae033c09552bf8a32141c31b52bd82ae358a95dc4c51e1619fa25bcb3d1d2e12da338ce970ce14ae609e88daa56f037c0c58276a56b14cc75252b391d6296a775c6330a02) (ReplayFast.packedGroup 6 0x2f6419b8b2916da10bc5f44b2981fe2ca23eac2bd055e000c5ea8be31792000c5c7833117b60cdc5b7842f0fa92f260018b8f02022f2410f87dc97c7092c080824497ab0cc45ed8337084e45d45fa4ba3866a0cdc6038c0909552da641d86a5106d2d3e53884fb0d8e2d3c2608b678fde2d7e0a187a6969f3d243de8a7109f61b1c09e87ee968f12fc3308335066e2d1a54ec113098226b2538c333066229c41d08a9d0a0e143c030858894e329c454e4b47822a2d1a592c6a110751f063e088010b4e1f0a3e0c5a10b461f0254ecb25153909861308dc0969b137422e4b25964a0df41988b4d066636da5a6c38316492cc626084f6964b0cc45928b30968f13842554b39862244da59bc48f1c912cce21e8c8096630ccc6e04b2586ee36e2585c2db1fa12b0627184aa95730de41c08c528fab104411187d493970ccc19889ca954f0c4472e4aa5897a451254ed1650ff129c628785070b0d272e6fc8def06f6381239fc31102611b9e27884ef1cf9104e373873f082526b633184df1cf90d0e20883428ed7009c8c442619b9a10f469a425d84c209723a8c5010a16172239cc2dd216d1cbe86192728aa7154c45b4723885243ac21545538ada2442294c4bb09e911be194832105be1b2220fc95115ee15b4544423b804a0d020b8c4bf2621028601c80031eb61c8a001c1710142410415782bd162a11bc0018f8d083a45e2001c00302e214a411d841f0ace2f140b8846f01421dac49f894b068a0f7c4a3441f82e214a4050876b093a128c20f8553129e24fc1b3845a8aa7107c2378171000608ec294876b093a12542518bc50ad2116c5408ac9068a2abc1ed84f515d9107e0b885290e5e2ee420f84330e72154a397c5610a4515ce4a583db12a1107e3978572847711bc58a81710a8a028424a84a30476107a39ccb1502e218961c78ffa8aa7154c24e849509ea13ac5674553962a0f5c2a98b3088df12740b88545162a118c79384a30a5211bc2b3845b000641d433383310cca3ccc99880a1065a15ac81b852315dd183e5f28c01086a2fc2291cbad177a10d45d7446f82e241d42a28b151e4e118c001856b01420cb42379331206e254c5d68b9317722ebc0ce83d7174e2b0411d8b691776103c5b0446f82e2151458a8f27175e05c42a28b1508c614a42af800301421dac291860f16c22da4237452382e2151458a84630a52157c00180a12082086c3b586650cc218c4291460f82e215143328661081e18c45dd446f975a2e9c5c9846f1779148e5dd8523175a2e4c5de803f0c1e154439c862480072c5439781710142000c1cd8b3680072c543a8872f02e214a40509041065a1dac777906f135a2eb4063840904360abc24e82bd0946091c7c68bb30ab2163422d85bd17c62d9c0018bee935b05c48378eef162a02842a284a304762da40818fda904718fc4ac472f962a02840b8832d0b3e0b0415781e9168602840b8904100720cc415e84a3029e1cba3a8c0a102e20e3c968455382e2154c1c780a1208200e419882bd0946053c5a3872f8082019c7a08ef30dc6208c055455381424b445fb452187da2ada0f5c49d092a07aa237c19d0aa5107e5b4842a82e311bc0b8841f175905c60b8846f175905c605081710a422c2a2b9c0a1094e127424a84a316651486023802b06662d34050814f164a0abc24a8b39135a2d3a0bec0f9264105c61998b4d0ed6199c33284950946053c0b88b1502fa2f545fc83b90ac214742a18bfd0a422fb4213840b17da127424a84f509d62a92290c49d056e14820bec17d175514861c98feb16a505f605082b7057a05f4218852104f203e408182748a43053c0be87510a862eec0a7817d0ea2150c2518495084e0ee45a68aa908162eba0bec3b906662d343b586670cca1254251814f1772158428e854302fa2e8c2908f23173d14865d1849509460e4c07f8b5f085e40020bec54f02fa06745dd8ba713961cbc19e417d8a9e15842fd85210cce198c2b9875d1d6e3c64000932b02f905c60b88b14935b019c7a2801f016639220b8cb4d0ed605c42a189ac8e5f3adc39749ad8bee17442cf849509462eac3038bbb077229c41c98aa7175d05c601585f70ba2167c5a680a1056e198c0a7875102e22eac3038ea107722ae44d685d915391cbe3ae872e9e47109c2058aa8954f109c2058aa697ef00ac05091ad168d25ce2d085a312e52fa6208881688df2eac5a680a10cce19940a78f2308de14e42ab851d001e41340b98be905820abc0f48bf7077220125fbc00f092a3cdc5a74be98cce19842ff85c4966f2fdc3ca8b3688df2ecc7918b4301421b7c5968b93006211bc1ae80a1033a2c545d3804117d13cde7398f449e472ee45a68bab07ae3c8c79c8bb70cce19849424f2381422c945a68bab0c0e0f5c3338665029e14e4791853907ae199c3308f370b8a2edc79cc3b90bee2a7279bc76b0af629ea791c80f0a392fa60318103073d11be2378baa96672fbc3ca8b3297c7198c5fb90051bbd11be050846f07722edc592c79516592c2e585879516492f4624e82b7179b03c4990446f969a02844a34003886a000c2374bc5972606745d34b9b893a0adc9904b7f8cc2198c3644b69806a41a25adc37716311dae3b58b14969b0284253849507961e541e44b1f86fa2c7a50fcb1d06f62c623b5c76b014200ac50f924f2082)))) (q (q (ReplayFast.packedGroup 6 0x99e0018b82807f2c543de8267007e2eca131c385163100fe1318267007e2efa0dbc6650cc21504161403f807e000c5c98b830a9e066c9988389070a149c2b88b15175e2eac3ae8f8d0dea2eec297810116c100fe01f87dd1fd62d0a01fcbb300062e0c2938b930336153c331893f152a15d40db875b0bde3c7401f8fed175900fe332803f065e3ebc219863f1e622ef2131c2630c422d0a131c2670fc62ee41318bad07ae29ea131c7e304c6069458a4263893a0adc13193208a7f14fc5bc47e39f2e1f765d987c986fe2eb23e0c389173d1ef624e82b701ee4c82310c6670cc6158c0fd85f28a4710242e74267801e2efc133855d034e265c2c68495094e199433381510a3a14dc1e486031f2e2ee45d687c1176e2eac1eb83b914d5099e5df82670ab6129c24a84a30c42148c7dc89971f12109c1e48baf176e2eac5dd83b90706102c53646218a4618847c1855b1f72265c307c495094e0f2415e82b704f62e4c5db8bbd17562dd41dc82571419099e13381031629148e0d88b1484cf2efc33386630f7a2efc1338bad0a4606c4331866105820adc0ff860f05361b2a3e3c7c70f9226dc2e989ba8f9317642eb8af08f8f2b2c4d785d5158d183e00784a3093a116c33386650cc615f42c08b1f0a3a1fdc3fe87f50f92176430745238b1a180c251849d08b62ebc2918bb906fa0f5c53a47bd8c062c6a133c49d094605ec3de826708ba2eb400787bd02f6099c2ac86670cca2e6c3e381b1051e2d6c32c853708ea147400683588f8f417c3e0c37717551ef633286630f4f156432840d1800619941578661057a14d406892428e8306d449946e7877224ba2e6c3fb08ea109a28cc2b90556090a28ac6610cc61b2a0eac15703a9143e625837f1899141e65883b9194d0cde05f90fa802f0c3406d828d20c1003e28785190a0e044c19b87c7169e11f454e84c113524afc328800f218613845a386e71cfa005c602400f801e04f43de450796be003a21fc4df0d290cce24a849d09f1003e00787ee823b0b5c08e4331860a3a82169c6b91e0902766a587eb033230c2045c2ff1ea5007608180f708c1005e41b87dd0c46205a007c7c70a2a141c5a7800f0d8e1b1427884ef002e171c55287c1176a2edc73e401785b62d3c00784ef09e21b1c00b859f02b239f415b81ab236a2d3c40081030a1e141c19983310b0e287c0f7401790262a948c08e7d0582301a007c09d097a130400e800f010a12fc283808b0a2a005c2e686090fc5005e00b801d21ae025c63b413b85363c2204ec09d02e22d3c5b68483257d027640784f909ba133c09d809d169e119c0458f070a1e146424184870ca21e9c19a86e705a620ea19ac2911e110b4e32f810f01160ccc19a8819103e1fec25a82d2866b197c087808b066612e440b87f9103a0b4e1af83f91c5610fc1ea87408277022c7838b4f0a1e141c00b800f0a32120c24386310b0e0b4c09d84e103de42a4031833485a70b4c41647e381163c1c2878519169e11f432885150a0e171c55287c11bbe4a74373479d82020ca2169cb25106d027608982d31cfa138426e873905ba022c783850f0a320c9c18186510dce005c00e809d19bd1b9e3f1883b0c7e207219ac33116450b4e16e82b7064d022e28a850f05a62fcc413808b153a0cd4363879c866b2fcc413808b169e120c4d492bf100a1b9c7a1883717e6209c5a78483011626a495f88050dce3d0c54e87f3066920165f98827169e121c3fc413b82762e8a373c08b17e6209c2608113169e0b4c19983310c061b9c1578a1f01fe392219ac33517e6209c5a784871012201219acbf3104e2d3c241808b13524afc26082d306660cd41988aa517ee0f2c30082331ad62c8c08180ff1396348c3ee408b97e6209c16983350662022c25e8aa5079616f491647f3935a2da43f949ad8d4a1fba045c2d317e6209c5b386c70a2a143c04590d724fe17ca045cb67001e007404582d317e6209c3638b4f065220c60818c0a90272cac73e82af0582000c0f14809901e0f643fc4801890e2d3a3f5cd81033636aa19bc337018225b45f847d9a55a0ca23e1c2911d291ee61588e5481a3034412147af891e119219bc331066e03045e447a382ae321a3cec7390be519c616d8e9287d319c489442d3a3e6198c53887c709be0b4c08a86e7171d0b4e3d789ad0976198c37389a510122a9426f8a9d0a32121c0f7879d06120b4c34c8c0905b60fa43d188310f862004409911f0fb10fa61f488048f3b1ee41f4879c8f731e8c3f581390f711ebe287850706660cc424385870f5e07ba404c5150a0e167c2e284bd02b226b23e3cbf3104d1f063e088310f8e16944044c81853641fa604c47d21123ea2603c00303c92c8e8858c58943f287c5914c0180060b0415781e497fb0c2435c8ec097f3083490c4bf7866a0cc42ff92d6971f2e047358b8e97eb16e48694bf387ca203a5f8c5070a3218cc5ce863097df133417590d317d31a045f44bed85d243125f4c5bb17b92f9697a8c4c97b71b0c5ecc5bb22612f5617581289793131c21747b185b21ec25c7c50f0a32195c3298b6f862a44da5b6c29706512ca616590f090230b4474390148fab139496447b1841a0a2c123479f841a0a2c181827082771f5473e8b2906622f640898115066e2d3c2138bf308161ec43cf813b10212ca63ea8e7d0662) (q (ReplayFast.packedGroup 6 0x20c40485170a12005400d85c725aa12f45c3809518ed2026006801b0106326a402c00d0036044c0418b2a9003054c0aa82db25da4b9c16247fd8b860ba497647a1860e0b7c7484147828e45843d047fb85b600340a9814f00362c3c97642a18efe1e0c38386db24660a8418d47f9897a432a3fbc0cd1ea11ea628b85091c9e0b9c2e292ec8f2f1ea42d187968feb003400d8083168248fa2bbcd290aee35b23f9c1130cc20bac74843d1801a006c04183d1010d1fbe15382708fd71fb43f1c6b1106916762d487e30d36123c24d8eb9055616723f1c2a705663ae4249859c88430cac21047dd8c92192a0afc05b02be06ca3e9c5e30d391f46197901a8f9f170c36447c988620cc23e0c3f507ca24023ded2eb07062ae4627420384064874197477b8022001c0424771860e222a3adc3111dbd003e188800e8e8314d475d473d8aea1a62371c2dd098242343718e488dfb1924321817c8dc74c7c2ee8f648d2b137c35f83090d31192e2718694801f138476f800f0261190626091268c73156430c817c8c43137c04d460f84aa09446c545ef9a76094c69743f780ba016400f436386fe0fdc39e83628bbb019c017800e8b2712fc27082eb1c9242348a58edf0262019c00745758abe3ae42c88186847714c4206823a8aa301341b645498cc60c54740453f89ba3fba291c033224a0d6c2a086828a3b164c03583b4801f003c72f44af801e4c3205cc00f0171107600792ba81cb003c0724415801e1b8a1ebc00f25250d860079086865f003c8c6432b801e192a161c00f16910b060078b34857b003c8814287801e1772075c00f01d5098e0078ed4849f003c8a14223801e454a10fc00f0ef506de0078f3e8357003c79941a1801e3c2a0c3c00f065505f6007851c803f003c00f40d19dca142c1da403f808e3f0a000c03f01a200040be8187043e113410f82b7057a09c414381a1036e06ac1c28bd6835706dc0d5824f056e0af41388bc50ad6000c3a041ab870a2e5a0d0c21f056e0af41388287178a15ac0d08b95174a2dcc12a81ab1621068610f82b7057a09c41438bc50ad6088c13181ab049e06845e341ab80060af41578245056e09c40d581b51245088e00182bd056e09c4143849d0262088c0dc8105083a000c15e82af048a198449589571266253412786231809088e00182bd055e091424a80ff1c92088c13ac86f026e237210fc003057a0abc795856b0a7e3e341228bc5036a24ac0d5c0ff0445061e0be80d10ad600fc00181b5007e03440d5817d962a0004068849d056e05f47cb87c882f7003c07c802d2059056e1fc814b896610520a0c02d06a90006291803f000619941578661057a0cbc1608663152a00040a0803f00061994157849d056e0af4251824513b6088c7cb877108b62a040ad82750295056e0788b148297280c31f8281178d00868188275031900060a08f9702822ebc00084a3094e000c24e849517120084160814b0c7a0b0a0a5c1410002128c001849d0cca198c3b88b8c8043000c2198435086e2e3437e8b708003003c01f80d10282148c16081510006199c33282af093a198c15e84a30a4e05ec2a08ffd0a3a090c2a485670aea116c3ae86f5000224944ee89d502b6061c01089c90c7e2daa000c00f01a2149c01f81410582199433381510a4605ec2a0851d0a9215d43af874b0eb63c743ae86f50cc2000c15e82af1ffa090c31c8409094612742b3845b0c3e2ebc331821f07ae154421a800112762a14541836108da052c0c184af260a268c3bb8785217d0f5e5e0821d16c9087e1eb8bc682f7003c01f80d10a4e05045d785230582054424e82b70bde05ec111854d1ece00dc3ad8f1d1fc2087c5978b77009e028c307801e843f087c5be80f1164d17be00182bd055e00fc12282c113b5148e5d782c101a200fc2f782670a462eaa307c06716a5148e5d3819f1f3a183c2938661163a2c9c5f08f6704361d7475b85230475183e0cf8fb117a22d822f7cf9702810b06068814107123e5c1bf8bde828303440a0864101a215ac01f8003028206e40d5cbc5127d050601f800301a206ac160814101e22f142fa860f17062e4c5b085270a9e455438b4141856e0abc19080030ad606d45e2849d057a09c409881410bde183e1c48bc28bdf1f04128838916f5050624e8495125a22cc0a084f512610b0615b803f000603442b581b5178a12745e6803f00060abc15e8243124a0b041114515a14611720d5c03f03562efa160c665092a198425186330b9e150421441eb8b9e3d7c214417b97ce087c5e040d1962a2ecc01f8bbf00060abc15b82bd064205ec12280d103d505ee5df803f176605ec07c85ee82f72efc01f82b7055e0c840f582b70cc22efc01f82af0642198c366817b0a6e00b4241835882f72efc15b803f055e0c8428a817b0ab21574307417b801e2efc01f8621056e0abc19085150c0a125425383c90c061ef433280030582079433382bd0a3a16040bd8271008a45641018f8b165905ee00786650cce181424a84a707921ef428e858102f6474c307c6050c1d1ef63e787d107b21f4a310c6650cc2086c921822301fe17be15b82af064207aa111c00304462e145c5822116b9088e794821f04462d8a297c5330a5d15c62ae81a923a514be30285c687af000c5c6821d16d50cbe7fe8541048618ca161c45b1501) (ReplayFast.packedGroup 6 0x8ee68987bb02a2053c623852f0d4e36346b181970a2214242c5877506ea0e741ca8dbf1b9e372411d85550e5a3c747f080f71a791eee3df81490f751efe3df87cb106520d617f8e668f9720d43f647bb8f761efc419882509821f2c1538e49107220ee0808ff0907305440a781b301fe3fc23e5c4e102a2053c0988f49236a03e40d947bb8f7e20cc41a87cb0f7520de26082a2906b022c3d4829b01160b6c9768151029e47b2419c7e30f7e1fb414d87bf0fc61fb4045814f0ff614442848151254d20be9788c25049114a62418528905b13847b748038a22054428d8155061a44dc06d88028fff03d474141f3838207ca3edc2850fb51f863f087ec8fd7142428d83d1017e18c43ff47e789c21f148ab43d185c602fc1e88ff888eb0fec23a845e8be71fac2f987e6865b0cb401a842c905710c497c482989921a0a394c2f70e52438a413c47b1ef520860288eca903f2cdc098481d8cea1bda40dc5130b91200602988009033468404b481785d6468a40ac2910ca920360f39041079904e649c8857027222da405c4e310151ea628b87a88a93139c2a4434380460d0a19ec3830679202e071927a9003000c821459d8d6a167231cc1550c711fce2ff92b48a7f11d429f45938fe6164a191c2db06451f4e18987d28b9b12ec2e647f58d5248d22d8c4c924ad136e29a8f608257136c095451d877e14720e3c5b1038d1fc616f911c85f30b3417c47e989aa42e20b4c0c302d102e617180b88f33139c3cc422b800608aa3efc29923751a6627186fd0d311cf61818b9085a7138c16f83090d721cf416946818d6a1a023ebd19d1f951f2e09e87ec82a7054c0aa866306120b123dbc3130589182630487ec8f67121c7a447a584164a6a3d0c48709f51a9e0a888151b1a066c6ec460f9002022a28bc01b101a145c3d287f31d4e1a9c34f87e90f421ecc18a860e8f67203428b87aa8f430bac2668be88d4f145c3f687a50fe6145c40687ab02920c441868315134e1f5c3e587df10520b1c13f8f1f0e4a1e1435345eb84fe082c11445178036145c2f587fb011517ae361930b05be13345ec91728a2f20343d087b30fe6145c09f83f50f6d145e18292830a2e144418485eb0a12146c3e588211052175466d47e9a1a61fd2353c80b217e1f2a307d2990d4e183c3f446a78d661a9c3f8480f82a2053c6438c8903323242406c01b097e1e94175880d21ca1b043408bdc901b20ac1f3880c8ffb11f48e347b38f66054c0a782df03c6022a3d2c7fd0f7604dc3d247fd8ffa1e8608a86610f411ff63f187ec8f67003400d80830ffa02123d5c80f0f5605243d9480f827e04f43f3480981ee040c22f4805a5da265c40248038ca209ea3f0c7e110711ffe0aa814f1f9d1f8e0a187a48fc31a9441a47cd8976120c7a447c589be42f23cbc47b09f51b4e29484bb215d18d626e845e89a31344344460f8d5620ca304c8350d5e20aa2f9c7e31049129e858860317010a562668bd48117022c14b851b052a0c2418185110ca6129c0458305054e05440aa814f048617cc3df92d301e217be304860f0bde34c2307c2570c1e3602304cdb30c1e34ea2f9c1510f9a05e46c58d8104aa34bc0788c2c8b8f20d431a8824894f129c14a452f82a2053c6b1931b1b69129e18187e087b7055c6af42ef8d422cf2045c29501160c1c3dd408b852a0c1400a801b060e024c04585090a36337409b863707821e9215ac5d922310abe24184fa8117187c0458171052a0c1c3dd813f1049022e14a87c501164b5441a808b06120c0c18283070f7604443f082d50cba204c30f82ef0fb620e43e6820b03821b4c15786ef0c6a209415a82fb10350ad626182b7056a0fec2e684dd0775022e1848303060a0c1c1ed882b106a0b543dd87e102221f6c41c87cd04161a8426d808a87b70c1c1848303060a20d43dd84a7104a1f841ed8838894f145c28886c70be618221edc3090c6a0b5418281110fb61f340e082af8cba0bbc10587210f2242fc40642958f2e198415783270642145c14a852f100a0a6c3df42958f2e198414a85090a3618cc15783270b8e2eec40988250d3e0004253849521ee200c1ed880c8c6b1a8c41c45c78f2e0abc19387c5052a142428d87970cc218cc25384950a2e1a7c36380010b8e18d43ff83c9068a204c5dd46358a12146c3308633093a12545ff863510250a5672b8797055e0c8414a85110a12162c3cb849d0cc6128c28d828b0ca62ef441c87e10c7e206c8c28b14852b0a544048796852b0a5492e48098f7e20160a8814f17662e0c0cd8b928f2f1e5c0a9815505be20123cbc817101e206416e82d901fa142428d81030c662024409879708592026284851b0c66003400d8083193d1e5e40c880f063e205c16e8809053614443ba81030b3e183427d882b104a05143cb481982a60554402c8050589203e3e2880f0641201e28885090b111ffe3ff882f0b4a201a3ffc5a70b461ffa407c80905ba20d42d1882b1e12203a40bc809102e206416c881d0a12146c3198c42903b311c335883490330c9c40bc15302aa205c58982c4902f0c7c16c81510a36053c40b809d2486053c0a88c43013a4b4c28885090b161624784882509d630ec2428813906a204c3ed4817863e4b4c3df4815829e358a409c623102920260ac8e9105ba2024407c825028a1e92404c00d0036))) (q (q (ReplayFast.packedGroup 6 0x13047278127146a04f4906890a946b29541f78a34950b03140844a7194e227a2541caed0292295a4dbc2f7136d1c561738714935f26bc5764981901e3ad23b6c9b9155e1db44c04a759d2e40523edc0750fb529c63118ae08bdb143428985ed216129b605f810892df16842d1896e94d702f403d932294430bdc1788a209483199477b4a1f82ba3942007c4c1001d27763528af493ab0fcc1f38a7493971abc57749c98d4a1abc57845ad869610b212fc30505b6070c12f8e9484bb167c0ac853305b60c8c0e18ed1066216b40d3855d22f6007c332825c82d70c4408a85bd05c2070c0b5905122d6300403f821f1cee080a4ddcaef0d422bd232bc39f0aca3e0230cc3e7148109a60e18311022a198c27387d30bc646fc1628ea10c3209a432b49b785e626ea336c2450cd926b61f289ac935f0f94564497f92fe26dc578906b158d26b61fa8ac6934744b40c6804f1af11d6e188875b0262034c12240e589824234724802f061a03940338ede930747a47fc806704d924fe181828f20fd24ee2668bda926312f45c3492f8d7a260a196c16d21420cb2496c6c70e7124961a3913c9073159441c469b8c3a007a33dc4e3054e0ab434d914f083918ae27183fb098a198433d8eb90c560a9c156841d229a1a6a491c54106a5222e26281470cf520e67658373009a2cfa30ec4010c3916762ed859c88cb42c41fd84e7167e119422f48338c9a1f4a412c05b0b32015c00d413589ca03ac09a47dd9cfe17aa2d4c5590a6a162214fc2eb0fba0a7c2d4829490270384753880f80ee01f400d43618d1a0d8229ac5350a66205a197cf87203603647e5887d065e3d62403c125054e44da2aacb3f0aaa01340378245012d201613f88109007019c08391b7004e006a3fdc1c110691fb626383fb0fd91f7601b8ffd21e6205a2d4d125102d11de35a90d31e8616a40a385df0fb9119623284771fd51fb623b842a8fd70c2435e8ec28fc71f4c36847e184da04b23edc26d0951148e18882450259109617584cd0a460a5401b842506b614f440b4463808e4bcc23144a9860e12a480447d19f0e3a9c4b6841520351f2e35f84fa8f7f12fc36284f68f77137487e47aba3be161a3ccd01b1fd61e6223ac4dd08e91ea60c3801b069e10a23cdc0330be11dd61b5836d0a02001c1ab472d86ae173237ec6bb0c811b8e22e85650499003e17386e900ea392403d800e8d5712fc36084f68d4f00241ab46a388f6209c27d8699897e1b2a34bc48721dd19fe106828d1f4118c627084c109f1183e03b807d008e006a2f9c64d08c117761d881868b3716845e945758d7e13da2aac4e521a914be16c8f3482c305842c081bc8a37482428d86b10d562c2228dd20914ce1a8c53445178b761ad486943ff868a121426180c1198a171c6ba83ff07fa055403b83d70af60ea2288c2eb099a4a42284c9eb15c6188c57e40e589c2039409844af85d64b8a12bc257087a365a093c2e7024d1086259828105a7082c2cd400d801a0b4a20ec00d0d31105600685dc87ef003421043d7801a0fda1e8c00d0df90d860068574801f0034007432f801a1f42195c00d0dc505ee006817a8583003425740b9801a02e215ec00d22190a1e006841c81cb0034072426d801a1052131c00d07ad093e0068360848b0034197423b801a0caa111c00d0579087e0068286834300348b740eb801a03aa0c3c00d04c505f6006824e82ab00341114153801a0b020a8c00d043d053e0068696828f00340d0408b801a061a00fc00d02f9006e006801e802b09b433f400d82a21eec0a78147013a065c00680150a36145c0459243003630d46aa8d811b6240f481d8063073a1efc6d283751b521554205879b0e5a3c747f08d3101e210b4409401b80361f6c3dd408b8116006c17083d08117022c00d81510f76053c0a3809d0a36145c92187e3024a1a9a045c14f028e142428d81550486091406385170c61006e00d87ed02a21eec0a78147013a054c04582db0f521814976401b828e006c0a887bb029e02740cb85110a121fb43fd858880371eec006801b0106203a0a3c14704761f8c1e889a71dae1faa1e8c3d10fc508ee11d87ec828f051c11dc1530f76065c288808b05b6201411d4147828e1fb211dc153063a183a0a3c1530f76065c288850902a2146c0a78317047647d44038997053a14bc0a386331886204c06087e2828f054c284851b0d821ad44018147018218dc40b45c7a32a1284882452f829e054411d87bb032e47d428885090b16146c3f1896d0c66310c40984c7090a3ddc61d849909d613d441244a9891e04c211dc51702060c5c0a987bb032e0a7411d86d10d961f8c157c4df098213d211dc0f701fa0c5c0a9823b0d763e1c3d5423b862e054c28881510a36055436687e309823924153827b054619420a9c5170f76142428d85f301160b6c976859f0952054c11d8329052e171c319852f18860abc409452f820613ea11dc7bb0a5e311c07e823a8c1313047ea45f38be6182408080fd0eea311a2f9c7bb0a5e05443dd814f013a065c28885090be61e842c547bf8f7605440a78d591b0a06646d346a790261a9c6af460984761efc2f987e10c121eec0a7815123ea027408190ee8f7f08ec3df87bb032e144428485f3090e162a3dfc23b0eeb17cc3f087ed09be2cc43f146a78f7605446c481991b61) (ReplayFast.packedGroup 6 0x1ca635487288fcf0c543f3474780461d1a356c6b50d5908f611e8ac890270a5c536433785320cda400c0d7102514be181852e829b05348634463871e118a1a1cf5b10010b26296834284573a540e18305260e0b6c11542a185920a825bccc0121c1080e18882028513067c1444b7785d216ec34142f585e60bdc17a88d881d703ac0984a458baa29121d9c3b325ed0a560ba803500620a525b0c1c316c2462a5bac55b08b528763458a1c96e714d42c34b7189860d34214405f80be2dae1a383a296d32b544e185d916092d265a4846096bb2d742c44b678b02007a5b2ce990abe3e8a5b1c29b03752d860b9860103c92b360e182db15991f3e2de87ce82b30564595859f230108ae11581e296bf2f3c8e685f381c617ca560c66315812d761b3855908c12d6e2478fa696a70ae405581b6969f138c8e4458f8a0a163a5a4c4010ca52d1e016802908512d16021804721a9106e762841a96870da402a4b1b9f2e428c13b441b883606ec58d81b2968307ac2154b3f87ca0fd456a4acd9d662b340f241358032002c9408134966f49440f444a3858a128c345845e966b00b49804b31a0ce116a597c1c305b6437c75947c98a0240aa252c4a509451ace7f587c88c37070c8fc80630056475a0f3d09d03cd128e251861b0589049e0e281268d63160494346ad8b3a0f4400f85df0c9505360a686b30d622c0a0a6ca610d5a299a01dd12b044500160a6803b00092cb62b28559074d2c9e1fd845b00a23e4a592c55b08c12c8e1f289e2963f193413b483389c620ca548ca91122d2c7625092d88dc7037427286e31ef12c6e29c858694f30f941f883f514f12b360188f44901b01fc566880c963300b47b64b15805a00dc08347b78cc6070c3db4b1185ce01ec0db80bd02512c3e28085050a06086478b4aed81c2035c57645af8b5e41c440b45978b2e01bc1da4af586d20e92578c9d314ce188c5274aef8c0242c2576c07b1d4d2b86570907a95d7124482947eda2923d7c3f64ae1a1d64692565d04107490f3e1e58b45079d14861fa85209593000c8e74aa387ca2a8a563c07515070384541407b80ea01ea562c0e108ba011c0834aa387da2a8a285c3b50a26142c3294ab99e86205c2dd86ce955f0acc8f581b681cf13941888e5d0262039c1224a3387ca0fb45194aad88fe46ca552c3e507da2a7a50dc0e121b925be09f814512de286c4244a9d9d1e477c4cb47c1827e1f02548c9090c4623724f4c13f1c9e27a2541c0d70035295e03a81e2946b035c059810893fb07144fe4a218f7229da4f4c9e911f5277623f89dc943b06dc1624a1b827e393c4b788fb12de27a609f83df1205277600d83d7152127560a489cb827e23ba4b7ce4d12dd049e03a80730926049a4b7c96f1393052472789b994720f7c52349af87de28e219bc2e7066d07c62ec81f1217d25be7268f468c33046c07286c5135d177608d896f01ca25b42ee86190f3b1e7427d47a7842a1e9a4dbd17300d20b144d6c0a52106205c40dc505103525be08d80e50d8a177430c482d9d3a420a30cc90b027e2bb210fc21f03fd177630c80e50656177230cc11b099a0394804830705be4c2c3618bdb095e0c9619280f31af117764d689b915d503964db86191506046c75385dd00ee03943e3c6c117dd039608d85dd1506164c17580e50fa2195427087c70136378450e896e8bbb046c54185dd0b261f4441684af0f8e26ee04d8cda8bbb186408d8a830b261f4487282e901ca026c3e38e4f0caa37844e5896e89030d1424083a08b270c442c945119e86205c30085108b8f464c8ca85c725fa17720e3c1c7003d01ee03d801a93730f9c562496f95e23a8c50d481f8622070c1738715100a148c122826d23de3972402c0d30166207a114ce7f0451046e08d8af28c8314147fa432f808603ba08dca35065e26bc08d89311441046e57789af09c2287408d45ada36a0ca208dc641023616b404485cb139225bc64d45ad95de26bc197880505b6070c890867113764c7c74a80f3060a138495691b51eca023c13689d50b5a26e24ddd097248126e6538897f8b9e310a402c641135e0cbc4ee8805126227a2402c64113d226bc4ee832f09c220144dd89b912fe287652a89d4937326bc19789dd100a138452a90c31eca19c457a8aef137217542c6912d143a253c54081790ada026c6cf4a55890e43f24eec9dd144228d64f48640944326bc19786c70c82046c183926917d644bc0448a9c93d304dc48549dd95de272e1f78aae8c8326bc1978641113e24b457783e715912016183893109c23c1c8c186948c8326bc1978641113e26bc19783c1135229c43ffc5cf21d11906195889e865f295c0a18a57135e0cbc32087ff13ba430c510889f218613044d48f49090620124e4caad07be2b1a320c641136f1ffc52b464194ae050c160864110fa227a320caaf07be2b22197ca570286295c19789af0c82227c3ff89a9136e138486189c913ba20164f48ae1100a28724e4c1251f961db6153919c8c8326bc44f86bb0c821db43ffc13d12151db626f83151f0e46743ff476b8ed63d12197c32f0c33295c0a1889e865f0cbc30c89c914aa1a8452c4619865e1b2c04d87c71bc50cbe19789cb14ad0cbe4d78a350c3204f448584df13520c547c391eb01a61db4407832f153b173c5388c9e8c33186452a4a3589be)) (q (ReplayFast.packedGroup 6 0x10b22f3c14709930224605408d87e20232261c1470a410fc63368147247a14821f2d01b0cd90f262348147090a4b121a2c7e31815051e234866d09ce0c541a281471546406a1a2cfcb015646720a3c66d062a139c23489d5028e0fc41f284c3112a29ec1a285c70b6a132432b8f6123be0f22264caef1701130e2428a7a839f488c34581ce811b2754176866d09d21b44046442f81b6491a0a3c66d062a139c23489d5085e29e41a28485028e20e432b83a1203601740308f6323c216fc1e6442f8b721322127c4c309560ec43d4414797021ad4858831509ce3e1c8cd80d3028e455c39b82191549051e5c090b109860b042f385e5018a0d3c0a3824f085e19e458e4aa3954611e41fd84e501ba117426186e3009a025c1a29062954711e41fd84e501ba11741888f110dc601340478aa28cdb11a45ff83c10cda2f9a56cc1310fef082c13f87f68cdb11a45ff83c1015619b40a48a688b8f12142e34aa58762198408a8e5d233a01b47cd8ef49547061c88249ad8a4602dc08442598502096230ac2c7180911a62748bff08d20f3c5f3892f0a410f3e7c380d3062a139c8f58b6f0fa2198c08a84cb015640644078bc70956400c399911b01ea03c45c090b10da2180c1d383ce88d311a41f28ac28a230f7c561426381560c4408a866112da133413182eb016645cc0e482c50c2a14444d64469954a2a8c5ff80ab167e2b645ff80ab15a6132c55185dd08d20fe43369009015a052c1f28ada95b32ffc56c8aa2967f3934336c1490cd92b6605581490cda4c2c59f466d948e267c8358966815721f405580d30cda09b2055c3110a4604c40598805093202aa551caa302922b647268a6895b305245ff84cb0bba4b6c1fc8ad315b2302480480ad17ed2b661fa83e515b24c2c5254c0987ca292a603c2932191301613f8bb8938327044564bff828a24da5fbc14b1611056e234815a97e7030c02e810c93ab086c56989d497cf05245194bd58d9a37a25e9c13117a62f524eacbe713a9080e0828773040600ac1244be7a3ba04fc5f34bf1827e24525cac2e305322e540019032972b0a64171820d0b322e548fb91c100352fa6030810a97cf0f944814be5806643aa5eec43117ba064a5f0c20d23ee02d45cac11917292f7e96b8b5b1fcd1f8e07c8f868e8f139c3f18b8085930b2475e874697bb159c2304bd99c8a17a21e4c4c326264c5c1e483fd02a92f5e7718fde97ab04b40988f6321e92f4e87a803316b52f46188921502592f36027819293eb27d49084787899a1e1c40b451982c648c428c4bc983f646f48bd4b49969211725e3c0511759196e28285010cb524560a2884887d30fa42ec85d712290fa61f489069203105408543e98baa240216ac5a305aa0fa23fdc5d50ff52f16286924897870b7c7494b898f121de45c489de964718fc4e744a981ee03f42544ad395a62c8a5e0c14510dd2efe04e80b125992ef60259132975b20e480f90b0912b051444a4a458bb22912569c149028a477444090391465270631f88749363175c525493d9f762b7244ac3f507ca225249bc3e5112d236e0138f62918b482c7aa47278d9a38320fcd03925d23fe2046c1150cc60c540468b81203607e47c3470f8d3e46c428d41d384160b3439381d30e1e089a3d4c4c30f511c6e23c87ac83a7197439287270e361de40e9488b81aa49aa0cdc19b18551a0e3418c628fdf0aa480840ab855202aa005c00b000e03ba0b7c50102dd1da617682c483f307e449b419b98d2066c61946918d221da40cf81991b391da66bd819d1aa11a466ff8d6503363642341c3830712314a1fbc03706ad0a1e462828711b509c661083f6804300841384627898a1a0a0ecca8303b116c63618b6c8b3b0b340e086268b2f045435a83d109ce2e04046901b0bbe165c5de455f85521fba109c213016e439a264c6b50b3a2e04046855f11150fde5f2893c84771ad42ce83f704750eee23f8bb486c30d8456989c086c317544d8428782ae22d2127c5b1099219842f285e706c2093c143814707fa1da43488829085e0aec1dd47e9862e1ab65d689ea852b0bac2669111052918ae37191388c4f17643f445b3861a30ba1e8c59d0d6a18ac356841d07a2189c7ee423b8b3a1ad444581470b6608ec0be4bbd8b3a1984262916305792eee2d98636975f0a345d74bb985ee39d25dbc5d51bc52ed614c8e469767142476e4baf841a48aa5d6ccfd12a11bbe37782fa816b02d4061801a97571334739910721a642047a1462b88f20fec3154ba788f23fba11dc23b205d1d665d4875905f52e968f3910887d317541f440eb89ca03aa5d1c6c724d10dae15581c922e50806100836a973f3b440e892ab165d1a0e174868305ca4902100c5510ac23e5c1004b9b8752156c1d043f78a02177c1fb49f58392006a4f9c9f506be27ca5cbc4e7062a466480d4b95839222a25c9d2dd13f52e3e3c2899f14d242fc5234b8d91ae176448148339e1a20cc3684aa187ca2a82315c4c522a218aa531c5a514c5231e46385a712252e2e0c081b891530c2c79a45e18bc222a25c4c9ef221225725c2ca97116d2e0e45b81571191229e2d288a696fb13340064b7b8d7a3c32564cfd1123123662d085a5119522a62bd860a90cb225443285d91151234646885d311b112de35084b694db045c889425d8c0a097212bc43904ad) (ReplayFast.packedGroup 6 0x2d4417c471d8c12446450a83e7144d1c460ad82810d3e029413584c31c9e135458187fb1315130e26584c320111bbe50783df142918262ea85d915ad09ae140815b04d6148655d83df15b509ae85986c5013209aa28bc06d15c50a0605289b9050213b453385118d822fd2276c06d14b50a063428a61133e175404c89ba82db0fcc0f740a5814a05b41408b09099640240a284c38d8a1e72140c2dd21b20a020b6c16d14cd0ec657887fe82db01b405282eb02da297c84680770f8e268453280990136179c66d416d80da269452d40a582da02941408b08814b029434f83b102d912c61ef8abc876302644b6826b8652097e07e8c1482db299c0b6826b04be05b61d8815b134a292a0adc06d25310296036815b09a6026427682dd078202940b682811602246c55f8ae90d8e04441d684b107f22d64844871d0dde28b2140d0a7029105b60b68abf07ba2c1a0b6c06d214e0f7c55a40a585ba026410d843302261984753896d229602cc14086c315f224ec7a190d3211205b491781dd014a03bc162830919a6332428880cf098514464b0815712690a0604c82810a221b14670451180da0f9c57d4281a1b60a02276ca67076209ae135860907be28f21d8c26b134a28f41ee8a6484d701b490f415b82b609ac12f83b115be01b48538ad087630b7421981130cc23a9c4b6914b0d8612bc977922f010e3d0c844806901de02941628309120e285c0678cc884bf292c304825e84d709ac585893b15bd09ae524806d21ca145c52f415b82b609ac10d83b115be01b42e583c1214e25c42e78509197e3d5c67c43b18782086c14087f102890a0635c8baa84d7056c140826b14a2172c51d89691f960ec47ab8cd884d701b48838a4d04d6294a140c15b0436102414085cb147625a41d88af10b9e3772140ca4b04be09ae35b8baa84bf01b4521415b80da02640ad825f15a2429c56f425fa1b62b720adc06d1486292452586b719c105260368afc828b2bfc036c149028a01b2053c2810f4901b649b826b09da097c334806d12de046c0538ed70e2a393c38885210ce22b4c3be80ad02b623cc28889ab12862aac5058a990f53176412c477d8fb64c8a388c4ed13d201b2135c88109da09ac036425f84be1c44455825f09da01b43be81cf8d86073a3bec25f11021c463be84ed00da393c388477d89da01b449d826a84bf097c2d8c8a507ce225a217ca45085d073e2d881ce8a4313b440f806c84bf097c2904769950a26b22e2c1130b89179631f88e08b8b02fc1469033000622a2217c99d0ba6266a12fc4ed1c9e01b20c2c293111601ec06f8184814f1df405389c904bd09ae7278a3284bf029c7a3413f83860c4c2f181d0814f10bc890877d014e10bc09f881f1781029e21787690612198c10d813f022a2ff47c3901b0efa0b6c74a87b704be09ac05390b1048a2c3c07b881f0bca1ea42e28acc8f5301fc605479383862e7a217c13f15a6086c3be82db0ed20c241f6d19b1f0e034c27391eb203604543318b9724160b1450e85ed085d04fe3be8bf11c9e1da409f83ec8efb13b4036476989da2c2c03647478aba09da0e7d26721520acc0e7470d8e1a42d239bc9c1113d0fd608a82e723d61c544028a1c87db0fd41f688f88e230fb455041239ee6424c091470f8cbe19745844681a27e3e2233cca83140a006a336c2a90f25130e46681571175104e2618a68825b0db4845804d02590fa6136812e867702bc19d841321590f961f483e511a9179e52289b08b2f1a3422f4555858e44022a9c5010a063d720f4d25303d109661058258826b04d43d442d58d420b52275c28d17c113a60cb8bbe829b1c3c0a644d18d522eda169c4b305a5130e2198b92844f0b1c1134469817e2e52232cbc9225909762ff825c885b0c4c54e43c9898e1fb20e7c2e924f10056332801480db04fc1e4806d078211920c6c3d71cca006a0a3c479021901b609f806d119204fc0a3806d13aa0634261842d08d213a431190150eee1df43c28711027e0f2416e806d11e6238456482fd039e134445b8871171913a609f891687cb0fa4468418d879201b416f84c30d864c2c2168ea715f21ce4844922f031a04fc4ea829511ba2e0c45b88d707ca2382261c06d0f8111a609f88dc88cb01b448a442d80da2fc21fed093016204321f8c90102190f960bc8d528793052403689ca8763169c53141cf859a055c0e7434f81c639c2178c62315750bb63ee822785e24c220ecc4e3044e198c0898479234a41ec778834f1ebe0ec40ec424f85262e2a11dc9e3202a2b0a113c2eb0d01084e5d4861f2175073e1408226830f0a9c931414780da242206ac0d5042504d608c824e811b154c47a406d828e19b4234806d0782022426183c90d7a13ac65b406d8cda0c542738469011a1f5c04683c90cda0c54273866308d204544ea81872036037440583fb08ba04d49058465009a15543458097158201b42628768830f19b48cd89d5028e19b40c382ed011a0f949408521258a0f2418a84e70cc604543b281cf170242c42ef86031fbe3e041d38ea9255a018404e884e830f051c33684690a4208ec2cb408d879219b4273846913aa13a40469107100e131c0608e6b05823f2c019842d08520ff47758746811b19b45b7866d011a139c3e983e5012211a4047818707e227541e485e723360b048b1802d1ec2))))) (q (q (q (ReplayFast.packedGroup 6 0x8a621986550b9e2bc42098da31a8e38bc21b8e3b090e04044f982511c1101be12c806e838301b44df82090cd202942198229062e070428d86cd04ae19540eb8de884af0c5c33486cd0a3644ec12b8fcb1eb20104623425780da0c5c33486cd0a36086c5d941c180da08a41048669014a086c331919b09ce0c5412b869f170246741fa8fcb130a0f3c28481c11ed5095e03683170436466c932831509ce0bcc40887d70a2d08a603682090cd2029410d843304ae08a434f851b23560f0440a82910952173c28481d718e108a6036820904ae19a410d843304520f042e7850911e60d92114c06d0452297a12bc06d02b602944978a5a8413082412b89c484b33e1c13d901a84af029412b832b218608243e884b7133e0b1c4e38999138609fc3548bb884af01b44df8209814a0824861825905da095c318869f04b72c2430a8a2884af029486184330caa138410d896d220e3a9c8a584b70166095c7278a55101e01dc14a829f01b20fa4025804d0082096c2f781b30b1a30e4501425b907625b212bc0a512da02cc25b8ea7220e0bac33084c109c210cc0898257095e45cc7ff806b09561e1c40d840684af25b4059914b1d4e441c33084c12186138410d84330226054c2d7807501b2026c1da83e90956012c02684070c263d0c34f82570c2a28941f38a1284af0bcc21986551456082c13f85ef044e040439282610e26095c12d84371b8d095e49e82571a6d12de3608630864b3c540be42ed814a0824861832b04b2104c219865509c2299c4b68ea722960c94059807705da203a192c0a5218610cc32a832b08260c942578cde864b3a9c8a590c308661954195841309c2054c03a82ed87d201046224259841202947c3901b04b209ee37e87e701ea019c7414259814a0824219806f9f0e034c18a901b0cc613042708113233a455c7e5806f0956446c2f68406845308a49018964845301b47279220841301b4052832504b22bf4052815b043610cc26682eb220e082434f8bf517da3d0c8b69071227e44ec04581d719bd082603680a5062e056c163821b086609ec10481d724ca3c7c3928785028a1354343420992da02b4753910705d61984163821b02260c3406d913b23c6012c25785b923fe1d5c30f913f1a4e1dcc1628277041209f4114427b80da25b40569107099a056c163821b08662ddc30f913f05da1dcc511806d02b613345bb861f22963a9c03a826d12da02cc03d80ad058e086c1868bbd030a09ec3f48209045308a478f432580da02940ad83250d3e2bf4036821b0226133417591071d4e2fd45f78f4321a601a489f817d002a0c1c910432580da12dc57e806d09a20c949859204864b25b417584cd22da13b418386c30649134603684cd1c9e2f6c91044b780da1f444978a5c85eb3a9c17584cd022626da12cc06d0fa22bf20b6c69f0c6102960b680a5096e096448c88d70d4a0bd44848ed7119241ac48142f584b212dc48c84d5014a05b435282f5202a1ddc3c28b8d0d1112de25b84c11faa096448883e7120512de036890d04b304f40b6c259096e05b485986c70eaa3c2212cc4b702da0294334821b04b202644dc84c389061bf426080c107fe43f424c8b711eee07ac0228633082614346798c1b06de07bc1be8cee808b3f2c09280c101aa203c06f8107008a1fba25bc16d09da01b41e0821b014a19a41d8c5cf0a1223cc21987eb06cb19540eb8de485df01b44df41d780da48ea0b6c16d13860f9c4d9416d82b605b4177891106ca429c1e080a5123213540eb890886cb244472780a505a20d9426a84b711f50d96853891885df23bc0b6c15b05de02940b68365214e0b74582898907621a7c8448a25056a2b521d8d06b15a90d96052816d214e0f0426b81d715ce1754350883503820f9c4ba41d78c4612cc1b281d713190d960e0836482db393c0b682ff956e06361ef8ad482db423c03a8e4f216602cc05e90a70782135c16882ff0762175425b911902da282c243829103190ec685383c115cd0bfe26b81d707de2af2177c15b0982029433482a504b30294334821b0761081672789ae83af0bbc3508a74814b09640eb8205014a144409e82cd92060f7c47d428180da23aa135c13d122d08161028259922e04f40524205814a081409e88d6840b133405281d7027a0964102891109a2188427c4205827a25b405982eb211a086c34f8615122223842db87910db6155445b826b052a08141f7880f11f509ae72783ef11f5096605281d7027a269448c41d780da23ac052c0a5050209ac0eb89c5014a0a0413581d705ba0524363809921120b3447189050bb2096409d88b8859b0b74363908905fe197c08882cd14520ad410582fb156225e2166c2dd0d8e422485986850866393c32a8f0901e60be437741d785ba10cc266930b1d4e25b43618af9127602b405990d3211245b4917859f01de075c16688cf1162089445e42cd88661a1432a82f913260f7c4ca41d792da0b7436190891d4e434c57c930b127648bc059843301de167c2618609059a07040eb87030e1221ac4814609918622fc3d488ae89870b74361908908661a1432a90d30b3e1334985893b22da0be44af82cd0382075c381870910d6284a17cc0cf0c7e331a135c28104d6056c26189c5014a0a04135815b0986393c16e86850e22422404c809b0c121c7448988cb11c6) (q (ReplayFast.packedGroup 6 0x25320c2c06f1c9e3a5413e87a502a728941f78a0c825728ac573842112b1029e48b89571452029c58440bd91e60052024c98912fa40543bb878521c625da022d0b3060a1b143aa9114802b0ad403780bd0f8a0054022813d009204ac0c284e101560c4409887f704ad04ae515891904fe207c055898d04f62af2024c7c5009204ac48b8a2909c20c4456c412b8b260612024cb090b262462022c01500de0ad405e87c513f629a402288ef103e02ac131896714722e94533404580de1f14534875913f5005603782b5017a1f14861830b002a0124095813d123213540a9901512123b5c02288c9221223ea0a9c7c512320bdc16387770f061e1436d86890d0e174431e831b04fa0a145c2412ba18609aa022c48301821304022404980de0ad405e830b002a430c09580c1090603547e58a4707be012451c412ba18623bc08887c514d20c0426a870f14ce293c1fc84b3202a1ddc3c2871f0d120f5452340498986203c0248802808b43f402284991d9d0056260811305d6441c87285110d820dac00a8f431776434a05ec2b5017a054c09586690d960814318818a840b054c09586690d9602f415a89fb14d22ea43c4878f0ef21bc480a8a4f17d60bec477412b82a602f415a812b04b601bc2c9818b827a24640c2c61511c104ae0a980bd056a01bc53389fb14d2164c5d488ef0f1e033c378812a82a70ad426089a5054a0ad44d280bd00de054c0c2813d03162864484827f103e02ac4be827b1551062e80a87830db6062c055822704ad062e11388e0830b0ad405e89a502a601bc52790150eee061447780ab1371061637682fb13f5054e0378a67027a245c0558520817b0ad403790c3017a06140a9818b027a244448c8909202a1ddc3c287f51205062e53083e7148d061618590c30982441c0608483024a3f2c36582ab09ee12642148f770a8218cc74e81d082a7062c16380bd056a430c0378433040a244448c89171d4e054c14a8185040d054e861891912220b1c0a98207916e0a143948902840b04f40c5c2b50982062c88382a4831702f403782b5098210cc5338a6112da452c75380b3040a259c14a81851272055c95e824f101e062c06f82071a4a040407e90130b5247d2127c2eb22da332a103c30b23ee4adc15c82151e620b0a0c2c06f086616641498185101e015c8fb92b70f4e093a0c2c06f030216644b682eb0cc20c2c2608433022645b41b59173084a2eac1038a4100d63cc420384ab180e115c27780f11d360e84803824e82a70c2c93a8f4d030902f615a82af07560ad486180bd024704f448840bd856a0ec41d589a50b9e054c86184c107b604f44848623017a048c5c18d5e817b430c2d184df0cc601bc18584c10866044c0c0829307d212ac05e82a9055609cc8fb8ee7040e1a3427c43db827a23220a9c4df0cc601bc18590c3098210cc08982e70386054c3748e4f1482004c20384ab1dfe07421d5c2b5055e0ad486188ef09ae044453083b10cba137c4d28663098201bc21981130b9e293c578820507f212cc80a89670eee1c7c1d584ab07d2048c1ed893887d316640c082930c8a101a05ec4c1211a392403580bd010e20941df8c6e87630ad44d290c304d60ad44d28a66855f120c15742b580da0ad4037815b246e0f041d843cf8c4612cc11442f596fe1b2417a896c864b004c796921085ab01b44a841c180da070447b41d385a20c6c594848b03a50ad6036806f054202ac95942a180da2acc1ef8ace84f7169c150910884b301b44c241f3984e46b4667416d899a044c7a190d3227e147419240a580da2432037c0a502da26a44c7816d13520294037832b05ba429c0f988dd13e209644f686c713c6422415a89ce84b30f044f284b307de0b544ef8e4f12b907ce0b6806f214e0cac4d480a503e623744f889cf056a278a0f9c9a90ce627ba037c16d13520294219827b00de07cc12c915d13e20f3c4ae906b13c507ce219816d04f6029403789a904b227c44f784d5096e27b43548b3d0f1a1c2c1e781f312b90f3e4d48e4f13be0f7c4f1427b82da029413d816d13520294179c13d11b909ee4d489d284b305b44d480a513a508a68f3866e83830f7c47f416d814a0704114830702d908a621980a5038208a413d865503ae096433482ed8a362f52165c2cb177109ee0e0901b1f0e09ec81c8ff91306231213dc06d014a27aa12cc06d014a0962114c06d1cd6123c73989ea83830294114820902960704036829706521a7c486806d14461d6457f4259a386052a114c8f3041301b495941c1814a0a04276830902db39540a5c06d13d5036603692b8814b052c06c81c1014a08a406089b48297082406c81c1014a430c219806f02da40543bb89c723ca266206cc14b01b210cc0528209038201bc86182590452030417642598d3e2fac179414b81b2029410481c1218608a405684e102da0fe40a5846721fa096206cc433014a08240e0806f21860cac06c866904361954209827b045203042e78af114a627dc4b18a3f1806167213dc0a503820cac219820900de05b413d4365854e45b213dd015171e1dda114c4c109c23a0c3b68e4881b310cc0528209038201bc260832b21861384334821b05ce393c0a98ed70e2a392400880d907d2012c026822904f60bb4179c6a515cd0bb650c861515cd09ee0b682599cc6095e50683df1425) (ReplayFast.packedGroup 6 0x70c182887111e6435c2528b2f00ea2a0c02a879302c2049c01d86011d3230040f28121045e0b12093c305094a058474d8e9d024e054431a412782262dfc3648127058905862718596824f2df4416896c80ab033c00990d70d3e3a5447982e710e20c140e18a6b1c9e003c2ee8e4d0782044c23e847f02020614000896d0d920b1401d8325043100ee282850d16c1004e00785dd106e033c535812700aa06240c7803b02b623cc2c7817302c2004c8058b650c15058600785dd00c606dc05980d7020d004e01d869f0002033c00785dd1c9a063c0ad88f3024e163c02a8189239a0b9c08980130d160584805831d058a02645b2860703ba31da0b0ca6b11e6163c0b982e720fe0acc0fc81c0807701b40c7818900aa049c0678a6b1c9e003c2ee8e4d07820b9c4799259239a163c1ad8173033614240ad803b24ce0ac415981e300ea2a0c33c805901322d0a01dc1d514d60b9c18e818b02c206dc05980d7206a2d4c01d81e4836f0b9c0db807b03c5075653582e7146a41fc4ee82b314ad066e49d896d1d4e16a4059807500f60f5c57a418f80da062409380cf14d6393c00785dd1c9a0f045be81850b9e142400785dd0c9a033c184866314d639341738113031628749548cdc83170164621418980aa033c535800f0bba39346408a1b0562062202ac06d024e033c5358e4f001e177472683c108fe01540c2818b127623cc2e78509031e163c0b9900b0382040c0cd8950838301b40e0418b80da003c2ee80cf078239347278a6b08fe01540c2818b0b9e14240ea41c1813a25420c5c0cf1c9e0f042d78ea700ea044c00785dd024e11243308445099a427a0c2c06d16fa2c2c2e785090309015600785dd019e29ac7268c81056201540c4c18b0cf1015609380cf07823204184893f056e0a6c727800f0bba1114225844f08923934008801300ae041404c8c7700aa047c8fe85130769049e0678a6b001e17747268127024202cc0e0806d019e06241e085cf024e142400785dd01c211840238c42824f01b406783c1031214242e78a6b001e1774726847f040e02640938679056232040318c42840f01b406781890782173c284800f0bba0b9c621820581c203fc0238e4909221eba0fcc605166d07565358e4f001e177472683c10d9242a40c2418980da0754067800f0bba24ec576896d1d4e02cc03d8aad03124374230841f0b1a011c0fc418980da033c49d800f0bba3a9c4b680b300f62ab40ea810101fe23cc0c4841f0b1a07e64de809b18cd062649d8e4f001e1774753896d016601ec55683c1084a2bb4726841b013201540c48b73187207ba0eac06d019e29ac727800f0bba39341e08b7d06122c2c2e785091902061423f8aad024202cc0e0c01b03170264093418580da0d5420f858d1c2e07bc1bb8e271f2231a2090c71505ce39240908ac715d50586173849108062c4425240cf801e177441b80ce825712cc594412395e204f454840cf819e13b4036881f11d5033e03682e7001e177409280cf0a12173c091851b16de43a2091c06d05ce049406785cf0a1213b409186cd1bcd048e00785dd16de0a02067c06d1d4e01d417381250b5e003c2ee8e4f09da0ed40379299019e04f40e040cf80da2ae44b680b31d4e01ec72782e7024a109457684cd02264504272913924ca496478a804d009601042308aad0c6e040429a854302c209c2037c06d001e17745b792b2809301b45d9400f801e01bc8908048819301b45114049801e26a403784330092033c09590391ff20c440a68e730246123c72e8f8b0192075c32a813f8d9a31d2064c06d0256003c4d4806f019e048c171812502b63fe481c83111ce6123c72e8f55006203247c5922f009202fc21987d3175a392c8b18ebb03f2092c8da8639074a1ef4544412b80da003c4d492b2824711a45d740cf8092003c4d482e300de10cc0e1881f0b8a3fe40ad813f03ae146c32a8bd48093269c007c06f056a003c496801513c60f9c4f6400f801e01bc0558048801f005415a806f019e1f1400781230256457c09e89f109aa23748618b2317121a1a095c015056a01bc2c982f2824700544e940cf802a277c1f789ec801f0ad4037800f0093005417989d2808b13843ad401580de005434f8739002a1a7c15a80490f420114318818503161a941354045856a005434f8049008a033c3d0806f0866164c883896d1d4e3d0c5fa8bef21ca02b4059861f245e019c0778123025604f44708909120623d438685ea825712c456e4123886619544fd88ef05f229a2067c69f0c6202f4067818b0d52048a067d1070c6227ec20988ef149e033c26b83f90f4228c423584430e8a1bcc17d40458092005434f82b500de430c022812b03aa0ad400a869f0f4206120eac6a5031704f448c4185948e0f8c518412b922e04f453340bd817a04ac35786a5160904ae53086a114d102f65818b09014f1aa45334049802a1a7c15a84c11fa50116185811305d6441c4b6914b1e86434c059853b0c6e085452081c9003613ec08091f6802b0ad4037801506560b741e088712166429c0568045017a029c095818b00923e3c47082d31211012600a83c100de0b7415a8871017a0cac8538045014e42cc056812b031624b41808185009207545728a190b4608920eac2d10c4612cc80a82290efe289438385a303a9062e1688933079e))) (q (q (ReplayFast.packedGroup 6 0x2abc092416189a60fe4235835f0881054603688a30286297a0a3c0570ce204ae0369294825301b4469412780da2282090c06d05c2048415887df0566015c41e91392532049650f91af1d09048602b8ec9226e20f202bc013001e0a6419b80bf0bba083c7fc871500ea01ec54180570209022e026901e810f40543c086d9215501de00785dd22720d9489b406f84762b6a02ac00f0bba20dc024c00f0bba021c02a806f00ee022c28d8049234a41ec26d839b142200740ec408b80da01dc043805500de003c2ee8f0d01164994090407780da021c02a806f001e177436886cd0c062d3c9328077024304940ec8120824b06c414e4077801e1774043805500de1b342718b6f0cb205440c2406f801e17744b68ea70a6a441c07f80f100de3d0c0b6820703160622037c53500de1ad430288170316066a037c5350312075202ac00f0bba0154037807701b1048628485cf1b610366036812080df021c00785dd08fe01bc060810d020e056c0718585053901be03680550a12173c03781ab0117021c00785dd1e1a056c2c2829d025101be00785dd08fe015404380130da21b34301858516de2d3c848829d021a03040b04055810e004c00785dd220e01bc02a8f43227e2dcc5fa84af227201b48d381ee80ab01bc4b680b3010e14d47538013001e17748038055102e18143678b731d3e2dbc271855b0aba1d4477e88011e5e203a02ad107010e14d48a5806f06b2003c2ee86750c6e10043088055011620045ad845e811701b400785dd220e021c29a86370c220154037896d00263a9c257922f0df2118407180f301150156043806f220e44fc29a86370c22162c33a914b06b225b40598013052a3a9c00785dd020203d40d980d9095e44e402a40d9901e014c5ef408ba4ca3352037d107010e14d475382eb099a003c2ee847f00de3d0c89f90710c6e022c20080d880df003c2ee847f1d4e021c29a806f0d9e18142bd8757102e007c200861101b32ab47bc8f411829021e00785dd044a049c043812b01ee040c07e80d9098e46941fd81251f9641ec5a382a90a823d7c1ab89ff0c1e118206cc06d024e04ac081808704fa08942e7850901b201bc28d8e431c7a13b41c489d7151629f454682f710210366093812b01fa040c07b808704fa0894009800f0bba1a7c3668b6f028e0a740cb81a500da14242e78d0f1baa34e46c484ed0dc2237c06c813d03f2074c48741478d9a1b445a7864d0bbe063a095c087001e17740958077818246947e5847920f62f9443e8107200601dc5414087801e177404388070411021e0368087024e0894009800f0bba173c28481c100c2054414e80b10a3645040a38d7e8383089404381c10a3601b428485cf18e5070600785dd044a021c5b784e302b6276403685090ffd021e09382250026003c2ee81130cb21b4436684e302a204ac8d28fcb20f60ffc1a5841700d6021a0a8c47f01ee03f4030829d106619345af8aeb0fde3922095c06d044a0482093c06d044a003c2ee812b024e05440ec81c10411076626380c107f63f2c23c8b4715c228d408480e1101d0546093812b044a003c2ee806102a207645b788070a3606da0ecc00f0bba11fc009812700c20ff410c41c196de450428d9265036d06ae28d8c728257089400785dd0cb21b443668b6f09c6049c0c2812b098e0fec23c81c0825701b41128659001e17743668b6f09c6049c0c286d10d3e004c2e785090356076493281dd1c0637f40958381214637da0ecc0e30c9a29ba0d5c2250cb2003c2ee86cd16de138c0938185002603fc07c81ab1d5200b41aa81610996400c1de805703b106ae03680f90a12173c36684e30da21a7c114816100b6015c0d5926503ba380c6f6837b1bee2cec22587d31d8906ae7d08b4f163e085430085db0a8e06aa114c06d0a12173c9938b1f24ca36c20c2c013001e1774089847f00ba018451a89dd07fa05848d28fcb20f601ac20b416180da05442e785091ace051e0b9813d0309049e00785dd024e03040a34127844a004c03685090b9e058409381bc844b01b44b6822901fa04048838225053e1a0c544416da20e3d0c869853b099a44fc175907101163a9c0b6841d0c960c4c7db422980da25b405980131d4e003c2ee8209228244e493284af101e010461a422798420b52112c00f0bba11fc4b680b300263a9c11280fd074e0da440784af22720822112cea712da02cc8a58013052a003c2ee89dd00ce44e4112806102a20a040c28ccc844b3a9c8a5896d01662774035847f099a1984089810b0e320e9a10cc15109da355409e8172840f434c7a182eb099a004c00785dd0dfe41ec89f907116e6022c5fa8461245e3b920fcc06d12b6261c408897a83bb01b4517896b13ae2a2c50088df03a50766536880e83ab2dcc74f8b24836f01b40db41c1968e0764570412b80da1f4c52d8afd15c64644095412980da003c2ee8129234a14240b041b78b9e1424705412989c6198c08985cf098e03041fd907b07920d241ff84170cf6192c77f812882db138c23b816c833744fc31b8611031f0dbc230418b8af60e541cd846120f649843238636831301845ae418580da259495089d082e701b414341619b62054603686ac824f01b414a81218b9e1424621405580760a0403683eb146d00ee0368a888027033c535800f0bba393417381130026) (ReplayFast.packedGroup 6 0xa06064824f028e268c1328e4d060e0bbc16d8179064220540eb8d8a84cb097c1278307028e088c0ed82db0d7a0fb41838f872036139c1928e4d05b6070c74a842d17ae46d49568acb23e9097e16d8595049e076c726814704ca07b44d1825e84cb0c1c16d832105de070c5e8861b01220a04198846504ca0ba60eb8c4485033fa462281d70d7a077401d83e1040d097e12f8207161619540eb93030191097e2fa858d050a03240bc8d86849f01d4095422380ea08168ee812a80eb29ac1e082db0026003c4d380bf1ff20a5c2ee8075209e2a0c00d8813020a288410241db83b649a409541db96da004a0e7c3110262148c24c92ca802b073c00a82950d8e1e8453f83e31585005614a86c70f4205843118a93002a22ac25a8137152239345d189310236262c17883f908d60cea00ac4c1002a433c57941cf827a2bc20b0c29513de0584260800f054629c20b0c161152204dc4374173826e2a420b0c29509c205cc0b089df126229544f689db07c2278a0b0c173045e21bc0878295263e03344f78e4d14e2278c4f283f913de12cc32e8295075a134c24686d707ba05840af89db038b1b1c3d0417382e60154437417382862bc20afc9ed1606188c57240318292081c0af840702e6073c0af82070292101c209828102e6004c11182810b760ba4938803103ca0714936829d186900c614085bb208200c40ed90550c4e032c14e8d091b4a36c4208851684470a74648417388260124209825f01121b0c16f867d0446321c81481728447104c024825f04460b7c3619029049d097e361825f0651104e4d383fd0d8644bc183812a880f081c0a48401a616012498583fc87ff18f40eb80dd09ca46d4230432b86564c2c090415f840e05240af832b15f220f2195caf90655057e0a482071786057c10d804882bf2be40af83fd934e04820afc05502bd0fd6030925a87d31394553407b958a01ea074c28d01d10f6e8b3833087ab06c42c643cf960a3a8c512415782ae254a1e4c1bd21f206ca1b1c36312ad0ec67718ee487573dc445543718a0a4cb21b5cbc50ee50d966e885f71ba50d8e4a686231255055e4f6815713110d861b08363124225221b1c5a30b4224721b0cab7123e169c4aa434b9ff201521a4c72d0b9a00dc72d43378afa2d9a195c9a700a901260248120836f146c36681b6864b3b6c36f869c863716245cd858c86330c6470385fb1c010c662fb85f91bfd0c4e1c98ffa85e70bcc2178a648617124482243099efa209c1ac42fb886a10dc6a242f99f72014489e42f79366174c4e342f3885e179c4d042eda1e60d542f8882885cf124c2bc42e1818e1c6a169c4df0ae90b1e26e847d0f7d0b0e2ea893c857f2e4c2098a58847713ec34c84f4814f1a84053422988aa142c255417382e604dc11d815704510ade12c81570295093e09b824e856b140490b427f9dc22f6213dc8590b4622420ffc8d91182168c47e416f918e23e2026c85d114e2232025c27f05360a4413d82bf022a0c1402681ff2316012c218873b0aba2cac019816f03dd0136026827f053609ec15a858d050a2ec215ac11504f609fc14d804d060a0ab419382911a5a3fac0f782970c0605bc16a82b7058d013608a827b03de013413f829b056905be3f28103162d013613f829b04f60ab4169858d0522045c08c804d009610c400d8b2b22ee00cc58b404d84fe0a6c13d82ad05a616341488297058611f408187b5058e1acc026816f06e10b4e36390b6858f1ed48208b168587127c24b84f4856f01040d042b58226045442b8137116d09fe18282ad064109ee08b811907ae2c4a12fd30b12da12bc12f42198ae60862117ce4d0423003c2ee420f83ae1954101c2950b9e3792069c2db2371005e2768017027a0484052800f16de177200bc27d09da005c13f827b027a04840698ff9014a003c05f90390bba44e406e8f8b0209005e2768017009207de0a18126824b42fc0ee4017841a13b413e815b0632050c074822f107a036c735913b002e2f2c2678125041e084489a823a81d3083400780bf05c62e744d385dd206629dc07187ad04ee041423f9326802f08342d9801701b639ac89d914116ae03a424c808f03f6159c0fb92cb016a080a0e6c519039a006a0b2c1650d350abe32a851b0d9a075c6a442a5873600b41ac406d80da0d8214ac06d0a110a1e0368362850b01b420f428180da24a213fc06d24c909ee036919e84e701b4395427180da2a6a135c06d156509a6036847084c701b4236425b80da11ca12bc06d13cd093e03688b4847701b442d422f80da228a114c06d10d90896036889a844701b442a421980da251210ac06d15a108460368892841f01b4431420780da2bda0fcc06d13c107760368ace83b34b1c73441d5818e18b421541d39b4235f40cc8e028383121c08541aba01a15346a641a5908a212c0a188f0834713047398054833719248e2418f88f61eea0c5c5331cf106263328667003d06160bc887282db14e40d14169854e40fa0afc06d25490546366851b18e9048603688a10286296a069c06d028e015c090883d01a6054494c815f024a44ec32a923902d2287c2dd82ec82d30acc0e287e0824b057c09281c3038a4a048cb801a82bf0b8414c926f02d21f7c2be82110445034e0a38057107a0484170829920363e1c273919b01a6056c134876502be)) (q (ReplayFast.packedGroup 6 0x9b40988bd3091e126c2da83cb1e1e0e3c79382950b9e32cc71784371a8d01f602f801d007617d4188801700fa139c3a982c100ba24948da8c0c80fb053401886690caa1b340eb8cc080bf17d402f85b90b7a04fc048807d09c2139c0a686cd03ae19540558c7511b633ea03ec05f078e01f47a4807d012204fc02f83c50b7a007401d85f5062202ac3a9913d255a236c80d807e80fb024409f805f078a0efc1e385b50b7216ac00e803b0bea0c4408a807d03120af43e98487236a01fa03ec4870af61784366807d0fc60c92048c05f077e0f1c00e803b022a1394075857b06ce0242075c5b501d6055209fc05f0b7a00744988e4d045e4bf401d8311027e009c46d8083003201844fa413fa4aa04a632a82e880bf2ce402f801d007617d403e865502d613845ad803103ae0e3c334812902a2053409f41298bea00c4334812882d7017c00e803b0ea6059a03fc3db00fd059e80f91fb1d9501f627388390fa5017e03e8b3900be02ac02282c10caa075c200812902a20a740b581cf1ec603dc60d415181560c4403a8c4501ee2f4a094c1d70caa02ac00e803b0bea01fc91380750b8e080a03fc14d002e0eb203ecb39003a00ec1888007068e01f4013807f227a2d6c1928bd30afe03ec2428a55080204a42e7829502a249541074151802e36c2094c5f5244e484c0a680171d76129c1d64091803a00ec0488b6b01cd024601380e680bf007401d85850122017c07340eb83124a3a048c01d00761614303908501221954030833b0376121c0fd81d71835024600e803b0b0a1834842806105360cec243832b0d99007618880eb003a12f427091b51e91007607583a701220dd42fa8311022a00c4334801d0cc6139c92a87d302520a748da81510336190c06e86e31dca055486a84910942100c0e585cf057a091419b835102ce151a0a8c01d09ce0c440759255025246d495680ab053a1f4c2f186630bea00c433483a7011e02441ba811506da046c8b192231ec205440d383371d42185c60581ef052a3194235851682a30c441d74129803a139c3e980eb06ea0c443cc8f8716de458c07b8299236a402c946401d825200742fa80310cd203ac188818307fe49cc0a841838bea00c407583110cd20ffc7268815036e046a00ec0eb06ea0c440ed801d030619520edc3110402060e27292ac803b17d4018866901d60e9c1888183029a1b3407b810307fe00741578e3f1c6210dc08d41839caa19a41ba80f70206007403a829b023608d412f857681d717d418880eb025244dc0c18031002e19a492a811b0caa075c0dbc1dd06be371a0c1c4bd09c23d24188813101f244dc5c387c50e5e02ac622812d8e6e050c15f412986ea0c441d840eb874e0dd42fa80eb074600c433480ab025a080412690a309ca0374726812903363e540db412d81d60e9c048837503b60ae4031812d0122023c00d821f03f6060c30390f302aa085c824421f862206d48378545043e412215cc02d0259076e07583a701220dd415c91ad2076009c0ed42b981d615c405585f5074600c433483a7011e02441ba831100b606bc2c0801b043e41241ac81db11b605ac0e180d31d42178c0db421f8572085c10f41db81d615c42fa83a3006219a41e685bd0c0a1fcc5cc814d03b50ec689b8200874712f427080eb06224a247a4412d9b4e0ddc6d240eb874e02441ba85f5076203ac1d18feb0df21e64096860a81d700c43348c0b011e024418883e11d2a0f0c01983bd029a03ac00d854907590ec63e284e1097a0ec427c43e1811e02441888031181619a41e18033077a3fdc075801b045e15240a683ac87630e9c04883750bea04b437c83a3076200c460586690d9a08bc74a8ff687630dd41d38091025a1be41d186050d3e0004188811509c212f47a481311f5a0f841d88e831f7e02a440743e182d6203402243b187463fdc605412d81220dd4188850f1fd604b41d8860709ca0aac2dc81310642113487e86cc87b719a4018414d806219a40a643afa55a46d494643a786223b7c1d343ad83ae1c9a1d3c3e9074e03941ba82010bea00c4334814d203619a40eb86550d9a38c41af81dc874f0fa41ba82011eca4c2c92a811b03ae19540ee835f19dd0e8e8878c4886770e9c946803a864b0e8c61c803a862b1ef401d42f185e247741fe42f1934e04aa094c1ed167220f414b812885031ccc02a424f814a09f4132824f00ea1ee49154129a44e04a2132c07504bf0adc16a424f826e049a0f7d17f24f903362c7900a807700ec1278a30807700ec0668a8f14f607bc49883df14e5033601d80cd15261dc40f740cd84be2a5401d86a103de1384117931f111203347358e4d14062a0426a863f17521e243c587790dae166c53990fd08ce120c22183f914fd097e01d84df03de0c541278a310d7e16b427d424f80760c5c0a181a31111088e64184391979033e4d480ce80e734b403941e98246310a0f2c357264a0d520a7c5f10a82053c20b83af06ad06760bf819d0ec5076e6fc83771bdd051e16d8e8f204e14cc1ed4075828e0b5416d859504be093c0a3822304ca0a0402c805d00ea0c1c16d8321255a03dc07e84991af23d645a981e880eb01741838075028e088c0ed82db03863a545e8808f165e4ab493687cf03ca41045ad428184ca093c7268307028e0a040e18e9517a22f5c40a83ff1889) (ReplayFast.packedGroup 6 0x52a064c0af1aba085c6118d5901f2040c13c8d251aaa358412a8a07163603220a6c48308f2032473d8276815f02bc6ac8c23073a05341028d57090607fa0a6cc2302ce05340d882cc82cf308c1ce80af1ab208146ab8f8d1abe3eb467f81ff1aaa0924110847904ae044604881f8815f3f346114065800e0d6201dc4c1001e433c2ee400580f6040c27d80af0076001414b80fd00f642cc07b931f0522040c13e869f0d8a1afc30c881504ea42cc98f81111092246447089170c7e082c9258dcd1a76242421b80651b8d044685981110f4a04dc4564111826e21d2057c07b000a00ec0e280fd216603dc98f818f00a501fe174891080cb0e3c823403b800a01ec166858d02ce057c111803b058e0a5c07e810301ee07ac2e787cb09ba42cc98f8111055e0194456807f15ce02bc68f41118b9e27940b08e371a3e103470b802d037d019608180f70f960b1c387829701fa07ac2e790b3263e0a4415782d10d420194424889d10ea3dc40888301202a082c72181a10eee0c7418f89f909490abe48b8137115507ae25d8e5b07f607ac23a41bfa1fa0d52032c2c7052e0a4407b810301fa1a8400080650b9e06fc50c80af0c46347a0dfc0fd020603dc350800100ca0b3c08787cb058e1c3c14b829104fa0bf4105924b03421244867831d063e12940df87210f22491456141a1820603dc26e82af08b9019626e84bb00ca2d141fd81a10851088e0af810301ee01ec00281670f960b1c26e829701fa42cc148827d1d7e24ac42b893312ae1a8410582232496428c7c9894c8447137486a8b4d044625320afc00500f6059c16384dd059a0a5c07e90b3052203dc081827d13da22945128b030416057c85190d5169a2b94111c49124961a7c867415fa166229414b89ed058e13747c985cf02be2b940578d0e82cf001416680fd00f642cc07b931f0206059c17186bf102a023408d858d0116011c0318027044632ba046c08d05aa0ba609b88a485c7040c27d807a85ab023401d813710ad0b36002807b02062642162d0cf0587124457590a316990b0626e838f06161172100c1370401069e0a181a6857f069c09e883e857b21ec09e884284cb10e463f41f1908a07c2130c4bb0e4509663268882829f137418585151105019626e814f21a900160328845000a01940f8424b91ce050c4204201828623a20f8c849028623ba0c2cdbb1b86083c6e5407d9b7208d46db4065834601ea002c07b034601ec07b8f871ffe1384098831104b246b400284e114aa430c3d0869f02860194456889710ce07c41ef818480cb21441ef8852800b03f408180f700f6138409883111ffe01041008259235a025c0328a551e8a430c87f82b3054e01f40f18a550c7641d46448c9718f631e40028c9280fb096407b807b1ffe03f408184e1235a29547a290c302620c4415382b100823e1c132863b0d560a7403e824b1d564194891855280fb481c7cf888300fa039415f8261017210dc69d426582620c447c38f1305e6327212cc0f700f61384098831124163ffa100c07b21864172024c28d052201220fbcd5b026a087c0f78d5d1ab228446ab407b83ee01ec27641f7852e01d4058820103ee0a5c07e83c112da173c14a8d5e84030a5c13241f780ea096414b807501620b5407b814b0f46009c7b18d79025501ee07e810303ee0c5c1a58201001e39cc81c80e50922123c01f904f00f50ae646d8ca0855f428c404426986ea09a2152c3750681098e1ba8262807715b401d4281870e00ea136c3e3007509ae1ec803a84b70fcc01d424d870a00ea11ac381007508961bf803a843f0df401d421786f600ea107c379007508161bb803a826b0e2401d411788f204d2045c117011504fe09f8daa81573b8c055419d8a9e067205fc397017d080e7638280835715ac0d541d5898a0752100c31700a9062e2ff818a82db15740b641ff8a6e0a920fec007124907ee7fd92c102a9053e25d84dd08ea0fec72d856508523b94003814e83df0e0c01d41dd896612e411241dba0de0c920e7cf9307f62cc20e5cdad0bf636aa09ac3fb164e3e4c06b8134838f21fc09b88ec834f239409b887682df098421b84351a75045e17d8d43087a38e205fc4831df502e669982610872371a050c1c305b60c14162408b9a82386c21c8e288103045c25e84ab09c23cb202bc1ff02dd014e16681370b6100fe1358053007e0a5c178800f02363fe417180bf1caa0ac41f5907d077600ea029c03f04120bc4007811b1ff244e459c88c4807f0814090403983960d9200dc4fd0611000e2b4803f1816028401c8f5b0ad2014c2a28003034e019c00d80570102461c0458fbf1e023b2a045c403080a022c0e34081807202840d380570786014c033808101723aa202bcf5500ae3d120e5c5f90bf6376a0dbc56900a6137476541a7814200e42a28569007e3e5c1c58cd706ea065c0298343187a069c1ad840904b61d343b084ff0bea17e42fd8c41187e16440ef85c8834f0f1461f85fb09fe1d7c3a5906d04d1066e2ea889883072da416182f682d70c6c0aa41678d8a13ea0aac683075200ea0a8c03b0b1a1a0a0a6c39d07a904fe2fc8dae81d714f479340ab88463f7c0fe409186be00ea03fcae70c4627c203ec16706d900762fa80310cd2046c02f801d00760c44055807d24aa01d472a8c0b18ee19540eb805d011e)))) (q (q (ReplayFast.packedGroup 6 0x69c15f4077a18607c2006c00d21da048494e800d801a029423e8479009201dc07f803d04121ec407180e9052a3f04058818121d103a64b6812a80ef029423e803d041203a4052847901c601dc093811d0209049e03b80a508fa01d4074847901c6049c08ecf97064a3e641ac4077814a11f403a80e908f2038c03b811d024f1e7c0dc82771d52112c192411d9f2e0c9483781bc80ef029423e80e908f200340828f97064a41bc29e826b0dbe01dc35c8b7b0cfe0a1414a8c6880ef00f474d86c300ee0a5466a824f1abd041623e847901c609dc225832520de089a074c0a508f211f400680e3020a1634090830305221b0c83f80e9023a14040a88295046a3dd43a1411d8b16402c3a34105814a11e423e800d01c60a4c13880e9020a048408e8fc11f2e08d208ec3030d86395414a410581b61d1c2c340e99f5a0412052c0e301d2029408e810a824b0a54874411d8522061415181208237087c0f78c4e814b038c0a780a4822308840b0410f9be607fc6f540a5807a082401e80a5026e23cc09340b1860603b483f8075007a45f403b8c910162093c00740e981c603a458d80ed85260012074c0e301d24504441810e81d31144076864f1dca038c074810f82160a34148816e81d3038c41b82a31efa041c07492c281b716341388e9e81ab00b4176400d801a1374294800d08fa137406a85cf097e13d206ac0d5001b01dc006803d01c6082414885951f820b7c3368f97022101de01e90730411003603b85cf20e244fc33b867502421b0c00682071cd217a401c407780ee012403b80db02b60484181912f0e7a173a06dc077007a038c23c80db1f2e118486a86470c9e123c088810f05be082206dc07701c6157c13b86470c9e11e406d90d5091e043c088c4790c8e0b847af924300f9043e75c817d02b5036e07184791636042a03bd0a501b60a3403b85ce81b7036c23e8fbc81b711f407182c481ab03a4151408fa54e09c40da4077897e433a02ac7ab04e21632009c9a9002500f68cd830d00aa0a442378055045e049c8a0913b052201d406d803d061a41cc5c881490b2a47c4194811b055219b40bb8bbd0b821a7c31e837106d6023c2d9920b05de3d641fa8175001e0354056810f00ee0852087c4d90289035664a8c9125460442047d14100aa036c14885950cda47c42b3865120e60c345c8836b177a0aa4735848f093244ec01e80d5048a023c3b4817b018a041202ac4ed007a050c0938b9d00a901de25c811d0dca1e140928144807b056c1869137021e01dc01e410fa3ba048201ec127021e083c0ee80db0cd219742fa830d024201d4735829123e2133c19484230b9e0a5434f8e6f0eee046c0a48dc51a720edc21d803d0e3e2f4c30283d3050e3752107c121061a083a090c12100ee08220b7c0551079033e243848325c900fe03b9039007e01d410440b982de02e203bc077045e40e402a4077845e092c06784c100ed0a2e774856e84970a2c117824a85170a2c72782a0851708bc0674283897a3f8a140c55704fb1634138858684d7181c01c820680af096c135404d809a04dc02b427ba31e14ba13cc1a303e109ce18282d306423c6c745420184020af2135cab704d62b52138c58104e2160c1368ad484e3160c12d420d87ee1064280820d00223b92133cc1f044a307212fcc61040a316212ac6752135090e26e843110562d3211ac25518a905e64d58a0b02f2250a0f5c1eb129d085e1418874841b140c1a683b4809b013442f85a504f503b637180ec829b053461d40e981d211f4071828d0586042a074c0e9024e04dc10b4185891e12440c24151841a05442c582d905164b820a8c1510d99085e8a080a4830b3d2c22d4151a33620f2059c2f121a602cc3618054816702cc178805481670bbc0c2881721a60c1435c82eb05e20f04479821110e241fc4b6925905ea01ec08080b313022ab414f8150830b0bc4009407d830a01f410b82811b8108661538fc6829301d404481490ece09b41384149829201846054149824208642fa80310e7a052210cc075007e022410c8c9f214208d210cc0750cd200fc14a8485065a086415b800e846b097c007420f9722052200ac0151521017e033809700be02520ecc58f0b15071e0e38ce719d6085c67841c7838e33941408cec838f083c11a8ce88343395416c82b125e2090c06381d8827b071c09e81a084af315c1028c5e84ab081462e41db837606f473d81da8497015481c803e847b3fcc1924223849604f409b887884170a6400241f988fa3ab20fbc23d019507ae411893282f703fc81a817b07ae12220dfc0f9181506860a1884682cf1c043a7414d83de30da057c7310e96098a007cc23190e009c007814d19960104064801701ca1864194401780ce3d040738096801f10cc665814d015e356c0078d59072a0e3c6ae8d5704e633fc64384151a4a195c809400f815e332c0a68267001e005c173830b190e4abc033808107ad005e0578d5b086e349400b8cca829b02bc0fb414b8a020dba064c0610009005e07b800f1aaa005c643807511b502be0648487019202bc6ac8393184502be0a580af06ba0c946658c87004e040c07f8d55002e01d47c590251ec5052e0648399184503260578d5d0192355c1128d59184609e407c810301fe3e346b08d251aaa33fc6af824904aa08840a6846308fa) (q (ReplayFast.packedGroup 6 0x584173816b06d2156c827802f05f602bc76281931cc20a640588bf313ba11647298089039201cc90d40af803e05340b58395071a156c05a81970b123be428f81dd086630ec621800f186e009420580af054902d610381dd003e08ec5b7814d02d60e5417d9169027101a67588268803f07740a6816b072a0da417d801f016a01a200fc1dd02c205340b5839505f6007c0618069823e041a00fc16b0ab605342bf802f03ba058430183b3003e0e5410382d105f6043408584590c3a0904034414d82d6156c0ee814d0b160a640c58fcd02d505360b58271029a00140238885244905360ee85370299062e833810a82d70bec0ee820705e6117408fc0dd03e104661798308820304a408c8e8c81fb081c13e80db16e9035e1fd8300800706ec00181bc813b09f406d8b24805f07741438161025604a404e80fd0c0a1f2413e810103ba0584143812b025203f41698221013a08dc30287c904fa0e84299816b069e20742e5818b092a0bcc17382fb0216302c06b8207082a00bc08f81df010a023c97891471d8903f61438221013a08dc09481dd02c20bcc17d820702aa03f407882f508ba3ecc2b28047045a08e47c3812f164208ec95785f5192632646488c89193e31ec296819c845b07741798207013a03c422e82f50aca03f414381290256089c17785cb1d2a01242c790950ca507a605283df044500a607880fd040e00a4073812f105e4a04065409d813a07740b0822103d208b415f828702520bec40e81f582ee07c204ec09d03d208b415f82fb03e2395416c90cc813b07740f4822d0f5a0a1c094820705e62b140b0812b05a60a3411385cb0f923a5476c823303ea0274036423383d208b40ee8161050e04ac09482d3051a089c2e58e950f920afc08487ad05ce016c5419201046627f2169c6050f92408c030827c851b07a411682bf04730bec0f8422d83ba0bcc17d800501920a6c31581f083d308840f49125181507a60ee810d020e03740b08287025204ac11081550c0a14cc37b87c90b120a6c14c81e882030a1c11081dd019203cc17a8b2d046e0554080822c846f00dc36e422d932e181414d82d2820303cc17d816f1f0e07c2061c22d051a0404179829901e6081c22e8369016a08e4061823701fa0bd459682d10ca6163c00d8155132e0cd2034cc0b011201a47284335850e125c17d83351742132219ac33522d508b6079820702020bcc22e8369016a0a1c24b849505ea03f4347822d066b01a46054333843e07bc6db432d83060cae1958135044a387a195ce35043e389218dce3303de3852130cdc1040a36e203bc30b07f603c4130401d80ee007218ac33500390a0e141801c8487090c00e4311a0420072139c273003909e613c801c819f033c00e42c18582007201dc03b00390c3634b801c827704ec00e430ba62a00720e2c1c500390c265a6801c84c3098400e4301a03a00720fcc1f9003906de0db801c817f02fc00e418f831e0072040c08100390bf680b801c83cb079400e42fb906e007217bc34900390bd6441801c858f0b1c00e401b80360072179c30b00390b9e173801c847708ec00e42f18a520072177c7cb00390bae3d0801c808b011400e41a383460072174cba300390b8e52a801c85c324c400e42df8d56007216ac43f00390b4e351801c85a343f400e42cf8fce0072166c7cd00390b163fc801c85871ecc00e42bf8ffa007215ec6d300390ae634a801c856f14fc00e42af8c420072151ce5b00390a86859801c82e305c400e429f9eca007214ad05b00390a4e4d4801c850f0a8c00e42858e0a007213bcfd5003909ae847801c84b33b7c00e424fa22e0072125d0a50039091e7b4801c848b430c00e422f9ffe0072113cf09003908867be801c842b3ea400e413382660072109cf490039083e31d801c84133abc00e420789ba0072101c4ef003907b6241801c83bb11f400e41d7897600720e0c4870039069e35d801c830b137c00e417d8d6e00720bdc4e1003905de363801c82eb1b1400e416f8d7e00720b0c4fb0039056e27c801c82a313d400e414f89e600720a4c4f100390516260801c825712fc00e4129897a0072093cc57049a31aa092cb090c7e28a2036c06d12a504861d58160823b0074000869f066504166868d11086a342a07fcd3f1c3210f470740e983d6311206cc3a5062901ee240801c8027004c00e40758606396201fc213048d00f66d281991b0500c61028dbc803b04840ad803100ea00fc605808900f600f4726801d02520c1c907407b806204aa01fc0310256056c090803100ea00f47268307007e139c35e87d8807f075c32a82b919bd00c601f8121006201ec1e085ce80f701ec090822f00620f04092407b82420b7479d803f024200c41e0829b00f60362059c1b3037600d4543406d928e0f744a5403185ba01b43348327060602cc0ad85f5006102ce01d806d8d8a02cc11780990d8a01b4059c1ed060a02cc36282f10d721b0c47980e90b7e01d417a40e98d861b14266907f0782080c14d912512da01ec080816a80db1b1436182070d7201b44dd4077801a071441b8076816311fc5f440498162012407480ff0d96003407181c1110601848ea8fc081ff0a4436540e98092038c12c4049801a11fc07180ff0c9a17cc024827701d22f3a07fc6c9016103a6030834e816300343cb815a814b) (ReplayFast.packedGroup 6 0xbda08cc20d1e0501960ee81ed052a0db42808064821f0e640a04101844a317a073ce2f044a3902061c17702c102d60eb812920ed02be6538205195100be2ad827c8037015c0bb8605034e006c0178211016207c41228655015d02c610880a5025902be6de824d1bad02b63bd836c814f195409681268037006c0f6927680c70dbc0aa401b80ae029c302806300fa0d7400d81fa814f3bbc29e86ff1632029c03180ad02ea0c7c0f385ca815b2c64031927703ae091c179825480c7181403140a7a1322c64086409d915a050c5344063867605540319276812332a41128cae811b01a410382fb05e60bc431581f5002d01de77d835302820d54280833f067501ae199826080d3046c628820518b5018e110877503f501261118049034a04f404880a71c59017696f81ff006e043202dce6d258d016609b83e48093088c0d285d3027900ae008835d03ba081c09482e3029e005c34f83fb168e0c2c15b80010089005e00881dd00560164726805b002e012202dc35d0b1a3a240e3405983ba068c024811f01390126015801106ba077403e4045840e2a0c22a8100805700940a040298132060c6618ce319a20a2467b40118022009609482868023006c008806100b607741ab8355029601da00dc1dd00220184179862b05ce00bc17e82fb00ae04ec0f4401783ba0bcc09d80fc8023006c02c8011004a093400281dd00ba0b9c01782fd05f600ac17f822703e244e400b80290a0e223c0a18a388053017410381dd05f60b9c01782fd0ad600ac17f822703e244e400b8161034e39ac1798f7901ce2d941cf836701ba2c84292843304d21d343b080290df615bc2a58c8e80570f9c1f78a9e805310cc134874d0ec207742b5839f06ce1494173802f05fa058417982fb039601742b7854f0a960bfc10381dd044e069c0f88e6b01ce03745908f7916ca364a012c01100b2006c012802903ba0b9c01782fd05f607a40e28052805315ac0ee839f06ce01740028207086603745909139002e31f46518ca70186322a012c01103ba0bcc17d80050c5600760f882270119004600d8011003a36ea011c22703e100760ee805905e6081c00e802b1f9a018c011845a803b3f340ee820702a204ac179801b0442001422d845d1bd635a476d874101e23654708824903320d8a008c1dd040e01640a8812b00360bcc17d8221000a004402e801d072a116c3ea845d0e8203c40718023049200a48ec82ef004900a611380258402048c68e840d1c41008e9278539003e07147e4401d80ba0774173802f05fa0884002839f06ce008c01282270052064400e8239057e44e483c8017008a0ee465c4045991a32bc65d840b02f100a602e8045000a089c11c4025804a077400282bf05ce00bc17e82fb00a5009601181dd005e10cc83c8dcb1baa01a46e8402383ba017410381510256125c24a802f05f6088400280290046091407187ad00920bd4326823b0f8601ac012827b047e13aa012c0cb1e5a31da011c02f015e00a40ee839f00ba0b9c17e816105e6001421982430046116405880ad0816098c3a48eb7054a0cf40128d7a815b0b9c17e82f3048637ec6bb8d9b033202b2058c0b5015a02c43488d4f1a560ee41288ab707ce282205acdff1c060ee47a78319156d02c605681990d22074c1dc8f4f156e17dc6cf40ad815a0ee465c801719e902b655b83e71281008e0ee82f3048600bc057820702a20bec002843315d63de407880b1015a103401140ad9a2e02b468140b19bf635dc6cd8e391c66066412986e68047008c15287310e6a1d2c36a82631bf635dc6cd8199161902be298852b1af500a60ee839f02c20bcc17d8221000a089c0d380af00523de40f8402983ba081c0a8812b05f611649038109005208e2057c005044e0bec052c24503e100460ee82e7003600bc17e82f305f6001400680110c5649b40578fcd0636015c1dc8227014902be0b082f3040e116c655858d0ab2069c0ec4059803600140ee820700864a5c023805906120034248814f015e071a056cd211a0e094c0cc88b3026e213200dc221005a02b42a2801a815b02c401680ad03e6081c0ee80b103fe02b46b78d6d005a10cc16882c1005e0bcc00d8b3501e2038c6b8882b0a3e17ec6b98d01035602d2056c20703ba02c419c8005086602b46f8810f0a4e046416882c1005e0bcc59a80f101c637d441585fb1bee34546c7854f0169046619c81dd0162001408781351be102b60ff80b1005a046405691ad19d902b608c80ad03fe081c0ee80b1000a0b4416082f3166a03c4071882b0492389c68d81391b31046605681ff040e0774058802d000a10cc293819f023246a43d6810904d20bcc3a6882b0ec205342a791d0823307740588118815b077405880ad1a3204660788118815b077405881ff1c36067c0168005015a1c5c8d486f50eba00bc70e85fb22b505366cc8d051a9a1c5c7768268827308740cc8926818705fc0b38268816b103c1458262816300b4023838f00c502be057858c80d7020c044806b05f901a6034833c815f11842ac8207034e2d22008c0090022018a039c3611935007e0b5814d072a0da42ad904f044200bc17d81dd040e0a1c0b08497003e08ec0398c2902da14e422c858905322ed40b1815d13ba43440b283b3039a1a4c0fb4073840e077400f823b0cfe0a1c095814d05a2))) (q (q (ReplayFast.packedGroup 6 0x28c0868e47071e00f404a820905fa1e54014403da4e231da01cc0231d8a08440e0817502ee3f5c0bd91dd060e0b44190876b05b6172c2748c0b00c201ca011c1c102ee0e7c01180339fae00c60bd82d10225008e19d8211053e0cbc00c81770572026c14f8c7724da0f1401c807e803f18640e082e700860cbc00c809300c203c494f80a9013e002c150817502ee0e6c1ca8301003e0edc10482fd0106078498c90232396332c9638cdd020a33541b182c90079007e0428c76801b086c5618adb15aa42ac31186eb1bba1e0c2fe806e8007000c0068b331951003621a82648007321465a8437195900060008003038a09e2000c00d000600040e2830d016207040bd82df05a2083c16184ad05d61a7c00f802300c200c41228655194100c6122817b03464abc099812f04b203c4158803110ae027444088ab10ea085c1654031848a068c0a18a4f14ce0b5c043809d13a600fc4fd4023803e000c1868001048a19540e281c118160fc40588c1a803f000c1868001048a0714064865501623112006c003038a0004072400783ae031c3144003800600340618007000217d40b081a7003e302c072815f01da03dc0d886550065007e0008ffb0002154460a4003844e007c011803100024b047fd80028067022c11281350162388a018c023003e00340038033008e06bc79e8030808f024410f8135195500ce608821f181d00c6011801f036600c40da40238002003400381fb015e087c0f78ca4803f0034000801f03f6007c0114031805a00c2011c00d00d5007e000800d0422005401b8031003e008c0854031801a0b9c0b0800700ba403c3028ef48047422c19d401f806e03c48d68062802b043401691a8801b0004108800d062a0292006c001042207b4003800d02ee069c32a8c0b03e2008c0758001000e003460580f9034e1954101814902ee07b439f822f0046010440c810e801b001c41880150002007c32a800d03da05ec0ad8227025604a4072802302822d5405f8923187e046c080813d0011008e00080b1001a00c46e3401f800e0d1400ac0010422008a006c00125820034000804700ca00ca006c00106d90026634822518b9001e00481ed001a08c40038001003e093c02f80670276028400a86810469019e10881f10162091432a8256802b07b405082e12616005202fc01f00020844004810301f2089c0f8824500be08ba00fc00104220034004808900d2007c07c92af00c708bc0f8401f801200340008211011201a405f800700c607c403382452036007a034c13b05d205dc0694063800208440f88245059e007e32a812d024d0036004800d00ca007c0068001006700cc0bb814a806708440f882450f32029a00fc00d00120004189400d801207b4000800d016a1bfc019835904ee0dc400f8101016205dc306401f83da00cc1ac85010002084408180f9044e07c40bd822f026201047fb91ad032a1ac2006c00104220c9408180f9044e07c41228f870caa03fa004c0010422001c004807d016a084c00640098012009c00f92df000e01aa00fc2cd00020844006c1f502c100260038001067605840bb806900664b7c166821103e1001e0008211000e4bf41b64007800208440568ff3258240da000c20703ba0b44073801f00c601dc00083530a020d5400381a702ee00340ee82071dca047c5a44001803e1a7c00081a700c600340ee820703ae0564004830b056e163c353822880ef092c031801f03ba01da031c063003e077406b808d00d21be483382fb003e00340ee820702c20bcc17a8ac50216069c96182990199023600f80d703ba3f34046816081af07740aa80dd00f9018e0ee80d7018e075c1fd8427003e00341038063039e136c308855907a2194a031c1dd040e053416f8062829b035c18580f101b1018e0ee80d7018e075c1fd8427178a018c00fc1c105e6007c0a681f90faa03761ae8010803f063c18682210382032406e82f5029a091400f858f02aa2c541ad40dd81ba053617d81c503e1007e0e28585003e0a720a5c23d0c15049e0e0825680bf010402f40ff81ca02c40938225040a03fa093ce13049a38a208ec1c103ba0194093411582ea0582089c11307de0632089cab707ce2a7a073c2fb0421016e9268ef9052e016a06fc5d30bae21a2069c2db06520c9c1598b6d166e0014299816103da070405f83910d0216340b880150469012e025809881430a5c113404b81be0b6c182804b0386074405080d3204e3a3a069c1c3060a489c8138b788143412c025830501be070c0e8855704e206240508f2d2556004c7a28e95035a0a3c95880d30d160ae474e40df85b6026475981c3255609740f1822b165e3ed40d683310646155c2c8816f0bd10256094856104fd013e0ee804f027203e40f68211048a03ec06f80e7012a4aac1aa4095a5563d0404a90f3050504060808c6a81cf007460b404f837e04e407c81ed20de00cc37f90770f360d642828501088e4bfc08e81dd009e3efc0c282030cb60c4407d80f50492039c5e68c2081cf0d8c0f580e6809f07b41ac80f920de045415d8113055a2d2c1768be3009e03ec6108363003a2fea09cc0f9027104f63358124824f4b04860812682731134192412384b62b5208dcc6d044a318208ccc4b044a3132068c17b02b500263ba82070232079400480071dca03442808353082e) (ReplayFast.packedGroup 6 0x22009c00503821132004c1190b9e044400440058006004c0ee80b103820004002802f01b6001c0f682570462304a002c1dd000a00441228faa800b000c0ee81c1000e004c058800480273e1c008400781f2001a008c00304f1001e00181a303e208bc020817b02620a9c39f8f87000e000c000801100560b8c108801311b600540f686cb01aa1dbc104401582f6000c0008011005603941718f87048a3fec32a80b880270004008817b045e01040988f870e7e000c003809700f205a42e186ca802300440008056802305ec7c380030002070411d4007800e05ec0ad8129000205840e08056801f0344003400d81b60a0416a4007800600ec0f84005823a0402001c0010006070413681228007005c094815100220014194816f000e0844000817b00060abc00682db0b2a0052006c011000a0ca40bd8003013231dc00082af02de001c10892fd001a195476683030b2a0aa40078fc100360082007c011000a0ca40b78017000600e4006817b013231dc01381290936273400082af062e03c400785590051003e0088005065205bc003800d0caa09bc0788017000600e40bd809918ee009c094849b139a000415783170ca2023c0098028801b00440028329002e05ec001809918ee009c00382110106006401c81290936273400082af02de0c5c00680f1065e01d40db800f0322006e03081a9005a0caa007c0010aba00a2006c011000a0ca40bd8003013231dc01380070422020c00c92fd007218640ba81090172032c3128ecb178a0af2001c011000a0ca400b80070c3205bc0ba8001060a3a5419082ab015600341628641056a19440018011000a0ca40ba8e950002489c00b800d058a3b4c24d8209060a0c84155853d1d4a221c79e816f0c82001c15a86510932127463b80811d5205ec10880f1065e2a5c007827502ae4a8c09f400d800e0c1400b8011000a0c8415580ab1d2a489c194817b09361264094861902de05d41088001004e236c0c38083139a08646658f250ac63a6c74e8ee1003202e431980f1065e3f6c0c0815707ce278c0068896802f005c0038011000a0ca430c816f042200049388089255e0b6c74a829f0b2a195419780b91d8a17bc0a940178022001c00283290c3205d41088001002e006c12285cb009a326a00dc1750002172c0b780070caa328464d83cf12e6049200bc011000e0014194861902de000416d85950caa006c650401185de004400f8b63000e007400b803f208219548fa80e8803f001c00884230675007600880070522042c19d8373084601d200bc01102a9004e28292288023001c00080110026005c181829111160434108859520e601d416d855d04fa132403d81fd0195005e0088013000e058400b8619003a001c15c8001188a006e1e783ef00350076003829b04220434009816105720004094801d04fa0a042ae8273007202cc3388014803b0a6c086810b0146001c108807b03fa007c82580ca802f004c0b080010b1a005c00e80231caa00042c6800703fa0b8c0bd85891e4205840ba8211004a0ad41628f631829009615c8001028e012c0c18cda80470004089401d800e0c1418e801f0215005e00080111f8a1632009c0070002004c32a916302de42a47e440138ab2001c00082910b2a0434085832905b609bc0b7801706e21622008c0130021005e83980b28027001c10840118ab6001c008882102150046008800705360be4008838d00020a6c08a805b057a156c14b800700464b0c76540118ab6000413e4007800e000400881dd05e603f2008c001031e044a003c2c7003a001c000801703ba00740088013000200ac135922f054203c4002829300c223cc5ee84e900d9004600e800100563934029400780220d740ee820703ae001c1fd8ba7061603c45a040058536001200ec01d052e0b1c103802505e225fa012c61f004a056400e8291052e00cc1638e4d006e0c7c18e803d152204dc01a8120807b00f40ee8207054602dc20c80f300e2128a01bc03b049605cc0904035828a0b74009916d182900ce0ee8154803b00fc019801d03ba042c071810d0002039c0518207019600dc01a80d908a606f44158c2100d900ce00e81dd021a393400080c100a500760ee810b01c20434051803d058e39341038981031e00740628032803b173c0658037006a03647cb81b918420d8c00e8c68807f0a5c9138038807b12541434039a3ba3e141498001007200b602c802c8073477404c8f85000226ea00ac1830caa00546f0402d90ca037c0cd88608037283431f8abc802b1cdc09b890b0bca2462003c01503da006c14b8bf31cda0b6406380232516075c1098287000e2fe405d832e800f005400d829703da031c17981d7000e0a1c0b080231d2a4c3c10a801e803707b4000801b02c200f43654023820e0324084401b83ae07b40c28150802b008c06381ed007e00e41058015003600040158ffb005a075c12382852096026c196403f83da00f617981d48073031c0f6810d052e075c00082468067011408b402d805a000414c858c805b008c06381ed03ae00047368015035e092431681a1048d008e0f680c705e60c0200dc00103ae07b40b0801b05ca031c12382f3052e18bc180802d1cd9007e0bb81c10066008c14f801f02ee0ae404d81831831008e0e082e7042205dc15c83170046014401c829f01de)) (q (ReplayFast.packedGroup 3 0x3a005c1c100021634138800501f6001c0f6800b20de0f22005c00103820024005802f01b6000c0ee80070162095a005c17d0019002600281c103da0774001800100121b2c0098015002e0a0406d92df2162002a00bc005038207b400380fb002a41bc0de804e802b00040e0800900061b2c0d180150502036c85881f0802b00140e081388027000c0f6800501f607040ee800100121b2c101830f00aa001c0ed804e8013004c00381c103ba000c00080090252056c0c2817b017a046c14081a300920392004c013000e07040f68003000200240068efb017a097a004c013000a03ec07a8007038207b41928267019e) (ReplayFast.packedGroup 1 0x3000200c400840038012001400381c103ba000c005800d02fa02c400782450caa1134080400f8006002400280f512da07c2006c0090256))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25632 : (runProg 6 (evenMask 217) (s25632,get4 s25632 0) p25632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h40 h60 h76 h80 h88 h103 h104 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u7 := (R u40 (R u16 (R u8 Z362 8) 16) 40)
  have u6 := (R u40 (R u16 (R u8 Z368 8) 16) 40)
  have u4 := (R u40 (R u16 (R u8 Z371 8) 16) 40)
  have u24 := (R u40 (R u16 (R u8 Z373 8) 16) 40)
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25632 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4608,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1197 u88 88),Z5667,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2121 109),Z6696,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2868,Z7719,Z2868,Z2868⟩⟩,⟨⟨Z293,(R (R Z5145 u60 60) u124 124),Z293,Z293⟩,⟨Z1415,(R (R Z5776 u60 60) u124 124),Z1415,Z1415⟩,⟨Z2279,(R Z6925 u6 6),Z2279,Z2279⟩,Z3208⟩,⟨⟨(R u76 Z607 76),(R Z5288 u103 103),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u29 Z1569 29),Z5868,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2506 113),Z7206,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3506⟩,⟨⟨Z967,(R (R Z5496 u60 60) u124 124),Z967,Z967⟩,⟨Z1826,(R (R Z6354 u24 24) u88 88),Z1826,Z1826⟩,⟨Z2667,(R (R Z7567 u24 24) u88 88),Z2667,Z2667⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4694,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1323,Z5697,Z1323,Z1323⟩,⟨Z2179,(R Z6793 u4 4),Z2179,Z2179⟩,⟨Z2953,Z7779,Z2953,Z2953⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5184 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1474 29),(R Z5794 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),(R (R (R Z6980 u6 6) u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3266⟩,⟨⟨(R Z718 u80 80),Z5325,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6006 u4 4),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),Z7281,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3596⟩,⟨⟨Z1018,Z5541,Z1018,Z1018⟩,⟨(R Z1866 u104 104),Z6426,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2748,Z7620,Z2748,Z2748⟩,Z4170⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5065 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1353,(R Z5726 u103 103),Z1353,Z1353⟩,⟨Z2211,(R (R (R Z6825 u4 4) u24 24) u88 88),Z2211,Z2211⟩,⟨(R Z3023 u60 60),Z7840,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u76 Z498 76),Z5213,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1497 93),(R Z5819 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2359 109),(R Z7036 u6 6),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3304⟩,⟨⟨(R u16 Z787 16),(R Z5382 u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1736,(R (R (R Z6122 u7 7) u24 24) u88 88),Z1736,Z1736⟩,⟨(R u113 Z2556 113),Z7364,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3716⟩,⟨⟨(R u29 Z1044 29),Z5580,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1967,Z6500,Z1967,Z1967⟩,⟨Z2779,(R (R Z7653 u24 24) u88 88),Z2779,Z2779⟩,Z4336⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z5107 u103 103),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1391,(R (R Z5747 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2239,(R Z6855 u4 4),Z2239,Z2239⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u76 Z547 76),(R (R Z5255 u60 60) u124 124),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1531 93),(R (R Z5840 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),(R (R (R Z7117 u7 7) u24 24) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3427⟩,⟨⟨Z922,Z5453,Z922,Z922⟩,⟨Z1786,(R (R Z6188 u24 24) u88 88),Z1786,Z1786⟩,⟨(R u113 Z2613 113),(R (R Z7510 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3799⟩,⟨⟨Z1141,(R Z5627 u103 103),Z1141,Z1141⟩,⟨(R u40 Z2036 40),Z6578,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2820,(R (R Z7683 u24 24) u88 88),Z2820,Z2820⟩,(R (R Z4502 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4616,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1254,(R Z5672 u103 103),Z1254,Z1254⟩,⟨Z2136,Z6708,Z2136,Z2136⟩,⟨(R (R Z2890 u88 88) u104 104),Z7730,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z5154 u60 60) u124 124),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R Z1439 u12 12) u60 60),(R (R Z5780 u60 60) u124 124),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R Z2289 u124 124),(R (R (R Z6959 u6 6) u24 24) u88 88),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3235⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z5295 u60 60) u124 124),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1583 93),(R (R Z5872 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2510 113),(R (R Z7227 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3536⟩,⟨⟨Z972,(R (R Z5503 u60 60) u124 124),Z972,Z972⟩,⟨(R u40 Z1835 40),Z6368,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2676 u124 124),(R (R Z7575 u24 24) u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4706,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1330,(R (R Z5705 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2184,(R Z6800 u4 4),Z2184,Z2184⟩,⟨Z2982,Z7785,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z447 65),Z5189,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1485 93),(R (R Z5799 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),(R Z7002 u6 6),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3273⟩,⟨⟨Z722,Z5347,Z722,Z722⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6026 u4 4),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),Z7313,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3619⟩,⟨⟨Z1025,Z5550,Z1025,Z1025⟩,⟨(R Z1870 u104 104),(R (R Z6454 u24 24) u88 88),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2762,(R (R Z7636 u24 24) u88 88),Z2762,Z2762⟩,Z4182⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5070 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1357,(R Z5730 u103 103),Z1357,Z1357⟩,⟨Z2221,(R Z6829 u4 4),Z2221,Z2221⟩,Z3042⟩,⟨⟨Z502,(R (R Z5219 u60 60) u124 124),Z502,Z502⟩,⟨(R u29 Z1502 29),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2363 109),(R Z7067 u7 7),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3311 u124 124)⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z5388,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1752,(R Z6142 u7 7),Z1752,Z1752⟩,⟨Z2575,Z7397,Z2575,Z2575⟩,Z3726⟩,⟨⟨(R u93 Z1082 93),Z5588,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1971 u104 104),Z6532,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2783,(R (R Z7659 u24 24) u88 88),Z2783,Z2783⟩,Z4382⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5114,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1401,(R (R Z5751 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2243,(R Z6871 u4 4),Z2243,Z2243⟩,Z3158⟩,⟨⟨Z555,Z5261,Z555,Z555⟩,⟨(R u93 Z1535 93),Z5852,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2435,(R Z7131 u7 7),Z2435,Z2435⟩,Z3456⟩,⟨⟨Z926,Z5462,Z926,Z926⟩,⟨Z1800,Z6224,Z1800,Z1800⟩,⟨(R u113 Z2617 113),Z7522,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3843⟩,⟨⟨(R Z1145 u88 88),(R (R Z5640 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 Z2042 40),Z6596,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R Z2834 u103 103),(R (R Z7687 u24 24) u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z4538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4656,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1287 93),(R Z5681 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,(R (R Z6724 u4 4) u6 6),Z2156,Z2156⟩,⟨(R u113 Z2921 113),Z7738,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z343,Z5163,Z343,Z343⟩,⟨(R u76 Z1445 76),Z5785,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2314 109),(R (R (R Z6971 u6 6) u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3245⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5307 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1593 93),(R Z5980 u4 4),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),(R (R Z7236 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3566⟩,⟨⟨Z985,Z5522,Z985,Z985⟩,⟨Z1852,(R (R Z6402 u24 24) u88 88),Z1852,Z1852⟩,⟨(R u113 Z2708 113),Z7583,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4716,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1342,(R (R Z5714 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2188,(R Z6812 u4 4),Z2188,Z2188⟩,⟨(R Z2993 u124 124),Z7796,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z483 u12 12),Z5194,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1489 93),Z5807,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),(R Z7017 u6 6),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3280⟩,⟨⟨(R Z773 u80 80),Z5358,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6068 u6 6),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7332 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3637⟩,⟨⟨Z1035,(R Z5561 u103 103),Z1035,Z1035⟩,⟨(R u109 Z1906 109),(R (R Z6470 u24 24) u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,(R (R Z7640 u24 24) u88 88),Z2770,Z2770⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5079,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1368,Z5736,Z1368,Z1368⟩,⟨Z2229,(R Z6841 u4 4),Z2229,Z2229⟩,(R Z3046 u124 124)⟩,⟨⟨(R Z536 u12 12),(R Z5227 u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1507 29),(R Z5830 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2385 45),(R Z7091 u7 7),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5409 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1757,(R Z6153 u7 7),Z1757,Z1757⟩,⟨(R u49 Z2589 49),Z7496,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3733⟩,⟨⟨Z1095,Z5603,Z1095,Z1095⟩,⟨(R Z1976 u104 104),Z6544,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2787,(R (R Z7673 u24 24) u88 88),Z2787,Z2787⟩,Z4434⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5128,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1407,Z5757,Z1407,Z1407⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z6881 u4 4),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3182⟩,⟨⟨(R u76 Z593 76),Z5267,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1554 29),Z5859,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2473,(R Z7152 u7 7),Z2473,Z2473⟩,Z3465⟩,⟨⟨Z932,Z5476,Z932,Z932⟩,⟨Z1815,Z6240,Z1815,Z1815⟩,⟨(R Z2650 u60 60),Z7534,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3861⟩,⟨⟨(R (R Z1171 u7 7) u24 24),(R (R Z5651 u60 60) u124 124),(R (R Z1171 u7 7) u24 24),(R (R Z1171 u7 7) u24 24)⟩,⟨(R u40 (R u8 Z2048 8) 40),Z6640,(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,⟨(R Z2838 u103 103),Z7698,(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z4550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4668,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1304,(R (R Z5690 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2171,(R (R Z6744 u4 4) u7 7),Z2171,Z2171⟩,⟨(R u113 Z2934 113),Z7757,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z5171 u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u76 Z1453 76),(R Z5789 u103 103),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2318 109),(R (R (R Z6976 u6 6) u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3260⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5311 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u16 Z1625 16),(R Z5992 u4 4),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2518 113),Z7258,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3582⟩,⟨⟨Z991,(R (R Z5529 u60 60) u124 124),Z991,Z991⟩,⟨Z1859,Z6414,Z1859,Z1859⟩,⟨(R u113 Z2720 113),Z7599,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4726 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1347,(R (R Z5722 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2199,(R (R (R Z6820 u4 4) u24 24) u88 88),Z2199,Z2199⟩,⟨Z2997,Z7821,Z2997,Z2997⟩⟩,⟨⟨Z491,Z5206,Z491,Z491⟩,⟨(R u93 Z1493 93),Z5813,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2339 45),(R Z7022 u6 6),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3294⟩,⟨⟨(R u16 Z780 16),(R (R Z5370 u60 60) u124 124),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1712,(R Z6084 u6 6),Z1712,Z1712⟩,⟨(R u113 Z2552 113),(R (R Z7340 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3644⟩,⟨⟨Z1039,(R (R Z5574 u60 60) u124 124),Z1039,Z1039⟩,⟨(R u40 Z1936 40),(R (R Z6480 u24 24) u88 88),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2774,(R (R Z7645 u24 24) u88 88),Z2774,Z2774⟩,Z4240⟩⟩,⟨⟨⟨(R u76 Z176 76),Z5093,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1382,Z5742,Z1382,Z1382⟩,⟨Z2235,(R Z6847 u4 4),Z2235,Z2235⟩,(R Z3050 u124 124)⟩,⟨⟨(R u76 Z543 76),Z5234,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1527 93),(R Z5834 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2396 45),(R (R (R Z7113 u7 7) u24 24) u88 88),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3337⟩,⟨⟨Z906,(R (R Z5416 u60 60) u124 124),Z906,Z906⟩,⟨Z1762,(R Z6167 u7 7),Z1762,Z1762⟩,⟨(R u113 Z2603 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3763⟩,⟨⟨(R (R Z1121 u6 6) u24 24),Z5613,(R (R Z1121 u6 6) u24 24),(R (R Z1121 u6 6) u24 24)⟩,⟨(R u40 Z2031 40),Z6566,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2807,(R (R Z7677 u24 24) u88 88),Z2807,Z2807⟩,Z4456⟩⟩,⟨⟨⟨Z283,(R Z5140 u103 103),Z283,Z283⟩,⟨Z1411,(R Z5764 u103 103),Z1411,Z1411⟩,⟨(R u76 Z2272 76),(R (R (R Z6905 u6 6) u24 24) u88 88),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3199⟩,⟨⟨(R u76 Z600 76),Z5281,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u29 Z1564 29),Z5864,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7164 u7 7),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3496⟩,⟨⟨Z941,(R Z5486 u103 103),Z941,Z941⟩,⟨Z1820,Z6260,Z1820,Z1820⟩,⟨(R Z2654 u60 60),Z7550,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3874⟩,⟨⟨Z1190,Z5658,Z1190,Z1190⟩,⟨(R u45 Z2084 45),Z6660,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u40 Z2846 40),Z7704,(R u40 Z2846 40),(R u40 Z2846 40)⟩,(R (R Z4580 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4610 u60 60) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1198 u88 88),(R (R Z5669 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2122 109),Z6701,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2871,Z7720,Z2871,Z2871⟩⟩,⟨⟨(R Z294 u72 72),Z5148,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1418,Z5777,Z1418,Z1418⟩,⟨(R u76 Z2281 76),(R Z6926 u6 6),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3209⟩,⟨⟨(R u76 Z611 76),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1580 93),(R (R Z5869 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),Z7209,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3527⟩,⟨⟨Z969,Z5499,Z969,Z969⟩,⟨(R u40 Z1829 40),(R (R Z6356 u24 24) u88 88),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2670,(R (R Z7568 u24 24) u88 88),Z2670,Z2670⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4696,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1327,(R (R Z5699 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2180,(R (R (R Z6794 u4 4) u24 24) u88 88),Z2180,Z2180⟩,⟨Z2965,Z7780,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z434 65),Z5186,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1477 29),(R Z5795 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),(R Z6982 u6 6),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3267⟩,⟨⟨(R Z719 u80 80),Z5340,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1654 u88 88),(R Z6008 u4 4),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2524 49),Z7291,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3613⟩,⟨⟨Z1019,Z5545,Z1019,Z1019⟩,⟨(R Z1867 u104 104),Z6440,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2749,Z7630,Z2749,Z2749⟩,Z4176⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5066,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1354,(R Z5727 u103 103),Z1354,Z1354⟩,⟨Z2212,(R (R (R Z6826 u4 4) u24 24) u88 88),Z2212,Z2212⟩,⟨Z3037,Z7841,Z3037,Z3037⟩⟩,⟨⟨(R u76 Z499 76),(R Z5214 u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1498 93),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2360 109),(R Z7049 u7 7),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3305⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z5383,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1737,(R (R (R Z6124 u7 7) u24 24) u88 88),Z1737,Z1737⟩,⟨(R u113 Z2557 113),Z7377,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3719⟩,⟨⟨(R u93 Z1070 93),(R (R Z5581 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1968,Z6508,Z1968,Z1968⟩,⟨Z2780,(R (R Z7654 u24 24) u88 88),Z2780,Z2780⟩,Z4356⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5110,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1394,Z5748,Z1394,Z1394⟩,⟨Z2240,(R Z6863 u4 4),Z2240,Z2240⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u76 Z548 76),Z5256,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1532 93),(R (R Z5844 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2420 109),(R Z7124 u7 7),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3430⟩,⟨⟨Z923,Z5457,Z923,Z923⟩,⟨Z1788,Z6192,Z1788,Z1788⟩,⟨(R u113 Z2614 113),(R (R Z7511 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3800⟩,⟨⟨(R Z1142 u88 88),(R (R (R Z5629 u60 60) u103 103) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 (R u8 Z2037 8) 40),Z6580,(R u40 (R u8 Z2037 8) 40),(R u40 (R u8 Z2037 8) 40)⟩,⟨Z2822,(R (R Z7684 u24 24) u88 88),Z2822,Z2822⟩,(R (R Z4504 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4630 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1255 29),Z5673,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2150,(R (R (R (R Z6719 u4 4) u6 6) u24 24) u88 88),Z2150,Z2150⟩,⟨(R (R Z2891 u88 88) u104 104),Z7731,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z298,Z5155,Z298,Z298⟩,⟨Z1440,Z5781,Z1440,Z1440⟩,⟨(R u45 Z2301 45),(R Z6961 u6 6),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3237⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R (R Z5300 u60 60) u124 124),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z5956 u4 4) u6 6),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),(R (R Z7229 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3540⟩,⟨⟨Z979,(R (R Z5506 u60 60) u124 124),Z979,Z979⟩,⟨Z1846,Z6392,Z1846,Z1846⟩,⟨(R Z2678 u124 124),(R (R Z7576 u24 24) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4710 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1335,(R (R Z5706 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2185,(R Z6803 u4 4),Z2185,Z2185⟩,⟨Z2989,Z7792,Z2989,Z2989⟩⟩,⟨⟨Z455,(R (R Z5190 u60 60) u124 124),Z455,Z455⟩,⟨(R u93 Z1486 93),Z5801,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),(R Z7003 u6 6),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3274⟩,⟨⟨(R Z750 u7 7),(R (R Z5349 u60 60) u124 124),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z6054 u6 6) u24 24) u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),Z7314,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3620⟩,⟨⟨Z1029,Z5552,Z1029,Z1029⟩,⟨Z1871,(R (R Z6456 u24 24) u88 88),Z1871,Z1871⟩,⟨Z2763,(R (R Z7637 u24 24) u88 88),Z2763,Z2763⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5072,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1358,(R Z5731 u103 103),Z1358,Z1358⟩,⟨Z2223,(R Z6830 u4 4),Z2223,Z2223⟩,Z3043⟩,⟨⟨Z510,Z5220,Z510,Z510⟩,⟨(R u29 Z1504 29),(R Z5827 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2364 109),(R (R (R Z7083 u7 7) u24 24) u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3312 u124 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5394 u60 60) u103 103) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1753,(R Z6146 u7 7),Z1753,Z1753⟩,⟨(R u49 Z2576 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3729⟩,⟨⟨(R u93 Z1083 93),Z5592,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1972 u104 104),Z6534,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2784,(R (R Z7667 u24 24) u88 88),Z2784,Z2784⟩,Z4402⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5117,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1402,(R Z5753 u103 103),Z1402,Z1402⟩,⟨Z2244,(R Z6872 u4 4),Z2244,Z2244⟩,Z3169⟩,⟨⟨Z556,Z5263,Z556,Z556⟩,⟨(R u93 Z1536 93),Z5853,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u40 (R u16 Z2453 16) 40),(R Z7138 u7 7),(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,Z3458⟩,⟨⟨Z927,Z5468,Z927,Z927⟩,⟨(R Z1812 u103 103),Z6228,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2628,Z7525,Z2628,Z2628⟩,Z3849⟩,⟨⟨(R Z1147 u88 88),(R (R Z5644 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u40 (R u8 Z2043 8) 40),Z6630,(R u40 (R u8 Z2043 8) 40),(R u40 (R u8 Z2043 8) 40)⟩,⟨Z2835,Z7688,Z2835,Z2835⟩,Z4540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4660,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1292 93),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2158,(R (R Z6729 u4 4) u6 6),Z2158,Z2158⟩,⟨(R u113 Z2927 113),Z7739,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z347 u72 72),(R Z5167 u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u76 Z1447 76),(R (R Z5786 u60 60) u124 124),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2315 109),(R (R (R Z6972 u6 6) u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3246⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5308,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1594 93),(R (R (R Z5982 u4 4) u24 24) u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2515 113),(R (R Z7237 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3572⟩,⟨⟨Z986,Z5523,Z986,Z986⟩,⟨Z1853,(R (R Z6404 u24 24) u88 88),Z1853,Z1853⟩,⟨(R u113 Z2713 113),Z7584,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4718,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1343,(R Z5717 u103 103),Z1343,Z1343⟩,⟨Z2189,(R Z6815 u4 4),Z2189,Z2189⟩,⟨(R Z2994 u124 124),Z7818,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u76 Z486 76),Z5196,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1490 93),(R (R Z5808 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2335 45),(R Z7019 u6 6),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3284⟩,⟨⟨(R Z774 u80 80),(R (R Z5360 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6074 u6 6),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7334 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3639⟩,⟨⟨(R Z1036 u88 88),(R (R (R Z5563 u60 60) u103 103) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1917 109),(R (R Z6472 u24 24) u88 88),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2771,(R (R Z7641 u24 24) u88 88),Z2771,Z2771⟩,Z4234⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5080 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1369,Z5737,Z1369,Z1369⟩,⟨Z2230,(R Z6842 u4 4),Z2230,Z2230⟩,(R Z3047 u124 124)⟩,⟨⟨(R u76 Z539 76),Z5230,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1508 29),(R Z5831 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2393 45),(R Z7094 u7 7),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3323⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5412 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1759,(R Z6154 u7 7),Z1759,Z1759⟩,⟨(R u49 Z2590 49),Z7500,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3735⟩,⟨⟨Z1102,(R (R Z5605 u60 60) u124 124),Z1102,Z1102⟩,⟨(R u40 Z1978 40),Z6546,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2795,(R (R Z7674 u24 24) u88 88),Z2795,Z2795⟩,(R Z4438 u103 103)⟩⟩,⟨⟨⟨Z244,Z5129,Z244,Z244⟩,⟨Z1408,(R (R Z5758 u60 60) u124 124),Z1408,Z1408⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z6882 u4 4),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z3183⟩,⟨⟨(R u76 Z594 76),(R Z5269 u103 103),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1555 29),(R (R Z5860 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2482 u104 104),(R Z7156 u7 7),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3467⟩,⟨⟨Z933,(R (R Z5478 u60 60) u124 124),Z933,Z933⟩,⟨(R Z1817 u103 103),Z6244,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2651,Z7536,Z2651,Z2651⟩,Z3866⟩,⟨⟨(R (R Z1172 u7 7) u24 24),Z5653,(R (R Z1172 u7 7) u24 24),(R (R Z1172 u7 7) u24 24)⟩,⟨(R u40 (R u8 Z2049 8) 40),Z6650,(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,⟨(R Z2839 u103 103),Z7699,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4682 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1307,Z5694,Z1307,Z1307⟩,⟨Z2176,(R (R Z6746 u4 4) u7 7),Z2176,Z2176⟩,⟨(R u113 Z2939 113),Z7776,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5173,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u76 Z1456 76),(R Z5791 u103 103),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2319 109),(R (R (R Z6977 u6 6) u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3261⟩,⟨⟨Z671,Z5312,Z671,Z671⟩,⟨(R Z1628 u24 24),(R Z5994 u4 4),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2519 113),Z7259,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3589⟩,⟨⟨Z993,(R Z5534 u103 103),Z993,Z993⟩,⟨Z1860,Z6416,Z1860,Z1860⟩,⟨(R u113 Z2726 113),Z7612,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4728 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1348,Z5723,Z1348,Z1348⟩,⟨Z2204,(R (R (R Z6822 u4 4) u24 24) u88 88),Z2204,Z2204⟩,⟨(R Z2998 u124 124),Z7830,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z495,Z5207,Z495,Z495⟩,⟨(R u93 Z1494 93),(R (R Z5814 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),(R Z7024 u6 6),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3298⟩,⟨⟨(R u16 Z781 16),Z5376,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1723,(R Z6106 u7 7),Z1723,Z1723⟩,⟨(R u113 Z2553 113),(R (R Z7341 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3649⟩,⟨⟨(R Z1040 u88 88),Z5576,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1956,(R (R Z6484 u24 24) u88 88),Z1956,Z1956⟩,⟨Z2775,(R (R Z7646 u24 24) u88 88),Z2775,Z2775⟩,(R (R Z4242 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5097,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1383,(R (R Z5744 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2236,(R Z6849 u4 4),Z2236,Z2236⟩,Z3051⟩,⟨⟨(R u76 Z544 76),Z5242,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1528 93),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2398 45),(R (R (R Z7114 u7 7) u24 24) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3339⟩,⟨⟨Z907,Z5438,Z907,Z907⟩,⟨Z1763,Z6172,Z1763,Z1763⟩,⟨(R u113 Z2604 113),(R (R Z7505 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3793⟩,⟨⟨Z1127,(R (R Z5614 u60 60) u124 124),Z1127,Z1127⟩,⟨(R u40 Z2032 40),Z6568,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2815,(R (R Z7678 u24 24) u88 88),Z2815,Z2815⟩,(R (R Z4458 u60 60) u124 124)⟩⟩,⟨⟨⟨Z290,Z5141,Z290,Z290⟩,⟨Z1412,(R (R (R Z5765 u60 60) u103 103) u124 124),Z1412,Z1412⟩,⟨Z2273,(R (R (R Z6920 u6 6) u24 24) u88 88),Z2273,Z2273⟩,Z3205⟩,⟨⟨(R u76 Z601 76),(R (R Z5282 u60 60) u124 124),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1565 29),Z5865,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7172 u7 7),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3498⟩,⟨⟨Z958,Z5489,Z958,Z958⟩,⟨Z1821,Z6268,Z1821,Z1821⟩,⟨Z2660,Z7552,Z2660,Z2660⟩,Z3875⟩,⟨⟨Z1193,(R (R Z5660 u60 60) u124 124),Z1193,Z1193⟩,⟨(R u109 Z2110 109),Z6662,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u40 Z2852 40),Z7712,(R u40 Z2852 40),(R u40 Z2852 40)⟩,Z4584⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4612 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1199 u88 88),Z5670,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2128 109),Z6704,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2877,Z7722,Z2877,Z2877⟩⟩,⟨⟨(R Z295 u72 72),(R Z5149 u103 103),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1424,Z5778,Z1424,Z1424⟩,⟨(R u76 Z2283 76),(R Z6930 u6 6),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3211⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z5290 u103 103),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5870 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),Z7218,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3530⟩,⟨⟨Z970,(R (R Z5500 u60 60) u124 124),Z970,Z970⟩,⟨(R u40 Z1830 40),Z6360,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2673,(R (R Z7569 u24 24) u88 88),Z2673,Z2673⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4698 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1328,(R (R Z5702 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2182,(R Z6795 u4 4),Z2182,Z2182⟩,⟨(R Z2970 u60 60),Z7783,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5187 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1483 29),Z5797,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2324 109),(R Z6992 u6 6),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3268⟩,⟨⟨(R Z720 u80 80),Z5342,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1655 u80 80),(R Z6012 u4 4),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2525 49),(R (R Z7308 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3614⟩,⟨⟨Z1023,Z5546,Z1023,Z1023⟩,⟨Z1868,Z6444,Z1868,Z1868⟩,⟨Z2750,(R (R Z7633 u24 24) u88 88),Z2750,Z2750⟩,(R (R Z4178 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5068,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1355,(R Z5728 u103 103),Z1355,Z1355⟩,⟨Z2218,(R (R (R Z6827 u4 4) u24 24) u88 88),Z2218,Z2218⟩,Z3038⟩,⟨⟨(R u76 Z500 76),Z5217,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1499 93),(R Z5823 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2361 109),(R (R (R Z7056 u7 7) u24 24) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3306⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z5385,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1749,(R Z6134 u7 7),Z1749,Z1749⟩,⟨(R u113 Z2558 113),Z7386,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3724⟩,⟨⟨(R u93 Z1076 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1969,Z6524,Z1969,Z1969⟩,⟨Z2781,(R (R Z7657 u24 24) u88 88),Z2781,Z2781⟩,(R (R Z4358 u60 60) u124 124)⟩⟩,⟨⟨⟨Z194,Z5111,Z194,Z194⟩,⟨Z1395,Z5749,Z1395,Z1395⟩,⟨Z2241,(R Z6866 u4 4),Z2241,Z2241⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z550,Z5259,Z550,Z550⟩,⟨(R u93 Z1533 93),(R (R Z5847 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2421 109),(R Z7128 u7 7),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3451⟩,⟨⟨Z924,Z5459,Z924,Z924⟩,⟨Z1789,Z6200,Z1789,Z1789⟩,⟨(R u113 Z2615 113),Z7517,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3823⟩,⟨⟨(R Z1143 u88 88),(R (R Z5635 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 (R u8 Z2039 8) 40),Z6588,(R u40 (R u8 Z2039 8) 40),(R u40 (R u8 Z2039 8) 40)⟩,⟨Z2828,(R (R Z7685 u24 24) u88 88),Z2828,Z2828⟩,Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4638 u60 60) u103 103) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1281 93),(R (R Z5677 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2151,(R (R Z6720 u4 4) u6 6),Z2151,Z2151⟩,⟨(R (R Z2892 u88 88) u104 104),Z7732,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z299 u72 72),Z5161,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u76 Z1442 76),Z5782,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2312 45),(R Z6965 u6 6),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3242⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R (R Z5304 u60 60) u124 124),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1591 93),(R Z5974 u4 4),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),(R (R Z7231 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3563⟩,⟨⟨Z983,(R (R Z5507 u60 60) u124 124),Z983,Z983⟩,⟨Z1847,Z6396,Z1847,Z1847⟩,⟨(R Z2679 u124 124),(R (R Z7577 u24 24) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4712 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1336,Z5707,Z1336,Z1336⟩,⟨Z2186,(R (R (R Z6806 u4 4) u24 24) u88 88),Z2186,Z2186⟩,⟨Z2991,Z7793,Z2991,Z2991⟩⟩,⟨⟨Z459,(R (R Z5191 u60 60) u124 124),Z459,Z459⟩,⟨(R u93 Z1487 93),Z5803,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,(R Z7007 u6 6),Z2329,Z2329⟩,Z3278⟩,⟨⟨(R Z771 u80 80),Z5352,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6056 u6 6) u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z7318,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3632⟩,⟨⟨Z1030,Z5555,Z1030,Z1030⟩,⟨(R u45 Z1873 45),(R (R Z6460 u24 24) u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2764,(R (R Z7638 u24 24) u88 88),Z2764,Z2764⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5076,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1359,Z5733,Z1359,Z1359⟩,⟨Z2224,(R Z6833 u4 4),Z2224,Z2224⟩,Z3044⟩,⟨⟨Z512,Z5221,Z512,Z512⟩,⟨(R u29 Z1505 29),(R Z5828 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2365 109),(R Z7084 u7 7),(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R Z3313 u124 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5400 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,(R Z6148 u7 7),Z1755,Z1755⟩,⟨(R u49 Z2578 49),Z7492,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3730⟩,⟨⟨(R u93 Z1088 93),Z5593,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1973 u104 104),Z6536,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2785,(R (R Z7671 u24 24) u88 88),Z2785,Z2785⟩,(R (R Z4410 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5122,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1404,Z5754,Z1404,Z1404⟩,⟨(R Z2263 u60 60),(R Z6873 u4 4),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3180⟩,⟨⟨Z557,Z5264,Z557,Z557⟩,⟨Z1552,(R (R Z5854 u60 60) u124 124),Z1552,Z1552⟩,⟨(R u40 (R u16 Z2455 16) 40),(R Z7139 u7 7),(R u40 (R u16 Z2455 16) 40),(R u40 (R u16 Z2455 16) 40)⟩,Z3460⟩,⟨⟨Z930,(R (R Z5470 u60 60) u124 124),Z930,Z930⟩,⟨(R Z1813 u103 103),Z6230,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2647,Z7532,Z2647,Z2647⟩,Z3855⟩,⟨⟨Z1148,(R (R Z5647 u60 60) u124 124),Z1148,Z1148⟩,⟨(R u40 (R u8 Z2045 8) 40),Z6632,(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,⟨(R Z2836 u103 103),Z7694,(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R (R Z4542 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4662 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1293 93),(R Z5685 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2159,(R (R (R (R Z6736 u4 4) u7 7) u24 24) u88 88),Z2159,Z2159⟩,⟨(R u113 Z2928 113),Z7754,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z5168 u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1450,(R (R Z5787 u60 60) u124 124),Z1450,Z1450⟩,⟨(R u109 Z2316 109),(R (R (R Z6973 u6 6) u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3258⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5309,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1595 93),(R (R (R Z5984 u4 4) u24 24) u88 88),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2516 113),Z7239,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3575⟩,⟨⟨Z988,(R Z5524 u103 103),Z988,Z988⟩,⟨Z1854,Z6408,Z1854,Z1854⟩,⟨(R u113 Z2714 113),Z7588,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4722 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1344,Z5719,Z1344,Z1344⟩,⟨Z2197,(R (R (R Z6818 u4 4) u24 24) u88 88),Z2197,Z2197⟩,⟨(R Z2995 u124 124),Z7819,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u76 Z488 76),Z5203,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1491 93),Z5809,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2336 45),(R Z7020 u6 6),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3292⟩,⟨⟨Z776,Z5362,Z776,Z776⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6076 u6 6),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z7336 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3641⟩,⟨⟨(R Z1037 u88 88),(R (R Z5569 u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1920 u103 103),(R (R Z6474 u24 24) u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2772,(R (R Z7642 u24 24) u88 88),Z2772,Z2772⟩,Z4236⟩⟩,⟨⟨⟨Z139,Z5083,Z139,Z139⟩,⟨Z1370,Z5739,Z1370,Z1370⟩,⟨Z2231,(R Z6845 u4 4),Z2231,Z2231⟩,(R Z3048 u124 124)⟩,⟨⟨(R u76 Z541 76),Z5231,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1509 29),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2394 45),(R (R (R Z7107 u7 7) u24 24) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3328⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5413,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1760,(R Z6156 u7 7),Z1760,Z1760⟩,⟨(R u49 Z2591 49),(R (R Z7501 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3737⟩,⟨⟨(R (R Z1118 u6 6) u24 24),Z5611,(R (R Z1118 u6 6) u24 24),(R (R Z1118 u6 6) u24 24)⟩,⟨(R u40 Z1980 40),Z6548,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2796,(R (R Z7675 u24 24) u88 88),Z2796,Z2796⟩,Z4444⟩⟩,⟨⟨⟨Z281,(R (R Z5135 u60 60) u124 124),Z281,Z281⟩,⟨Z1409,(R Z5762 u103 103),Z1409,Z1409⟩,⟨Z2269,(R Z6883 u4 4),Z2269,Z2269⟩,Z3195⟩,⟨⟨(R u76 Z595 76),(R (R Z5274 u60 60) u124 124),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u29 Z1556 29),(R (R Z5861 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7158 u7 7),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3489⟩,⟨⟨Z934,(R Z5481 u103 103),Z934,Z934⟩,⟨Z1818,(R (R Z6248 u24 24) u88 88),Z1818,Z1818⟩,⟨(R Z2652 u60 60),Z7537,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3868⟩,⟨⟨(R (R Z1173 u7 7) u24 24),(R Z5655 u103 103),(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,⟨(R u40 (R u8 Z2050 8) 40),Z6652,(R u40 (R u8 Z2050 8) 40),(R u40 (R u8 Z2050 8) 40)⟩,⟨Z2840,Z7700,Z2840,Z2840⟩,(R Z4558 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4684 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1321,(R (R Z5695 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2177,(R Z6755 u4 4),Z2177,Z2177⟩,⟨Z2942,Z7777,Z2942,Z2942⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z5175 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1461 u124 124),(R Z5792 u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2320 109),(R (R (R Z6978 u6 6) u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3263⟩,⟨⟨(R Z696 u6 6),Z5318,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1639,(R Z5996 u4 4),Z1639,Z1639⟩,⟨(R u113 Z2521 113),Z7262,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3591⟩,⟨⟨Z998,Z5538,Z998,Z998⟩,⟨Z1864,Z6422,Z1864,Z1864⟩,⟨Z2731,Z7618,Z2731,Z2731⟩,Z4156⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5062,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1350,Z5724,Z1350,Z1350⟩,⟨Z2209,(R (R (R Z6823 u4 4) u24 24) u88 88),Z2209,Z2209⟩,⟨Z2999,Z7831,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z496 76),Z5208,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1495 93),(R (R Z5815 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),(R Z7025 u6 6),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3299⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z5377,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1733,(R Z6114 u7 7),Z1733,Z1733⟩,⟨(R u113 Z2554 113),(R (R Z7342 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3689⟩,⟨⟨(R Z1041 u88 88),Z5577,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1957,(R (R Z6488 u24 24) u88 88),Z1957,Z1957⟩,⟨Z2776,(R (R Z7650 u24 24) u88 88),Z2776,Z2776⟩,(R (R Z4244 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5098,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1388,Z5745,Z1388,Z1388⟩,⟨Z2237,(R Z6853 u4 4),Z2237,Z2237⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u76 Z545 76),(R (R Z5244 u60 60) u124 124),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1529 93),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z7115 u7 7) u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3413⟩,⟨⟨Z920,(R (R Z5440 u60 60) u124 124),Z920,Z920⟩,⟨Z1765,Z6180,Z1765,Z1765⟩,⟨(R u113 Z2605 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3794⟩,⟨⟨Z1131,Z5616,Z1131,Z1131⟩,⟨(R u40 Z2033 40),Z6574,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2817,(R (R Z7679 u24 24) u88 88),Z2817,Z2817⟩,(R (R Z4460 u60 60) u124 124)⟩⟩,⟨⟨⟨Z291,Z5143,Z291,Z291⟩,⟨Z1413,Z5769,Z1413,Z1413⟩,⟨(R u76 Z2275 76),(R Z6922 u6 6),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3206⟩,⟨⟨(R u76 Z605 76),Z5283,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1566 29),(R (R Z5866 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7185,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3503⟩,⟨⟨Z959,(R (R Z5491 u60 60) u124 124),Z959,Z959⟩,⟨(R u40 Z1823 40),Z6284,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2661,Z7554,Z2661,Z2661⟩,Z3876⟩,⟨⟨(R Z1195 u88 88),(R Z5664 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2115 109),Z6664,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u40 Z2854 40),Z7715,(R u40 Z2854 40),(R u40 Z2854 40)⟩,Z4586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1200,Z5671,Z1200,Z1200⟩,⟨Z2133,Z6706,Z2133,Z2133⟩,⟨(R (R Z2889 u88 88) u104 104),Z7723,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z296 u72 72),Z5153,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5779,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u76 Z2286 76),(R (R (R Z6947 u6 6) u24 24) u88 88),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3234⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z5291 u103 103),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1582 93),Z5871,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2509 113),Z7221,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3531⟩,⟨⟨Z971,Z5501,Z971,Z971⟩,⟨Z1832,Z6366,Z1832,Z1832⟩,⟨(R Z2675 u124 124),(R (R Z7572 u24 24) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4700 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1329,Z5703,Z1329,Z1329⟩,⟨Z2183,(R Z6797 u4 4),Z2183,Z2183⟩,⟨Z2978,Z7784,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z446 65),Z5188,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1484 93),Z5798,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),(R Z6994 u6 6),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3272⟩,⟨⟨(R Z721 u80 80),Z5345,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6020 u4 4),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),Z7311,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3615⟩,⟨⟨Z1024,(R (R Z5548 u60 60) u124 124),Z1024,Z1024⟩,⟨(R Z1869 u104 104),(R (R Z6452 u24 24) u88 88),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2754,(R (R Z7634 u24 24) u88 88),Z2754,Z2754⟩,(R (R Z4180 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5069,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1356,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1356,Z1356⟩,⟨Z2219,(R (R (R Z6828 u4 4) u24 24) u88 88),Z2219,Z2219⟩,Z3041⟩,⟨⟨(R u76 Z501 76),Z5218,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1501 29),(R Z5824 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),(R Z7066 u7 7),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3310⟩,⟨⟨(R u16 Z793 16),(R (R Z5387 u60 60) u124 124),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1751,(R Z6136 u7 7),Z1751,Z1751⟩,⟨Z2574,Z7395,Z2574,Z2574⟩,Z3725⟩,⟨⟨(R u93 Z1077 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1970,Z6528,Z1970,Z1970⟩,⟨Z2782,(R (R Z7658 u24 24) u88 88),Z2782,Z2782⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5112 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1396,(R (R Z5750 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2242,(R Z6870 u4 4),Z2242,Z2242⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z551,(R Z5260 u103 103),Z551,Z551⟩,⟨(R u93 Z1534 93),(R (R Z5851 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2424 109),(R Z7130 u7 7),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3454⟩,⟨⟨Z925,(R (R Z5461 u60 60) u124 124),Z925,Z925⟩,⟨Z1799,Z6216,Z1799,Z1799⟩,⟨(R u113 Z2616 113),Z7519,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3830⟩,⟨⟨(R Z1144 u88 88),Z5638,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 (R u8 Z2040 8) 40),Z6592,(R u40 (R u8 Z2040 8) 40),(R u40 (R u8 Z2040 8) 40)⟩,⟨Z2831,(R (R Z7686 u24 24) u88 88),Z2831,Z2831⟩,Z4534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1286 93),Z5678,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2152,(R (R Z6722 u4 4) u6 6),Z2152,Z2152⟩,⟨(R u49 Z2895 49),Z7735,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z340,(R (R Z5162 u60 60) u124 124),Z340,Z340⟩,⟨Z1444,(R (R Z5783 u60 60) u124 124),Z1444,Z1444⟩,⟨(R u109 Z2313 109),(R Z6967 u6 6),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3244⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5305,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1592 93),(R Z5978 u4 4),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2513 113),(R (R Z7235 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3564⟩,⟨⟨Z984,(R (R Z5518 u60 60) u124 124),Z984,Z984⟩,⟨Z1848,Z6400,Z1848,Z1848⟩,⟨(R Z2680 u124 124),Z7579,(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4714,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1341,Z5712,Z1341,Z1341⟩,⟨Z2187,(R Z6807 u4 4),Z2187,Z2187⟩,⟨Z2992,Z7794,Z2992,Z2992⟩⟩,⟨⟨Z478,Z5193,Z478,Z478⟩,⟨(R u93 Z1488 93),(R (R Z5804 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2332 45),(R Z7016 u6 6),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3279⟩,⟨⟨(R Z772 u80 80),Z5354,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6060 u6 6),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z7320 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3633⟩,⟨⟨Z1031,(R Z5560 u103 103),Z1031,Z1031⟩,⟨(R u109 Z1905 109),(R (R Z6468 u24 24) u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2769,(R (R Z7639 u24 24) u88 88),Z2769,Z2769⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5077,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1360,(R (R Z5735 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2225,(R Z6839 u4 4),Z2225,Z2225⟩,Z3045⟩,⟨⟨Z531,Z5223,Z531,Z531⟩,⟨(R u29 Z1506 29),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2382,(R Z7086 u7 7),Z2382,Z2382⟩,(R Z3315 u124 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5405 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,(R Z6152 u7 7),Z1756,Z1756⟩,⟨(R u49 Z2579 49),Z7495,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3732⟩,⟨⟨Z1091,(R (R Z5595 u60 60) u124 124),Z1091,Z1091⟩,⟨(R Z1974 u104 104),Z6542,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2786,(R (R Z7672 u24 24) u88 88),Z2786,Z2786⟩,Z4430⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5124 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1406,Z5756,Z1406,Z1406⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z6875 u4 4),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3181⟩,⟨⟨Z564,(R (R Z5265 u60 60) u124 124),Z564,Z564⟩,⟨Z1553,(R (R Z5857 u60 60) u124 124),Z1553,Z1553⟩,⟨Z2467,(R Z7143 u7 7),Z2467,Z2467⟩,Z3462⟩,⟨⟨Z931,Z5475,Z931,Z931⟩,⟨(R Z1814 u103 103),Z6232,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2649 u60 60),Z7533,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3857⟩,⟨⟨(R (R Z1169 u7 7) u24 24),(R (R Z5650 u60 60) u124 124),(R (R Z1169 u7 7) u24 24),(R (R Z1169 u7 7) u24 24)⟩,⟨(R u40 (R u8 Z2046 8) 40),Z6636,(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,⟨(R Z2837 u103 103),Z7696,(R Z2837 u103 103),(R Z2837 u103 103)⟩,(R (R Z4544 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4664 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1299 93),(R Z5686 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2170,(R (R Z6742 u4 4) u7 7),Z2170,Z2170⟩,⟨(R u113 Z2933 113),Z7756,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z5169 u60 60) u103 103) u124 124),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u76 Z1451 76),Z5788,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2317 109),(R (R (R Z6975 u6 6) u24 24) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3259⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5310 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,(R Z5990 u4 4),Z1606,Z1606⟩,⟨(R u113 Z2517 113),Z7242,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3581⟩,⟨⟨Z989,Z5526,Z989,Z989⟩,⟨Z1858,Z6412,Z1858,Z1858⟩,⟨(R u113 Z2719 113),Z7598,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4724 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1345,Z5720,Z1345,Z1345⟩,⟨Z2198,(R (R (R Z6819 u4 4) u24 24) u88 88),Z2198,Z2198⟩,⟨(R Z2996 u124 124),Z7820,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z5205 u60 60) u124 124),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1492 93),(R (R Z5811 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2337 45),(R Z7021 u6 6),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3293⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z5368,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6080 u6 6),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z7339 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3642⟩,⟨⟨(R Z1038 u88 88),Z5573,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1924,(R (R Z6476 u24 24) u88 88),Z1924,Z1924⟩,⟨Z2773,(R (R Z7643 u24 24) u88 88),Z2773,Z2773⟩,Z4238⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z5085 u60 60) u124 124),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1380,(R (R Z5740 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2233,(R Z6846 u4 4),Z2233,Z2233⟩,(R Z3049 u124 124)⟩,⟨⟨(R u76 Z542 76),(R (R Z5232 u60 60) u124 124),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1510 29),(R Z5833 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2395 45),(R (R (R Z7111 u7 7) u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3333⟩,⟨⟨Z894,(R (R Z5415 u60 60) u124 124),Z894,Z894⟩,⟨Z1761,(R Z6162 u7 7),Z1761,Z1761⟩,⟨(R u113 Z2602 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3756⟩,⟨⟨(R (R Z1119 u6 6) u24 24),Z5612,(R (R Z1119 u6 6) u24 24),(R (R Z1119 u6 6) u24 24)⟩,⟨(R u40 Z1983 40),Z6564,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2797,(R (R Z7676 u24 24) u88 88),Z2797,Z2797⟩,Z4450⟩⟩,⟨⟨⟨Z282,Z5139,Z282,Z282⟩,⟨Z1410,(R Z5763 u103 103),Z1410,Z1410⟩,⟨Z2270,(R (R (R (R Z6889 u6 6) u7 7) u24 24) u88 88),Z2270,Z2270⟩,Z3196⟩,⟨⟨(R u76 Z599 76),Z5280,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1557 29),(R (R Z5863 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2484 u80 80),(R Z7159 u7 7),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3495⟩,⟨⟨Z936,(R (R (R Z5485 u60 60) u103 103) u124 124),Z936,Z936⟩,⟨(R u40 Z1819 40),Z6252,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2653 u60 60),Z7546,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3873⟩,⟨⟨Z1186,Z5656,Z1186,Z1186⟩,⟨(R u40 Z2051 40),Z6656,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨(R u40 Z2843 40),Z7702,(R u40 Z2843 40),(R u40 Z2843 40)⟩,Z4566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4688,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1322,Z5696,Z1322,Z1322⟩,⟨Z2178,(R Z6758 u4 4),Z2178,Z2178⟩,⟨Z2946,Z7778,Z2946,Z2946⟩⟩,⟨⟨Z406,(R (R Z5180 u60 60) u124 124),Z406,Z406⟩,⟨(R u29 Z1470 29),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2321 109),(R (R (R Z6979 u6 6) u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3264⟩,⟨⟨Z715,Z5323,Z715,Z715⟩,⟨Z1645,(R Z6004 u4 4),Z1645,Z1645⟩,⟨Z2522,Z7280,Z2522,Z2522⟩,Z3594⟩,⟨⟨Z1004,(R (R Z5539 u60 60) u124 124),Z1004,Z1004⟩,⟨(R Z1865 u104 104),Z6424,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2734,Z7619,Z2734,Z2734⟩,Z4164⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5064,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1352,(R Z5725 u103 103),Z1352,Z1352⟩,⟨Z2210,(R (R (R Z6824 u4 4) u24 24) u88 88),Z2210,Z2210⟩,⟨Z3018,Z7832,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z497 76),Z5210,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1496 93),Z5816,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),(R Z7028 u6 6),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3300⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (R Z5379 u60 60) u124 124),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1735,(R Z6118 u7 7),Z1735,Z1735⟩,⟨(R u113 Z2555 113),Z7356,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3710⟩,⟨⟨Z1042,(R (R Z5578 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1960,(R (R Z6492 u24 24) u88 88),Z1960,Z1960⟩,⟨Z2777,(R (R Z7651 u24 24) u88 88),Z2777,Z2777⟩,(R (R Z4302 u60 60) u124 124)⟩⟩,⟨⟨⟨Z183,(R (R Z5099 u60 60) u124 124),Z183,Z183⟩,⟨Z1389,Z5746,Z1389,Z1389⟩,⟨Z2238,(R Z6854 u4 4),Z2238,Z2238⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u76 Z546 76),Z5253,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1530 93),(R Z5837 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2411 109),(R (R (R Z7116 u7 7) u24 24) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3417⟩,⟨⟨Z921,(R (R Z5451 u60 60) u124 124),Z921,Z921⟩,⟨Z1770,Z6184,Z1770,Z1770⟩,⟨(R u113 Z2612 113),(R (R Z7509 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3797⟩,⟨⟨Z1140,(R (R Z5622 u60 60) u124 124),Z1140,Z1140⟩,⟨(R u40 (R u8 Z2034 8) 40),Z6576,(R u40 (R u8 Z2034 8) 40),(R u40 (R u8 Z2034 8) 40)⟩,⟨Z2818,(R (R Z7680 u24 24) u88 88),Z2818,Z2818⟩,Z4494⟩⟩,⟨⟨⟨Z292,Z5144,Z292,Z292⟩,⟨Z1414,(R (R Z5771 u60 60) u124 124),Z1414,Z1414⟩,⟨(R u76 Z2277 76),(R Z6923 u6 6),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3207⟩,⟨⟨(R u76 Z606 76),(R Z5287 u103 103),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u29 Z1568 29),(R (R Z5867 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2490 49),(R (R Z7203 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3505⟩,⟨⟨Z960,Z5495,Z960,Z960⟩,⟨(R u40 Z1824 40),Z6288,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2666,Z7565,Z2666,Z2666⟩,Z3877⟩,⟨⟨(R Z1196 u88 88),Z5665,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2116 109),Z6680,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2867,Z7718,Z2867,Z2867⟩,Z4606⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25632 ok25632)
