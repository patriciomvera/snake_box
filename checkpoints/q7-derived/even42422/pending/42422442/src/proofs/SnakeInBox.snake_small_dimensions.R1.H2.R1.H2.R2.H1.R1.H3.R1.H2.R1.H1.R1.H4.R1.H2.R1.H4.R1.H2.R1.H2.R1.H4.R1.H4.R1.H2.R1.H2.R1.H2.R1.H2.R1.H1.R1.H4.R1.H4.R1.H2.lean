import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s25954 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1144013269854871604) (lf 155653) (lf 155653)) (node (lf 9002857885867424759972) (lf 1008892085954936860) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15034163414) (lf 1130511270958104632) (lf 15034163414) (lf 15034163414)) (node (lf 3162383) (lf 9002947953457562779696) (lf 3162383) (lf 3162383))) (node (node (lf 12013707411) (lf 1144026463994478659) (lf 12013707411) (lf 12013707411)) (node (lf 4362575901) (lf 7896026214343152943150) (lf 4362575901) (lf 4362575901)) (node (lf 1990891) (lf 7674638245168773726220) (lf 1990891) (lf 1990891)) (node (lf 3342661) (lf 1153040265016705092) (lf 3342661) (lf 3342661))) (node (node (lf 1351843) (lf 819750793317302288) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 1135006070466281524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139104127393965) (lf 9002803822876323872788) (lf 139104127393965) (lf 139104127393965)) (lf 3506557)) (node (node (lf 8707709976289488437388) (lf 6420241642551826022428) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130855844003982) (lf 1008918473160163404) (lf 130855844003982) (lf 130855844003982)) (node (lf 7986913337) (lf 7674737337554715590692) (lf 7986913337) (lf 7986913337)) (lf 89620667334684))) (node (node (node (lf 2617368583) (lf 1144021519950659638) (lf 2617368583) (lf 2617368583)) (node (lf 135802102669479) (lf 7896017206044386557996) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056395) (lf 140754334285892) (lf 2056395) (lf 2056395)) (node (lf 3227941) (lf 7305793459875714990136) (lf 3227941) (lf 3227941))) (node (node (lf 98966516703378) (lf 117655261069379) (lf 98966516703378) (lf 98966516703378)) (node (lf 16980091053) (lf 1144009971320029230) (lf 16980091053) (lf 16980091053)) (node (lf 15906709733) (lf 7969885229540465754124) (lf 15906709733) (lf 15906709733)) (node (lf 3375445) (lf 9076770970644182138950) (lf 3375445) (lf 3375445))) (node (node (lf 10847144912192639614982) (lf 1008905279020367888) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453701) (lf 1135007169977581622) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856946281) (lf 1153056754470141972) (lf 62129856946281) (lf 62129856946281)) (lf 95662008287248)) (node (node (lf 131403519221903) (lf 8264925057125391384604) (lf 131403519221903) (lf 131403519221903)) (node (lf 16309215443) (lf 1144037459110920276) (lf 16309215443) (lf 16309215443)) (node (lf 2089211) (lf 1153052357497307172) (lf 2089211) (lf 2089211)) (lf 1144000075715338268))) (node (node (node (lf 42333143965709) (lf 105560633008192) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639157) (lf 94565516771372) (lf 12416639157) (lf 12416639157)) (node (lf 16980353229) (lf 1130534362850115672) (lf 16980353229) (lf 16980353229)) (node (lf 3359023) (lf 8781587028970692018232) (lf 3359023) (lf 3359023))) (node (node (lf 14563860629) (lf 138546787516483) (lf 14563860629) (lf 14563860629)) (node (lf 17114325175) (lf 1144009971320356910) (lf 17114325175) (lf 17114325175)) (node (lf 7449927719) (lf 9076870017950147264524) (lf 7449927719) (lf 7449927719)) (node (lf 3408225) (lf 9076843033735778336848) (lf 3408225) (lf 3408225))) (node (node (lf 1400875) (lf 963875879145439248) (lf 1400875) (lf 1400875)) (node (lf 59928551710789) (lf 1135007169977909302) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443662547) (lf 9076680872263355498518) (lf 16443662547) (lf 16443662547)) (lf 13086916624)) (node (node (lf 62126769446957) (lf 8264961085922410414108) (lf 62126769446957) (lf 62126769446957)) (node (lf 65426915254295) (lf 1130531059349127182) (lf 65426915254295) (lf 65426915254295)) (node (lf 2089087) (lf 9002947947960004640806) (lf 2089087) (lf 2089087)) (lf 1135001675037114412))) (node (node (node (lf 1215997189231337478) (lf 13087146056) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 417819) (lf 9298167914032467279916) (lf 417819) (lf 417819)) (node (lf 123709823844560) (lf 140754334629998) (lf 123709823844560) (lf 123709823844560)) (node (lf 3277113) (lf 7969885260326791331908) (lf 3277113) (lf 3277113))) (node (node (lf 120956816359564) (lf 85769423388688) (lf 120956816359564) (lf 120956816359564)) (node (lf 1153027620231151800) (lf 98961684234292) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282160193960349040712) (lf 7231952417295469838350) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3441009) (lf 9076861052532334362712) (lf 3441009) (lf 3441009))) (node (node (lf 90673421238059478307651596) (lf 1144026463994478608) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886822541) (lf 963875879145603136) (lf 130305886822541) (lf 130305886822541)) (node (lf 138554908639412) (lf 7231916400593078714404) (lf 138554908639412) (lf 138554908639412)) (lf 774708756574732316)) (node (node (lf 16308936883) (lf 1134992876326420508) (lf 16308936883) (lf 16308936883)) (node (lf 1108004270019068102) (lf 1130511269750145062) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 141304224555201) (lf 9076626843361478115376) (lf 141304224555201) (lf 141304224555201)) (lf 98960878886964)))) (node (node (node (node (lf 1204363) (lf 100060390514742) (lf 1204363) (lf 1204363)) (node (lf 9002857885867424645268) (lf 1144000075715706908) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1007709) (lf 1130531062167699512) (lf 1007709) (lf 1007709)) (node (lf 3195157) (lf 9002983982254581809200) (lf 3195157) (lf 3195157))) (node (node (lf 945853788350218387) (lf 123151745450051) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8389107765) (lf 9371765740242601426990) (lf 8389107765) (lf 8389107765)) (node (lf 1990819) (lf 7231952416195958210572) (lf 1990819) (lf 1990819)) (node (lf 3293511) (lf 1153051260133146692) (lf 3293511) (lf 3293511))) (node (node (lf 1351717) (lf 95663149137936) (lf 1351717) (lf 1351717)) (node (lf 13691822274) (lf 7527136373262611120182) (lf 13691822274) (lf 13691822274)) (node (lf 1135037413930401964) (lf 7305793440084505690132) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3408255)) (node (node (lf 61026184060967) (lf 774704903452196892) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388905489) (lf 8265105227498765598796) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852597337) (lf 1153030367264423972) (lf 7852597337) (lf 7852597337)) (lf 963856087936163868))) (node (node (node (lf 4765048839) (lf 918839882200670272) (lf 4765048839) (lf 4765048839)) (node (lf 7010591510958326464662) (lf 7084369473998944649260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321741) (lf 1130533262130511942) (lf 6510321741) (lf 6510321741)) (node (lf 3162407) (lf 8707746009480191049784) (lf 3162407) (lf 3162407))) (node (node (lf 10256777044238822162438) (lf 1144031961552699459) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592311) (lf 1008901980485746734) (lf 4362592311) (lf 4362592311)) (node (lf 16443613413) (lf 8707800028486463782924) (lf 16443613413) (lf 16443613413)) (node (lf 3539285) (lf 9076843028238220197958) (lf 3539285) (lf 3539285))) (node (node (lf 1035927981531652258) (lf 864791188308672528) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729796874311) (lf 8265060179407863906358) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129856913457) (lf 1153012774138593302) (lf 62129856913457) (lf 62129856913457)) (lf 100066497314832)) (node (node (lf 8781505959783715651750) (lf 7084360458003596869660) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 64327403610181) (lf 9298167937122211463254) (lf 64327403610181) (lf 64327403610181)) (node (lf 14020088513050675347548) (lf 9076590809066900946982) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 864785697394393132))) (node (node (node (lf 81000834017453136196747268) (lf 1135014321366990912) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12953526453) (lf 8265060173910305767468) (lf 12953526453) (lf 12953526453)) (node (lf 6510338135) (lf 140754334449752) (lf 6510338135) (lf 6510338135)) (node (lf 3178801) (lf 8560262128882793775160) (lf 3178801) (lf 3178801))) (node (node (lf 1515669) (lf 1144052854756982908) (lf 1515669) (lf 1515669)) (node (lf 1581121) (lf 8264961099116549947444) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 9002677718788222386190) (lf 16040927463) (lf 16040927463)) (node (lf 3514795) (lf 1153051260938453072) (lf 3514795) (lf 3514795))) (node (node (lf 15772000427) (lf 1144019866924613648) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 105558754000960) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 8707800033984021921814) (lf 2007157) (lf 2007157)) (lf 123156241842192)) (node (node (lf 11216124835161333678124) (lf 864776895194464284) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 103367511432038939215151126) (lf 1130531059751780372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544365527102) (lf 9076861025044543668262) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 864786790463569966))) (node (node (node (lf 1140973581) (lf 112161125466188) (lf 1140973581) (lf 1140973581)) (node (lf 1548459) (lf 9372080991117006307372) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 6493893502061884063756) (lf 843877) (lf 843877)) (node (lf 3506491) (lf 1153030369411907652) (lf 3506491) (lf 3506491))) (node (node (lf 12751913102) (lf 810742494416699408) (lf 12751913102) (lf 12751913102)) (node (lf 565315) (lf 918833287546896436) (lf 565315) (lf 565315)) (node (lf 15906726091) (lf 1153022669206519822) (lf 15906726091) (lf 15906726091)) (node (lf 3252619) (lf 9076861061328427384936) (lf 3252619) (lf 3252619))) (node (node (lf 130303739125901) (lf 138546787287056) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 1144019866924777536) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986667575) (lf 8560081973902582349860) (lf 7986667575) (lf 7986667575)) (lf 810737553593761820)) (node (node (lf 31339638579237) (lf 8265060165114212745244) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108003719927611542) (lf 1130537658029604902) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1157564759124213952) (lf 7969876242132420296752) (lf 1157564759124213952) (lf 1157564759124213952)) (lf 98966985932852)))) (node (node (node (node (lf 1597587) (lf 1008906383028650038) (lf 1597587) (lf 1597587)) (node (lf 65424767508519) (lf 7527055302971760164908) (lf 65424767508519) (lf 65424767508519)) (node (lf 680011) (lf 140754334187576) (lf 680011) (lf 680011)) (node (lf 3375389) (lf 9003074054247129382960) (lf 3375389) (lf 3375389))) (node (node (lf 10182981046450943836164) (lf 138549404860500) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953559221) (lf 8265006131814288850990) (lf 12953559221) (lf 12953559221)) (node (lf 7852597349) (lf 8707691942095406694412) (lf 7852597349) (lf 7852597349)) (node (lf 3457353) (lf 7969930297422576746566) (lf 3457353) (lf 3457353))) (node (node (lf 12148121765) (lf 1135002771930857488) (lf 12148121765) (lf 12148121765)) (node (lf 1630279) (lf 864791191529979958) (lf 1630279) (lf 1630279)) (node (lf 110621361578709332567834670) (lf 7674737328758622568468) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3539327)) (node (node (lf 61027123585063) (lf 9297933718055750565916) (lf 61027123585063) (lf 61027123585063)) (node (lf 62128917192777) (lf 9298167931624653324364) (lf 62128917192777) (lf 62128917192777)) (node (lf 1693418338862825560) (lf 8781587017975575740452) (lf 1693418338862825560) (lf 1693418338862825560)) (lf 1008913529384468508))) (node (node (node (lf 11476770955) (lf 107215269298240) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651826838) (lf 9297978762848117375020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369941) (lf 140754334302278) (lf 8389369941) (lf 8389369941)) (node (lf 3309863) (lf 7969885253729721565240) (lf 3309863) (lf 3309863))) (node (node (lf 1499287) (lf 123158389456992) (lf 1499287) (lf 1499287)) (node (lf 8523341879) (lf 8265105211006091182126) (lf 8523341879) (lf 8523341879)) (node (lf 16443547813) (lf 8560262104693537964044) (lf 16443547813) (lf 16443547813)) (node (lf 3490135) (lf 1153055658313941062) (lf 3490135) (lf 3490135))) (node (node (lf 1908903) (lf 963870381587218448) (lf 1908903) (lf 1908903)) (node (lf 57730333745221) (lf 100063075008566) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129722499121) (lf 7969786155846221561878) (lf 62129722499121) (lf 62129722499121)) (lf 105557613084688)) (node (node (lf 1450033) (lf 8264952078723155656732) (lf 1450033) (lf 1450033)) (node (lf 102762089264516544363790356) (lf 1135030259722092640) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 114852565098911132447113276) (lf 9076626837863919976486) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 918828892922937388))) (node (node (node (lf 112711552966797) (lf 112155286896707) (lf 112711552966797) (lf 112711552966797)) (node (lf 516157) (lf 94565516869676) (lf 516157) (lf 516157)) (node (lf 6510338137) (lf 1130538761970434152) (lf 6510338137) (lf 6510338137)) (node (lf 3375413) (lf 9076861034940148318264) (lf 3375413) (lf 3375413))) (node (node (lf 118759605059732) (lf 810733698323546128) (lf 118759605059732) (lf 118759605059732)) (node (lf 106115691389105) (lf 864790089333997620) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040911047) (lf 7969732108252646506510) (lf 16040911047) (lf 16040911047)) (node (lf 3309929) (lf 1153055658985029712) (lf 3309929) (lf 3309929))) (node (node (lf 26941055131685) (lf 7516782608) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947084) (lf 1135012667535720512) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7852564533) (lf 1153049058022850582) (lf 7852564533) (lf 7852564533)) (lf 7516741648)) (node (node (lf 106114751783085) (lf 8265006121918684200988) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311441748119) (lf 140747555692566) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304358887615) (lf 1153056755678101542) (lf 141304358887615) (lf 141304358887615)) (lf 1008913530592428078))) (node (node (node (lf 44533509398543) (lf 1008918473160097859) (lf 44533509398543) (lf 44533509398543)) (node (lf 2056383) (lf 8264952088618760306734) (lf 2056383) (lf 2056383)) (node (lf 1925349) (lf 9076464693983683182604) (lf 1925349) (lf 1925349)) (node (lf 3408193) (lf 9002947964452679057476) (lf 3408193) (lf 3408193))) (node (node (lf 12751913102) (lf 918828887084204048) (lf 12751913102) (lf 12751913102)) (node (lf 1614019) (lf 1135006070466052148) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 1153030365788028942) (lf 1941613) (lf 1941613)) (node (lf 3506553) (lf 9076897092324469669996) (lf 3506553) (lf 3506553))) (node (node (lf 130304812916909) (lf 1135024762163740688) (lf 130304812916909) (lf 130304812916909)) (node (lf 16040730823) (lf 9371909865326282195008) (lf 16040730823) (lf 16040730823)) (node (lf 1144050111280365782) (lf 7674674287159932289060) (lf 1144050111280365782) (lf 1144050111280365782)) (lf 878301993364799516)) (node (node (lf 64325255864357) (lf 963856087936303132) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973401685) (lf 1130512369932877872) (lf 5973401685) (lf 5973401685)) (node (lf 3219847) (lf 7674737344151785357360) (lf 3219847) (lf 3219847)) (lf 1008905283517022260)))) (node (node (node (node (lf 2483200005) (lf 107214598438966) (lf 2483200005) (lf 2483200005)) (node (lf 65424633159703) (lf 9297942734051098345516) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810635) (lf 1130522266879852612) (lf 1810635) (lf 1810635)) (node (lf 3522845) (lf 1153052358302613552) (lf 3522845) (lf 3522845))) (node (node (lf 10537312403) (lf 139646433132611) (lf 10537312403) (lf 10537312403)) (node (lf 12685058221) (lf 95663149350958) (lf 12685058221) (lf 12685058221)) (node (lf 7315693605) (lf 7969876222341210996748) (lf 7315693605) (lf 7315693605)) (node (lf 3457357) (lf 9076734941847163109446) (lf 3457357) (lf 3457357))) (node (node (lf 1368103) (lf 98960878764048) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 100061195862070) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114718439) (lf 8560262109091584475156) (lf 17114718439) (lf 17114718439)) (lf 94568939094032)) (node (node (lf 91277957943850287122169870) (lf 783712101901647900) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396716473473078722576) (lf 9372081008709192351820) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1693417238545760312) (lf 8560262117887677497380) (lf 1693417238545760312) (lf 1693417238545760312)) (lf 1134996726765027356))) (node (node (node (lf 909820592747806859) (lf 1008911880586788928) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 4362543159) (lf 7896071249239915102252) (lf 4362543159) (lf 4362543159)) (node (lf 8389369885) (lf 140754334384208) (lf 8389369885) (lf 8389369885)) (node (lf 3440941) (lf 1153030368606601272) (lf 3440941) (lf 3440941))) (node (node (lf 14429642899) (lf 1144037461594194016) (lf 14429642899) (lf 14429642899)) (node (lf 1581247) (lf 1008901981559586862) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 8781713105571002810380) (lf 7047274567) (lf 7047274567)) (node (lf 3440987) (lf 8781623070961850581072) (lf 3440987) (lf 3440987))) (node (node (lf 1515697) (lf 1144014369366392848) (lf 1515697) (lf 1515697)) (node (lf 1679563) (lf 9298122883533751631926) (lf 1679563) (lf 1679563)) (node (lf 13577312605488510795824) (lf 9002839852772854530070) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 112161125400592)) (node (node (lf 35737416622097) (lf 819740898920677404) (lf 35737416622097) (lf 35737416622097)) (node (lf 102762974726248130400518164) (lf 1130531059214909452) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445872513900345131228) (lf 7969885243834116915238) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 1008913530458210348))) (node (node (node (lf 112161730035853) (lf 117653516124227) (lf 112161730035853) (lf 112161730035853)) (node (lf 516147) (lf 963864885774172204) (lf 516147) (lf 516147)) (node (lf 141302345474265) (lf 1130538762238869612) (lf 141302345474265) (lf 141302345474265)) (node (lf 3359031) (lf 9076897063737167347768) (lf 3359031) (lf 3359031))) (node (node (lf 6241361941) (lf 918820090991050768) (lf 6241361941) (lf 6241361941)) (node (lf 141300197728433) (lf 8265006135112823734324) (lf 141300197728433) (lf 141300197728433)) (node (lf 15503777959) (lf 1153012773601722382) (lf 15503777959) (lf 15503777959)) (node (lf 3285391) (lf 9003056061838852423768) (lf 3285391) (lf 3285391))) (node (node (lf 59927477723173) (lf 963882476215304208) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306960662733) (lf 8265060184905422045248) (lf 130306960662733) (lf 130306960662733)) (node (lf 1135041812513980596) (lf 6494001601647080685604) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 138551552344080)) (node (node (lf 1466419) (lf 85767544700956) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 1130538757407031332) (lf 135804116164807) (lf 135804116164807)) (node (lf 1148555360443678910) (lf 7969822198936891752496) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 819754099167117364))) (node (node (node (lf 10035389090457605750796) (lf 112163273179212) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1126004373065187498) (lf 7084369475098456277038) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1925351) (lf 9002749775282748817420) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 8707836088069808390212) (lf 3547567) (lf 3547567))) (node (node (lf 6510092305) (lf 94565516541968) (lf 6510092305) (lf 6510092305)) (node (lf 1613893) (lf 9298122882434240004148) (lf 1613893) (lf 1613893)) (node (lf 68726792233005) (lf 1153052356020912142) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391869) (lf 1153055660998295662) (lf 3391869) (lf 3391869))) (node (node (lf 8707709976289488486564) (lf 1144037459110920208) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13624729743) (lf 1135012667536048192) (lf 13624729743) (lf 13624729743)) (node (lf 1144050110474928310) (lf 7969876235535350530084) (lf 1144050110474928310) (lf 1144050110474928310)) (lf 85766739353628)) (node (node (lf 93091568025198314593337364) (lf 8265105201110486532124) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288981) (lf 1130538758212337712) (lf 6510288981) (lf 6510288981)) (node (lf 3514795) (lf 1153030368069730352) (lf 3514795) (lf 3514795)) (lf 98963563241524))))) (node (node (node (node (node (lf 155655) (lf 864791194952532022) (lf 155655) (lf 155655)) (node (lf 9002857885867424759956) (lf 9298167905236374257692) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778333) (lf 1130512370469748792) (lf 778333) (lf 778333)) (node (lf 3244303) (lf 9076734929752535203888) (lf 3244303) (lf 3244303))) (node (node (lf 14161191059) (lf 117653516222531) (lf 14161191059) (lf 14161191059)) (node (lf 8389140541) (lf 8264961095818015064110) (lf 8389140541) (lf 8389140541)) (node (lf 1925315) (lf 7969786150348663422988) (lf 1925315) (lf 1925315)) (node (lf 3162439) (lf 9076843027138708570180) (lf 3162439) (lf 3162439))) (node (node (lf 1368227) (lf 864786790262095888) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 1144013269855240244) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1135037413930598604) (lf 1153018271562596372) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3539325)) (node (node (lf 1433647) (lf 6641602571436743295004) (lf 1433647) (lf 1433647)) (node (lf 130855441318030) (lf 112157702914124) (lf 130855441318030) (lf 130855441318030)) (node (lf 7986815065) (lf 7969885242734605287460) (lf 7986815065) (lf 7986815065)) (lf 85767544659996))) (node (node (node (lf 4764852231) (lf 105557948653632) (lf 4764852231) (lf 4764852231)) (node (lf 135802102669463) (lf 8264952087519248678956) (lf 135802102669463) (lf 135802102669463)) (node (lf 137453719142602) (lf 1130517868967493702) (lf 137453719142602) (lf 137453719142602)) (node (lf 3260709) (lf 7674728341350577111096) (lf 3260709) (lf 3260709))) (node (node (lf 1237015) (lf 1135024764781297750) (lf 1237015) (lf 1237015)) (node (lf 16980091037) (lf 8265060175009817395246) (lf 16980091037) (lf 16980091037)) (node (lf 16443580645) (lf 8560181039900245147660) (lf 16443580645) (lf 16443580645)) (node (lf 3391829) (lf 1153040265150922822) (lf 3391829) (lf 3391829))) (node (node (lf 12282355879) (lf 98963563118608) (lf 12282355879) (lf 12282355879)) (node (lf 48933166964805) (lf 1144014369366540342) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856946257) (lf 6493992586751244533782) (lf 62129856946257) (lf 62129856946257)) (lf 98966985670672)) (node (node (lf 131403384971407) (lf 783712104586002460) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134419) (lf 138546787516500) (lf 14430134419) (lf 14430134419)) (node (lf 2056435) (lf 1153056755543883812) (lf 2056435) (lf 2056435)) (lf 1144021518205829148))) (node (node (node (lf 42334217707533) (lf 107215269527616) (lf 42334217707533) (lf 42334217707533)) (node (lf 12953526455) (lf 1135001672419442732) (lf 12953526455) (lf 12953526455)) (node (lf 14832738461) (lf 1130537661385048152) (lf 14832738461) (lf 14832738461)) (node (lf 3408175) (lf 9002947957855609290808) (lf 3408175) (lf 3408175))) (node (node (lf 1515671) (lf 138551552344176) (lf 1515671) (lf 1515671)) (node (lf 1564847) (lf 9372080992216517935150) (lf 1564847) (lf 1564847)) (node (lf 7986798663) (lf 1153052355886694412) (lf 7986798663) (lf 7986798663)) (node (lf 3440993) (lf 8781713142954398154832) (lf 3440993) (lf 3440993))) (node (node (lf 3154485291) (lf 1008911876090232848) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162629) (lf 1144014369366868022) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443662515) (lf 7969885235038023893014) (lf 16443662515) (lf 16443662515)) (lf 117658683621392)) (node (node (lf 62125695672337) (lf 819740901605031964) (lf 62125695672337) (lf 62125695672337)) (node (lf 65426780905495) (lf 1130538755930636302) (lf 65426780905495) (lf 65426780905495)) (node (lf 14093884496544902529118) (lf 9076734924254977064998) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 1135001672419401772))) (node (node (node (lf 1171595) (lf 138546787188803) (lf 1171595) (lf 1171595)) (node (lf 94905178124558540946620442) (lf 9371954890327439704108) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 140752589652184) (lf 1130538762775740532) (lf 140752589652184) (lf 140752589652184)) (node (lf 3359035) (lf 8560181070686570725444) (lf 3359035) (lf 3359035))) (node (node (lf 120958896808084) (lf 1134992876326060048) (lf 120958896808084) (lf 120958896808084)) (node (lf 1153027620231151792) (lf 1008905279020531764) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638249700) (lf 7305739393590442262542) (lf 15638249700) (lf 15638249700)) (node (lf 3457393) (lf 1153051261475323992) (lf 3457393) (lf 3457393))) (node (node (lf 90673421238057828838834188) (lf 117653516222480) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898132676) (lf 1008911876090396736) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023543) (lf 7305703376888051138596) (lf 2023543) (lf 2023543)) (lf 774704902311346204)) (node (node (lf 12282388627) (lf 1144000075715379228) (lf 12282388627) (lf 12282388627)) (node (lf 972895731106496662) (lf 1130512369261789222) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141304291885280) (lf 1153022671488221232) (lf 141304291885280) (lf 141304291885280)) (lf 107214463893556)))) (node (node (node (node (lf 1335435) (lf 107214598111286) (lf 1335435) (lf 1335435)) (node (lf 1499191) (lf 6641611587432091074604) (lf 1499191) (lf 1499191)) (node (lf 761883) (lf 1130534360702631992) (lf 761883) (lf 761883)) (node (lf 3277077) (lf 9076770958549554233392) (lf 3277077) (lf 3277077))) (node (node (lf 1220629) (lf 123158389325908) (lf 1220629) (lf 1220629)) (node (lf 4094009373) (lf 864786790799114286) (lf 4094009373) (lf 4094009373)) (node (lf 8929278100447367282850) (lf 7305739392490930634764) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3342663) (lf 1153052359644790852) (lf 3342663) (lf 3342663))) (node (node (lf 10773348927599370608674) (lf 963865983540641808) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125358017388738) (lf 864791189650931766) (lf 125358017388738) (lf 125358017388738)) (node (lf 1135037413527748780) (lf 7969876226739257507860) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3441023)) (node (node (lf 61026184060943) (lf 7895981168451274506268) (lf 61026184060943) (lf 61026184060943)) (node (lf 62128917192781) (lf 963882477960216652) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852597305) (lf 7969930278730879074340) (lf 7852597305) (lf 7852597305)) (lf 963877533110681628))) (node (node (node (lf 1138699) (lf 918841539252813888) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651925158) (lf 7527091331768779194412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389402717) (lf 1130534361642156102) (lf 8389402717) (lf 8389402717)) (node (lf 3211559) (lf 8781532985775163473976) (lf 3211559) (lf 3211559))) (node (node (lf 1252047979033059334) (lf 1144031966183538774) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 4362592303) (lf 95665028497454) (lf 4362592303) (lf 4362592303)) (node (lf 15906676933) (lf 8781587004781436207116) (lf 15906676933) (lf 15906676933)) (node (lf 3359063) (lf 1153049061244076102) (lf 3359063) (lf 3359063))) (node (node (lf 1368229) (lf 100060390408208) (lf 1368229) (lf 1368229)) (node (lf 57730333745223) (lf 918834387058524214) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129856716849) (lf 6789194535126662774806) (lf 62129856716849) (lf 62129856716849)) (lf 100060054863888)) (node (node (lf 8781442908838841073806) (lf 810733699665920028) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972254741) (lf 9371954913417183887446) (lf 48933972254741) (lf 48933972254741)) (node (lf 14020088513050675347516) (lf 1153018272770555942) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 864785690951942188))) (node (node (node (lf 95118293049483) (lf 1144019869408149568) (lf 95118293049483) (lf 95118293049483)) (node (lf 12953526453) (lf 9298077842039919706156) (lf 12953526453) (lf 12953526453)) (node (lf 8523620447) (lf 1130533264412213352) (lf 8523620447) (lf 8523620447)) (node (lf 3211569) (lf 8707836081472738623544) (lf 3211569) (lf 3211569))) (node (node (lf 1777813) (lf 1144052852273938499) (lf 1777813) (lf 1777813)) (node (lf 4362592313) (lf 819754095744565300) (lf 4362592313) (lf 4362592313)) (node (lf 16577798375) (lf 1153003977508569102) (lf 16577798375) (lf 16577798375)) (node (lf 3342691) (lf 9003083079038570184784) (lf 3342691) (lf 3342691))) (node (node (lf 11745452171) (lf 5637734416) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 963875879145504832) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7852679221) (lf 9076734915458884042774) (lf 7852679221) (lf 7852679221)) (lf 123151745310736)) (node (node (lf 11216124835161333678096) (lf 7527136358968959959068) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 103367511405016791359471638) (lf 140754333892628) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 115457101795695841518534718) (lf 1153051258119880742) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 95662344003630))) (node (node (node (lf 26939175854093) (lf 112155823800387) (lf 26939175854093) (lf 26939175854093)) (node (lf 2056381) (lf 7084360467899201519662) (lf 2056381) (lf 2056381)) (node (lf 876645) (lf 7674485122781442850828) (lf 876645) (lf 876645)) (node (lf 3522875) (lf 7969930296323065118788) (lf 3522875) (lf 3522875))) (node (node (lf 1228942) (lf 819749693805658128) (lf 1228942) (lf 1228942)) (node (lf 581699) (lf 9298077846437966217268) (lf 581699) (lf 581699)) (node (lf 15906726059) (lf 7969876223440722624526) (lf 15906726059) (lf 15906726059)) (node (lf 3375481) (lf 1153056760107286632) (lf 3375481) (lf 3375481))) (node (node (lf 97318390243469) (lf 139646433132560) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 8265105220901695832128) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826975031351) (lf 9002803831672416895012) (lf 69826975031351) (lf 69826975031351)) (lf 810733699330375708)) (node (node (lf 31339638579221) (lf 918820093407363100) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777753) (lf 1130538757541249062) (lf 1777753) (lf 1777753)) (node (lf 141304291655872) (lf 8560172052492199690288) (lf 141304291655872) (lf 141304291655872)) (lf 98961684193332)))) (node (node (node (node (lf 106663500726410) (lf 1008906378532118582) (lf 106663500726410) (lf 106663500726410)) (node (lf 65424767508503) (lf 7895990184446622285868) (lf 65424767508503) (lf 65424767508503)) (node (lf 679963) (lf 1130512371275055172) (lf 679963) (lf 679963)) (node (lf 3391773) (lf 9076861030542101807152) (lf 3391773) (lf 3391773))) (node (node (lf 10182981059645553156114) (lf 138546787287107) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12953559213) (lf 864786793483468846) (lf 12953559213) (lf 12953559213)) (node (lf 7047258181) (lf 8781478918390379118604) (lf 7047258181) (lf 7047258181)) (node (lf 3375437) (lf 8560226107782356140102) (lf 3375437) (lf 3375437))) (node (node (lf 15369347237) (lf 1144009971319816208) (lf 15369347237) (lf 15369347237)) (node (lf 56630687899719) (lf 9298023804341949300790) (lf 56630687899719) (lf 56630687899719)) (node (lf 13503521126143666995246) (lf 7969885233938512265236) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 89620666875920)) (node (node (lf 61026049777679) (lf 9371720694350722990108) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750363153) (lf 9371954907919625748556) (lf 53331750363153) (lf 53331750363153)) (node (lf 1693418338862825528) (lf 9002947946860493013028) (lf 1693418338862825528) (lf 1693418338862825528)) (lf 89620667564060))) (node (node (node (lf 13624254603) (lf 963875884313002048) (lf 13624254603) (lf 13624254603)) (node (lf 1515577) (lf 864785691287486508) (lf 1515577) (lf 1515577)) (node (lf 6241820701) (lf 1130531063778312272) (lf 6241820701) (lf 6241820701)) (node (lf 3326247) (lf 8560181064089500958776) (lf 3326247) (lf 3326247))) (node (node (lf 1761431) (lf 1135030262339436640) (lf 1761431) (lf 1761431)) (node (lf 8523341871) (lf 963865985285799982) (lf 8523341871) (lf 8523341871)) (node (lf 15369543845) (lf 8707836057283482812428) (lf 15369543845) (lf 15369543845)) (node (lf 3539287) (lf 1153056757825585222) (lf 3539287) (lf 3539287))) (node (node (lf 1450149) (lf 1008906378532012048) (lf 1450149) (lf 1450149)) (node (lf 57730333810761) (lf 1135007169977679926) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129454063665) (lf 9076590800270807924758) (lf 62129454063665) (lf 62129454063665)) (lf 107215269134352)) (node (node (lf 35737416622125) (lf 810733702350274588) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400632852) (lf 1144037459111051360) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141304224719085) (lf 1153022670817132582) (lf 141304224719085) (lf 141304224719085)) (lf 918841537910636588))) (node (node (node (lf 94568470126730) (lf 112163272884296) (lf 94568470126730) (lf 94568470126730)) (node (lf 499763) (lf 1135001672419541036) (lf 499763) (lf 499763)) (node (lf 6510288977) (lf 140754334580840) (lf 6510288977) (lf 6510288977)) (node (lf 3391797) (lf 1153051259327840312) (lf 3391797) (lf 3391797))) (node (node (lf 237595) (lf 819740897712504848) (lf 237595) (lf 237595)) (node (lf 141300197744825) (lf 7527136372163099492404) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040911015) (lf 9002749776382260445198) (lf 16040911015) (lf 16040911015)) (node (lf 3244397) (lf 1153056758496673872) (lf 3244397) (lf 3244397))) (node (node (lf 26941055082509) (lf 138546787188752) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114897932) (lf 1144019866924679232) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7852433461) (lf 9076861016248450646038) (lf 7852433461) (lf 7852433461)) (lf 13087146000)) (node (node (lf 12953460911) (lf 864776897878818844) (lf 12953460911) (lf 12953460911)) (node (lf 135804250415303) (lf 140754333909014) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153061709118619886) (lf 7231952435987167510576) (lf 1153061709118619886) (lf 1153061709118619886)) (lf 107214061568046))) (node (node (node (lf 3288473613) (lf 1008918479804039244) (lf 3288473613) (lf 3288473613)) (node (lf 1466539) (lf 810743597954924590) (lf 1466539) (lf 1466539)) (node (lf 1990885) (lf 6789140486433576091660) (lf 1990885) (lf 1990885)) (node (lf 3440961) (lf 9076734940747651481668) (lf 3440961) (lf 3440961))) (node (node (lf 4362313745) (lf 94563637493776) (lf 4362313745) (lf 4362313745)) (node (lf 1630403) (lf 1144013269855010868) (lf 1630403) (lf 1630403)) (node (lf 68727060930637) (lf 8560262105793049591822) (lf 68727060930637) (lf 68727060930637)) (node (lf 3187075) (lf 1153055660864077932) (lf 3187075) (lf 3187075))) (node (node (lf 130304007577741) (lf 1144031961552699408) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027382927) (lf 1008911877164236864) (lf 14027382927) (lf 14027382927)) (node (lf 1144050111280365750) (lf 8707691955289546227748) (lf 1144050111280365750) (lf 1144050111280365750)) (lf 864780749122306076)) (node (node (lf 64325255864341) (lf 85769423847452) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288983) (lf 1130522265537675312) (lf 6510288983) (lf 6510288983)) (node (lf 3350935) (lf 7969885249331675054128) (lf 3350935) (lf 3350935)) (lf 1008905279020490804)))) (node (node (node (node (lf 4630683653) (lf 1135007172595253302) (lf 4630683653) (lf 4630683653)) (node (lf 93696104730989123407855654) (lf 9371729710346070769708) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056413) (lf 1130531062973005892) (lf 2056413) (lf 2056413)) (node (lf 3211553) (lf 9076897059339120836656) (lf 3211553) (lf 3211553))) (node (node (lf 12147925139) (lf 1008923970718318659) (lf 12147925139) (lf 12147925139)) (node (lf 12685058205) (lf 1008901980485648430) (lf 12685058205) (lf 12685058205)) (node (lf 7852564549) (lf 8560172032700990390284) (lf 7852564549) (lf 7852564549)) (node (lf 3490125) (lf 8560262136579375169606) (lf 3490125) (lf 3490125))) (node (node (lf 10846928735012479320070) (lf 918833285130780688) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027736550504384708614) (lf 963870381587365942) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 140203773452463) (lf 9076861015148939018260) (lf 140203773452463) (lf 140203773452463)) (lf 94562496643088)) (node (node (lf 91277957943850287122137102) (lf 7527055294175667142684) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15101206733) (lf 1008923970718318676) (lf 15101206733) (lf 15101206733)) (node (lf 1024123) (lf 9002983975657512042532) (lf 1024123) (lf 1024123)) (lf 1134992876326379548))) (node (node (node (lf 1155085) (lf 1008911876090257472) (lf 1155085) (lf 1155085)) (node (lf 4362543157) (lf 8265006130714777223212) (lf 4362543157) (lf 4362543157)) (node (lf 15101305037) (lf 1044953867785797659) (lf 15101305037) (lf 15101305037)) (node (lf 3457325) (lf 7969930289725995352120) (lf 3457325) (lf 3457325))) (node (node (lf 14429905047) (lf 1144037459110920259) (lf 14429905047) (lf 14429905047)) (node (lf 17114341567) (lf 9298167915131978907694) (lf 17114341567) (lf 17114341567)) (node (lf 7047274535) (lf 9003074034455920082956) (lf 7047274535) (lf 7047274535)) (node (lf 3490139) (lf 9002983999846767853648) (lf 3490139) (lf 3490139))) (node (node (lf 1908913) (lf 105557948629008) (lf 1908913) (lf 1908913)) (node (lf 1925323) (lf 1008906379606097974) (lf 1925323) (lf 1925323)) (node (lf 13577312605488242360368) (lf 9076626829067826954262) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 112155286855696)) (node (node (lf 62126769446959) (lf 7527091322972686172188) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 1130534357749841932) (lf 1761367) (lf 1761367)) (node (lf 9445872513900345000124) (lf 8560181054193896308774) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 94568939651116))) (node (node (node (lf 1171471) (lf 117660831105096) (lf 1171471) (lf 1171471)) (node (lf 516139) (lf 9298122878036193493036) (lf 516139) (lf 516139)) (node (lf 141302345474257) (lf 140754334613612) (lf 141302345474257) (lf 141302345474257)) (node (lf 3424567) (lf 1153055657374416952) (lf 3424567) (lf 3424567))) (node (node (lf 6241361933) (lf 85767544340496) (lf 6241361933) (lf 6241361933)) (node (lf 141300197695665) (lf 864790092018352180) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870068535266164902) (lf 6789194530728616263694) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342703) (lf 9076843038133824847960) (lf 3342703) (lf 3342703))) (node (node (lf 59926403915789) (lf 1008918473160097808) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301325) (lf 918839884616663104) (lf 121510062301325) (lf 121510062301325)) (node (lf 138554908754100) (lf 7674593222366639472676) (lf 138554908754100) (lf 138554908754100)) (lf 139648916504592)) (node (node (lf 3691421747) (lf 963856087936204828) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 140754334023716) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304359002337) (lf 8707691961886615994416) (lf 141304359002337) (lf 141304359002337)) (lf 864790095440904244))) (node (node (node (lf 1204243) (lf 1135019267223158860) (lf 1204243) (lf 1204243)) (node (lf 1548349) (lf 819750794525327406) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 1153011673955860492) (lf 1990887) (lf 1990887)) (node (lf 3178821) (lf 8781623064364780814404) (lf 3178821) (lf 3178821))) (node (node (lf 158336117080080) (lf 1135001672419213328) (lf 158336117080080) (lf 158336117080080)) (node (lf 46734412161093) (lf 1008905280094470196) (lf 46734412161093) (lf 46734412161093)) (node (lf 110016824868412175078228012) (lf 1153056754067488782) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3416479) (lf 1153056760509939822) (lf 3416479) (lf 3416479))) (node (node (lf 8707655931444491223180) (lf 138546787516432) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040648847) (lf 1144019866925006912) (lf 16040648847) (lf 16040648847)) (node (lf 9372058511608756486326) (lf 8560172045895129923620) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 107212853280796)) (node (node (lf 134702322573461) (lf 963856089681149980) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973385289) (lf 140749299908635) (lf 5973385289) (lf 5973385289)) (node (lf 3547567) (lf 7969930285327948841008) (lf 3547567) (lf 3547567)) (lf 107214464221236))))) (node (node (node (node (node (lf 155659) (lf 864791188510081078) (lf 155659) (lf 155659)) (node (lf 9002839869819446395028) (lf 9371954881531346681884) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761939) (lf 1130517868027969592) (lf 761939) (lf 761939)) (node (lf 3375377) (lf 1153035865627951152) (lf 3375377) (lf 3375377))) (node (node (lf 12013723795) (lf 117660831105108) (lf 12013723795) (lf 12013723795)) (node (lf 4094074925) (lf 819750797209681966) (lf 4094074925) (lf 4094074925)) (node (lf 1925283) (lf 9002803818478277361676) (lf 1925283) (lf 1925283)) (node (lf 3211591) (lf 1153049061109858372) (lf 3211591) (lf 3211591))) (node (node (lf 1400995) (lf 95662343831568) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 9372080995515052818484) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1135037413930598572) (lf 7674674278363839266836) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3359103)) (node (node (lf 26941189349415) (lf 6715389547731715719196) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 1135019264605585484) (lf 1712209) (lf 1712209)) (node (lf 7986815033) (lf 8560181053094384680996) (lf 7986815033) (lf 7986815033)) (lf 107212853379100))) (node (node (node (lf 2617434119) (lf 107215269199936) (lf 2617434119) (lf 2617434119)) (node (lf 135801968418967) (lf 810742498443296812) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810525) (lf 1130522267014070342) (lf 1810525) (lf 1810525)) (node (lf 3309861) (lf 7969876246530466807864) (lf 3309861) (lf 3309861))) (node (node (lf 1252030384766599174) (lf 1135024762163740739) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 9298023808193998979228) (lf 918829989012013102) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15638241477) (lf 7969930265536739541004) (lf 15638241477) (lf 15638241477)) (node (lf 3424597) (lf 8707908146763358076998) (lf 3424597) (lf 3424597))) (node (node (lf 15503581351) (lf 1135006070465789968) (lf 15503581351) (lf 15503581351)) (node (lf 57729259987013) (lf 918834385179476022) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856946225) (lf 7674584207470803320854) (lf 62129856946225) (lf 62129856946225)) (lf 98960543219728)) (node (node (lf 131403384938639) (lf 9297942725255005323292) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309182611) (lf 1144052852273938516) (lf 16309182611) (lf 16309182611)) (node (lf 2056427) (lf 6789194543922755797030) (lf 2056427) (lf 2056427)) (lf 783720897659125804))) (node (node (node (lf 42334217805837) (lf 1135012670153392192) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953526455) (lf 918828887621337132) (lf 12953526455) (lf 12953526455)) (node (lf 16980353181) (lf 1130538760896692312) (lf 16980353181) (lf 16980353181)) (node (lf 3440943) (lf 9076734934150581715000) (lf 3440943) (lf 3440943))) (node (node (lf 1777815) (lf 139648916504688) (lf 1777815) (lf 1777815)) (node (lf 17114325167) (lf 7084369478396991160372) (lf 17114325167) (lf 17114325167)) (node (lf 7986798631) (lf 9076897039547911536652) (lf 7986798631) (lf 7986798631)) (node (lf 3473761) (lf 9003074071839315427408) (lf 3473761) (lf 3473761))) (node (node (lf 11745468587) (lf 105560632983568) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 9372080996614564446262) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577880275) (lf 8560181045397803286550) (lf 16577880275) (lf 16577880275)) (lf 117653516083216)) (node (node (lf 62126769446929) (lf 9297978754052024352796) (lf 62126769446929) (lf 62126769446929)) (node (lf 103367511432038939215151174) (lf 140754333843470) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14093884496544902529086) (lf 8560262118987189125158) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 1135014320024813612))) (node (node (node (lf 11745222795) (lf 138551552344136) (lf 11745222795) (lf 11745222795)) (node (lf 1564861) (lf 1135001672419770412) (lf 1564861) (lf 1564861)) (node (lf 140752589652176) (lf 140754334679156) (lf 140752589652176) (lf 140752589652176)) (node (lf 3391803) (lf 9002902928456405270596) (lf 3391803) (lf 3391803))) (node (node (lf 120958896808076) (lf 1144000075715018768) (lf 120958896808076) (lf 120958896808076)) (node (lf 1153027620231119024) (lf 7896125296833490157620) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449976939) (lf 7969822180245194080270) (lf 7449976939) (lf 7449976939)) (node (lf 3482023) (lf 1153056759033544792) (lf 3482023) (lf 3482023))) (node (node (lf 97318390292645) (lf 123151745450000) (lf 97318390292645) (lf 97318390292645)) (node (lf 8117504253868195217548) (lf 105560633147456) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523800663) (lf 7674638258362913259556) (lf 8523800663) (lf 8523800663)) (lf 783715955829489692)) (node (node (lf 8929043885775664726162) (lf 918820091528314908) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108004270019068054) (lf 1130517866820010022) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141304291885248) (lf 7305793455477668479024) (lf 141304291885248) (lf 141304291885248)) (lf 918833290969448500)))) (node (node (node (node (lf 1597579) (lf 100061195821110) (lf 1597579) (lf 1597579)) (node (lf 31339772796967) (lf 6715398563727063498796) (lf 31339772796967) (lf 31339772796967)) (node (lf 778315) (lf 1130537659237564472) (lf 778315) (lf 778315)) (node (lf 3162391) (lf 1153040263674527792) (lf 3162391) (lf 3162391))) (node (node (lf 46732801187861) (lf 10939662420) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107757) (lf 864786791604420654) (lf 8389107757) (lf 8389107757)) (node (lf 1876069) (lf 7674674273965792755724) (lf 1876069) (lf 1876069)) (node (lf 3408201) (lf 1153055658179723332) (lf 3408201) (lf 3408201))) (node (node (lf 10773348923200854310916) (lf 1008901980485435408) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15302435010) (lf 7896071254737473241142) (lf 15302435010) (lf 15302435010)) (node (lf 1957999) (lf 8560172037099036901396) (lf 1957999) (lf 1957999)) (lf 3473791)) (node (node (lf 25841409253391) (lf 8264916049926136627228) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750395921) (lf 9371909871923351961676) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852466233) (lf 8560226089090658467876) (lf 7852466233) (lf 7852466233)) (lf 1008895937198424092))) (node (node (node (lf 1006739467) (lf 105564055699520) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651925142) (lf 819749695819005996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321693) (lf 1130537660177088582) (lf 6510321693) (lf 6510321693)) (node (lf 3227943) (lf 1153029269094957112) (lf 3227943) (lf 3227943))) (node (node (lf 1237139) (lf 123156241973344) (lf 1237139) (lf 1237139)) (node (lf 8523358271) (lf 1135002771931168814) (lf 8523358271) (lf 8523358271)) (node (lf 15906676901) (lf 9002947933666353479692) (lf 15906676901) (lf 15906676901)) (node (lf 3408215) (lf 9076861042636729712710) (lf 3408215) (lf 3408215))) (node (node (lf 1450151) (lf 918834384642424848) (lf 1450151) (lf 1450151)) (node (lf 48933703852101) (lf 9298077847537477845046) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129722695761) (lf 7305703369191469744150) (lf 62129722695761) (lf 62129722695761)) (lf 107214597963792)) (node (node (lf 8781505959783715651726) (lf 7527082315773431414812) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 64327135043605) (lf 1135024762163953750) (lf 64327135043605) (lf 64327135043605)) (node (lf 14020088513050675216444) (lf 7969822193439333613606) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 878307491996762156))) (node (node (node (lf 112710479093899) (lf 1144019866924638272) (lf 112710479093899) (lf 112710479093899)) (node (lf 1515701) (lf 9371864818334892130348) (lf 1515701) (lf 1515701)) (node (lf 8523604055) (lf 1130534363923857512) (lf 8523604055) (lf 8523604055)) (node (lf 3244337) (lf 9076770962947600744504) (lf 3244337) (lf 3244337))) (node (node (lf 14564139157) (lf 774704900767711248) (lf 14564139157) (lf 14564139157)) (node (lf 4362543153) (lf 9297978767246163886132) (lf 4362543153) (lf 4362543153)) (node (lf 15638257863) (lf 6789140487533087719438) (lf 15638257863) (lf 15638257863)) (node (lf 3178857) (lf 9076870055333542608976) (lf 3178857) (lf 3178857))) (node (node (lf 8633859947400709554314) (lf 117653516124176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344237589254090412032012) (lf 1008911876090298432) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389566549) (lf 8560262110191096102934) (lf 8389566549) (lf 8389566549)) (lf 123158389325840)) (node (node (lf 11216124835161333661712) (lf 864776895999770652) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 103367511432038389123694614) (lf 1130500273559961622) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304358953199) (lf 1153052357631524902) (lf 141304358953199) (lf 141304358953199)) (lf 1008901984982138926))) (node (node (node (lf 3288473615) (lf 963882476215304259) (lf 3288473615) (lf 3288473615)) (node (lf 1564851) (lf 810743596075876398) (lf 1564851) (lf 1564851)) (node (lf 106994141370981130044981282) (lf 8707529812508821061644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 8560226106682844512324) (lf 3350935) (lf 3350935))) (node (node (lf 1556630) (lf 864785690750451728) (lf 1556630) (lf 1556630)) (node (lf 614467) (lf 1008905279020630068) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 9002893891570336563214) (lf 16040943787) (lf 16040943787)) (node (lf 3424633) (lf 9076870070726705397868) (lf 3424633) (lf 3424633))) (node (node (lf 130304007577765) (lf 1008923970718318608) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027415751) (lf 963875880890449984) (lf 14027415751) (lf 14027415751)) (node (lf 140204310192311) (lf 9076590807967389319204) (lf 140204310192311) (lf 140204310192311)) (lf 819744752848519196)) (node (node (lf 29140480991253) (lf 9298077833243826683932) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348821) (lf 140754334040102) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304157438144) (lf 9002893910262034235440) (lf 141304157438144) (lf 141304157438144)) (lf 107214463991860)))) (node (node (node (node (lf 2483134469) (lf 1008913531129298998) (lf 2483134469) (lf 2483134469)) (node (lf 30239992635415) (lf 8264925065921484406828) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608356753915930) (lf 972885277557686299) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3473693) (lf 1153051258790969392) (lf 3473693) (lf 3473693))) (node (node (lf 10182981059645083369476) (lf 138551552344148) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953559197) (lf 9298023799943902789678) (lf 12953559197) (lf 12953559197)) (node (lf 7047258149) (lf 7305793435686459179020) (lf 7047258149) (lf 7047258149)) (node (lf 3391821) (lf 8707800060372300988486) (lf 3391821) (lf 3391821))) (node (node (lf 125906229502117) (lf 819754091852234768) (lf 125906229502117) (lf 125906229502117)) (node (lf 47833655336967) (lf 9371810780636921724982) (lf 47833655336967) (lf 47833655336967)) (node (lf 17114718443) (lf 8560181044298291658772) (lf 17114718443) (lf 17114718443)) (lf 85766403489808)) (node (node (lf 91277957943850287122169894) (lf 6715398554930970476572) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843385361) (lf 1135019264605814860) (lf 62127843385361) (lf 62127843385361)) (node (lf 1693418338862694456) (lf 9076734923155465437220) (lf 1693418338862694456) (lf 1693418338862694456)) (lf 85769423708188))) (node (node (node (lf 11476787339) (lf 963875879145463872) (lf 11476787339) (lf 11476787339)) (node (lf 35737953558581) (lf 7527136367765052981292) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369933) (lf 1130534362313244752) (lf 8389369933) (lf 8389369933)) (node (lf 3375405) (lf 9002902921859335503928) (lf 3375405) (lf 3375405))) (node (node (lf 14429905047) (lf 1135030259721961539) (lf 14429905047) (lf 14429905047)) (node (lf 12953575607) (lf 9298122879135705120814) (lf 12953575607) (lf 12953575607)) (node (lf 1892455) (lf 9002983962463372509196) (lf 1892455) (lf 1892455)) (node (lf 3359067) (lf 8560262142076933308496) (lf 3359067) (lf 3359067))) (node (node (lf 1515685) (lf 100063074762768) (lf 1515685) (lf 1515685)) (node (lf 99135754527527676485877828) (lf 8265105215404137693238) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13577312605488510992464) (lf 7305739397988488773654) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 4832387088)) (node (node (lf 26941189365777) (lf 9297969746852769595420) (lf 26941189365777) (lf 26941189365777)) (node (lf 102762974708232082422267924) (lf 9372081019704308629600) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141304224719069) (lf 7969876236634862157862) (lf 141304224719069) (lf 141304224719069)) (lf 1008900885470511148))) (node (node (node (lf 112160656171146) (lf 5637734467) (lf 112160656171146) (lf 112160656171146)) (node (lf 499755) (lf 1144008871808499756) (lf 499755) (lf 499755)) (node (lf 12986944728738600517712) (lf 1130534364192292972) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424565) (lf 9003083065844430651448) (lf 3424565) (lf 3424565))) (node (node (lf 1286173) (lf 864776894657298448) (lf 1286173) (lf 1286173)) (node (lf 141300197744817) (lf 864790090139303988) (lf 141300197744817) (lf 141300197744817)) (node (lf 16577781959) (lf 1153011674090078222) (lf 16577781959) (lf 16577781959)) (node (lf 3162479) (lf 8707908156658962727000) (lf 3162479) (lf 3162479))) (node (node (lf 59926672416805) (lf 139646433034256) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323589) (lf 918839882737614912) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727329169461) (lf 1153052356557783062) (lf 68727329169461) (lf 68727329169461)) (lf 138549404860432)) (node (node (lf 12953460909) (lf 9298023790048298139676) (lf 12953460909) (lf 12953460909)) (node (lf 119311441649815) (lf 1130517866685792292) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153061709118619838) (lf 7305739412282139934768) (lf 1153061709118619838) (lf 1153061709118619838)) (lf 1135002774548742190))) (node (node (node (lf 5435957261) (lf 112161125695564) (lf 5435957261) (lf 5435957261)) (node (lf 2056371) (lf 9297969756748374245422) (lf 2056371) (lf 2056371)) (node (lf 1876163) (lf 7969732107153134878732) (lf 1876163) (lf 1876163)) (node (lf 3473729) (lf 1153035866970128452) (lf 3473729) (lf 3473729))) (node (node (lf 6509797393) (lf 963864884028997648) (lf 6509797393) (lf 6509797393)) (node (lf 1663171) (lf 8265105214304626065460) (lf 1663171) (lf 1663171)) (node (lf 68727060930605) (lf 9076861011850404134926) (lf 68727060930605) (lf 68727060930605)) (node (lf 3219847) (lf 1153056760375722092) (lf 3219847) (lf 3219847))) (node (node (lf 130303739076749) (lf 123152819290128) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730767) (lf 9298167925027583557696) (lf 16040730767) (lf 16040730767)) (node (lf 1144050111280234678) (lf 1153022670682914852) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 864776894858919964)) (node (node (lf 64324987297813) (lf 1134992876326518812) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401673) (lf 1130531061630828592) (lf 5973401673) (lf 5973401673)) (node (lf 3449251) (lf 8560181059691454447664) (lf 3449251) (lf 3449251)) (lf 1008913530995081268)))) (node (node (node (node (lf 4630814725) (lf 1135007169977540662) (lf 4630814725) (lf 4630814725)) (node (lf 93696104730989123407855638) (lf 7084360466799689891884) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728715) (lf 1130534361507938372) (lf 1728715) (lf 1728715)) (node (lf 3178789) (lf 1153055656837546032) (lf 3178789) (lf 3178789))) (node (node (lf 99516339626131) (lf 1008923977362178134) (lf 99516339626131) (lf 99516339626131)) (node (lf 16980091061) (lf 95665028399150) (lf 16980091061) (lf 16980091061)) (node (lf 7852564517) (lf 9002893890470824935436) (lf 7852564517) (lf 7852564517)) (node (lf 3539277) (lf 8781623065464292442182) (lf 3539277) (lf 3539277))) (node (node (lf 10847144912193109418018) (lf 98961684070416) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15503909063) (lf 1008906378532159542) (lf 15503909063) (lf 15503909063)) (node (lf 17114718383) (lf 9076897043945958047764) (lf 17114718383) (lf 17114718383)) (lf 107213926793232)) (node (node (lf 97318524477583) (lf 783712102706954268) (lf 97318524477583) (lf 97318524477583)) (node (lf 15034097868) (lf 123152819290196) (lf 15034097868) (lf 15034097868)) (node (lf 1040507) (lf 9076861023945032040484) (lf 1040507) (lf 1040507)) (lf 1135014318951071772))) (node (node (node (lf 42332338626571) (lf 1008913531800387648) (lf 42332338626571) (lf 42332338626571)) (node (lf 1405158271937331252) (lf 864785693971841068) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 16980386013) (lf 1044953869060997208) (lf 16980386013) (lf 16980386013)) (node (lf 3506477) (lf 8560226100085774745656) (lf 3506477) (lf 3506477))) (node (node (lf 1237141) (lf 1144037463741677664) (lf 1237141) (lf 1237141)) (node (lf 12819292335) (lf 9371954891426951331886) (lf 12819292335) (lf 12819292335)) (node (lf 7986864231) (lf 9076861010750892507148) (lf 7986864231) (lf 7986864231)) (node (lf 3318163) (lf 9076770976141740277840) (lf 3318163) (lf 3318163))) (node (node (lf 1908921) (lf 918839882200645648) (lf 1908921) (lf 1908921)) (node (lf 1663115) (lf 9298167919530025418806) (lf 1663115) (lf 1663115)) (node (lf 13577312604388730732592) (lf 7305793441184017317910) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 10939432976)) (node (node (lf 62125695688721) (lf 819740899725983772) (lf 62125695688721) (lf 62125695688721)) (node (lf 65426915254343) (lf 140754333827084) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445872513899808129212) (lf 1153030367398641702) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 94565516730412))) (node (node (node (lf 9961448974183116652550) (lf 123158389325896) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 516123) (lf 9371909854331165917228) (lf 516123) (lf 516123)) (node (lf 141302345441489) (lf 1130537662861443182) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522871) (lf 1153056756886061112) (lf 3522871) (lf 3522871))) (node (node (lf 85837127663780156267462668) (lf 963856087935844368) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 869299194305118384) (lf 9298023803242437673012) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1908841) (lf 7674638246268285353998) (lf 1908841) (lf 1908841)) (node (lf 3375473) (lf 1153049062452035672) (lf 3375473) (lf 3375473))) (node (node (lf 90671650296583557193433100) (lf 112157702848528) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306155323533) (lf 9298077853035035983936) (lf 130306155323533) (lf 130306155323533)) (node (lf 134706416615604) (lf 1153012775078117412) (lf 134706416615604) (lf 134706416615604)) (lf 139646432993296)) (node (node (lf 12282405043) (lf 1008892084880998428) (lf 12282405043) (lf 12282405043)) (node (lf 135804116164759) (lf 1130500274633703462) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304359002305) (lf 8781478938181588418608) (lf 141304359002305) (lf 141304359002305)) (lf 864790088998453300))) (node (node (node (lf 1543675923) (lf 1135019264605519939) (lf 1543675923) (lf 1543675923)) (node (lf 4362575925) (lf 7527091332868290822190) (lf 4362575925) (lf 4362575925)) (node (lf 1892547) (lf 1153012773467504652) (lf 1892547) (lf 1892547)) (node (lf 3195205) (lf 9002983993249698086980) (lf 3195205) (lf 3195205))) (node (node (lf 303139) (lf 1144008871808172048) (lf 303139) (lf 303139)) (node (lf 42336097181701) (lf 9298167918430513791028) (lf 42336097181701) (lf 42336097181701)) (node (lf 139104127639725) (lf 6493992585651732906004) (lf 139104127639725) (lf 139104127639725)) (node (lf 3441021) (lf 1153056760912593012) (lf 3441021) (lf 3441021))) (node (node (lf 8707709976289488486540) (lf 139646433361936) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130855844004038) (lf 9372081002112122585152) (lf 130855844004038) (lf 130855844004038)) (node (lf 7986913385) (lf 9002893903664964468772) (lf 7986913385) (lf 7986913385)) (lf 918823944650850332)) (node (node (lf 134702322458773) (lf 9298122869240100470812) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288969) (lf 140749300523056) (lf 6510288969) (lf 6510288969)) (node (lf 3178765) (lf 8560226095687728234544) (lf 3178765) (lf 3178765)) (lf 1135006073083625524))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878307492667850806) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9002857884217955877012) (lf 1134992876326748188) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761931) (lf 1130522266074546232) (lf 761931) (lf 761931)) (node (lf 3522833) (lf 8560262124484747264048) (lf 3522833) (lf 3522833))) (node (node (lf 14161207443) (lf 123156241842260) (lf 14161207443) (lf 14161207443)) (node (lf 4094074909) (lf 9297978763947629002798) (lf 4094074909) (lf 4094074909)) (node (lf 1990851) (lf 1153018271025725452) (lf 1990851) (lf 1990851)) (node (lf 3260743) (lf 9076861041537218084932) (lf 3260743) (lf 3260743))) (node (node (lf 1466531) (lf 918829986595848208) (lf 1466531) (lf 1466531)) (node (lf 125358017388738) (lf 864791188845625398) (lf 125358017388738) (lf 125358017388738)) (node (lf 1067481769849749676) (lf 9002839851673342902292) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3383707)) (node (node (lf 26941189316623) (lf 7084324429206577840156) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418185) (lf 1144026463994544204) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986683961) (lf 9002902910864219226148) (lf 7986683961) (lf 7986683961)) (lf 963859940924637212))) (node (node (node (lf 4764917767) (lf 918839888039215168) (lf 4764917767) (lf 4764917767)) (node (lf 135801968320663) (lf 9297969755648862617644) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321749) (lf 1130531063107223622) (lf 6510321749) (lf 6510321749)) (node (lf 3326245) (lf 8560172056890246201400) (lf 3326245) (lf 3326245))) (node (node (lf 1252047976952643590) (lf 1144031964036055126) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1564735) (lf 9298077843139431333934) (lf 1564735) (lf 1564735)) (node (lf 15638241445) (lf 8560226075896518934540) (lf 15638241445) (lf 15638241445)) (node (lf 3473749) (lf 9003056051943247773766) (lf 3473749) (lf 3473749))) (node (node (lf 15503646887) (lf 1144013269854748688) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852103) (lf 7896125297933001785398) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129856913489) (lf 6494001593950499291158) (lf 62129856913489) (lf 62129856913489)) (lf 107214463729680)) (node (node (lf 7010555477762724118670) (lf 9371729701549977747484) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1089988771729391762) (lf 1008923971792142422) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2072701) (lf 7674638259462424887334) (lf 2072701) (lf 2072701)) (lf 810742501865848876))) (node (node (node (lf 81000834017446539126980612) (lf 1135012667535679552) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1515703) (lf 7896125292435443646508) (lf 1515703) (lf 1515703)) (node (lf 1135030266232406172) (lf 140751984877656) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3457327) (lf 1153035866164822072) (lf 3457327) (lf 3457327))) (node (node (lf 14564139159) (lf 139646433361987) (lf 14564139159) (lf 14564139159)) (node (lf 2089151) (lf 819754093865517108) (lf 2089151) (lf 2089151)) (node (lf 6912794663) (lf 1153055654421626892) (lf 6912794663) (lf 6912794663)) (node (lf 3490145) (lf 9076861048134287851600) (lf 3490145) (lf 3490145))) (node (node (lf 11611234443) (lf 1135012667535654928) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 918839882200711232) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577880243) (lf 1153030366324899862) (lf 16577880243) (lf 16577880243)) (lf 117660831105040)) (node (node (lf 11215908654132681342992) (lf 9371765730346996776988) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103366625961301253300994070) (lf 1130494775867523092) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 14093884496544902398014) (lf 9076770953051996094502) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 864786796906020910))) (node (node (node (lf 1433743) (lf 139646433034307) (lf 1433743) (lf 1433743)) (node (lf 1548467) (lf 1144008871808729132) (lf 1548467) (lf 1548467)) (node (lf 140752589619408) (lf 140754334695542) (lf 140752589619408) (lf 140752589619408)) (node (lf 3473723) (lf 9076689904751377694788) (lf 3473723) (lf 3473723))) (node (node (lf 990895282651824268) (lf 783720896249823248) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1153027620096901296) (lf 8265060178308352278580) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040960235) (lf 8781478919489890746382) (lf 16040960235) (lf 16040960235)) (node (lf 3506545) (lf 9003074085033454960744) (lf 3506545) (lf 3506545))) (node (node (lf 97318390292621) (lf 7516880912) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 1135012667535818816) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523800631) (lf 7969786163542802956324) (lf 8523800631) (lf 8523800631)) (lf 783712101566103580)) (node (node (lf 1482805) (lf 7896125283639350624284) (lf 1482805) (lf 1482805)) (node (lf 1108004270018969750) (lf 1130531060959739942) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1157564759124213952) (lf 7674728336952530599984) (lf 1157564759124213952) (lf 1157564759124213952)) (lf 918833285130903604)))) (node (node (node (node (lf 1335443) (lf 963877534855512118) (lf 1335443) (lf 1335443)) (node (lf 31339772698647) (lf 7084333445201925619756) (lf 31339772698647) (lf 31339772698647)) (node (lf 778267) (lf 1130538758749208632) (lf 778267) (lf 778267)) (node (lf 3277079) (lf 1153049059767681072) (lf 3277079) (lf 3277079))) (node (node (lf 10182836931262867980292) (lf 7516880963) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8389107741) (lf 7896071250339426730030) (lf 8389107741) (lf 8389107741)) (node (lf 7315726437) (lf 7969822179145682452492) (lf 7315726437) (lf 7315726437)) (node (lf 3424585) (lf 1153056757691367492) (lf 3424585) (lf 3424585))) (node (node (lf 10773348927598900822020) (lf 95665028186128) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125358017388738) (lf 8265006136212335362102) (lf 125358017388738) (lf 125358017388738)) (node (lf 69826572574767) (lf 9076680871163843870740) (lf 69826572574767) (lf 69826572574767)) (lf 3506559)) (node (node (lf 61026049810471) (lf 774704905331245084) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843418129) (lf 1008918474234003532) (lf 62127843418129) (lf 62127843418129)) (node (lf 7047159865) (lf 8707800041680603316260) (lf 7047159865) (lf 7047159865)) (lf 1008892084880957468))) (node (node (node (lf 9597722763) (lf 105558753960000) (lf 9597722763) (lf 9597722763)) (node (lf 9076626847213796245654) (lf 8264961094718503436332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820749) (lf 1130538759688732742) (lf 6241820749) (lf 6241820749)) (node (lf 3260711) (lf 7674737348549831868472) (lf 3260711) (lf 3260711))) (node (node (lf 14429642899) (lf 123152819290179) (lf 14429642899) (lf 14429642899)) (node (lf 4228309039) (lf 1144009971320127534) (lf 4228309039) (lf 4228309039)) (node (lf 16443547845) (lf 1153035863212032012) (lf 16443547845) (lf 16443547845)) (node (lf 3424599) (lf 1153051260267364422) (lf 3424599) (lf 3424599))) (node (node (lf 1515687) (lf 100061195714576) (lf 1515687) (lf 1515687)) (node (lf 57729796874309) (lf 9371864823832450269238) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129722695729) (lf 7674638250666331865110) (lf 62129722695729) (lf 62129722695729)) (lf 105564055535632)) (node (node (lf 8781505959783715618958) (lf 810733700471226396) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726248130400632900) (lf 9372081014206750490710) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 14020088513050138345532) (lf 9002839861568947552294) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 94562832375852))) (node (node (node (lf 112711552835723) (lf 1144021520621748288) (lf 112711552835723) (lf 112711552835723)) (node (lf 1581241) (lf 1008900880974118956) (lf 1581241) (lf 1581241)) (node (lf 1843297) (lf 1130537662458789992) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 9003074058645175894072) (lf 3309873) (lf 3309873))) (node (node (lf 1777849) (lf 783712100156669968) (lf 1777849) (lf 1777849)) (node (lf 11806208975238779568176) (lf 9371765743541136310324) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577847527) (lf 7674584203072756809742) (lf 16577847527) (lf 16577847527)) (node (lf 3211625) (lf 9076897076931306881104) (lf 3211625) (lf 3211625))) (node (node (lf 1417261) (lf 123151745351696) (lf 1417261) (lf 1417261)) (node (lf 100344827885064449117683724) (lf 105560633049152) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389566517) (lf 9076843001849941131286) (lf 8389566517) (lf 8389566517)) (lf 10939662352)) (node (node (lf 11879702701) (lf 7896071240443822080028) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748167) (lf 1130531059885998102) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304358953151) (lf 1153055656166457382) (lf 141304358953151) (lf 141304358953151)) (lf 1008901980485607470))) (node (node (node (lf 5435957263) (lf 1008918477656555596) (lf 5435957263) (lf 5435957263)) (node (lf 1564843) (lf 7896017207143898185774) (lf 1564843) (lf 1564843)) (node (lf 1892581) (lf 9002677717688710758412) (lf 1892581) (lf 1892581)) (node (lf 3375425) (lf 8707800059272789360708) (lf 3375425) (lf 3375425))) (node (node (lf 1556622) (lf 94562832187408) (lf 1556622) (lf 1556622)) (node (lf 680003) (lf 98963563380788) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 1153029266276384782) (lf 15772246187) (lf 15772246187)) (node (lf 3449251) (lf 1153052362329145452) (lf 3449251) (lf 3449251))) (node (node (lf 103915728511117) (lf 117655261069328) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027415695) (lf 9298122889031309770816) (lf 14027415695) (lf 14027415695)) (node (lf 135805189939383) (lf 1153018272636338212) (lf 135805189939383) (lf 135805189939383)) (lf 819740898585133084)) (node (node (lf 31339638464533) (lf 9371864809538799108124) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106603593) (lf 1130504673351368752) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195139) (lf 1153029268558086192) (lf 3195139) (lf 3195139)) (lf 963869282075697204)))) (node (node (node (node (lf 4630618117) (lf 100066497790006) (lf 4630618117) (lf 4630618117)) (node (lf 65424633258023) (lf 783720900679024684) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810643) (lf 972885279906660420) (lf 1810643) (lf 1810643)) (node (lf 3490077) (lf 9076870037741356564528) (lf 3490077) (lf 3490077))) (node (node (lf 10182981059645553156100) (lf 139648916504660) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16980123837) (lf 9371810776238875213870) (lf 16980123837) (lf 16980123837)) (node (lf 7315693637) (lf 7674728317161321299980) (lf 7315693637) (lf 7315693637)) (node (lf 3440973) (lf 9002947965552190685254) (lf 3440973) (lf 3440973))) (node (node (lf 1026919682631049378) (lf 864790088797028368) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12027736542807803314182) (lf 918834384642572342) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 140203773485231) (lf 8560226080294565445652) (lf 140203773485231) (lf 140203773485231)) (lf 107212852920336)) (node (node (lf 91277957880799342247591950) (lf 7084333436405832597532) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 62128917192721) (lf 1144026463994773580) (lf 62128917192721) (lf 62128917192721)) (node (lf 1693418338057388088) (lf 1153035864822644772) (lf 1693418338057388088) (lf 1693418338057388088)) (lf 107212853608476))) (node (node (node (lf 13624270987) (lf 963877535526600768) (lf 13624270987) (lf 13624270987)) (node (lf 3825655861) (lf 864785692092792876) (lf 3825655861) (lf 3825655861)) (node (lf 6241755165) (lf 1130538760359821392) (lf 6241755165) (lf 6241755165)) (node (lf 3391789) (lf 9076689898154307928120) (lf 3391789) (lf 3391789))) (node (node (lf 12282159251) (lf 1135030264486920288) (lf 12282159251) (lf 12282159251)) (node (lf 12953575599) (lf 9371909855430677545006) (lf 12953575599) (lf 12953575599)) (node (lf 7449944167) (lf 9076770938758344933388) (lf 7449944167) (lf 7449944167)) (node (lf 3391835) (lf 8707836094666878156880) (lf 3391835) (lf 3391835))) (node (node (lf 1908901) (lf 1135007169977434128) (lf 1908901) (lf 1908901)) (node (lf 1663051) (lf 963870383332311094) (lf 1663051) (lf 1663051)) (node (lf 13577312605488510992432) (lf 7969822184643240591382) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 13086818320)) (node (node (lf 62125695688749) (lf 7084369465202851627036) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974726246480931749908) (lf 1144052852273938544) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141304224653533) (lf 1153029267886997542) (lf 141304224653533) (lf 141304224653533)) (lf 1008900880973979692))) (node (node (node (lf 112161729912970) (lf 13086916680) (lf 112161729912970) (lf 112161729912970)) (node (lf 499739) (lf 8265105209906579554348) (lf 499739) (lf 499739)) (node (lf 123709890961617) (lf 1130537662727225452) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522869) (lf 1153052358839484472) (lf 3522869) (lf 3522869))) (node (node (lf 1946329101) (lf 85766739034128) (lf 1946329101) (lf 1946329101)) (node (lf 106115557171377) (lf 7896071253637961613364) (lf 106115557171377) (lf 106115557171377)) (node (lf 16577781927) (lf 6789149494732342476814) (lf 16577781927) (lf 16577781927)) (node (lf 3244399) (lf 8781695132953935151192) (lf 3244399) (lf 3244399))) (node (node (lf 59926672416781) (lf 112155823800336) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724033677) (lf 7896125303430559924288) (lf 114912724033677) (lf 114912724033677)) (node (lf 138554908754148) (lf 1153056754604359702) (lf 138554908754148) (lf 138554908754148)) (lf 138546787147792)) (node (node (lf 105564995961004) (lf 9371810766343270563868) (lf 105564995961004) (lf 105564995961004)) (node (lf 135804250415255) (lf 1130531060825522212) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153061709118554302) (lf 7674674293757002055728) (lf 1153061709118554302) (lf 1153061709118554302)) (lf 1135002771931029550))) (node (node (node (lf 5436219409) (lf 112157702848579) (lf 5436219409) (lf 5436219409)) (node (lf 2056363) (lf 9371756733043346669614) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 8781388846397831544844) (lf 1876131) (lf 1876131)) (node (lf 3522881) (lf 8560262135479863541828) (lf 3522881) (lf 3522881))) (node (node (lf 6510092317) (lf 1008900880973791248) (lf 6510092317) (lf 6510092317)) (node (lf 1728707) (lf 963869283820683316) (lf 1728707) (lf 1728707)) (node (lf 62129722466349) (lf 1153051256509267982) (lf 62129722466349) (lf 62129722466349)) (node (lf 3375485) (lf 9076897093423981297774) (lf 3375485) (lf 3375485))) (node (node (lf 6936768500368374268044) (lf 1135030259721961488) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040681671) (lf 9371954901322555981888) (lf 16040681671) (lf 16040681671)) (node (lf 1112522164304265398) (lf 7674728330355460833316) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 878307490923020316)) (node (node (lf 93091568025198314593337380) (lf 1144000075715477532) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287332425) (lf 1130537658700693552) (lf 53332287332425) (lf 53332287332425)) (node (lf 3482023) (lf 9076689893756261417008) (lf 3482023) (lf 3482023)) (lf 98966986162228)))) (node (node (node (node (lf 1543626759) (lf 1144014371850010678) (lf 1543626759) (lf 1543626759)) (node (lf 135802102669491) (lf 7527082324569524437036) (lf 135802102669491) (lf 135802102669491)) (node (lf 2056403) (lf 1130538759554515012) (lf 2056403) (lf 2056403)) (node (lf 3195173) (lf 1153056756349190192) (lf 3195173) (lf 3195173))) (node (node (lf 12147990677) (lf 117658683834454) (lf 12147990677) (lf 12147990677)) (node (lf 12684992669) (lf 1135002771931070510) (lf 12684992669) (lf 12684992669)) (node (lf 6778560549) (lf 7674737324360576057356) (lf 6778560549) (lf 6778560549)) (node (lf 3293521) (lf 9002983994349209714758) (lf 3293521) (lf 3293521))) (node (node (lf 10847144907794593103878) (lf 963869282075574288) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 126458200121538) (lf 100063074910262) (lf 126458200121538) (lf 126458200121538)) (node (lf 1144045712696983726) (lf 1153055654958497812) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 95668450738192)) (node (node (lf 131404458762415) (lf 7895990175650529263644) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839167571) (lf 1135030259721961556) (lf 5839167571) (lf 5839167571)) (node (lf 2072827) (lf 1153051257985663012) (lf 2072827) (lf 2072827)) (lf 1144003926019784732))) (node (node (node (lf 24740957921293) (lf 105564055928896) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639157) (lf 9371810775139363586092) (lf 12416639157) (lf 12416639157)) (node (lf 15101304989) (lf 1130531064315183192) (lf 15101304989) (lf 15101304989)) (node (lf 3522861) (lf 8707800052675719594040) (lf 3522861) (lf 3522861))) (node (node (lf 12416376981) (lf 138549404860528) (lf 12416376981) (lf 12416376981)) (node (lf 1564855) (lf 1135002771931398190) (lf 1564855) (lf 1564855)) (node (lf 7449927751) (lf 1153051256375050252) (lf 7449927751) (lf 7449927751)) (node (lf 3375457) (lf 9003056057440805912656) (lf 3375457) (lf 3375457))) (node (node (lf 1044936280432230564) (lf 105558753935376) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1679437) (lf 9371954895824997842998) (lf 1679437) (lf 1679437)) (node (lf 16577896691) (lf 7969876227838769135638) (lf 16577896691) (lf 16577896691)) (lf 5637693456)) (node (node (lf 35737416605713) (lf 7896026204447548293148) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106488855) (lf 1130504671069667342) (lf 48934106488855) (lf 48934106488855)) (node (lf 9335178535360133824700) (lf 8707800042780114944038) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 107213927350316))) (node (node (node (lf 9961448974183116652550) (lf 7516782659) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 417835) (lf 1008900882047959084) (lf 417835) (lf 417835)) (node (lf 1153045214430691536) (lf 1130538762373087342) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3178809) (lf 7674737355146901635140) (lf 3178809) (lf 3178809))) (node (node (lf 103364630315148) (lf 1008892084880637968) (lf 103364630315148) (lf 103364630315148)) (node (lf 9445602264933595545776) (lf 9371810779537410097204) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7584161865) (lf 1153018271159943182) (lf 7584161865) (lf 7584161865)) (node (lf 3408241) (lf 9003074076237361938520) (lf 3408241) (lf 3408241))) (node (node (lf 90673421238059478307651620) (lf 1135019264605519888) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306960629957) (lf 9371864829330008408128) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135041812513980596) (lf 6789194542823244169252) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 139651063988240)) (node (node (lf 12148170899) (lf 85769423749148) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 1130504672680280102) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358772929) (lf 9002839867066505691184) (lf 141304358772929) (lf 141304358772929)) (lf 878307492533633076))) (node (node (node (lf 10134659219) (lf 1135019269370642508) (lf 10134659219) (lf 10134659219)) (node (lf 4362575917) (lf 819750795330633774) (lf 4362575917) (lf 4362575917)) (node (lf 1892515) (lf 6789194529629104635916) (lf 1892515) (lf 1892515)) (node (lf 3293509) (lf 9076770969544670511172) (lf 3293509) (lf 3293509))) (node (node (lf 319523) (lf 810743593928343568) (lf 319523) (lf 319523)) (node (lf 97926681115943860034904130) (lf 9371954894725486215220) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 139104127590573) (lf 7674584206371291693076) (lf 139104127590573) (lf 139104127590573)) (lf 3473789)) (node (node (lf 8707709974640019669132) (lf 1144052852273938448) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114362766901390) (lf 1008923970718318664) (lf 114362766901390) (lf 114362766901390)) (node (lf 7986913369) (lf 1153029267752779812) (lf 7986913369) (lf 7986913369)) (lf 918820090991370268)) (node (node (lf 6936804533563976614036) (lf 9371909845535072895004) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101272279) (lf 140754334122032) (lf 15101272279) (lf 15101272279)) (node (lf 3244301) (lf 8707800048277673082928) (lf 3244301) (lf 3244301)) (lf 1135014320561684532))))))
set_option maxRecDepth 524288 in
private def p25954 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4c481990371a49192608f81cb0c9218a281bcd71018a362c2c3858d1b2a364c2659018a06b09a40d350339ab635c410780a302763594166893b125640c615a822904ce0b72817c5871b151836379860ca05b083c09044c38986402c7e0438186720e027e0c0ff1f81406e108820f20363652815c54704f140a603e80a8a04f13343134fff85d608647ff90172017402c344502587b2108a811c4c705d6082c11190171a4a18cc1df866d0d160c627c5c2f309963e2a7e0c4c51f8140862c38d94a00b4014281501f8a7e16cc2ab501d9fe235da80dc3df1a49406625184e2847b0b3411e501781fe131c0905015830e047a809c20b20230eec2bb500f8cda1a2c7df44c385d6130c1de831882df0b1c076416782de059c13c4f839f06364a342c67d0d09029607f820f014a3fd4090500d8aea15dc2678f96a0171af431850098902147a803c189023d40162408556a0070ba424d83a9060540062c68d92861b0bcc1864f1b85e23c6a053c2eb0632029c343c2090d0d3ffe26183c3063108c626a831e845f08bc13682309ffb007c0534f9d81fa3e7202ec0ff030e047c02e862d0c071ba43014ffb897600940904ff981fe01f410781211fef02a47fac62f04131b6430742058412099c1024ff381660f927bac2c51ee93fc625284e29fdf158456e828d14391586141827d04fe289a2adc33906fd142e2b084730ab5142628584710a113fb62cd84350086101c27c8feb82c23fa637f863b8dca18ea7f3c54f0aa62d9a31fc6790c7d1be62a785ab0df21bfc37d86e50dbe18ec29c807502c13f960a18198844f089c111813e9fc7139c28f4fe1805e014a7efc53f0ab13f7613280ee82530afc16181289e2711bc238851e99bb0ae40774c6b833216747894c6989563d8a086c0fd002a056c086406998d201a4635807319b93f6e01780568af33cac13c854703c915d62ba847b0af13f6626b81289faf10ec2304fd580fe03b27e9c1d505263f4615c82e29f9f0754171466b8e22098c33c866a9f9b08747e5c70b0cb71bbc32d4fc9899e17342b94f3f9e7e108a7bbc2c31eed3f1e2b98571044e0f8a7e2c2b70a3d01a6036806919013f0e017805498d301bc03a807718d1051e0828147002517462e882d30bd53f0610881209f7f131c7dec2eb062d0c1e1788306833f067c2e8851e9f770bac014831887a3021c1e883a69f7316842114fb79f6e24942a6891c9f6f153c2a989688c9b1ba43264fb589c2047c78b86cc8d3f1af434f46498de619227d9c07700e632b2382c7050e0e1a827d8c3af1f5f1bf4352c6ef0d493c362cd8f0c9f5b018c0094fab818e03b27d4c48b0b4615142114fa785560b3a376c6fd0b2a17d62fa86ec9f4b10ac2d4430185d20c02341c6f30d053e8e07e810c8b57166c2d545a98b3616a27d0c59b051216aa7cfc5a30a82108a7cec1ef092a00640874f9b858e175a78ec2bf1e3916f62ce85650b85101e14684f90b5d0d4e2d082bb0bbe17542678297087a16f427382e6869f0d3c203835287ef109c1fb84549f3310d42798f0c9f2f16842ef8f958576175a7c9c4410b790b9e2cf85bb0b7a14fc254848a85cb0b9c13282e48be30e8c2f7c37307c5001e00385f10bdd3e4678386be9e9b07447a64f8f858a17627c6c4950219189e17986269f170f4c18f4db189aa14fc11185769b5b36b42c18db09b8f163c2c28dc69f130a7415081169f0f053c0eb45d98b421762330c6d90cc10d7e178830c861f12ac1af830e9f0b1bd430446d58de61b5233fc6bd0cfd187e37a861e9f0714fc2bb462787aa0c7a2f9c5f30c4d3e0621d833907360d920d6c37306e206b27bfc10302513c0621f8f009efb05140e781ac9ef7093c1498f7983aa0b727bbc06701dd3dd62d0851d0bad17fe37485fe9ee70a5c171460b8db2182a369c6e90da5195e29f85568bf717ec32b4f718b3e16f233ec6f50cf91aae38386aa8c6f1bec31b4f6f8d561c1c37b46b18d921ac27b6c5f50d5d3dae2218f69852a0392028c44300a13d9e2228f66920b07140dd89049ecf0a8c0724f658a9e0a242d64f6389ce14127b0c1d31e951b8e37185389ebf195437786fc9ebb1c2c05185f50cb608727adc14503513d6626584e29def159c77b4f5788de15ca7aac4cf0ae53d4e29d86e38e0a1c1c36e45f78bee1b8a797c28b1e5d3c8611b8f209ea33c1c37b4f4f8e123c247a34f4d85260b727a3c2871e8d3d2e12782dc9e570414083827894833cac4a881bf14813d262cf82a10a0216fa78fc59b1e3d3d1e2cd84390a9e16b27a2c2a91e41184e37d86129e873c9c1674f4182220a640bb4a43850609fc5214f3f810e03b279ec6710ca71bec3294f3b85ea0bdc2114f39846e3cde0ed81f89e6b0fc41cf83b29e670e7c1e44f0b9e1614f2798c4f502c13cbe21c84f50b5d3cb60a2829904f13cae0e081c511dd3ca62cd823b0a9e0b3c2d58f279e1219c2792c29b013e038a791c19904be0872790c1db04393c7e21c85ac9e3b02c40764f1b895e0c3278cc61d1e2f1bcc3144f158e220b3c33bc5fb0ced3c4e2e4870d0c8f1b943234f1183321b74320c7070c813c3e03f80129e1b14e42d78f0b8dbe3c2637d86f89e0f1c1c3824f0584920a4416e4f038e0a1c1c337405180a23c0614f80e48bf317e430b4eff890211e407680b3016215da19dc33b06f9) (q (ReplayFast.packedGroup 6 0xc1a6adc2bd0455349621f80e099ff19a426381870d171a2c18b811e999f16146b64bd5858e03ba383c2bf01dd1bee26c831e8de7133418f46178c2e1182377cf3b20811b9626b8fc6814f009c05340a589760292368c59b1f31183e25d86d0891f123c30746098052182236dc28d1fd91b2e6e38dac8d930a34798412785e2049a363c0291ffd1af6014901a8d7703f47c644078b36101a1a9c3531f2d16f622685bc8b63166c2d8410b81fa042a087c0fd021d037606980dc85ff0ba417f430585d20c1235bc2351e89046e07f811a86330bac18c411f81fe047a08ec0ff023917162ce85c48b9716742e545c78b3a171a2e1c59d0b851ad62cd8f2e8cf3166c7b245ad8b3616b218dc2eb063516be2cd85ae8b9316742e4465d8cf2197230cc6790c31181e33c86068cdb1b24336469b8d921b1a34cc6c90d351a2635e86888d2b1b9434c46918dca1a42347c6ef0d1d195637786548ccf1bec33346658df61992343c6fb0d29105638384148cb31c1c32c446d8d9611b220ac6b5082919b635d84148ccf1adc20a42638cce098a332c66504c512660149016821b126408643d185ee0f42334c0291f7d18ce2cf8f928baf0adc7a645d58b423e522e9c1011f110536082814c8b7f16842e945bb8b4217522dcc5a10bad045e080811686130bc4184446b8b3e16ea1ecc59f0b710c7e179831e83cb041c0f243a785ee0e9a187c59f0b7d0c361478f1e8617135437941818b423e6a094c4411e91049e1ab830a815702ac6c081270052356c0c0812f0251089e0568012825304a46b840ab830202ac0628d8a81570604055858f0b0616246b88d951b260f7c6d84181844e35c469280ab061e009c1868d8082f705ec1348180861f049c1138d7101560c3618686871b150c361139020846312bc1864227825e34946ad8227019e362c012812705e602ac25d80ff17aa19a40648cff00fa04e46b28d97199e3ed410c8d9504620f641bc837b084636442948189023e18cc33686db0a2611ac27286d11b1e0cc41878d769f6b009407f90291fea3fea6cbc02501fe061c7fe8ff5023d089e0558d711b2e089a334c2f30cd1365e6928d5b1ae202ac01281270d0f0f4c7fc466987760f041188d9487a70bcc1e98230825302ac2c781291b15185e20c837e8a23185c13186c90cd1049e6c080ab024e362c195858f0b0616246b88d951b26365c097853f1ab6408c28841278196049a18bc66d0c65049e0558d8119fe049c18b8d5b203e0cac2c185891b2a364c6cb853f0a2202ac19584b905d6082c1118d25077e40a434383188a2302ac7e48d911fb203fc25c82eb0a520624368811f08d618cc336868b0db60c647da8510a03f049c0678d8a9fb304e46b24fb5877640ea7c5c33906d13e0e267903c8da303fc0c485291f690cee273833a862f04bc093c1272085089e2c78d8a824f35c40558d81024e0c946bb8f1b203d049e09380c51a4904a67fc812d015613741eb822709ae3e0a093cd710156360425c82eb024e04b46ad83172059049e67f807d014635c40558d8109720bac26e8d65027e0b3481781271fb204a41dd81a50632364434485290d7a1b441be8f8b083a0fa2817c0a3199e01b4817893a9fb301f40518127025204947c18d9504260f0c58d4129820602ac25c8fd91b2a0f0c05341278206049c094504586720df2351c6fb0d4540de1759036a08740846c550419f3e108c04383a6825304a4076503f81fe064c08f430385d20c0a090c0ff024140b607f84bb20590c5e319866d062d40f62e68570a07717042ba43178d160c5a7c1c0ab0b163e0a810d021015540e60328012a06f0efc18c50218b1e35c2803c0ff200d407e2c58d928d730f14357c4150d5e1bbc35c501d89764052800c03308453fe62c28d949fef124c25b852909c13e2e05584e10b1612342478d93203e365a6c6c51d1f1d183e29784e08157183c05546f385e60f7c18f46e9804a3fe2055c0ab1b1635c437490008157363405590271a4a3e2c6ca84cd05e60c7c1dd90371ae11ba60558d8d099a4062055cd8d027a02aa300c6f30c011b5e37486d68c1f04f46c6460984320f0c7fb9016815736043048d711b16363430780ab1b1a362c191901c8c9303fc32446099b02363409d86088deb144c32fc6330cda1b6a314c4a506bd1826062903b1ab600a46b88d25203618cc336868b098e0bac3048d9507860c6a304d03b1ab600a46b88d651a4a406c31486f30cbe083c0658cff0c1235dc78d8d9303e608f2304c0cb1b1a132c81d8d5b005235c4692901b0c561bd430484c719fe3fe400d807d0776408481c46638e0e198c131503b8262363280ac0ff202940e66c9903383e60eb404a502f857203a2810c4a30a7e15742ab857703ba0a740ff501b841e405a055cd8d204240cc09e84cd05e60c7c6b8902f1ae21334179831f077604c409d8d5b1aca406c6928d5b004a03fc0368ccf06f636440c484c1023e02ac3175037819633fc0988d5b004a13147fc50339b1a04f46c090331a4a03146c58d710262356c2618d950996403c10590370a7e02cc2bb5037a00235c2807c029201e405a819cd71004e04c46ad80ff098e083c8078120a05f0f7c6ca9027205d130e01484c2a01f403c31950219b1a04f4819501fa03e363a36cc29501bd183e265902081571b6430780aaa067) (ReplayFast.packedGroup 6 0x1c3a67ac66b0b9532f615b82e298b310fc6d649518ad6171a37dc2b10ace171a374c285085e011434fc08d01b91a167a885c68d0317d437e464f8d2a1852325c6b10e1d192634c8700829305dc0a485028c1b12042814603992232cc2c68cba8be710fc7b44543887e0392295c2b5048a0b8225bc4c7023d12760ed82af09370664323826288d30eb424d43db8776082c6d843cf890215721ccc6630c6a05821bbc3ad03e6025a1b5c54303c9049e35683c481ff12cc1af40a9879e108a053c4a5024d02561bc842280ef130480340718132004a013c1f1093a043a00ac1dd0459001e00a8007019e394200fc53306521382003c015000e03146a98077000e04dc6ce849f002a04c46e4801f015e18ac30f820900e1001e00a8ee90b163bc478d8e87012a3ab41928007004e3e6a04ac36b1b923ba400a80ff1d8e136437d83730c4e0eec67a8d53019604ac68d8d9d00fa3e747fe860d0c39001e1b58dc91dd23bd400a80ff1d8e11742c58ef11e363a1c04a80071c26007c0658d1b0036029c27086cf0c3e082405440a7814e0e74756833f1f7a1a14180405d804201721b5c0151dd203fc76380cb1a363bd422e801f018a354c37483bb080103fe07f8d9d06d604ac6e4436b800e384c00a858b1de23c6c743801f065e14cc6bb86cd1e2e02bc7cd40ff803e001c70980150b163bc478d8e87065e14cc6bb86cf0c3e3e74038c0cb1a35007e00a801f1dd212dc25c8eed1d5a0dec06280ea803f01c400f8ec680e303fc26384c11fda3ab200fc015000e384c00f81311b92131c2608ead1dda409c1bd8d5319ea009410781870235007e316860301fe00540038e13098e13047568eed204e0dec6a98cf5030e01c400f4209803607bc08741cb87760c6a057c025041e048204ac4930922025202ec02d00d60172054c12b1b3900f6057808880571a042f9810e802b3b8400a802b1d5a3ed4774803d064601de3148e86807b3b8400a802b1d5a00f46ce8077093e127404ace871e363bc203bcfb51dd2367403b8fb51dd236740038e1303ce02f40618d1b040a0064251810f0c3a3c5c09888ef1b923bb4048c029098e401a03bc0771d0e007405486810be6043c05e80c3012101de0038e13094a025448c807700e63ffc76340a9803a0c0c1d58fbe812b04f405e80919ca207bc68d403d81223b82015c0151dc200ac67a803d1b92001c70980bd0186346c72882cd1f6a3ba409b83731b3a3b1c1bd81ef0032114c03b8eed0312130429581cb0c92192c32780031f0a1a7c04a83fb073100f60038e1306e604c47638ee90a660ccc03b89508057005477080c31ca200ac01e40a78a6614a47f68ec68057001c70980c31ca20b3403680bd1a36316409884cd0de604dc6e483db1b3a00840c381ef0032029c80a84690982043c776861d0c420ddc300864d0846017c015802d197900ae0e3814f00be00ac7b2844300a5029e315861f021e12342714015802a364c6a940159dc2354c00a8cbd012236740038e1301523944097813d019237247748d1b004a12ec24a807d04123ab419583bf014d0826104860f1f31082619983731d8d02a60178d53000e384c2c7858d1dd23bc409884a31b920094107836b0c5e0824271847d08fe13340098ead00f60efc05448ef8992138a1b5c11b093206247cc8eac81ff04c46e440159aa63b847e38cf5002a024609a813706d500567ec803b000e384c6ce817b002a054c47780ff1d0e405c728813d01923ba468d86bb01ae0fec03e86230c16024280bcf1b0b1a3bc27ecc00700e6384a7e3c05b01d505f6137817c9b2f19ac2e240079f8e001c6cb8ee0800f04e4728800719ea00847ec8d1b027604cc7748d9d1f3a187478b902d1f353ffe0938cbc9fdb0dc47764fd99b2e032c7704f958c3e043a6cbc13b02720dae1b58ee89b27028c07540ff865a0c8c07f400782763ba46c98e87000e0cbc19280fe800f364c0038e869b2704e4728813b1ffe3ba207fcfed1d8d00f62c78ee8800f001c09d8ee8800f0ba46cb8493197a005c7ca8ee10196033c0628d1b1ca2354c03e812d1b9208bc07f8025205a18ac33e8007060200f46c94fb581860daa6cbcd971d8e3ed40968139026637246ce84bb202e3a1c1978fd8a02f39447ffcf1b0b163bc27fdc09f05363fe622180e29feb027c14d835b01c53fb61b98eac9fb3007424a84e10d9e19f430f83011f460cfc0a78fda9f8f04b46e44d97825a37240998d9d0272394477a83731d5a365c19583251dc23a1c22e83570739365e7978d970c3a354c7ce8fbf817a346a7dac5270a663bb4709812d1b920dec756832902723e547288ee11b2e3e6e0628d529f330dec7764f9582720dae2c78e5086cf0d9c20c836a89a7131c01481890d1506960d284d31efd02de05b80129f27009c81b4f8d848a0b72018c4eb00613e2e31d82629f1307740ff4ccf999e357a7b2c1c700be053c015805680c311e428140318062053200fc01f00c13d362c48d6a9e930fcc1fc89629e8b0b0413c43d9887a0f62798c02520593cbe34186689e3f082c2bb4dc78a7e3e0a24dc49b060536c6090900b063136b614a80e29b2f083c8074d9580660152070c44301c1364e107892a9b2312ac7c54d8f8aee362e15f80f09b03008480e4d77892613826b8d00b093133fe0118cfe8d171a2c3344d658956))) (q (q (ReplayFast.packedGroup 6 0x365e28784f3071e1b4429c82550dba03bc3209134831b0abc108818d1b2d4496076912501dd44f626790090ae5384e15d82e0822b0454709513b85723c1289cc44d205d3cb61618f2ca26f028c0764f238302435c07680ef0a1a158c051805b1e4544d602d8198a2670a0c2d65131881e171a897c26d03be44b67d680eea0c3159c830421b84361712895c0b301a144a6267857aa24f13dc5c85125815a3eb2891c4f102c1448613c836b09db13b4876511f9e760b9a88ec26f02fd025e286856321cd024e1c482fb069d000604b80010125446e05990da9efb0d24711451d8a3a3df288cc26d03fd085e10b8194a22f13d40a1815ea22b044409f511383b2198a10dc25f031e086a888c65d0e05443e2ab8200a21b155c101510b8962155a884d0d31701441e0dc81c5157109ce13982690401441645688b10915440e27a8a489efb0b140338f7ca203077c00950ff85323cb479581e1091543e615590f8a1fb3c2486950fb9fb6039287cc2a9150543de0f08278a1eb11cc2378576a18b0bd486250f39e32043a878c0a3043943be33890e99e1243a2876c035029943ae0e281bf14bd43a61418db11739439e16385d8a1c313e487050e580b603ba871c2bf04f13c2e279838f1e1641be279906ea1c3010c0b05069856641a27ffc2b11ffd3d6e28d8f5a9f27131c7c9437780360dda00fc4b9003d029601280a4a05f0acc8174d9186723642799c4491e6543060dc90c09f7f0a847df4f9b85323e6a80ac021202904960e7812492a30ac44a8436988760da2865c4cf219512de01484b6a0f30a5c83c4469803611a282dc28d20b5406e21e901a9e530a0c79441fb8a4a12fc0c584e50a2502060fd8080a1bf12bc1835071852e41c2851c44521453d6e0c090d71e3a133c2bb451b857242aa092c2c50a3604947ad50dd80ae03924a8c44d12a1436e161806701e136466c88364a02f0a7c80b4d8b8176362a2e4c43b0736117a10bcf070b92171420782170cc543660dd8fa69e670fb479946e3855a143c0dd86e2a1af0b1c2dd50d581620afc1144f6984e6099c7b44e138532384c10050d3850636c21b4c33907360da2805c5010c650dae16380f0810302041b54303803a127c1814f939f26402c057500589524012868c5b308ba178a345c0290d15433e00e849f1f451a2e263868a8413127c10450cd89560d8418350cb89ce173428f50c991d2011448d416b82d6014a863c439051e16ba33ac63b0ce94316179837ca1870dec0d450bfa17e430447681b7128943060d981bb11f142fe473890f0382240a85ec4a10a0e11e427141c78c9a071a85dc74707da1d021aac4ab06a942e602288e68c1f00a4307435586aa0c1a85bc20b0931011e016806b008d1bd637a811ea16b050c2ce8161073218d478386410b96085c0ca50b3820a040c0d340b98172004a84ac44b0b3a034c216866683fb07f484a50b1857e02ec07650af88f611bc2ae50ad816603aa855c0b301d942a615180e31ece0264416883116aa013400950a785720b1c2f550a58ee603d439750a3854611aa82cc44520b142462229090a14309fc0d990a0a12b12c408b41af888a42520d5c1af04de06aa83ac29b20e9101e2148ee9080d42860a18160a13f142c70e4f998b8e346c11d8f98a13b1594828509b8d02414a84cc6ad1e12367284bc43f1e49425604f9090a12710f42ed8464a1230a8c071508f85463d9c1ae8632a11b0aec2ef907aa0e310f4838508b8076037a844c143036a1b6a843c3a3011142160ec82789ec30adc7b05083a0ba06643208634a1030e6c230507f852e3dc283ec43f052a038c15d85df200e0b8283dc29104960b82826d04d0df941e615d85dd05c141de19e8038a0eb027c06f507387161b8a1e7c4a9079e141a838c5e11ee1402623d9008a0df10d42d7506d8b3a159c0ed866b0b8d41ae2a283a6a0d306dc77850678dda0c32832c5951a36171a206c5df08c907b60f680dc86a30d442068454a0c70a5404580dea0c3143c2e2505f884e0fe422a505d828606dc0b0505b89f210d42d8505985463dc282bc435080d415619c8362a09f09fc8278671059e096c12c816103f2195431c504f8c6e194c827505387e215342ca5051873e0fc41e4504f82c2097c0fc504d8d4a0eca825c2ad1ffb11347fe5049855a171a823c2931e953e3615a8f8c9d8f1b8c29c840d1d8e1b7a821c69b0de1410628786d0a07b04440ef81fea077112c37d4705873e0fc42b283b30e0a171a81bc11103fd40be28785c8a05b12ac1af50298cb2409e2b486b6a0473d0c2d646a983f217ee2fd86a8a04315547ec501f859e3c9c2d7501d8c920d2a80bc43f202d406e2ed8462a02f3c040718071809601c2803c0cd08c53f661448fd89fff159c2e38d1b0b25186630c86a89ffb15942e34fed8dee19e27ecc1f90caa3f1e37e85ac9f7f3d9c22281731ee13ed60888f9b0b6605e27cdc111040132f614981d119793e662a985949ed304440bc4f6587fe118a7afc24f05c93bd61ff84609de3143c371460d88e61832776c38f0da106160c2821a9dd31c0434d84549dc310c433c46e38dc61722763c68706a133d62ce856b03b633d2756cf9f0ab93a1e7af81f89ca31c2478486789c2709cc0bc4dc985ba09bc0bc4db1886215342d64d9d8a9a0c326a9c5951a3717d4385466d8cda) (ReplayFast.packedGroup 6 0x2e7489f81c5050603cc78e91592206066c30a9163053e2a8c776906f0a1e1bdc3818f070cee25441678ab123b242ac04f811122312a8e14f886f10e62a8c5c091ef206e2b9a8b1c9e9229e3bb20cdd13f01e6440c0288b9d03360e544ee419b973a44fc079910300a23c744e089a1038a097c8b18299022208e40cd51639382268414191591362076c11a919b1f4e42b433789f90ad6086a89fcb9d04be2a448da850f227e2d6421a84f31dda3b1c8b182890076274483a8ad8a27f097c881805113a22e7412f8a91236a3c74587910323d20a6408891eb0336143c8a987090e1a3c242fb913e8337066c07780eb04da02f40ff51e9973a097c78e91e923d70e545a651e9961e2b640ed8a91233642b40758b6b0146468c7e6519ba346066e0cd83751c8d440e7bb9102a25f3c544a8510384be43ac5ce90e303ae03cc14191811e3a44bc8818e150a1246c47fd8e190a1e4762881c4f52206466c7fd8a22a25f26344e091e913412e7612f8b7301e6280478e8b3b23d63ddc5ce829f176222c44568b73220e2ae48f78afb206f027c8979036a3df0a0c11a8ee123db3c9c7d351eb9eee297c8758bb116e6075c55c91810286469c36d8ffb171d097e7e9825ea083454c68d85969e9f191c38691528c2b2a0c8208b2884bf093c78e82b920f6146c12f82e104f60a547a78a6115fa280c59e8ba901a61854308c1430c213d3e15c82e1052a3c7483d851b04be3d3c5648af5144647b44d84f4f84be0b940d882b905c20a5413d8f1d0a36074c8f5898d142a295c7a79138a3d747ac8f489a1156247b68a486b4a3d713d48ac859d13822a0c01f8439028607ac8d451e98a1e167427a8143042e18d436e905d00ea14e28f3cf6b00761b228d4c19b2362394a12fcfd31762297c12f8295049e454212fc28d0b3a280415c80d3049e146c83d82e515f6074c55c82b302863c7459d81db0cd646a20f5c0d304be07ac06e51e59eee2af28f1c2b901d9172e15885ca833b43540ce870685c713d417151e1832636aa8efc27d03f1477653890611591476e27a8f28a24f440c8938a60a3b329c411a8a82a3af0a0c77651d584fa08d459e8eed1651469e8d38afaa263143c70c8561236238548ea84f52262288a8eac59d167a29840a18216a26313d47708a4e84373c1c2ce91310435474e14185aea3a30a248d7cf07235e103c37d4fa989aa3ea2332c143050a19927e8c2951fa10b8e2a785aa8063416485182a30b3e0ae48a88f6721220b8c121808103a6075401851cf89ea0a3478491cf081616ba8d8cf6309ce46c28e7c143051a166c31b866503d2445a871ca3b16ea2dcc5bb8a9103ae438a8c2d1031722298427b8bb0a20746142799102a30b461452f51cd9e56110c19c8f3f2259402e150900aa39709f414089b0a3930a8413c51c786ea16e28e2d107236a2a428e1c37517a9470626f8b728b2b15a41f88594a23f0b1c2d08f2b223e3dc27e7c2931f9d447e27e911ea37f154c5cf51bd8a9a2bb28d1d1bd23462b628dec23b046e2c3a8ddd0ab0ae942ce1618067216546e61ad8f3a997b178c65e45cb889a172a8d7c1db235d46de0808103027d46d688381bd16e544f68bd8a05134228048a781bd227946ce32c90f0a36311bc28f4f4b85723d2a8d7c59d0ace086a89ece19227a387a8d6cbb515762cf48a98bb0a35713c429c51a9976625445d351a7846a2cea2a8c18103422f522a5c7091ff911b62a5855108d94696046855303f1468e11c8ac89f173c1c81741eb83de07ac7c5815c84bf0a1412f51a185560acc5bb50af8a7e42bc2b95159a2b22a0c1588abca33f3ff45d3519d852e0b828cdca2f046a28ea67ac1a103ad13b60d184ec8c2b3ddc55d4611855e143c2268cf484bf184430a86630c76097c0f4815c9f9b0ac42b58fcd12a1066e2878e56832f066c12d8196a3333d1c8cbcf511ff94656253817aa04310e40469020a32710e47ec5041871e41028c8c00b00a9452e8c7914b167d463e2b38569175546362b1821ca31728ec01f89d0a313159c6a9416184fe05828c3c00d00a5461627c8b8ea1d743ac51d81c316e5460e24084790aed46062f48de29fd312a428246c9851a070c27a86c91fd216aa8bfcddb1abe056c63f41639fd2058a2e5c56b0b9545f623c8504a1ef168c87b517b9382159c5025179888a416488f84e7030145de32583c4a25b3cec8965175808613dc8b9c42f1d8d45c62878c54a2df21bc4398012a2db3cec2218872a2d707fc2588202a1c7143c8718f131c31438e27a850f1c2a3d8c70c45b1851a05847f485b082bf07748714141840209e4084814102bd45a61468db088230ebc208834aa2cf3dfc09f4031806209e28b2c1b105c9458e21b80411d8d45862568f62842f0acc320821684370abc78386590436198a8afc2b322bb143c0cc50e18aee439a82dc4df0a7903c6146905b1fd2438205dc0bb01e1456e26a8572a2b30abc1598b3ea2af298401f8a02a28f281401f8a62899313248a350f1a1e203b28aac145039e05e2763c38f037a0acc2878ec682e711147b38173061d447e2cf90d70302133c88f5153855e41828a8c2b905c1453e500850f134145367d680eaa297159459a51498dee3c1c4a85147899617620c6c20d031945162658572a2870e9c211514185663ff289fc30d0b1614ea89ad0092251)) (q (ReplayFast.packedGroup 6 0x6362a4846a817700c44bc81d3121a0acc4ba8921057202ec1198243126603b40ed85671eba454a05dc2b9006207540e989210362467401888f7121a050c4bc82b312ea143c142859d12ee13d48d491cf0e12190c817913922ba0654207896d00b6063405d8932810b076c3324081857641ea03fc4b10ab101c603891bf15f901c62a791bc806300c416380ed17aa01c40ae807f1fa2060486b85a1044a4714875851703460a7c0288f2b04f202040428f691f5a11d428142259e3a00c416380ed17aa01c40ae807f1fa2435c0c084cf0a1a168411290ab015a15dc2448fac82bb0b1c2d082a31e5645e203fc409036200c40c0850d058e01c42d0815d17aa03b47df829f00fe3cac7d68225a2da22dc45891d7107901fe14f808500fe059c06f4081844a0202204c03100e20a548a8824906d7435c14a9151058e03b41118bd503021684040827903aa13b2038c071054a098c01882c701da02b47d68bd4854b1e34079883884c71e44079883c80e301c401882bb1f9d03a606180ec80e300c4038815d17aa060478e81a5058e03b485590d7099e13b407485a10aee11cc2a382790186174c12fc4e3027d07f60f881ef1a0105762a881d680e300c415d80e9052e168486b818120f22f54076807109da09e483d8081810a066a038c08100e103a607480310b42435c0c082c717aa3c7407680ad09da07f4126825f04c6057450180f316e9098e51d80f31319097e16380ed015a2f5412f80f30f221e3481c425f907a20e481c415d843e13d4146859b006206045ea81a500b6143487581d702ba27444d089c121f2050c5fd8de31b56083424d415d81e600fc587815d1521087e5b980f3140107f615285788337151c0f240e980620aec83d80e915f6288c57e89b1038613d4146818117aa00fc2868f1d00b6093c56482e503a629c40aec143055e420a074c031057603a45d88a0314c2455c0e190d703022f542b1850d1e3a03b402d8b3d0146052c55d85511ebd052e0ed828701a6050c15781990936190c32284090c2618dc32d80dd02ba07bc10e40e98062093c07490d71e3a28bc7ad853f0a9e08dc72d40e9829613d412782e503a600c40c0850d1e3a3d6c2398f6301d208dc72940e981d22a0a0a5c24f05ca074c0d882890b3600c45008ab901a606045ea81430a1a3c7402d849d167503a60a184f503860a3437c40818b42087c111827903460daa038c5a1043e088c890403181d222f445c814b033642447b380710296066c84890a30546167c07488b9117a2ecc53181c3013200c40408b7714c606bc57f82852122428c0fe8f670076022c82c84f10a922ecc55e81d72342050c82e863b050a413c5fe8bfb1ade07a41314031829600c40cdc14b01d22814079825f16ed052e0748bb3176a052c5bb80f3038a28140cd91e5050601445c9906f0e0619dc5d0829f117222f47d382331e3a2cfc8f7903715fd066e074814b16ee03cc5028bb3038a3ddc5da8bb314c613d45bb8abd03ae468470a85091ff63ca457f414b8296066c0ea8fd083373ddc0a582b901d22ecc53181c3176a2af40a1907b15fe1b6c2a791e71725052e7e980e9140a0ae483d8aff176a2ecc531914703863ddc5d98a6309ea10e455e81430a9e16c2074c19b0b3e1a7c222905921223d9c2788099007603a4805804b02963ddc79d80130f9a21bc8b9888682973d9c0259091013222b4458801281d3066c34f8f6721220264045905909e2428c2548549035e111430a8b9d0b3e43ac0748f7703ae00ec2788f1d1e76052c70c850f142a29c48ec904e8297139c283851f06ba11fc2688fad0ab503a67b3803b212202640458549035e0a8c2cf88ad1162297c31c8ab9010342d41619039010203a413c814b044d18e657d827d214218e432a8f1d1676469c79b469f9eee18540798a0103361a7c80589e9071e071415689a11e3a270411c91530e2219dc16791cb049a2a8a34fcf770c2a03cc5ce81d71e3a44f230acf77173a066c5b9861520162d6478e8b0f05620e3c54891b50a1e418438685f70a7647045a64633850e1a7a30acb9d16e6066c51d8d97054618cc78e8b0f0c2a3ddc54850b5a122026481c87069fdb3ddc0eb4d979eee365a34fc4330d3d365e5ce8a3b13a20a2c069918b21d62dcc0cd8a9123423c745878d970c6609948558b6b053a184456c4d978286143c85a905d089a18d45b58641215a016c8ae463389e213dc3198b588c2b050c0de850f056218525cec25f033518568a9870d0c8e17dc0cc806f0a71097e127829722a1066e12f819b0c2a2ec45ba81c51eee2dd415682470466093457e91ad04fa3c5230acf7704be066c30a8233173a03cc1568283038a0b3c33786711e0e3c248378d971fda01448844fed83ae3c7411982ad05060b3c3388f090cde3c1c126913123ba476c50a4d97a29e171478e917a973b097c0cd8615152246d48d090e31fda01445ac84351b2e0afc5ce4fed84be066c4e884391e3a2e765488b0f0466093456c8b91a3a23fb230acb73055a185416190ab233e43a4384461585060ab4119910721de0b3a0cdcf770336097c5ba80f314062e740e28abb0a1e18545ba8f1d01e6280c0288b91071e0a7c0e288b3116e2a8c8ea903715f92a8e1ce8e468c2b2aec2878b7503ae460470c91b11e3a385459e9127046a3fec57e419b9eee) (ReplayFast.packedGroup 6 0x3c5c2d185a109a614cc6c081210416195c18c84d507bf0f7c2bd43198d063c5c03b8121041619ec2d185a1063215ec267866918550c661dd83d70632163c612467b8b46168460584cf0af60eec1ef83191805195e17f8f1700ee04d432b8bbf18160dec7978c028caf0bfc78b80770d063f045e18c5f06f619a4617453389a604ac17f86830a663ef45f14533825604d45ef830b183911a609582f30b4a168c08084b309162f842588be908d202f45e344d389a60c2c095813502660bfc26181010a6609ac13882dd059a09c4412912489a704ac09a84d30a6630740148585185d14ce601802917bd134e09581350a66031436580c50cae134c6074657818a08442c78c448a6704ac09a813305fe130c78b8533186a36045e18585177d14ce13a8271025604d4115813304ee14cc8618a7a8a6704ac099813505fe130c2998beb03120dec62f4533826a0314269c5850b06301a261cf1717ba2fbc7988bcd0b4216145fc858f17e60f4c1eb8bf1216e15d217fc135026604dc2cf82ff17ea2fbc2c58bf70962161432b8bf885ff1b3433d8135026604ac09b801f18122f9c17f8c2709a6130c3638c3f018a2f3a269c137025604cc09a86cd003e19ec17f8c2709a61a2c5f344d3826e314417f8c2702562f9c2d185a103123134807820b1ea912ce2d285a302020bc4259848a85ff04dc0958be7026a04cc2d28277084209c420d810105e6124460d84d318a23ea41e9848d0962044c61f8c4f0752400c17f8017067e2ee47ed81a71782061c54c44d3826e04ac099813505e630242d285a304e209d40808563045606b424584b10b02313a249c18706f62f020d6cbe7042209dc13884d1035912461798be71812169413b84210b4609c420d8275020212cc7d4848b18a208ac2688211035b06a4626818914f5007e2d284210836040400f82f3035a12cc7d484d2835b169413b82710b4212445ef8c0109763fdc6bb8c0b0a66134428f81ad1809124617985a50842168c20d810109223ea424584d10926161460f44939fee161462f4491895a12c424884bb0b162fa2248c48f0b16315a00fc27704e212446208c5d186e060c0d38cff18462f8c5f08493003e0dd45f24c238b16123c2d0868b1852304c6168d770b1e14cc6128c3121a2308a61bcc5d186e33fe6018bdf1802124c00f8c0506ea33fc5df4c5d897212ec5f14c378b4a168461b8c55899e147a61bc58b091e16842c28c1f000e318c61784930b1e007c6228c3721a2319a620c5a50b46040417884b30916133c2694c3597be30762c28bea8a53163c2c18c0e89a7134c6078f1b0afa3032269c58b09a513862c28c4489a73c6c2c28c62892312446018c2b1fee162c6098f1b1859124625c84911816123c2c58c5518ba134c78d8c1c89a71684249858f003e310461a90d118c1124625c85291fee1384248910f09a62f82887c4d31e362fa2886c4c7202a3c6486750a9852e42a2884d109064a0cac64c5109992a0cc46505103a0f602824aed10312f613e44ae510389ee13d44af510183de07c468f4e0d9c1a37e41918deea1f31abc1e64fbb898e3eea877ce39064638b2875ce2f0646388a874c01d004d438e0f88e709a0b07d46824a5194a213e45c150b59d6e3b141d48e6e9dc73bcc77183a91d1142a62f0846aa1071bb4899506d87f2153421a859b073e112482f86bf0d821a8c78483af0b5a16a412b83410829413e1618bd501da02b481c504d83820b3a81bcf1d11a51bc611a82ce8d631ac43784fd384761022335c59d028619ac8174fd19dc215548264173854205ca7e7c29522a13f2e22290a88e0b11343824fbf856241b27dac2991f693e661568f989f170ac453c4115894604527bec2ad05560aa45444f63851a16b201ec09b00793d763c2854d0f393d164a3893d20ae23b279bc29d061d3c5613682650401365e004805682f304040bc4bfd888a0c3a5dacd1701ae329a1f0c2f7090e11f42b983e097670bdc243847d0ae60fa20bcc10502f100f61d1803c97632ec44c381b913012ec60df81b5132d2e86214842712ad2e760aa815319512e4e2228f67005e43725c2c8fd122606cc4a44b73885a10a421389e496bb159c4df4a6184de03b21b1c42d084e236a0f0c44106c5077e0ef827503c2450a24ec2c701da0b1c87390ab1e3a298424e403d83be00f259fc42b0852257a551caa3127603d44e44aa381f203dc46b4a63a1ce0b1c18580ec94c3122423f8576940b10ac216842713e9280e7be8e3e940316840ee8f4493a324a407a89b6936302f4076486f81363eb237cc24d1f351a7e1f983f916c1199618f847b074d19561c689ca8c8b01044c34643885610a45ae463985363cac88082788c6b093488a461588f611bc2ab45d38202041c2448477221d16c62158429084e2e122a3c41d0705080e101853f0a8d15e613f828311f5151e8b5910c8a2f11241e2449d81664494243847d0aed126e7b78f32881f0e1c82d4409855a3c547fe436b890e11d42ae41a3834641720fcc2650b75068e7c58634817702ec0188f1d1266248411b81a306d63f420d1c92111be0a1c7ba890d1e3a24cc15781db057616ec2b18965011a154c0fc91b30ca102ee05d82330486068a112c54f2325068e0188979124225d449981db0ace0ac415c80ed1eee028c486821d1f96454a05dc0bb05c9)))) (q (q (ReplayFast.packedGroup 6 0x35e4099812b022e37a46da805d2212015c7fa9186805b011c0a7865705e21e5c00b83251cf201fc17982f505ee00340ad802d2211011e3cb82f100ce005c1928ceb0046195c73c84b900be35e409186bb0c3a1a0c18d87970cae0bc41928e790776011c73f83c31a7e030c2c28e2482470bc400c8d0b00d702f4075405f8f2e0c9425c82f1026a04cc0958e251bd236d42978187202a1efc31686350c9a07243fd4047890e0bc430e86d5008e36d40968de903f639ec7c18e80808f187478b847d090e3c7c24c401780ce01fc17886570f2e11f42438e7719e63b540118497002e381c09c8133025a39246cc8dc5003a131c0238fa30c3a3c5c34184991f820c6c1058edb07762f542bd404785ea0bdc006814f02b632c4016c89500ad005e32b8ed500ce33cc0168cb102ae005a016c07f10423b7200bc1b10f2e008c76a82f11cee32c400b8349005a01ac023871d0bfa05ec300812b00be061c6e240678246019c1ba8ed680cf048c32b8ed500fe1e5c23e8487097e019c2928e071dba04e4099812d0cf639246cc8dc5073a00a479d835b1962043430e8f170d0612647e0831b0416404476d406782460644421824f1c921d4c32b8ed5187630f402d838508fa019c78e87d31efe20641578dc50312063c703813302b236620c8c75302463c7403388190fa606e4703813904723922091c05b05e2195c1c28797064a305c60a8e7902460dd473d85210ea61f4c3658db50312063c0c88de9027204cc7128d7902b2210c11c8f1d1031056678e81d510321efc106815b02b2198c30280788d9711f443941238f2e0c94178812306ea39ea091c1830cae0bc43cb83251cf212e429084e5024636d401486f482470bc473c812f025a04ac0918e251bd235e440c81550f7e45541498299108608d43fd41c98476072232bc65706ba12ca32bc2f509660d6417b86570846120c23a859f04d609dc00f8c3f0a0a04ec0bb465789660d643cb83250cad01fe17982f100fe30fa259c47509661b2a366c39d0cf61b3244ac35b08451b2e1ce867b0d9521ce78e8f7e8f2f0bcc1788e6108fa11d43cb8e91065e138c74d479785e63094241847d08ea121c43987531d4619ec1ce910501ea3cec2218796910b3c647ce487385e6137c3348e9a904319ec8dc839c901f203c73583251d69203e19483211ced1ffe44a85530ffd1e16241847d08ea121c882887309e622da0fac3ad03ea1fb2366c00d08c610fc02a46cb890611d423186c7887a140a345d1890df514b62d08f3b01461e4429680b10ee114b63cb879d0f160fcc22484250ad21e147ae8f330d5a3db43558f090d861bac7d284550a5a1642344c475090e155a33ec2c301dd19ee17a82f708b6108a32bc2f10cad19a623e847509c5198621c901d218d195e60c8f3a8c63116479d462f87e622122b7c5a11e75000606b80008a67382c1e18d308a5308440c4811c89c30a3427a842b0b5d135e78e91ba89a70b9416e82970bc5130e21e90a8897730442c78c52896b009462942218b46168426b82210ae512ce2d2859f0a0512c622e859f0b42178a249c333064e309a1efc3df181a162460344918b4616848ad44699ae23eea210c3d70ae10f6e26380290b4616842b883db0ae50f7e2c7858b18850bfe2cf8556847b2a042b28a88839720842b2880e835b09ac138859f0b420b742f240ff8b4616848a2401f803e0c62012cc110b0a319a00fc0c5026a007c1858025035a007c09a830b0a52009200fc01f004a03fc062807e835b1384603407f80fe0c941958c1880ff30941988c12804b007c09a8133025604dc2d08c0917ce2fd40128c270052131c03f823d0416084462881ad099e313403b86310d12072c2ba41ad8b46168425981ad0af508f660485a30b3e168411e82ff1eaa31442c0910b189d0bfe5fa8be704ee09c40d48c4d03120bfa11ecbe7184e09dc1388275045608f42b784cf035231345fa8189181209ac13882dd059a2a3c1fa80c5187d08f62d185a1096615c40d6cc1b07ae0c8c61f407f826e04ac5f38025184e04cc09a8c0904e209d41148bcf0d7a083c317866117ea30242d1826b04e2167c16e82cd047a2c4c0f3854f00fe313a012c133026e2fd40958be7026a06b40128be718122f3c107827504e208a413b83df06f606a417f43df97ce30245e7820f04ea09c41148277084106b609b812b17ce04d4604813304ee09c413a830b18a208ac10881ad07be10860d382ff97ea3024135827105fd0f7e0d6813702562f9c09a8c0906163144108827504e208ac0998bf504ee09ac1bd81a905ff0b741668a78835b04cc09b8bf502562f9c012c18908d1007e09a8133025604dc138827505fe3c5c00f8c0917ce2fd40128bcf0842309c1ef83d318a208ac0d686268843007c09b82ff02563cbc5f343df803e04dc17f8f17026a30240958be702662fd40128bcf0b4616842108bc1030e008480a811b1f8212d410583df18a1108609b812b026604d400f8bf509220bcc17f8f1718122f9c2d28277084209c420d810106f606a462684c10312047424982111f523142249cc4d183630fc5fa84ad0962312c62783a90a4a2aaa012c0250d7a083c03b8c27023611a62498c4c803f007c18cc27101d9007e0958133026a0bfc261801f0d9e19f418c84b5097611a462e4319825604cc09a82ff0986) (q (ReplayFast.packedGroup 6 0xab4103830d0dee07ac783814c84c7222c45e82ad040e07443fa8165035e07ac3c8889d08661c12103c1d10fea0b2410388b7035e0926131874c83d70bcc05990b11765074644581d1116e155421881650476434c7ec86fd03b61a9440a8f35216222720e8c4b303a107a621985531e6907460f3816500223c7440a84bf11160dac05085531a3a15a417b819d816622720a6cffd1139045e0e987d0817f093c0e881d5017e1f44243847508fa120c882819d116e09242ee88bd0a1e0acc2ce851f03a206c40a687f5050e035406987b9022e050c3a69187007e324c63b81eb03d2100c33541d1833a22dc14b8f4a833b05343fa8439050e059433c87010bf2037415c81d105ba0a4c0ce87b883a306740ea87b8833b00fc3a640bf829a1fd41438165033a22f41cc85dd116e10e47a387010bf203742a78475090e156415b80ed0e9a00fc03987b90bae074405f8d00873300c43a64249829a02ea0cec5c10492053440a81d30b820adc23e84870ae6159c12782dd052e0672124c1d3056e090c269414d84920a4406a80d3090611f423a8487001a1d347b082b91e96146c3e881b103aa227488287b9230e0534145803f028614842d09079140209e445b881503b2166c27a82af07311486243847508fa120c88287d1117a147c28782b3089a2eec842866a897f11f424385770ae60fa616390aa82cb059425f808b0e9a14842e480c7046620f41f58263212222dc2a782f7210610c444542f78ac60bcc17b80ed1e3a0fa4163918f1029172612687f48a431d340b2808b08ea121c00685210fea098c8488ffb20ea155c02b8111040914863a68165011620f411d81e708fa11d42438263212222dc2ac854f1cb6179c16390ab1e3a227440a85770ad206720b5c5eb006105963a680310b921e44243847508fa12fc045800d02ca22dc2f182bb01ae146c44e8f1d1f5620542bb8569033a3c1444585570a9a08140b58cc4833b22dc23a84870fea15642a782371cb1059614b859f0b921e4404585fd048a3e342908483001a1fd40ee81ff02be06740b2814c8bfb17243c88815111602343fa913b0e9a00c416a85dd117a159c15884bf07d6222c28d889d073e3ff4226870b1eda44dc1e445c98116424414a80e308861e1424184750a06106c8b6888b090e11f488282f110ba0bec1c3839d1cdd14ce14190228a5f0a247a18ee08a43023444544bf802e2172259c59f088a3cea1f0cf691f35081e2a6888a83eb15340fa40cd819a3cea0fac54f0fd9033613a826b003e0f840668207003e2f6c1788c2103ea2f2a103c271018203b2066c207019a08021f0c2f1184231241d48c490b42017c44582f305ee18bc1f080b507c5125e17a82f718ca108a22fcf9108a90ff63af80f30f45017e334805e86b3147c8b8420d887a176c22f4191887e15ba02fc05f024710f42cf8f3a80bf005c39b805f104a03cc3bd843f0ade048a0acc4f32169048e00b847505e60bd424382f70e6e209443280f30ef63c741f09097087e202c2ba885b0fc6156421185690a9e318a02fc24f08ea0044243812308ce064466e82b91f9e3f0c23182e1087a056414982912206157c02f88c310fe1d643ce87c5008213dc301405f88ea045c02f82f11dc6367c72991010fd906462e481238246063e21d9080824717841278017090611d4243850310c2219442984f30aae215c2a68e4f1dce163c76f405f80be21e427c87be80bf13cc27a87b280bb14cc6f9401788fa11d4271801700be0c8c178832b00ba064460d867b02450566241847506b21b1a03fc2931b91017e334807f00ba0bc417981591826017c0c7883d0cf639a20c7c3fd002d017e0ac82f305e2005c731824f0b1e017a0acc2f3002e0cc40ac8d85002e0cc403f847505e604ac099818f022e44ec39987ad041a3fec8c38777007e328a106c7ad0e660bcc006882b00ae010c651418f85e6005c1988dbb039201fc17980170662063c719820d1a2a0eac418420d85e602f46a2820f03f73c74403415985e6005c198818f02b238ca0e4c2931e95063e00b833105e6032468a83ab00fe093c4184159803a127c00b81590c4a19fc1fd8305067e0bcc00b8331184e01740c78ea506921b34651418f896601720acc01d093e0bcc00b8331004e043c0ac8ea680bb005c179866900ba0c8c198832d1d2505660f3836a80ff005c0c7832702b201fc02e82f105e604f4875813b059a379a03fc017031e0cac0ac807f05e219a460d81c8831f0bc40ac82f300fe304c0c781c98cf6064600b83fd07f6222a0c7c2f102b20bcc00b805d0276379409e82cd1c4105660ac8017065a0cc4191807f05920bcc09d8c271d2619ec1ce82f505ee17b4220842282b3005c1918331065a0bcc0c78159002e0cc4191807f05e619a402f8c27019219ec68a83ab07fa222a0c7c01706460cc423e847505e60b342718df482b33a4c09e8e2e80ff005c03f813d02470bc4091407f802e0bcc178807f059a383409d812382460c8c1958e8482470bcc1788e6906623aaa03fc2f305e243ba033c43f08c5017e178805f06460cac713405f85e60bc471983311c41017617982f100ba398c1998e5e80bb0cac1938e6c802f0bc43cb80170cd2203a00bc669002d011e0aa90ce805b0554886401780ce1e5c23a82f305e2003400b84b9064a33ac023814f005a) (ReplayFast.packedGroup 6 0x2f5c604827103de26c45e440ff987e09ac20d85a1063202f45e480e301fe306c1d58aef15e6143c7bb8a6c821f12c4613801f17ae3024135841b04ea30fc18c80bd03fe2f2407181ef01fe306c19183ab15c103fe5e4801f17ae09dc13583550612312c1ab8bb902fe035c0ad8982814f0f540764077804a16842cf824f0bc9009603b8c53027a009203bc0ff1892029c012822117da01dc618810f18c203fc624832b003e2f6c24a860f17fe04e4012410f80ee30c407f8c490b46168420f810f17da1b9407f80a71891043e053832b022d01de03b8c4901ff0bd4012407780ee319c0128583027a314a053c58318cd01de1858318804b01dc01280a70262168c13885a104ea08ac11484cb0841029e01285a30b3e029c2518556814f03fc6338c110b023192012cc11004a007c5ed859f03ce07c42858c64804b314c03b84b507a630c425c801f17b612540128bff0b3e029c78d8c21003a0c9408786250c3e19fc3678301091e0cfc8028c5a814f314c608858b18c901de03b8bed026212ec624407798923044012807717a6046461886bd1f2618ac30f80a6823309c413a81190452124408c801f083e0f94379813e80ef312460880770616064203bcc11004a2ffc62480770c56187c08c826b04e20b7c13b8c3103d6048c63081a90312029c1668a8a814f007c5ed832706560c8c61c8c531842029c1aa8bbd021a316a0f5cc49182206462c38c668247133c1ed84cf06560c8c6298ff1184101de2d285a1024630c401484b700ee3f040c18c6118aa319a091c30b18ce1314294901518c20dec5e240258322009409d8c52804b3044091801f17b630442d1826b0b3e168413a80cb179607fc7ce861d1e2e3cc42c58bd318ca00941eb8fdf039711bc2b84191825a2fb2091c58f1891045e26783da80bf020c79f826501c5005600a805f194a0d0c64c405f868e0d2473540159d6e32cc1a28e7880230afc05882410029003623e8487001a004402f83ff032210fc84b836b0ae23c7409181cb1e76045c63140bf8aca3e62008c0bf002106762a68ef2817f02fc07c800d033a1d7c15681eb0e8e42ec25f8741084e15947fe8f990e121c3c3938f090d3606bc7fd90d303ea1152006c0bf001a07ec00882f1049107ee05f805f07fe3c7409183eb033a0ff413180f30f161dc47ae844d040d07963528696817f00340ce884f03ca017c008844b017e20c40f58427106e0fb422a86bf1e0e07ea0f2c5c103d63c740068807106e11344a887090e1e3c2434d83eb03ca00342ea8011017e11542158429084e3f2c42440bf801a1ccc05f82f3070a0e34822882a8bab003484b81230fbe20c4770884883cb00343bb819d109e0bc4008805f07fe3c7409188370396079442488311b3a113434241fb92a207ea2e4c54d08621c122b7c5eb201514b622f902e8a43146c7a444d3837a0acc7784393889640ba1aeccdf23c23862006c35d03aa00321aec2b9208e0032066c45f2075005e2ee85d4801b067400b800d049e03342f18fce801b0a541c9800d1ece11140d7805706ba0dac187449d856619aa0cec0bf0939005e06680110a36100400b819c897f112c22488aa896719e41f98ee8892f1bdc8898278890710ac23acee909c1111e14a8f8c8733056c0a98dfe872702fc86242f584e23eaa066c0bf05e60bd402f80cd08ba0df2066c0bf00be0bcc17a80cd08ae0df2066c12301990d9e7a89056819b11d42438557019a125a17bc01f02ed0b4e72382cd1c09098e091805f07d61d641ff8f1d0e8e1d04396844d0a9a081e11c868a83eb1d641c6887e83cb0ab4158880682b317747b9411783ea1ffa05fc1e5022e02fc0f281590ade1164008820704c60bc43bb426381ee092607c871683a30e6c84940bf83ca098c12481e50bba168405f85df05a6470c0e842d3888e3cea131c4871eb502fe0f285a1017e098a0b2c24f02c9098e124800d00ae079414a82bb02b203b406080de8493079413182bb049205647d581d502c9098e0f282490322081c08b424983ca056412481e50022098c16982f181ea03dc39942d382b2079414982bb1f563de2131c26305a60aec076851b0a590b4e24385dd1eb5098e008871701f21dda124c5a10c62045a0e5c1cb0ace15a445541e5890611f40f24207896617b20acc47d090605640f2cf770a3d0746241847505ea0bc48c3836506ce11042824165852a0b720acc05f0022005c5ea81d102ca0dd40ce801710a62184241847505e212cc34488650a06056442b41d1802e017c00885a1017e06763bd80f50e6d05a6141906e82cb05943a9839310c105961cb83910e6d053634a86c4822f435c78e84be817f110c79d401187321d34445848308ea004400688b1022e45bc1c780bf116e1a2428187850a9a0e7476240bf829a20f405f879111160a5423e8011090e00342cf84451ece06bc86e85dd0fea0dac0b988bd0aa60c3c7c68169102a15cc0f28567046e09e41698e58822f053441e80bf0f22045c25988b6822f22c43a6814d107a02fc3c880510f72070c4458ffb0fea154c1b58f6b0076120c23a85a709ea1b242828e110286045a0a6c2c9029a12cc124414d916e0a0c0a6856f084a081c2d686fd0d4a0b1c076816511163cd40ce414d840e07443fa82c902ca11d42438263116e179c0a687910aae027c68f414d917a))) (q (q (ReplayFast.packedGroup 6 0x1d48d5448b8e2e176c2f08f1d1eee0784382871d001e0284393867b0916200c15787c68e4f0ffc895448b8cf61dcc41687db1066212c219808d091519ee079867b04721da43c3879f04fa102238ec47f08ee040c082810702020a7410085b302fe075c12f4717887a167c23b800f0912041c080846308ca0ffc1d3842306de3f74075846b0182031c0ff855c8e0b041408081b10c6a0d4c15081768bfb167c2fe41e18016014c02a850108ee0ce41cd835f03c11bd63b287930a1e1e7a372c43d08c11b3e2e788b28d0b1a143ed46cd8496174a342c5cf0d0a173c10c80f71166221c11d902103b63c7440846cb854e3caa363c23b04721f6234bc03f00821ec22e7c6970b9e0ffc164847f09123c74059857307ca105c2c7469787d2173e2e7821901e61a5c24284770a0a11fc2448f1d0aee19ec38c874f0e8615a427a80068b9f08642e780f30d2e14a41638f1d01da0a64051867b0e8618043918569061a444435b4697843203cc3aa45cf9e3a173c11c867a8b9f173c46488a7103e15a430788968b9f086407982ad0b9e3ff43a145cf84321c2478480f30eaa367439e458f8bca118a10ccf1d0eda1e6423b8103091208e42c786c70b9e1a5c3c085570a9a36bc10c80b31a71173e2c78f1d0eda08e43cc82a908fe11dc0818105091215cc3c08557086215346d78e5b0a66173c7e481b11caa06a40c487648d2f163c78e876d04721e6423b84890f02155c34b46c79e3a1b1c2c7c7991e3a1db411c858f0f0e15a43c0860f886215341f890828b1f1e642c7878d0856183a2c7c79907fe183c21a858e8c1f093478e876d04721e6415487690c1e14cc38981b921560b0c3b246c78eda1e1c3c0879908fe11dc24485570aee08e42b486978a9a3962344c7f101f21c8a342c76901ee1fc233dc72901e61db20a8c80308fe1224080884b0ae6159c7df8e1f02a2368a10bc59d0286143c10b466b8bb6428a294c5a1058e3caa1a9c3530a521c640e0874e86a71cbc41f81c30f51084e335821306a634aa109c21904263692335cde1042634ca0c5c50d06ba062c0c48cd88cd3076c24e45118a221ba232bc47709121572268c0f509a118d612786348c7318e445f84f710f518e627c84f510e918d68db847f08ee138a318c63102b6055c6b5463198f20554642462f9ae6376c0a98c908c1f153c3cc4605916613d43da46038fee153c45f46018eaa153c39141798a020a840bc45fd85720a5c795447d887611f22ebc48508ee041408091910a0605fa0b0c6ff0e0618ec33b816104b60b3a2eacf031f4d169685580ed1066028c7e645a3a04220b22c7c18f0ef915fe242847700a20a7c28181788a5306fc0e287ba89cf040c0838d5a89a31e6427a8760898b1d84021877c897f167c1518f2a80af002c0298ff900ad0bfe23b848905fe11dc08281070016092413c82a31fbd12ee2f58f70896312ec25887fc8977153c25d44bd8f4e153c3e044bb8aa6224225ac7e50aaa21a2258c54d0fd112be0218041132512564bc85671265124e2498e4b0afe393a249c5810b0e3b7a229c95d11e223e427988fa83f307e459d8453162203e449a4491858e2f540fd83391e7d0f6e16183d483f3114c5889097159609f41ed8b4303f224d421f88170476118c2f29091063202641618a850372102459b80b304410f6e0fc8067212e2b2c1ed8b3083f307e45a0893508a62c4440b8319058e0b0c5a18a850372425c1ff8acb166e0d5e13e8fd283f32cc42298b1121a61bf4352854d08620fac21f909707fe2b2c59b83571e6a158c2b2808b1686038c1ed81f8891f06cc7d3448b8aa61c12243c2b703a63c1209fc13f0b7511f61cd846488430a5421f85430842038a229c2b9102e081a210d1e30602337220fc2b9239901960a2804b00ca41da1fec37503010f7e2ef82bb0b750f6e40b85db168210c42aa8ee10dfa1a9416380ed01de42ac0568b371e6a022c04689c31a4a00bc00943d5801a03b21d5c5db053a11aa1b5c43d0b7604fc2dc43578a9e08ec84143558a32145409142138426083c6d443539a66084469340e581de09940724319887a0a8c071854301de03b4180c02f001904fe2678f7109ce04fa17ac4e709a2048a179c5a1058e3cfa178c4bd0a510b9e2bb8a010ae10b7e866830704ef12bc187400d801a3c3a13ac00d209d098e006886e8493003431c40b7801a02da113c00d044d0886006914c840f003489241fb801a3eb20fac00d207107ae00690fe835b003480b40b9801a02e20a3c00d028d06460068352827f00341734123801a122a009c00d002504662f18030822f007c6078bd903e2318a012c02504e2031407640ffa32e434a03bc4311fa1009603b801f04d6167c13a8025063202f40ff850a804b01dc1ef80ff02760092087c10f022e287c2798a24822f13e427a8ae8821f2bac51384f7160100960128077035903fe03b80ff022e043c0068bc9003e09d413581ff236e2fd4604827108360b7407182cd1352035c5dc891700da2f04017822701d9043e13889b081ff009403b80ff1866007c5eb8c0904d609c420d8275063202f406281ff179230fc23081ef08a62b8c249830b18a204b45f3822b04222b2207fc01f17ae30241358275021e0dc462684b1022e03fc10081ff1e3602f40968c1b179e2f9c24f801d098243cc0574117803e) (ReplayFast.packedGroup 6 0x227c80683df118a25443848f09061a180c14886cc820f014c0d08055117e045c456810718b2022c84b888d0fee10c42a78db10dfa1a9479a851b113d045e07a8793052a146c15c889f111a3cac1f6839f083636b4792808b00ee1fda083c05500a622fc14681d50f75014e0d0805502ce014c422810701e61e62083c053020e168408b82c51e560a7c5ea83e91e3a33d41684117820e059c02a8053108a06840eb80f90d9e0a7c294410782ce015402981a1090a11fc4648f770faa147c287884508ee122407c88b30d9e425c2af85e509623be202bc5cf0549014e0d0805502ce014c45981d5057211fc23b81030912041c07a8799052a015c127851b21aa1c5c795855f0ffa228c2bd881b119215ac08b4053857201540b381d30faa07543e0814308ee121428281a10362002c0b888c90bbe1c5c14a847d00a6122c31c8cbe82e31f54159850f0206041c66e805b22be191c38691530b8a206c2b182430455059e0ce82cb0446068402a816701e6086414f85290bc9059e165822303420154242847705ae1f1c0b3829f00a2140c413874709e610d401d8ec70a52212a0b3c22305ae1f1c0ce82cb034201541528773051e059c0b8877308723c742eb882704ca13cc0208ec721560b44425417188fe10ec1cd90451dea0c7a0b3c1b1090a11fc083850d0a3e067c77685a10a52209c0b3817106d10b5e0e782ca85a311fc24490e0833b088c0d080550362067415285cf0ee60a3c7bb82d70a1a0b4216bc18107ce0b46776847d104d067602a81a104460b2c2428477053e0144281819d006203e4018882709e6316c33d8f2a833b11dc2428503212e067421f80e308ee12242ac82d109e61f9425a823b200e396a168c47709120b420cec82709e611dc244882d0aae0672168c55909623bca12cc23b05063ca47d082591d0d0b2e7f682238342015411182d91eee0b2c2448f5a85970a4c005829500a60a4423b84850a0a0b44165803085a311dc244847d0ab2122c6638cbf09ea12f2165c48508fe147c23b850509a23bbc07a86f484470ae40128f2a83430b2c0d0872f05a20b5c1ac41a1859608cc02a81b105fe0aa415582ad0e521c7c3ad8bd502de06841118f8e85ff1d3c3aa828305920b3c3388f090b4a1d54141906f0e72014438c84f50e7a474a165c74f00aa06c43a982cb0ba61694397847709121c8c2ac860105fe08ec60686ca85ff1c8c3aa874d0e2610d432b871885971d3c02a87550ea61cbc0d8848508ee0414005826504d61d64282871903ae13d42d282490e460b2c39482a91e510b2e391872f0eaa139c79482cb05fe1804727475980aa1d4c14f85a48ea71d4c16c82d506b31d3c02a8755090a11fc23b81d303aa1c7c282871909ea1c5c79583590eb51d4e3a9829122a11d4e3a780550eaa121423b81d50a0a1c6427a8477091215643008ef280af0a6c04f805720e91cf6218873c8bab0a6c2ea474d8eaa1c8c3008749847614ca3a3c10502020a7c0bf4743858617f2089c11322a91d06220830e8e6f120428347338856153c37686788e5b0a8c5fe46e3811603721ccc399190115fe02a857e83d302340f444bf836e1b8a18cc4bf06311c9e0fc89c28e3b0abc7914611850a1842171c28505c51c4e0e091da8dc70a3488b41158942045234bc2a1223d04fe2ee813f002d0dae2ed836a86a701541a94573846e15ca2d2c72f0e26173c34b43538b4a0d4c0d8857f0e3a3d2c85986e28e3b06c42bf82930dc606c485946e38eca1f1c07b85cf0f9916961a9871d03061b8c41f85a50e5d1c7614981b11e95062e0d8818b19f2061c6e64717820a041c2d082bb04f11b8e0dc81bb0e9d17f62cf91c8848f091c39445d5849a174a1a9c1b10c6a0d4a2b9c1db1f9905ce15d8fc480ab07842b9875b02e617f402a872f0e2614a4150829d0baa176c34bc0f70e911756005805317aa1c4c007818119ea321c06b80a11a0515ce0f081730e2617f439780550e9e15cc156828103c20b0c15f871f0e5208e42ea90608ae707842fe872f02e61c4c140805521563c743a18729098b08e420441738bfa078439784bf0e9e121423f848905860afc163871f0e52147c3ad81bb0a1e1a5c2b985671c2e13140b9469783c21d3c39784bf058e1d6c161871f1ece00ec3a4869709e217ac82c469787261c2431b844b21421b8c38c838b0caf014439c41e183c2195c0d7869683c31a5c22282a3061e13c40f085fd0e2e20e425f867b907e0e5c16182c70cf51c5e34b84bf054e078407c82c3057e0b1c0d787f10f9a204445c827d037208d40ed8fa70cde086e2b3821a8e0b08d40ed91de8d2f07842fe82a5854a03e4852467b90961f1c41f84d38896134a2d2c1c5037a1f1a0f0c5a50592078425f847f08ee040c08084c521220b0c0b980c904bd05ce0b981d68b4b078425f85a50bc2176c84b84c50fb620b42a9884b090a11fc2448f1d0586200c2b9851f07ce3bda2d2c1e12146131623b8489212e1572245c697098905e602190a080ab002c0d8870506a605e402a43e7907e1f1c287884a83c31c5c2ed85e103c21c1421e847f09123ddc78e8573091608cc1f3824d0b490f9e1ff8ef5016642b41b983e68b4b121423f851f1e3a0414080867b107e1dcc40187db10661f1c42580d30ace454c14381db0c22143c38685a50f5233042fb826502fe)) (q (ReplayFast.packedGroup 6 0x146c3984259887a17842314179884a118c07081790bc21dd421b882882f30bd43cd843710f904fe17782eb06a90386070817904b2108409f8161031e03841f5833501e61d72210c13f02c2063c1f580e1066a0ee40798744866b1e841dc878882c30ffc0c740e181c205e42108161091621f20b0c17908420584070909101161cec1ca81c510d60b7e26f82e905d60fec19a868d0d1e1a8c37082a505be14f2210c025087e04fc164847d067217942118f672122020c026801282c303840b08485111d05862108161111d108611d90970ff1058607083fb02c201443de88c10ea206fc848808b04fe04fc46382ad05d20b3c33890970d461fe42a982a482c305e443b413f82f20584210849110fa424c1c2813e892305840bc80e1091721ac242c3fb059510860b0817904b31dfc079873a82c305841f5818e82c3063c210816f01c2058426f82e905d60b1c20f8f1d018e074440e82391c4209647194421883e108411344778992138a210c41f0b4e03840b084df05d20bac1cd8519081e0e5472f8ff11d25107e5ea837b14c509662648ff082c30e6c21d846121261082070c17910a2063c1f580e110ce0ee41ff885881c303843bc80f30e6903860bc885110be0b1c02883191ff61ebc4318a430fc207042a784f505c608ec12c8161011600ec07043fd804a108a1edc2c7024505e60bc888f08ee0ff420f901b07b511de23b83fd02f2121421e8461118e0ee445090ad016617c4245879501e61d42245cf67091300bc009448588ee05e41ed447f85d20bbc77085551f6111de23b83fb02f2217a23bc179111d107e1fd885e87fb0ff40bc841f118d049e138812688430fac1ed441f87d605e419f83da8837153c11d84350a65103e39f82cb0ead1016351868c87fb0ffc1f58179077222821edc88f0596230216fc4f10a921cb209fc2a30b3e10fc17482eb0cd6176c1608f1b20b239a473a83710b7e135429f8577027e4092168c2e905de0bb421783ef069607941d7417982f20b4416f8779070e0cfc3d08f770ece06ec28784df0a761b74783915322721dbc8588788869f137c7a99152867f0ff45ea42df82f23d9c01d8319058610f419f82c907b60d3c0dd90911ece0a8c2cf82e905d602640f082df02a20cf405981d7084619946f2434f85d21f2c3d28387069d0f6e0bc83cd9ece424402581e18132004a0bcc3cd05a21e6c0bc83db085e224a0bcc3cd05a21e6c349869d1e0e18fc0f087c309ee3ddc3eb81790ead078621f829f1e02012c07181e1035a1f5c16382bf1196454c40e43db90c60e1c17482ed06960d3427b803b1e021f0a1e6c2e905da13cc21a828320de0f3437f869507b60d2a1a7c4f703820d3c20786990dcd0b46079840507b62f54168875707fb176c1fe9092880b03cc3ae8f7701e610dc06982ef05da167439a8721070e3c7428782d10e561d5c2028745089a19b44a84405887a1cd417583ff215a3bd41b983751d3a0fec39f43e789be0cd21edc3870e690b4617482ed05a10f5621e85e4879b0a0c21a836a87730ab41ccc2ef05d60e621dad1771ff90e662b28ffd089a45da1b5c2e905da0e3c279901d20dd0d66333854a86ab09c435683c686a710e417482ef1b3a15347d8430d8a361e22181c5e1052e10f415c91e305c2031c231430185de0bac2b283cc85ff0bbc175856b07990bd621c84350efd0b5e27990c685a313cc33042cb85d20bbc2a684311f62434a162c54d08620eba160c2c103410a961da8405077109d66c58d8e84e30bb4177866684d7101420185650789098e21e830e84bf2e741cc40b7816e03b2124c27f2099017e2158e51207500ae00e802a801b0ce4221810300be09c413580ed001a038a02fc05f0845091e14a841e84870a8c5c9400b85760a5c220800a84570f041de8d34844f0e6c82242239a6a34ec1de8d368443015c7e1411b830e008408d413f895213a4029400b801604fa10cc00b0601081e00582f483f7002c1aa41f5801612420f0c00b07b506b600583d48343002c1b5419f80161082006c00b0019067600582748323002c13140b7801602da0b3c00b044d054600582208247002c1034105801644b2081c00b03f503a600581f48173002c05c4057801606b202ac00b0321014e00581228027002c009402b8606127c015400f84ca03b2005c47700aa122400785d50ab2002c0748353089e014c07c86890eaa180411d842b0a66377c15482468017003c07480550016014c2bf400b833a21141a9844f00a61ea4146800b1096179c2258bfb0baa3c740a887da80170674422805308ee0414244800b0b420b1c124855900ae17b470e4101856631aa074c35300aa003c0b3800f087e014c23f84770206040412f80c901c609940744167833a014c24284770afe14140b385ed1c29015e2a787da801f015402b800f033b014c31a400f9e3a200c0ce8101108a1dcc23b8489105a155c2a6800f0d0a028678a89b10409003e00781e7046e02340508d06833b3c744018773049a1f6c0ed8845049a1f6c11985a280af015c16480550b49015e16481e100ad05c60a1915e82cf1814456411789f23fac82b410788563ba47704053834201540d88053117e041c41f80f901e622b43c990971e3a1fdc40b86c7055214bc446410780aa014c45f81a10912045c45681070f26478c78e80b3102e) (ReplayFast.packedGroup 6 0x13843b1413f81b60a943ba80e700ce1e3c224813f0b361e6c2ee9079188e031c5e842a581b61c5406d81e580ce03e43c740e781b6019c3c784270f05036e03381e5054a0bd43a582c500ce21c417480e72122026406d8301182a03040a843018132019c1b088bb02062f52073c44500ce0ba417686930d420c04073834d071e22ba180c06705d20bbc04583b111110bd60f282a50602424422482e905de0bac0458099058a0bd4435430183ca0c0422482a505d20bb41c684291ece00ec0704301854a1cec214844905d20bbc17590910116026439f82f587621a8435583c705bf028c0a842a585be0bd4152830106aa11241d7873b066a0ba41768455080e1b041cc871a875f112417a82e905da03e4414838d08aa101c36087ab07331a1c14f908b06990d5618082df01b3019c06c888881cf019c01d804301ce0a7c3db434b889a0bbc17583b486030a94180433587161d42180c6d923c60ae407782ff815a1222152c2df05a2027c03382a5013e0bfc04582f506021cfc07c882e8603112417482ef07621a8c360847f08aa0e3439242ff90d609ac3f342df80ce0ba417782eb0eae21f445a844908520b7c045889307620bfc35042df80ce22d418086d905bd0c0603388b5085211241c682e905de0bac176803b069a1a4c17fc6ab078e028c07c91e3108d0bd6033842b086a21c2162c067058a22242178870858b109c214886a83cb079416282f505fe1cfc7fd826b0e490bfe16282ff01f20b4441742ff858a0bd47fd80f904d60b443ee42f58eae0b4416fc0f9108d0b4615c8122858b019c45a80671ff60a963f9888904d710c423f41e583ca167c12341e580ce079441d826b077222ea138d091029a3d9a135c59f088607d20f2c1e50e6220bc213844905d20bbc1758841072e115435f86c10d8a1aac35185f70a2e0ebc2a4872d025213c43d581c30afa14f20f2c3b901f23d9c3ae804d02f3059c0b7414d809a0782070c455029a0d3206dd0df060e12ac39640d980ce0b2c41d40b980ce22ec03cc16f1ece424410c8bd480cf038403c80db04d6019c454907d0f11019e033826b01b60c0405c80e101b209c43d0843f0be636b401d808b02f20ba417782ed03c909c6070907d01c202e402a826b060203643bc879b08fa1dfc3ca84f305a21554846876a80cf09ac18080d907d609c41f780670ef109c6135830100f2019c3c4426b81b60c0405c80e101b20ae4135847d20f622043ae880100820b14327863284d7038466e8f97083e0dd418080b905d20bac2328e5f08760c2206dc0e101b2036c13580d3086609c41f7848b05e909c6226859d04e21ab407091e301460bfc78e880884d70c0423e826b01c20b7c19a82a5033e1dfa152c26b01b61134070834b0d261aac0cf80e101b20bbc175877907de0a921a5c0b901c20ba4176834b069a13cc01d85f30f290cd61cc80e085bf036c180843d05be0fac23142df81c2130c2a4844d01b20ba417782eb075e1a8435582a589160f1a135c0db0602038406c82e905d61094217843105be11f43bf887d1b5a130c0458549054a1a84355826a85bf0364218842f06020fac1f7846710c61de4847885081b701e416f80db0f110b7e06c843300f2216405c80e105d20bbc1fd8335114a130c2a483af0d4e1a4416f88a08603038406c80790bc2036c18083e710b10c0605c80db060203842f080d906aa1de43cd83ef08620d4a1aac0b901b60c0406c843306d50c0607085df0bc2036403c88a910ce232c3d0835507de367418082de81b7067c07040b981c2036406d8433086202e42f08399833e1e6a06dc0e10172177c06d886706aa0e543ae40db81c2178406c807907322164452833501b50e6606c836b87e20d4e1b5825d073102e61c280b908ca119c1f580d9087a10fc43183530ef102e61c280b908c90f9e3c48335114902e621d83e701721cea1f3c38707121d42070c0d900f2038417782eb104620d41f783e7109a113478e8805076b0ac42b583b487cf03841f3833f108d0f9e06c80e100f220d441183ef0e6221041ca809d080a0b7a1b0c2ef05da1674226841486033c2434640d981c20364417417988fa2202093c2ef05d6049a06cc0d91132015415d908d0fd6224c285854f00f2220c42a83f501b22264175841f1e3a3a7c4068fab046e38d206cc0d906c205e403c91e3033e028c3c483011eda1c2c7bb91410ecd0d86070882e82f301e422680db833e1e2206cc0e1105e0f9c2b2848501aa034c2e091e3014610840bc84390572478c17484d701b60364060889310d631c4687836120e105e62128461073605e2242c0d300f210dc44184850842122e05191e2890b01e40708823106a0fd41b544218b3a0bbc176844d0d5e0c021f3c07911050dae2ce82ef05d60bb422685650d710bd62ce844d027d0796217834d03ca0ec216fc2e905d60f9a162c2e905da010421b834c81730e241ca8876813b0ba417782c480f30ffc03c819f01c21cc4070818f1052208c03c843f08c20e144208f770f9206f404e88472122022c16f882e813b03847bb87c9087e10d41b5908905ea09ec3d587dd0a86038c025809d0172054217ac28906d501e60c780e105d20bb40bc82f50a361dd44118829071201041a690ab215a1a74161805b0c0e1f2442081bd00f10d562ef88c6866b0fec1a942f581c2))))) (q (q (q (ReplayFast.packedGroup 6 0x640d88171024d042647a897112de00640d8896d09c21bdc37f8f070c82196431d824712e605bc5ea80a300b6056416c82db1e3a24c47bb890b02860abc0cc81090a1a247c873823703b64632084c143051a00640d88109022e2372084c0d3051a166c0a184bf055e042433181d9032207fa0acc97111ea25bc27a84e10dee3c1c123897317aa016c37f85f70c8200640d881810aa214344858539032e050c04083910332247c1bd82af0a9e11a42858eb081cf075400c40b9803206c427a853709be253200cc15901ce250400c891f04fa25bc05c8f1d12e624c411a856703ee1c2c388865b0cee1adc86c80a321b6242a00cc0190b3e039c4a08159212e237414080b91e3a25cc49882ad0472159c4b781f70e161c4432d86770492436447a890b1e5a0b0c0ec90f083ef454c093401981ce25040ac801901f702e44b9401992e2056410c9097123e035407389410506113c156823b0a9e03ec78e861b1262187c0ed85671eee242c10d86510cde1bac38281f7059e164c00c81b30d7508664b880e71282237478e89310432247c11a81db2042258a074c0ad01d1089635a8f2704910866073894102b202e44b98f1d126215d411c856701ce17940d1c24d1cb9039e0ac80e70bbe3d7a073c159033e056418188dd12e625c4073913b123d039e7a386f70cb2478c78e80a312620ac4073415992da068c0ac894101ee23740b78bd5013a25c40e4d09104323d9a04ec0f711ba3c744988f77121605bc5ea896302ca247c04e91ee82cb0bfc83a415983460aec0ac89710392059446e4159857605620e4c1a305763c1448f8f1d126208dc14381db039223d47a386ff044a18ec06b896f09ea417409341a3824e25b44b981a3128203dc46e826b12e20a0c15288f5028606cc08b891f1e3a24c48f78962822f41d47fd803b022e2562152c0f711ba0ba4152891e85d33c9483a809f082e012c0b382cb81da09b4044801284d703dc46e8973089606bc48f896307f23e642b3826a854f03dc1e688dc834725cc4b6844b054e23744b7850f07261c24386870f1e1217dc34d81a312e210ac27088f500a22564279838b0b5214d42c48454834725b44b9896f07261c3c34d82a711ba112c0d188f500a225641c5905f12c5068e4b68973054e23747b3803b2122022c222896f07261c243298295089606bc48f8285034613c41878549088e3ce449842c59b623d4481d42a78896034c15c8f05123e0a1c4b782a7039223d2153c50f028606dc24e810103b6016c3838930854b017c135cf1d1261095e15081a0848f0e4c09342458572167c123824301dd01360268166824f3ddc48540c78bbe3dd205ccf7712163c7449882a9067e25c411c89630a9a10c4299809d837625ba033c09d00ce03dc07a87310172027403380f505721d7404e806701ea031c8558744818f0274033842d07e60d4a05cc16f0146027403380f501ee10b406987311e3a146c39587450ad20fcc224826b024e1d5c2ee9079018e311a033c06701720a9441d40b980ce02e444440e78ace3c8205cc067013a10cc05c88bb06d6095a05cc06701ce22d444482a710760a5c15d85dd05c2092c12287f30172204a153c067054902e604e8433050e076c2a98237011a1aa405c42a5813a03cc3a540e780ce0fa444d8f1d01ce204a135c09d0872166c06982ef05d60bb487c40e782de028c04e828f00ce039c37b8db11111039e2b4806705de0bac35583cb07e2222205cc09d05d20bbc04683b6813b019c05c888901ce22ec04e83f107d2226a12ec5ed0061039e12e806701721e3c07390a320b212a42e0809d07d622241f8889b035e42c42ae90af0a823fca073c0670172027445a88890a9a0fc4218889b2156039c85882a705861d2c41d88130f9e08e40dc853284bb02e4033825d116a1e3c04e888907e2226c165909084bb170403385a70bce039e05c8067013a22241f8825681c30f0473340db9e7a1c1206cc4a309421cb205cc09d01720fcc1fc8882817302741fc80b90a3620ba05cc0f90e7d0036031800c813b036c073809d01b2097405c844b0a360b1421582e905da20bc13587dd20ea3fec01d82a501c220a2162c5a701f2103a152c731071a20a205cc44b058a21b4441842b05d20bb417a830108aa1b0434386a3069a0a9405c4301871a1d1217ac83501f21d12162cffb0fde09ac441425d84ba039c06d82c5114a098441a42c5858a0b2e04c80b302a10b16848851b108d097606c80e701b603e43a290ad058a42443ab40d981ce036c033889b04ba42b406c88b521220b1604c810284bb019c06d82578a36226a05cc2e905de10c41d8409d81ce036c033809d04ae02e445a425784ae036c073809d04ba0fa446542a58076418a12ec2570a360972130ccdd05723d9c848821901d9097612b825d01f20fa43ae425d81ce01e4426425781b6039c04e88a900f2229204ec06704ae226c2158883013a153423f86a50fde1bf47fd8fa510da13cc450425787d2095c28d884c84af0b2c44c41e58bda16ea09fd057036647b2073c71501ce07943ba40e7861a036e03382ef05d6036c3c7844901ce0a943ba82b905ea1e840b78f1d01461dbc1e3813f0d5a1acc12e825704c23c2432e8569043a0b1411990790f350b16033878f0b5a153c3b58f050f2a075416242f581b60d2c78e876e858b) (q (ReplayFast.packedGroup 6 0x5143a142ed87ae05ba175c2830502238a173c0790bd90a9e14f80e284eb29e411b8a6a84e33f9c56e854d15a909ae49f89471dc2245a0e7c145039e05da10cc54d0765085e15682b31f15083608183a3012a0f8a01cc4190071078e0f185fc83f717ac85141f785763dea0c8c191039342ac13690ad0166018c00981e1210d06467bb851b032203e41f480f513ae42c44db903b0e1e1a6c4e9844b01ea03e41cb905f13990646856805b07d242c40e488cf11aa234c47282392076112c388867711c2143c0dd819121b1072607b83e91546240c4a48945127e112c1c983911f220fda0ccc075012e00642f085dd0332072417382b9174e3ddc5d58ab11e9e295c0e18bab03ee2ac20e4c075012e039c00c80f51e3a27ec1cb85dd13fe112c4df903b0e1e1a6c0e441f7a1ca05c20e4d05f13e106660848096829711cc39b40e780ea111404b859f057236b404ecfd50209025e073801902963c7403a81c91eee025c04e81d7073606642ba81fb01e627ec4ed804d03ed07ee2ba8b6d018e2d2c0fbc3951c05052e03a80e70392052c03c8f67054610f42cf8271048643746cb803308460e9c33290090a8d072607380750032072421e8097025214041cd8f1b20a9025e7bb809703f603cc4fd89e7133e0e3c19f8f1d13fe26fc0fb89da83f73ddc04b8b6d16ae2a3c1c7833f1e3a2dc45868b4b03ef143c1a741c9879a01d20ccc339087a167c211839b0bb6435c0c0820d0d2e151428c81fb07a215dc13a8fe11b21056602c8cae82970b0c18c40e780ea00640a58b6b174e039c8488f6701322e6c03c8bab0096295c1388b8922ea3ddc558414b80ea006407c80f516da273c0a58f77151d052e5b09091013201e45b88f67009628e48ba827116ad012e025801281d3151404383a680a713fc27e805280eb006403a8159013a052c66e80e923c5031e5b8856716190276063809c82b304247bb8019012e01d20a5c14b1566070c509414b837a06d452c40e781f203cc4fc40c7837e070c5b6409d9472071452c4097812e2a3c0e28ab2812f06e40de8b6c80eb01d40738a5b175a07245b78097175e027466e8f1d00b62ce47a78170812f01d40e48b6f01ce296c00c819913fa025c0a580c71569052e01f8159211a2be41ef85631f2e14348f18f1d0146052c59c41c980ea06644fe80f30031066604b819f00ea039c52d8097212e2be41428bad16de3c7459c82a9046a06645d782490cde3ddc10b8ab48333425c57c8f1d167208d40ed82a917aa05bc02d80a3049219bc3208659043a158c873850d1fca02720acc05b17a9039e084807516de025c00c805701e627f204bc07500320b445d480f916dd01d67bb826b012e10ec03a91e3022e02b4012833908460e9c3329009044d025e03a8019012e2acc5c590890212296204bc26b00ea0ae404b80d501ce135c78e8439003205640e485090332001c10c81f721123b1c52e415980ea042614981d51e95039e8f18cdd1f2e177c1ba80c508cd025e7bb826b00ea025c0cf82b919ba3c744cf89fb00b626fc08b89ff22a61c3432381711ef6262a04bc26b00ea00640cf89e701ce27ea03acf7704d6006403a809702b20a0c079899f13f627fc2878eed0212279a0acc09700ea09ac00c8a8f16da2dc44e7850f051e3bb45ab81098bca11f204bc075012e0a0c00c80f3133e0aac78e89bf0472056416740fb8472436204bc26b00322db403a89cf01f62d5c0c783eb16c22d2c6ce854d072a137c37e86ff0bea17dc2c880970a7503ee14782a680eb0f6c13590970032179417581d700ea03ec23e810885d7015c135410985d60bb40848713086a2e2a176c41b148d0bae5378ae52112288203ad097151e2db456b82eb1472153c0a186c900ea0e6c2858e0085d7425c5b68ad716ae0a24153cf0b09be2d2a135c26b05923ddc175426b9eee0bb4135801901e627e455882a717360ba478e8af523de2cd2153ca5721120a9a176c26b01f2006207dc2ad01f50bae168826a85cf3c7459a42a7801a2e22135c01916d62a3c07a89cf054e28e4844826a83eb110c2d081f4854f00645b580f5139e2dac34f8f1d05d22c3456b805f046e2dc439982c70ac60792152c04b082e004c0b3808884d700345ab4247872a416a10dd06b084501365ae89fe801b110c00680eb009a039210ccab70ace08f20fbcb8d0ace2c9a0e4c1c9008601044c541c9948e00fc4f3419989e613d4523419184aa04020acc67121fa27c2033c06708d9049e02d8d92822f177c23e40e799ba016c09389ff01ce143c08b412799ba016c7cb85df0a1a045c7ba899e822f13cc1c781bd0da214e412a82511e2103ee1558ab681cf3ddc4cf40b9a1ee0b9a04ecf771569006604e801912e605bc5ea81c911ba0cfc4b680e701ee250200bc2c70b3e0a5c00b85dd1eb613b481590d68033027400c81b101720c0c4a082ad12de3c74498823903ee1c4433b82cf050209f446e81af123d02e604e896d0172039c153894081cf039c05cc2d11fda006204ec117128202744b680fb022e17042f28127022e25044b18f1d126225c42e08019036247bc48f824d0aea159c11c8e5c813b045c4a080b912e202741528972822f039c05cc01901723fb2084c54f0e9102e647a897112de042466e819f00b6237435a86f70dfe19042fb811712e63e5c28680b8822f) (ReplayFast.packedGroup 6 0x4240f680b9085a0ae483d851b03323c7407a890f1226240448383f3071603320f6c0b9057241ec28d819904963c740b79079070102e615c907b0a36066405c82c5134e0e8c467899b071a0fcc25a40b9857241ec28d819904962f5483c81ed090501be481806f05d20f9a037c0b9152e240c07a899700de3c7410b40b992060f9c22783e905d202e2248c2d1092112fe213899c896b033478e89948703028c07a8911120215a41c089088907112446789a31302120c4d2449192063fec1f3c0f5132d0406080802b09220f9c084891687cf0f6c1f34491820200ac24882d1122d1246080802b07ce12d4248851b002e01d407a84bd8892260c4d989b509070fcc1cb8482897743d487344b587ce0404015807905a22b7450e9089001a2b4a1f3c2d107cd12c62378f7e8937010401f8a1e87cf04040158adf09362b4c214838d1e3a2b541f38ac489370034248c0f513510f8e0de81b514490e665ea82c721da13b477f90e682030f6c08040b9858e06bc14d8f1d01710e0624d8d9c818f159406343618566274c4c389cb036e0e02080c02b05a20402103c56912710406103842d089e0e644a489450a1e0e4c3848f090202064404b856507e60f8c1c5893d06c2251c6ce893e820325244a283930e123c24159844f01ca23b41c084e1127a251c080844109210e6607a820785a2081a162c2b920f6113c0d785e2840f0e6446a89d708960b144e58429071a064410389ce858b0e6446a844f058a06441b089d7139e4504387869b07e6112c4ea842b08aa0c361cb89d2858b275c46a844f130e0b144ea8441061a1242162c28d139a0b1478e89b6873306bc7fd839912922df45af8b69071a41b40c8807487330acc174806f88963c740d78ffb0c86113c2f390750392025c34f85750732159422a85c70e123c247a2806f1fb633ea186c30d13a50e6635f86c11e0e3c244a8839916110c36278830c840f0fcc22f9140820313c4072844b128a23b4287814320d204041c2805b040d12ae04585c887f3238447184e11199095611c825487230fcc2b283e28703112c28784f720e5068e1f983f913e104fe11c81a2805704fc01580f911fd00ae09f80f9005606bc1c0402b827e03e401582e9070303dc467402b81f204fc488838112260a0c16488e7122210ac22785ed121e075c072818109ea3854286851522c23fa46348f0d1ade38746f783910a9a00aa1c0c28312123c74162890086c311042808490827f03e409f8381095601e41e68f1d124e23a41b08914895703dc4684381827e03e44928f1d122a08e40c88075123a09562b4860e83cb1524247413f81f204fc164844f035e064404b80f71e3a234c11c856907b617ac1c0413f895603e417490c11e3a0b247fd82550af20a6c22781c900ea12c409f82c7017307942f69183017104fe47e8939027e2582258c0ff081208e449742558af20b2422788fb126e06cc11c836104aa25fa257c36111a512ae07c84ab050603dc78e88d3032201d425781bb11c112be11c82c9089e102447282558bda0952255c0f711c5127e05182858ad625443258f3283db3fec7ed907482c710e42cd8285008a058c82b86f70e02198c2fc81ec82c713e4022816320ad0e062ba81a2802f005c5ea42078702081c2ad4491853a12ea143c1e90bf60a1a210c27f084111a63288468891f15946a9914081732f5416390d7030243b405c448b8b3a0e7c33685ca89130ab489743cf8bd60f3a143c28723491216319861903d111a60468468884b194c212447f8cb21ada236c23b21b1026e04d801288d3154c38243cfa0b20f3c8514447a3c6028c221c44d0aca41447b78db0885f11342b2909920a10ebe0f486190dd108661cf821886cf0d9c7fe40ff855a03fa12acfa70cde190432c83ae824f08e48a987110cee1c34323870b0cb6159c86c825504a6457c093821c812710d42a680930c9216a2210c42120b91096338835c884319d41ae430f853a06820c2c567046e0c3c0ed818485cf05ac173803086b316741cf8358861f0a1c7df42bd854213fc251830e83c70a8427f8112828b051415e81e2882b0a6420a44138ad21cca1e4c413079110660dd81b912f5039607290be8173133c05c42f78532051417b8f2c882b04440e7440f9eee240a0fdc54903f5101e2cf8445013a4242202cf77132d0fde2278cbc86a30a2c02284f707160d4431e905c86a310a434d869906a10f9e1fc80cc87c7112c22f85c287a313e45db408585661674042417b851e05ea1e5c4f309ee28c21e3cf1311dd0ee61dc8041008626021dcd0b9119d0ede25788e5008a23f21dac1b5037a299a110c2211fb506fe00d903281cb06fc0724207a012081a1d9c299207905c60db8170816f0afc05b43af858e1c721d1c42d0852266a1cccb1320ae28a21aac14306a90dae02288ec86c308e481d8f0306bb09fc247413f84720a0c09f43558516034c0ed8510819b112c066426f94ce13cc53440e581ca2a4c0e18a0e81cb06f40da8a3c807303bc137803901c906fe0e290c1037e285a103cf13040d0d4e15882b31201062e0c5835c8637131c18d434f83e234121a6c4a123290d2e2398f5682f70a244d9406188de01820a4c14902f50cd61398f4085db0bb486b431985520aac480430d872e134a180c1b913450bfe1cb838d13d50bd62b6822e85df))) (q (q (ReplayFast.packedGroup 6 0x19e446841a584be02aa0d1c493000d036e06d816385521bc2083c4f51731033678e892880ef3ddc467405f9c7e05546eb403b814611fa005c3db001600ec7bb802b019a01dc2d881a5020e112c0b182b90a36039c78e80ed0146068c02f838d0965017e02f8b24834715cc5994163807603347bb8077001606940d18162834b00ac4b588f312ae24244b482b300be0d9c49790b101cd068e01d80cd1eee01dc08381a30056138478e81a5146e28b42b081b905d1069607c8b5521122d9a0d1c0f91519041e5d28a55170e4224557403b801600ec0668f7700ee041c0b1c1c901cd041e01583ed1e3a058c083838d03463b8437b8f0712a2450453e41a3954e1444596410787da112c2138455020e1afc783895122822a1a0b1c353096a254438585f5002d01de00580cd09c2113c12283ce8077002c066803b00ee146c856911b16be252451f8a97048642245be4077819a002c073844907da3ddc01580771e3a058c0d18ee1020e1bf41c685f5002e2cba0d1c44917322d141c680172086417a0b1c3ed12fe0d9449c4077801601be8488099017a054201dc0cd00163ddc164802b00763c7403b80f912262e148f78938807700ac8488f670486022c01d870701f201ba066c00d001501be47e891300de24e203bc0f912fd01be0a181b304fa08d4212835d0e0a19c42a4863722461cb200bc5530425002e005806f1e3a01dc2698f770056033406980f501ee255c4978909127e050c157801702c625a2066cf7700ee134c037800b13ca236c4ce84e92112005c4fa407780de0fa40058f770056033407a80f7011a00641f6839f00ee068c00b891112be133c1a8897a83470fb4476893d12060d444a240cd9eee00ac037816f01460fa478e800b16e6068c066801700ea11240f6826b071a0692135c02b11a60d9447141ed91b227b417f8106819b05bc05183e91e3a025c273856908923ccc3598f6d0cba1b0c35b84550caa2352037c00b09c201bc26980cd01a603d407b826a819b2dcc4fb88db09d20ce44f9406f801601bc7bb8f1d01ea0334015851b00320ae40f6830d01da028c14283af11d50c361db848483db0a1c49640cd81ee03d4270814111da245c49e859d1eee3c744818929042e0d52037c00b16e60c347bb806f03da146c0d1801900ea06644f389ff071a0a5c06641ed82820d844cb406f861a002c5b9806f06c63c7415c844901da028c0f6838d11ca0a144694363857227bc78e80ed093e26ea037c3ed028223544e5838d1e3a01ba186c2c901f205044668f77119e3c7425742f987e60d92174c235091107b61f684550d7e1aac79981018aca15a44e34085a05219ba005c4e10016102c2168427140a26bc4c4836309d2146c00b89f113ee0ba47bb81010c223c744de400b89c2002c07a80f7010a3c741f4801905f2247449f892f002e25a40f6836485f3002c07a808501ee0fa400c839f07da3c7427082f9002e3ddc015808d00ee0a1c22f42f98032245c1438928810b002c07b80f5010a0be4290893e85f3114407b80f501a613841f680192162146c88d8929028223b448b890303b60a2c24e8944810b002c07b80f501a6138404284d304d724744b5893f12ce146c00c8f771e3a2424308892e810b002c07b80f501a6138417c80850a3600641cf8f771e3a00ac0468077099e25ec4bf89110c22117a042c14104d6251422586f71e0e021217cc00b05a203dc07a80d309c205044768917128a112c14582f9012e42c488d89290cd2240a17cc44b09c2245c220839f05f20216817840e801702141f4800b11b627c42748449002e27d41f9898913e60e5c23a400b810a0fa40d1816f01462f5402d83e91e3a002c03a81a51eee00ac1868ee10dee19043558f330ac6439c2868381072e15a4393438191c2233446788d3036e0abc7f2430d940e0e5c47141a58892138422a86bf0d821aac7848f3307f212f408385691389002e0b780a309c2002c20980970892139c2b48f330d663db432e86c30d6e115418688d4810b06944fb88db09d2146c4f883f31312146c4f882b9089613844d78f771e3a03b44ce89bd014625442b587090e1602147b683c88673146c4f883f30a3627c41c08f771339033629580cd137d069616881a5012e446c2708413089e075c07283390bd20ec42aa909e86730ce4855826509c2113c22085eb08d63dc42548eac8827234407c89a88763275407c88e2842708dc2ca41a5873e0fb41dd81410896113c7bb8f1d03ae039403784e7070a25442b5870b1eda3ccc1e280a3062203ac07690452012069489482130ba2387a1b2c23708250be604687090e1e184c35190950d3618cc1d8833708aa00ec17c838506c90a1e0ed82868a23154c282c237091d13fe1f68106850f08dc14344fd83b60a1a274c0f501f22732037c44900de139e4e880f701f2234a0a0c14111ca03dc4a4414181ea03e44eb401f803e0502270c1e709a1134e4c480f511e513467bb802a899f264407a88fa897f1bb47b144b591d624dc1b3892c89230e5c504426f84de2932241c0c502dd117e07a8936803f007c10044459dd63aac1e18d5087cf1114377872c874739fc1e18d3e870311241cb845f22710ba6216842713e50b160ee8a7e83db0fcc03a4101885a12fa05cc33703bd01be22f895080570404015806f05a229aa037c49100de) (ReplayFast.packedGroup 6 0x3404280e303723c7484b805700de2c145668fef0989015e02b800c81c70aac78e9097124e245449180d58376049a04cc00d1e3a00ec042909715be2b74562909101322b5456d91530e163db416f825e810b10fc2d0816f058e02b40824051801a425c01d8927122a014411c88e903661222035c29f01c612ac56a4051801a425c01d8925087e0a7c02880e312363edc48e808b086a16b4032c3f11f5e0862015d1490b590036005803b001a084c0d78abb15523c7454182550109003601d802b0b4e003403282b900d6178c83d406b8016169c08c892080cb0eec01d8f1d001a15d407a802b0b4e179c06a8ffb00ca01ac01c813f01750196005894300ca259206ac00b12422b2457f91a315b206e41418488801b2f540b78165001600ac01d89210072288c844800d15cd00ae005803b029a00ac15c80d5035e04644bb40d58016101c57e402b80160eec01d8f1d029a15d407a80d5005606bc59e85e7027d00ae0058aff15fa468c57683f100550536005803b00f205bc5ea816515f90516005896481b7002c5b140d580162dd40d78ad880cb002c12a89328077051406a8065087e067c78e803b0b4e0f6c2c783eb155e2a3453f844d0a9e08ec34540d580760f6c06d8145001a0aac78e80d503720d5c20d8b868297294427a84f31489051601d803900ca0f6c0cf81e70b4e142c2aa81418bca075c0728e1c81b700ec03283db1e3a067c10b803901b603e60cf800d16d228dc1b38b5481b7019478e819f077600ec1ed82f30aea00e40f385a70a1615540cf80db01ca386a06fc237235d036e0cf81d681ab255c497896b086a08d45c84065801600ec0328aa90862155478e8a83007215a411b83f1097e285205dc00b16524224517406b80162ddc01c82b314760d9c0a040658076019415580f880cb002c01d85a703ce019408c85e30176250a032c00b0076169c0f385a11e3a05bc16380ad00ca03540fa829500d600e41cc91850a1209e40cd8569000d01ae0058b29211200e4517406580163c74499856903ea08dc06f909b12c900ee0a2819f1e3a01ac03280db150e2a5455f856904fa08d415481c506ae0b3c561866f007605ba06dc145033e3c74035806500f24244045814b01b60d5c22681c5017e2aaa06dc27d155e2b045448553038a036a0a5c1e7151a2a5c53c82751526154c2268fff09be2a2a0a2c00b00d62aec03c8abd089a2aa405f808585a22a42035c065010a0f6c035814500ae00340dc8357176e29a45cc823b09ee010c2104145801a424404c8f670546167c21f83bb00ae090c86e80eb0066108c1f3814b074d01ae0428f1d033e0f6c17983bb0aea079c0a290911ece053403541458bca142c1388efc80d7424402b824300d505060068b5881ab002c17340858016019401890a7010a101c08c408580163c7403c816f167a028c15781db046e15a410e8b9f0cb21bac00b406580160194488890d00f2067c48989090282240a032c14501aa3c7404280571e3a03dc1dd8575033e03940eb8e1f0bca0d5c032408580f205bc49b8419014602140b1414581aa067c78e8929128e01e44a4893f0aa60fc428240d5801625dc03c8979089a098406a89428283113405f40f980160b242d385ed006224344ba81bb047614bc4b240f78aca081a07ac00b2295037e00586791dc210d45c040d5801602fc4b240658bb625f44b5823b048a154c1f886730bea166426f89548097002c05d402b83f6123a005cf77001600ac03280f90322006422480f703c202fc46d400b8016019407c80f7009600e4472406589a23ddc005810900ca03d448180d5009605040c8801922821c2435181e9127d01967bb806503c205140e4802b01be07b41cb89f283db10ac2d3819100ea07b401540df8b4e064403a81f71dc20e5c37b8f1d1e0e037a0e4c02b0b4e064403a844908560d44259414580ca078401581e7085605143848f090391051602588e50b4e064403a8951206d037e4a8872680cb01940f0835313a9019616881e113a6002c06f80650809037e21483391395019603282f90a1e064404b8397072101961a982f911aa01941aa897b0896037c0a28191167e257c4b4891101ce0e2c1f6852c86ab251c032c261128a112c0058051032224fc5d0893d01ce0fb41c584550d7e3c1c1c989511206019449442f985f2012c0a083538212002a1a8c04b092223920a2c00b00960fda032c00b00ca051400943398096113c2b742f985a20be2186c06302cd0be60258b7d079a002a025c04b09a10a9649b8169125907de22484fe83c300e400540df80a2002a025c0df00963c741f4816f012e028c22481e101f203dc46981f711b5078602580df07d2025c224816f01463c744e881f703c213a446d41f78ad24144358801683c303d4143893e81bf01e4025800b0322037c04b803900963c740f080f901ee0be446941e185f2274206fc00b03c2012c07b80de83c3012c4a380f501bf00e41d8404b83ee002a01cc0df0132012c01c40df824609b414f80df054a038a01cc09903c2040c01c42ff8c8a28d2026c10100990bce2b2856916290ba60b380ea850b0bcc1d3426b8566466210bc217152e0abc58a409b8012093404d83b2817f0fc405f40c78b82031a10cc4310431058e13e816284bf113484e424584fa11b2109c02b14e107b622484b28393)) (q (ReplayFast.packedGroup 6 0xd520b2cdb51cf6064c67540c7818e0bcc5b8416188ce0f54230415f9c2e14c476640ff8436439a071c2b101a90206071851b130e446c4c0808113263c744c282b102c9038e4c580e31e3a26140ed8081132605847e680a323c603b44c382c306ae2ec446640e381c63ddc4668bb102be26444c4843101fd057e4c080811326038c4c382ad1306081c2cf829d131e03544c282bf2162057c11690ed01dd059606a898e81ff038c4c3808113260ab407f854d131614cc11c90b11309038e28d80811326262c22691e3014615944c781650102264c81780e282cb1c2c7b690511311038e7bb89808103081c07185df0102038c28d898b02c2081c071805513220f7c2b189890862414c340867882c308dc78e898481c7261c10380e3067e2642071c2c72156262c78e80e2810302044c1414b8c96097a07ac14b14a500ee21c895100561c242a486130dc6081200fc1b103a6075400f803b03920d841ae84f506c604fc0f686b50dfe17dc12381648077074c00f836300620b542ee80ed014605fc28d8f1d03c20ce407a844d12a21c2c7b6905105cd007e1818227003e00ec0ea81d323c6337409f821f08760e6c0c7823d081a058210fc13f134a087c15c91e312222a9c2848059071e13dc654851b00ea08bc6598aad07de2a7a117c45d018241ec6368aad011a29d2113c01f03aa074c1818a18803f007c0ea81d3027e169c01d91e319ba096c117818f047a05868d881610c4e089a11ecfe106d108be15c85a7045e142411e425b99ba239c2d38f970bbe0dd423e822f0a120164508838f077232a200fc01f007613d42d381d503a604fc23e850900b232fc1dc8907007e266a00fc5df05aa0a340e9801f1212244c8f180a3088642ac00c401f85aa00ec2d381d503a6007c28485df09ea169c11ec51b1e3a135c03a80070ad208f20b0c46f22f9007e16c85df05b60b5401d81d303620a3427a816115322abc12386dd0dbe3c1c31b8f090b5e16ac17184030a9229b437d82c5003d05860c783eb073610ec27a85a70a9a45a437b86fd0dfe3c1c2fa85f7048e2a840b0825b1dea01d212dc5650b7a149c2c841618862063c1f5828d09ea169c786850d044e0c440538075089a159417a403b83aa074c0d88a17121e0a6c1818abf04b62acc54e8aab02c2285c552826f0075096e7cb8ac1089a096c2b28aa5031e089c1f5831115560bd61cf91691ede0f12170c43b20a9096e36d825b06cd0a6e0e981d5027e0a6c5608055157e0aec2ef85bb142e243c4d1803f05c210ec02c826f0a122aac2a68cbb0a7e3d6a170c1d3027e0a6c56082bb0bbe11941ba80ee8537074c0ea8a1713460a2c28d91e3060601d40518abf08862aaa137c22f142e13e4552422f89ea13cc508421f9222269401f8a18840736f469483c31ba1041e137820309ee041a101c3d1172d0776229907106a2098427b8354827f146c08c412b837a06d410f4119801a039a05dc3db05823c741c0823906ca04fc08c81af001a3fec17a80e70176446c19c409f83ba003404f829b035e039c7c48203016a04ac11742c182d60d4a141c2391c9909f6141901e845b167c14e815f057e0b0421e81dd090211e427584ef0ae23cdc377823f045905ee13e80f116020e2c1818ada81e309f4491819f136603c40798ada81e303c413e819f02f62bbc28d91e30bbe2bdc051838c81e309f4491819f13662bbc1c58adb0a360ae48f18af701460e447d582e505c206c4149842f0a9a2894581855114e6050c23e80f115d10e46577838b15b6146c57b827d23c6028c66e819f02f6119c1ba8181071b110c581438b84fa248c0cf80f31365067e0cf81568017002c24a416b801605aa018c00b006101c600580708703002c8d14365801624ca1b1c00b12190d860058a1486bb002c55d4355801625d21a9c00b12850d46005895a8673002c54142f980162c7217ac00b16790b9e0058aa885bf002c5bf42cf80162e9a159c00b16990aae0058a22853f002c490427d80162bea13ac00b15f9098600588f684bb002c5244245801628ea10fc00b14bd084e0058a4e840f002c4c64201801627720fdc00b13d107de00588de83eb002c4bb41ed801626820f0c00b156107260058ab88367002c548419180162e3a0c2c00b12f105fe0058abc82fb002c4a7416580162a6a0abc43f1e4a01ba0a6c56709be41020a0c26502f904fe00589c101e62c3a08cc00b021205ac0058109007205bc5ea85a1023200c42f6813f0b6a1bbc01b8166827f2f5414c8111049a04a410082731f8605e40bf80370b6e077a093c00b043d046600583e902d504160d8862f02aa055c63940f986f202a2071c98904aa261206fc0df08d10266069818480df0034073806b07fe10fc231806f07d21792042cddf0b0e386a035c00b00d601c4285800d01ce00e4042911b0281024e05a82f4810b00341f480e680d7424400680e7010a428c82c84a9019602f40354085801a039c1f485ea80d715741d0853f07c9015e005910680a3002c12e403b8086024a006cf77001a067c01d800d212e0144535808514ee01bc53a80ff14d90146006819f001a425c01d8f1d010a015c2d3806b050601440dc8283013203fc2048239158d02665798255159d01ae02b803b001a021478e843f212e085c56f8ffd00d61c2450e8f0922d203e202bc0990076) (ReplayFast.packedGroup 6 0x5a005c035007e027c0054035828a00d41a9804b03ea0d9412a821e809700fc0d7800a807f00d4037800a802f0b44058801707b62d4a00bc117002e0b44058803f16a20a3c01e8b4b169210cc0158f1d009500fe02d82d1016200f45a582b3169224ec2e08117002e3c74025856b0aea0fc40928a33007e32dc0c78058824b0b44058812515160bbc1598f1d00960ac421e803d1696113408b8017169210cc069828715a202e41ac412585a202c41598b4f054200f45a58f1d009615ac158843d00b6113408b8017169210cc49d85c101a6143c0de848b08c2063c2ba8385168e05341f88ef1068239fa02dc2d101622d3c1f582d1016200f45a5844d0566045c00b8b49086624ec0698f1d00960ac44a8828706b21c24385870d15a20cdc7848f6d0c8e367412f8b51014610f407680eb049a077c161805b1516143c0de8171032e28cc10781e51f3500ae2a6802a822f067c09240b38a020a8405940b182863c7402580b107d20b240ab8097002e03cc08b895304aa252a08bcf1d00960b1c1878919050e252a058c03d1e3a012c08b801701e6255411c82810592025c20480b11eee241208bc117028705f40798017024b003401e82de822f425c164806e80830714020815c8203234406a89ac80d7126c86440178402005c4f0843d0606272478e804b047201ac231810103021a5c1638bd519ea29047d58de28203080478e804b002e278421e806b1eca276c2b4846307d60c0c4e482390552278c226811720ca09ec0c6406b8402005c4f0830313923c7402582390552235c2ed89e300d6277c88d82c3038a276c07684890146094c7e64017824a272410080171356478c051814313b63c74846804b0202278c4a8844d0e163db482889d8802f0a240a189db1e3a012c4ec8db10d02005a0a1c1250a362722092c03d13b63c74025825513b1045e78e804b11ae12240e289de80970be40258b0723c604fc05189b90a362c6c1818b21051e049458c8443022d04960258b070212012c58382f9125604fc4dc830316422c7c58b84f3071e010466e850900b232a41ba8f771f2e32e453d850f1645045e08b8b2280970b2449580f3009626e2059c17f20a9012e0ab82f8806b04fc005cf1d001607dc025812706ca0fa400c856902de02b40518bd5058e16841a982a9017600d487390d70bda02cc3378659204e087414f81d9053a09e40a384ec81670d4c1b2828101f606741b1403586ca0fa400c8569058e02ec77f90f5006a07ec0fa403586ca0fa400c856902de02b40518bd5058e16841a982a9016619bc32c9027043a0a7c0ec829d04f200d40bc40b3858e16841a9836505520a0407d824906c60984177812503d6066a005c365016607dc0258353050202ec0c2800b045641243888677024e03ec2f583631cba446c2ba40b39e3a0d94025835302860614005822b20921c441268677053e058c059812682873c741b2804b06a60fa40b7824d0032028c14f90270cb619cc126829f06ca0d4c0b18127037607041b1851d04c1012e0fb8195028607d483c85dd0496012a0a1cf1d06ca146c00c8127057206dc14f82912276007c157810903060a3c2cd85a101a609841cc8143092e1ad20dbc569046e153c83383f502f906560ca8f1d06c906560fb8227024e065400f913b053e0a1c0a24195830a143c11582b10ace171c38686470e163db4069810904c20a2c0a181b7093a065410a825f028902ce0dd80b2820b04140bd422b889a089a021c0d500860972113c03d0031087e01e8096824f00f4167800d017e0b4409341fb828a15341f89066813f090404f415f82be14942918e02839711cc0e541058a9e154c5d14045808a0aaa078c10522fd011613a84f501e1010e0218351008a07da021c043007e07ea10dc4c1207d08362878caa82d7035417f803f139505361838d6504ed037e0de81c5151903560208043010102ce7bb8362807b146c88d803d07fe0fa485883eb017605ac1b1818506ca05f40a680be80d7278c4cc80d513bd00f601e90ad01660fa428d81030be2058201ec51b007a0fa488d90b1058201ac079828106c6061414f836501be0512035c06b02d607da01ed0ad007a040a103c9510a1e3d4a0f6c22b1c6d07861de83bf1a9d076e132911c83a710f415e41919c5238fc1a28c90815302a4332417fa05a0c2478d874082bb074c0c8817f02f6425c0ae89ea83a702fc0c8817f02f6425c4f580f316b505fe0c8817f059202fc0ab80f313d505fe5ad851b16b605fc78e8b2a82ff2e2c09f89eb050e2e0a0aec191049642341488b9723c6454428d80a30bc22e2c5ca842f1705052e0a58ffc817f076c058800d11c102c60ed815d12fa11341aa80b112f60eec1818945055a259c21e80d308660a0405f83f103a610242b28ffd06b205ec832870b066e15247b681df20a2028c07682c30df203920aec0b112f60d542ed815d11c20b1c187817b03b6259c143817e83b700641aa80b112f610f42cf83ff0166083485641d3847205fe78e8934816302c40bf894506aa259c78e893504aa006405990ad07fe119c23184170bdd02c60bf8945016224d42d385e512ce09541f48018816305fc2d385e5016205ba0bfc13f11c2478c051851b0032074c0bd817f12fa10bc4b341d39e3a24d428d8019027e23841438966839310f41d5417fa11a)))) (q (q (q (ReplayFast.packedGroup 6 0x74405e81fd18de01b41108cc883a308ec11b8b6520622cc20e6c0ab03e2094c01e86f28387049c22e80ab037a05ec0f88e711c0206cc0aa82cd0c42193401d81cc838305ec0dec1971e2a3c142f241b98276375a0dacdd71bce369c6f881e500521af424c8dfb1f8234bc1058e0307ae43d2085c1b30216438c71141b3803a433c02f80271c02055476241af9c7236cc6ba802d19d106b66e98dd503ca37620cfccdd17aa3f7413185e4832b0dcc07541898a4a13940c484c10a250646014831a82fb1d041ce411381a6044a063c0c71f6d051e22d83fc8117176c1ec40118022022c046c15d045a02fa045c4a50022049c250838505c101960e88a34802305f42d380b10436129c25284a1094613740c88011027e23640a3807512ae0a3c032808b011a246c1278204828f002c4ab822b0a9a367437e85f50b22158c1ef89610ace42c449640118162086c0058385028e255c115854d21a61bf42fa85990b2208ec11c85631236004449641918436002c1c284a509420b820bec0b104360e1425284a1094605f400584c305c2257a0bec21b001602c410d8385094a12840a382e10942128c4af843d057a065c1ec85db11e2246c4b081c106ae3bd40be414785c224f20a2c5651ffa346c2c8409f83f20f2c59684f51455012e0c8809f009504ae140827f010103f60bc82150b2d037e123824103d6005c6f940d384ca40d205cc0b91962328c0f28c9a817302e464c81eb194102e60fd8017192902860e181c50489026e2ad8d9506fd026604c81fb03ca3a0a04ccedb03d639fa01dc12b007a025c1ed803a80830b1c26483750976138a01dcf77025603f40cf80a11eee04ac07280990136093402083bb01fa3c740d7819f036206e406980df037a2dec01d8b79087a02e45b2403b8b4e00ea06fcf7701fa067c09581b901320934072811100823c740d78a9701be01cc0da40df9eee03f40cf812b0372034c072809b049a0eec0d8843d151a02e60a38433032a02e47da409981fa3c740958f77033e02840dc8073013206f4535848501bd02665498b1102f62dec4a8844d0e16196c04c40a1838a03cc0a2404187763ddc09580e501fa01040d9843d054211ac2328f71095215747cf836f009f0cf4174404183623ddc07e812b01ca0eec78e8111049a026c02091670142051c009847b004a18547a083a7087a4002020cf770256093407281b1022a010423d84e2808306c47bb812b01ca093408a809b01fa0eec1d380410b3e10f4211833d002501067bb812b049a039408881b101fa067c78e855700820cd41028f15009e06b2020c041037200ee039803a8373274c0de89968077039408881b5037a2c445bc803b16f506d653c8a95152e00ee147803a8083039408881c50372051455f8a8515820a04020803a836704ac07e8f1d033e15d42f280c70a16013477e412b81fa3c740cf8f770362146c89d830323c601d405181091ebe177c09581b5037a0f8c1da808104d62992095c12b0386020450c8a1b141a08bc505412b82f62a142b98ac081fb3ddc07e810900af015c09381bd036503f67bb81270256070c1b040c7820a0714138404d818e03cc026406781fa130401084e50c560c5c0338f94837f06fc6b382231ac607ec6b48231027a357a118c1bf1ace088c6b181fb1ad207946b084a51eb2161c6b64223837e359c11182311ad2406409e8d6b0b1a357a118c1bf1ace005c6b082311e99088e0df8d67099a13546b485831ad906fe06781bf1ad2088c6b081eb1ac60f4c6674223819e357c0df8d691e36162c6b541bf8c5235840658cfd018a348c03e80cf1abe088c6b181311ab21af4304862b1ada3e1426581bf203235aa12ec3ff0de5088e1e98d6d099a406409e8d6b0b02357a0e8c25d11e20b2407981570101050e7fe81430e12022c7848c5903a236c20f6c22303da38c41e18e4c83db0efc0f640e7887e00347b280e6847f280411f827280cb01946d841d1851e0a3404041a1834224f40e8800a8343002c130805503420a8c14e82a111aa245c1d788ec8343002c16381a084c3002c2ed843d05da118a0cec5490aa6153448b819d128d096e0bc80be84a7094c12d8e7103ca3aea12dc1f503c239f2129ce9f1cca063474b424b9b3236140f28d7a848f37ac6fa81e51c0d09066f481fb1bc908f61d18e60845f0ac48cc40178662005a116c389002d08ae1fd801684370e5400b4219865e005a10bc2fd002d08561fa801684030fbc00b41fb8656005a0fbc329002d07d6193801683d70c9400b41e58646005a0f0c321002d077e18a801683bb0c4c00b41c98666005a0bcc4df002d058e0bc816282870fc40a1402b886200aa0dbc4f103b9052e156814a8043008410d41af9efa085a074c3dd01d106760e4803e83370c3c01f419780de3cda04cc2b101310656226835880ab025c02a8074831b0cb400b418582f60f8451e417d8332025c83f8074806300c4005405d80ba0efc1de8d3282f307846a683c31db505c6696805d078237da0b1cd451d360f0475441458602274a0a1c5c90432153421882510d4a3f1a097cdd300da3382092c92904762452091cfdb00723f0a080c4cd01f303e418f406b80d6040208bc12f09b502c61c38016813f0d1c501406f887a00fa02dc0f70031012e0c88c890686323201fc00b0062429c091403585f6) (ReplayFast.packedGroup 6 0x1141888043002a117400385df09461284045813d0022129c25281b5009643d4105849901963704028c205018d012e09d8045062212842528043002a117417080070bbe3634072834d02ae3f0c04d4045802204f4021801508ba001c022841f1c5d011625184a1094a004409e80250086005422e8459094e02ac00385df011601140808e5f1d2e007401386230c16012c060816e80973a5c1028d111f6e09c40798376808b2f54003401f9c7e3b1400f825d1d29007e737801d004e187478b813100d636fa00ac007003e0052020c2cd0309007e01e8f1d00822f5200ac0070086128c250813d0022129c252848d002a0114170808b08a6007a022c48d0946128425284a7002204f40038043002a177c0458045027604c408a80bf1f6e390c7628e011b82149476580930b9a04941088ece808b010c25084a505c20114230813b087e3f0c1a640458de6185a00ac2e10bbe022c00a80451cd63aec71d804b02ba041401a8299047e2d9411c8b30809702ac0a790cf0c4a19fc31086d31c763aec0f8801d1d6e012c18285810a9a3af427d85cd09ca3ae2025c4f3006a2d9c5788239053208fc5994045842a00f40cc401585c2177c0ab8059002a019409d81a4802b005406a80d30095010e003813d0022128c093800b0086011402882bb0bba04ec782807100763802028c00b017602840dc40458086002c003813d002201142ee81e30176015c0dc404582120142021c00b027a129c25084a3073a010c094807f00a1010e1ce800b01e2001c25384a10946010c220835b00a20aec09d8f0500e200ec7088e090c6208ac1094043801603c40938007027a129c25084a3008602ec0508f1d07d2129487a86f31b1a075c0d640438576002c02180250139010e2ee820500e200ec09d8205037e38446ef81fd0089007e71f8ec50b1a3ada003c0430942004400f806700be04f471f84a51cde129c05584a31d8a0074013813b0c3a3c5c00382650b1a04c46df8eb700d201ae35e80c51a9101a675b8e95014e1bca003c13d0022128471f84a70156128c76284a51cde0074013861d1e2e11c423782dd1f1a37fc15b817306963b0c7bf800705e236fa033c45d00be007c09e84a10946019c15a806880cf017c09e806702760b72033c45d0946128400f813d04ce019a034c34b0345017e00f813d0022129c25284a1094617ac2f2819701b2098c0e9826704ca017c22e80678346072c1a580b5026208a202fc0ab1c7e3b1417081f100b201ac654401f827a004425384a50942128c033805f010a03c4170801f0bca065c06c81d300b204ec05581a500ca012c03481f1143a01ac47481c5190101a673881231959007e04f84a1094a128c02f8085002203c41708459094e02ac0338025027a130c16c829505260a44083810f01ea007c0d2810d0c3a3c5c0db80d500d204c452581010a9e3ecc0da40f58942017c07884a509460214170809f05260a5402c409f8942128c02f80f108b2009409e84a704c61794097811318b203d425084a7027a017c07884a304c617940978113094a0214170810700ce11c423782dd1f1a05cc1a5809f0ace057a097c1d51b91044e25084a30022017c0788263094a02141708067027a129c083811300b2007a089c4a10946004402f80f104c6129404282e1020e179425380ab00ce04f4238846f02b604ec0de82dd021e0adc0b981130a1e09bc50c41139d9607c4720401f8bca02ac6568c8d03e2043c78a8f05090e007c1e3820c81e300f4200408588ba178c2f5829702f9017e25084a300be010c078839b034e065c06c826303a6178402c808500d604ec08980e5190a16346414113827604c409740859fda128c253813d022609941338131017a08a41a5812f01ca06fc0f880851c1104be1348265025d044e1348265027604c408980e5025f04bc0d4411383fa06fa07ac2d5013903c60d386e50085034e2c68cac8087004425084a30bc617ac06c829702fa1d0409d800b021200ec02c80431901017e09e80110942128c02f85e30bd60a5c005817d027600ec6eb405f80ce04f400884a7094a128425180f101560b847218e231c7607941d4813b026238bc6eb805f0a4a39041e3837b01a6044c13180f481e3019c07881a785a21792078c39b027a129c25284a109460364131825903a6016407841238692056c03240f184d209941cd813b026203c403281231ba614940728e2b025f0dd406941238692070463f81a701c9043e2f2810f00ff075403f4067827a129c25084a30246019c0bd813b0379019e093813d0022129c251806708ba02ac72180cb069d019e05f813d0022129c25284a3027604c40f3812700ce1184721843d0209019e093818f02ba04bc1a482170382070c24681bf035a377c6d28cdb06e2019c6ee41c380da335c6728ccd03ca011c671861d06e21b540c48ce683830dcc1108c8b03ca323a097c12f1ba608840398c88824704ec09e84a70942128c0e084a3094212942538011027a070c09181f1037e07342c68d78839b049c0c7815d069202fc253806d0b1a31d41108cd08247128c25284a70022128409e81c3039a02fc09181bf1b3635f403681e519a60dcc6c341238262049c25184a5094e0044250813d038602fc0c781d11bda01b40398ced024632720e8c127031e057401a834903de049c05f818f0946)) (q (ReplayFast.packedGroup 6 0x3aa004cd65001200c4029806280133594035808300a200940048087009e108a043c051004a0dbc0048422810735940358083007a0c7a041c36d06e60144012831d01d6108c056866480d7026c01e831f00c70184037805680a7014c1b78031099a002404940538062133400f804f0705002602a8009006211ec0698087010604f4068400980aa002428480651eee03940eb80de80130154029847b00c201ac0048375007a018c1d38087010602dc0688575022d002623d800901a502be05780ba80130024174405385a2014a069c03d074d014e02880d3007a014c20e860d050a1792029c053074a040a069c41d07063ddc5ea8fe2813f08f404f83bd077e350204fc0e11a79026e04f809a80b73c74026c04d00b502c60588d18815f02bc72481e51c4d02be18881eb015d02ee05d8e32818f371476b819319e5030603380408177388400b8e30813f027c0e4809c813f027c0fa818d1cc5027e04f8e6c816b344c68581eb1a3102c605881e5002e3452058cd0d03f63422057ce2503f63882053c1eb03ca3b72050c1fb1d09027e0f28e92813b026c0fd80171cbd026e04d8e6b1cc207dc73b409b81363a440f58eb48137078410c8e9a807f0cfc01f4093828e00fa048c19f007d0236073803e8117055c01f4085860600fa03fc161007d01e6131803e80e33f5c01f406da12600fa035d01b007d01a67c0803e80cf0ffc01f40658bc200fa02fc39b007d0176233803e80b3118c01f405788c200fa02ac45d007d014622d803e8097116401f404788ae00fa022c43f007d010e21d803e8083063c01f402b88ca00fa008c0110056002a018c00709c500b649f803d16c23ddc0168b69151a3c74585803b16ca086c0bc8206805b2d9416390ab012e086c018802d02f208542418eb480630b1c06d80ef02de0dd41b785b90bb203a40a3402b81620232014ce7d1d3e07ac76c401d800e3d62005c00b005224f4181895f027e23641478f1d003a146c4968961003200ac4ab40298062258478e892d0082006488d80288083255c01889611e3a24b40a580a301da0b0c014c029120d00c602082c7001600c4478825712be42ac0228054806302fc16380311236066c021404584aa255a00ec00b067e010c47882c72156046446c8f1d125a0154149908d003a246c11984fd12ad010e00582c72156046446c8f1d125a0154021893d211a246c143895680870b1c855811911b2257c78e892d055202fc11c82248063010c01888d9008a257c11282350081011619f800a80870aa4020cf1d125900c603c871312bd009e01382268053038c05f4027805223b447980310572009a018c03111fa002c2f088fb028609442234027804e41ec4744031804e23a4846800a805b001c23b4029805223ec78e88eb04aa23ca014c0291e3a23aa014c02911d208e401688fd20961c2c7b6804100620b0c07680a304be23ca020c2c902ae002a018c2c902560394204402d858e066a014c0270016055c0408f1d11d60a1c4794027801a020401388fb1e8e1bf435281e911e5009e181800a804737e40f58dee804300d4208401f800e23ba00ec5df1c25005602e81708023086c116815c800f001c09e801102760b92008c0150022001c25384a50942128c00f8e891de6367c00e80270c3a3c5c0108cf706e60dd47578eef027604c470a80911b95008609d8e1500423abc0988dcb098e4052010c3711dde00840988dca803f00540088007027a129c25284a1094604ec00f8041005200b40258df90c3a008c0988f170d0636ac7e080431c3d00b601480410022001c00a80310736128425183d9094a129c09e813b003e04c40228187005a362425b82cd00da18b44ae81c6805b011c016861d1d623c5c08d820f1a8e02f4028404587b235746e781f1059a01b422983e1122d00a60208011000e0054018839b0946128425284a7027a04ec00f8057008a05741a480590c3a3c5c36a802906ea04c41108c7d0312330a02cc04719aa088463d4045800e004409d84a700620e6c02080570a4a0114315861f008e33541ba8da080af129c0df8cdf04420d340918c86808b01040088007002a00c41cd84a309421294253813d0276007c292802906ea3684110834d0246330a014c007094e33c466a80470c3a04c43418cd900523f040218cfa8083001c00880310946128425284a7027a04ec6f78d7f02aa01042928e8b008a0dd467740459bde3a341ec839b008a0f84063404580da114a020c015000e12942518e8d094e35fc0f88def027a1284020401f86e60dc409881ab0316011400f8d5d1b56373c6e681f102aa149450b83e102f5007e02b80590982008400f811d0616084467d40599c323be467c858102363bec107830b1aa9015e315862d0c3e1b5c025804703123682025c1bf21d23872022cdb71bde33bc74581890cbe0082021c46f08e612648098190803f130401080af199500560088007027a129c25284a11c5a394c00a813b1bc500566ba80470c3a1b540988db30312395c1b88375035d004625084a5003e0b8400384a307b200540d884a7002202ac09e91651d9239d47688465087e0b4c13881150246056200fc00700610056003801102763812003c4a309421294008813d0086005422e84a70156007c246813b008a187478b83ff000d01160d9810b02aa379a003c1310276) (ReplayFast.packedGroup 5 0x4cc12581ef0412187431086231e2e17fc305812d1b8a00547e086bd0242003c6a6820b000232c40568183002600bc5ea9135018d005674d84b71b89000e001800585a20052001c02b00460184031804f00aa360c7ce861d00ca350c75185850b16003c0148f1d02ce371c01b85748003006c06b8001011e00d40018005023e01240c18f8680cb3c5c798812d1b7101560998022809f07ac015806305a2025c0118133025a35e402a8db51f3a082c108820f0c3a003c69f8f17096e060c027830d02ca173489a40639a1607ac689405583d612e40ef8d791b6a2214090402380c2037c02a8e0f00c2037c02a802280c300ac04d405f812e021403a4047805601c40084037a1ce2f540c080e9006e01447dc40458186001a020c215077600ac168801f003a439c0258e0a807300ac020402d817a001a015c0c5000d005610a8096800f03ac076826502de001c1688015018204640158fe10bca05fc034402b802a05bc003804305a2017c05985e4802b03ac0768265002a011401c90fa802b436c07580ed02de3c7400382d1043e00440048fc305a20eec0258575005605040728e0300aa0dcc00a402b85a2075c09981da800f436c168803d000e00ac021804700223c740b7857500963b4a015c02d032a00aa016c007019e032c01e82d1012e3c740b780ed0aea012c13682651a4239746ab8eb300fa00b422281eb014a3a3c10184b106bd00b672e8d21027604dc0988e1f03fe368c6e882cd03de083c562400780b200f40038f1d00c1001e02e819500860c2420b803d05a2025c003816f01da05441368089019207b401680150276012c00b402d85a20b3401682011d45001e021830900de00f41688097011a018c04f81eb02c603b40758007027604dc1328fc3002a052407240639e3a00f4030c16f0ae9016e1f8896a80a70dac46a40178132003c73380171d51013e05380a11d01003e04c8ea08013003c06280088097046402d400f9aca013c00480550676004400790bd0a12141c03284ad015603ac1218fdb01963fb40308dfd176a329c0a98080801f03ac008804f0012015419d800f02da12b40ba81110a063d9c2d98137026a032c0308d171cda2ed475f8e3d075a07cc4d7400f801e013c00480550096032c1538fc300c6073c008806b2196014c8f1816f01da0afc033804c80d7032c1be841d067a0b2a031c13b14c205da030c06303d637c40308c9e80c7325c6f3806180e6096a029ce991d8207ac739404f8012012c02a8025009e018426a84d9099a0c740368065002203ac076809506f20afc054807b011601347608d4b1b8602940678e44809f0024025802501f2))) (q (q (ReplayFast.packedGroup 4 0x3c740138939007e0fa400c8f1d007202fc15286fd0d4a002c49b84f3003610dc002802b125e15340114027804e0b2410f823900360a0478e80bf01ee3ddc0168912804f009c1f48019007e3ddc2b4823900360a0405f8911005b03ec33980298bea03f2013c3e9003215a40b780a3047200e4005801b086e001405f84f302d2089413e82550dee009c0d881bb0cb2087481381d9123a0bdc484401b9e3a0b240458039001602fc46982a90052239401f816f07d20bac47180a3003205a400d85690dee11fc46840298592022c78e88d3017e038c03b40239e6a0fc406b8cb5200a32ca00dc0bf0072002c0b487030cee0014164808b047203ec12488cf082a009a002c2c90072022c0028fc317a90016002801b059201140158f1d011600f400c804d0aea085472640058592022c01c80bf1e3a0934003803d014600647e1867d17aa008c0a5800501c62422011c0190592022c0158939009a15d402d8282803708e411d8f1d1229005e26e809c802b01bc0a640138056015a007c16b00a6002a002c92f161603cc4de40038056017c10a802d016a3c740008045015e0b34003811905a200ec49488d501ae02e47bb8167005e00cc5ea8383129244d42b580168003008c0158139015e00b416880970056008c00180b1000a3a6c73b81df03ba) (ReplayFast.packedGroup 3 0xa005c02b00ae00945ea816f06de0dd405680fe800b0b4400880050072002c05f821f001a235400c800f128e465c16b400f803200e40058005043e003446a84370056004405f806f00b21594004821502f23ff40a287090e16152430985f500f2065c07e827b0542245c0f9800f01b90066008800505620332008c2d1000a25240088005034224fa008c011000a08ac49f4011800a251c05f80390016022c46a82d70dfe1a5437e86a5127e00140ce8039001610d405f84f300220082002c0bf000a0ab400d82390ace00f400c8ffd00521c2a00dc2c9043e001478e892f0296028c00340059e3a00147bb8318800b)) (q (ReplayFast.packedGroup 2 0x3b92002c2d10056001400e801f21ce01fa002c2d10056011c03f80050056004c021841f0612005a002c02b1d6a08541f4805e800700ec00240018056015c02c809700161794001836f06da3f7400a800102760102001c0250846000c1d380ad000d000e01580590012015c239847b1f3e0c1c018809106e6) (ReplayFast.packedGroup 1 0x1e802b00022f541638003238e0172001c00300a20012001c00b000300ac00182d1007201fc00380510001001e1688f1d0aea025c025802b042a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25954 : (runProg 6 (evenMask 217) (s25954,get4 s25954 0) p25954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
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
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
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
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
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
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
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
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h64 h68 h76 h79 h80 h84 h103 h106 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u84 (R u76 (R u68 Z175 68) 76) 84)
  have u66 := (R u84 (R u76 (R u68 Z181 68) 76) 84)
  have u72 := (R u84 (R u76 (R u68 Z184 68) 76) 84)
  have u100 := (R u84 (R u76 (R u68 Z187 68) 76) 84)
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s25954 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4467,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1355,(R Z5183 u120 120),Z1355,Z1355⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),Z6496,(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨Z3382,Z7664,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z440 65),Z4619,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1503 29),Z5526,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2515 113),Z6974,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3641,(R Z7753 u64 64),Z3641,Z3641⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4814 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,(R Z5648 u120 120),Z1735,Z1735⟩,⟨Z2780,Z7235,Z2780,Z2780⟩,Z3878⟩,⟨⟨Z1147,Z5088,Z1147,Z1147⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z5797 u106 106),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u60 Z3056 60),Z7531,(R u60 Z3056 60),(R u60 Z3056 60)⟩,(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4512,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1395,Z5437,Z1395,Z1395⟩,⟨(R u109 Z2325 109),(R Z6568 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3491,Z7688,Z3491,Z3491⟩⟩,⟨⟨(R (R Z510 u66 66) u106 106),(R Z4679 u120 120),(R (R Z510 u66 66) u106 106),(R (R Z510 u66 66) u106 106)⟩,⟨(R u93 Z1535 93),(R Z5550 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2549 113),Z7002,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3707,Z7780,Z3707,Z3707⟩⟩,⟨⟨(R Z960 u20 20),(R Z4833 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1819,(R Z5670 u100 100),Z1819,Z1819⟩,⟨Z2841,(R Z7292 u64 64),Z2841,Z2841⟩,(R Z3995 u72 72)⟩,⟨⟨Z1184,Z5110,Z1184,Z1184⟩,⟨(R u109 Z2121 109),(R Z5846 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7563 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4187⟩⟩,⟨⟨⟨Z262,(R Z4539 u120 120),Z262,Z262⟩,⟨(R u76 Z1442 76),(R (R Z5469 u100 100) u120 120),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2363 109),Z6640,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3536,Z7708,Z3536,Z3536⟩⟩,⟨⟨(R u76 Z595 76),(R Z4715 u120 120),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1592 93),(R Z5583 u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2588 49),Z7032,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3759,Z7806,Z3759,Z3759⟩⟩,⟨⟨Z1042,(R Z4853 u72 72),Z1042,Z1042⟩,⟨Z1930,(R Z5703 u120 120),Z1930,Z1930⟩,⟨(R u113 Z2927 113),Z7360,(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R (R Z4024 u72 72) u106 106)⟩,⟨⟨Z1216,Z5133,Z1216,Z1216⟩,⟨Z2199,Z6148,Z2199,Z2199⟩,⟨Z3211,Z7609,Z3211,Z3211⟩,Z4362⟩⟩,⟨⟨⟨(R (R Z325 u15 15) u39 39),(R (R Z4576 u100 100) u120 120),(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨(R u29 Z1478 29),Z5501,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z6700 u64 64),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨Z3585,Z7734,Z3585,Z3585⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z4764 u72 72) u120 120),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R Z1655 u80 80),(R (R Z5610 u100 100) u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2651 u20 20),Z7118,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3828,Z7825,Z3828,Z3828⟩⟩,⟨⟨Z1119,(R Z4875 u72 72),Z1119,Z1119⟩,⟨Z1969,(R Z5732 u106 106),Z1969,Z1969⟩,⟨(R (R Z2998 u106 106) u124 124),Z7502,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩,Z4130⟩,⟨⟨(R u93 Z1287 93),(R Z5155 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2236 u111 111),Z6412,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3306,Z7641,Z3306,Z3306⟩,(R Z4431 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4475 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1359,(R Z5189 u120 120),Z1359,Z1359⟩,⟨(R u45 Z2300 45),Z6512,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3413,Z7670,Z3413,Z3413⟩⟩,⟨⟨(R Z455 u77 77),(R Z4655 u106 106),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1507 29),Z5531,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2519 113),Z6982,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3649,(R Z7762 u64 64),Z3649,Z3649⟩⟩,⟨⟨Z883,(R (R Z4819 u72 72) u106 106),Z883,Z883⟩,⟨(R (R (R Z1760 u66 66) u100 100) u106 106),Z5654,(R (R (R Z1760 u66 66) u100 100) u106 106),(R (R (R Z1760 u66 66) u100 100) u106 106)⟩,⟨(R Z2784 u120 120),Z7248,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3882⟩,⟨⟨Z1155,(R Z5095 u106 106),Z1155,Z1155⟩,⟨Z2043,Z5802,Z2043,Z2043⟩,⟨(R u60 Z3066 60),(R Z7538 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩,Z4167⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4519,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1407,Z5443,Z1407,Z1407⟩,⟨(R u45 Z2331 45),Z6584,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3498,Z7692,Z3498,Z3498⟩⟩,⟨⟨(R Z536 u12 12),Z4691,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1554 29),(R Z5567 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2553 113),Z7011,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3715,Z7785,Z3715,Z3715⟩⟩,⟨⟨(R Z988 u67 67),(R Z4838 u72 72),(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1824,Z5675,Z1824,Z1824⟩,⟨Z2847,(R Z7331 u64 64),Z2847,Z2847⟩,(R Z4002 u72 72)⟩,⟨⟨Z1196,Z5116,Z1196,Z1196⟩,⟨Z2150,Z5855,Z2150,Z2150⟩,⟨(R Z3179 u64 64),Z7576,(R Z3179 u64 64),(R Z3179 u64 64)⟩,Z4326⟩⟩,⟨⟨⟨Z272,Z4548,Z272,Z272⟩,⟨(R u84 Z1450 84),Z5476,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2383 45),(R Z6652 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3545,Z7712,Z3545,Z3545⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z4730,(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1606,Z5593,Z1606,Z1606⟩,⟨(R u113 Z2602 113),Z7050,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3763,(R Z7811 u64 64),Z3763,Z3763⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4858 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,(R (R Z5710 u100 100) u106 106),Z1943,Z1943⟩,⟨Z2946,Z7372,Z2946,Z2946⟩,(R Z4030 u72 72)⟩,⟨⟨(R Z1223 u20 20),(R Z5138 u100 100),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2212,Z6212,Z2212,Z2212⟩,⟨(R Z3235 u64 64),Z7625,(R Z3235 u64 64),(R Z3235 u64 64)⟩,Z4379⟩⟩,⟨⟨⟨(R u16 Z355 16),(R Z4594 u106 106),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u93 Z1486 93),Z5508,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),Z6889,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3595,(R Z7740 u64 64),Z3595,Z3595⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z4800 u72 72),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5621 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2713 113),(R Z7127 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3854,Z7835,Z3854,Z3854⟩⟩,⟨⟨Z1131,(R (R Z4887 u72 72) u106 106),Z1131,Z1131⟩,⟨Z1974,(R Z5737 u106 106),Z1974,Z1974⟩,⟨(R u60 Z3009 60),Z7506,(R u60 Z3009 60),(R u60 Z3009 60)⟩,Z4138⟩,⟨⟨Z1309,Z5160,Z1309,Z1309⟩,⟨(R Z2241 u111 111),Z6440,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3314 u120 120),Z7645,(R Z3314 u120 120),(R Z3314 u120 120)⟩,(R Z4442 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4494,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1369,Z5422,Z1369,Z1369⟩,⟨(R u45 Z2306 45),(R Z6532 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3451,Z7679,Z3451,Z3451⟩⟩,⟨⟨(R Z481 u12 12),(R Z4666 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1527 93),Z5537,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2524 49),Z6987,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3656,Z7769,Z3656,Z3656⟩⟩,⟨⟨(R u84 Z920 84),(R Z4824 u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1765,(R Z5659 u120 120),Z1765,Z1765⟩,⟨Z2809,Z7257,Z2809,Z2809⟩,Z3886⟩,⟨⟨Z1166,Z5100,Z1166,Z1166⟩,⟨Z2047,Z5809,Z2047,Z2047⟩,⟨(R (R u60 Z3073 60) u64 64),Z7542,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4528 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1411,Z5452,Z1411,Z1411⟩,⟨(R u45 Z2335 45),(R Z6600 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3505,Z7698,Z3505,Z3505⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4696 u120 120),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u29 Z1566 29),Z5572,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2557 113),Z7016,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3722,(R Z7795 u64 64),Z3722,Z3722⟩⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),(R Z4843 u72 72),(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨Z1832,(R (R Z5689 u106 106) u120 120),Z1832,Z1832⟩,⟨Z2856,Z7336,Z2856,Z2856⟩,(R Z4007 u72 72)⟩,⟨⟨Z1201,Z5122,Z1201,Z1201⟩,⟨Z2158,(R Z5864 u120 120),Z2158,Z2158⟩,⟨Z3183,Z7586,Z3183,Z3183⟩,Z4334⟩⟩,⟨⟨⟨Z293,(R Z4555 u100 100),Z293,Z293⟩,⟨(R u29 Z1468 29),(R (R Z5490 u106 106) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u16 Z2442 16),Z6668,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3563,Z7725,Z3563,Z3563⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4755 u72 72),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1637,(R Z5598 u100 100),Z1637,Z1637⟩,⟨(R u113 Z2613 113),Z7088,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3799,(R Z7816 u64 64),Z3799,Z3799⟩⟩,⟨⟨Z1096,(R (R (R Z4864 u72 72) u100 100) u120 120),Z1096,Z1096⟩,⟨Z1948,(R Z5715 u100 100),Z1948,Z1948⟩,⟨(R u60 Z2961 60),(R Z7387 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩,(R (R Z4035 u72 72) u120 120)⟩,⟨⟨Z1229,Z5143,Z1229,Z1229⟩,⟨Z2219,(R Z6291 u64 64),Z2219,Z2219⟩,⟨Z3246,(R Z7632 u64 64),Z3246,Z3246⟩,Z4404⟩⟩,⟨⟨⟨Z363,Z4603,Z363,Z363⟩,⟨(R u93 Z1492 93),Z5516,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2507 113),Z6915,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3615,Z7745,Z3615,Z3615⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z4804 u72 72),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5636 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2734,(R Z7144 u64 64),Z2734,Z2734⟩,⟨Z3863,Z7846,Z3863,Z3863⟩⟩,⟨⟨Z1136,(R Z4892 u72 72),Z1136,Z1136⟩,⟨(R u103 Z2009 103),Z5742,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z3046 u124 124),Z7514,(R Z3046 u124 124),(R Z3046 u124 124)⟩,Z4144⟩,⟨⟨Z1322,(R Z5172 u106 106),Z1322,Z1322⟩,⟨(R u60 Z2245 60),Z6460,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3320,Z7652,Z3320,Z3320⟩,Z4450⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4500 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1380,Z5429,Z1380,Z1380⟩,⟨(R u109 Z2315 109),Z6544,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3458,(R Z7684 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z486 76),(R Z4671 u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1531 93),(R (R Z5544 u100 100) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2529 49),Z6994,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3675,Z7774,Z3675,Z3675⟩⟩,⟨⟨Z936,(R (R Z4828 u72 72) u100 100),Z936,Z936⟩,⟨Z1789,(R (R Z5665 u100 100) u106 106),Z1789,Z1789⟩,⟨(R u103 Z2830 103),Z7272,(R u103 Z2830 103),(R u103 Z2830 103)⟩,(R Z3990 u72 72)⟩,⟨⟨Z1172,(R Z5105 u100 100),Z1172,Z1172⟩,⟨(R Z2055 u39 39),Z5816,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7546,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩,Z4182⟩⟩,⟨⟨⟨(R Z244 u77 77),Z4534,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u60 Z1420 60),Z5458,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2339 45),(R Z6628 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3530,(R Z7704 u64 64),Z3530,Z3530⟩⟩,⟨⟨(R u79 Z551 79),Z4706,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5577 u120 120),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u49 Z2578 49),Z7027,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3737,Z7799,Z3737,Z3737⟩⟩,⟨⟨(R u84 (R u68 Z1032 68) 84),(R Z4848 u72 72),(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5696,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2864 u64 64),Z7350,(R Z2864 u64 64),(R Z2864 u64 64)⟩,(R Z4014 u72 72)⟩,⟨⟨Z1209,(R Z5128 u100 100),Z1209,Z1209⟩,⟨Z2162,Z6080,Z2162,Z2162⟩,⟨Z3205,Z7598,Z3205,Z3205⟩,Z4352⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u72 72),(R Z4567 u100 100),(R (R Z299 u66 66) u72 72),(R (R Z299 u66 66) u72 72)⟩,⟨(R u29 Z1473 29),(R Z5495 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2473,Z6684,Z2473,Z2473⟩,⟨Z3572,Z7730,Z3572,Z3572⟩⟩,⟨⟨(R u16 Z684 16),(R Z4759 u72 72),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1647,Z5603,Z1647,Z1647⟩,⟨(R u113 Z2617 113),(R Z7106 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3823,Z7820,Z3823,Z3823⟩⟩,⟨⟨Z1113,(R Z4870 u72 72),Z1113,Z1113⟩,⟨Z1964,Z5720,Z1964,Z1964⟩,⟨(R Z2994 u124 124),Z7489,(R Z2994 u124 124),(R Z2994 u124 124)⟩,(R Z4044 u72 72)⟩,⟨⟨Z1254,(R (R Z5150 u100 100) u106 106),Z1254,Z1254⟩,⟨Z2229,Z6396,Z2229,Z2229⟩,⟨(R Z3263 u111 111),Z7636,(R Z3263 u111 111),(R Z3263 u111 111)⟩,Z4422⟩⟩,⟨⟨⟨(R Z376 u4 4),(R Z4608 u120 120),(R Z376 u4 4),(R Z376 u4 4)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5521,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2511 113),Z6956,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3620,Z7749,Z3620,Z3620⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z4809 u72 72) u120 120),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1712,Z5641,Z1712,Z1712⟩,⟨Z2754,(R Z7169 u64 64),Z2754,Z2754⟩,⟨Z3874,(R Z7850 u64 64),Z3874,Z3874⟩⟩,⟨⟨Z1143,(R Z4897 u72 72),Z1143,Z1143⟩,⟨(R u103 Z2016 103),(R Z5748 u120 120),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z3050 u124 124),Z7524,(R Z3050 u124 124),(R Z3050 u124 124)⟩,(R Z4151 u100 100)⟩,⟨⟨Z1330,Z5178,Z1330,Z1330⟩,⟨(R u60 Z2254 60),Z6488,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3337,(R Z7659 u64 64),Z3337,Z3337⟩,(R Z4455 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4470,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1356,Z5185,Z1356,Z1356⟩,⟨(R u45 Z2297 45),Z6500,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3385,Z7665,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z441 65),(R Z4651 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1504 29),Z5527,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2516 113),Z6975,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3642,Z7757,Z3642,Z3642⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4815 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,(R Z5649 u120 120),Z1736,Z1736⟩,⟨(R Z2781 u120 120),(R Z7237 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3879⟩,⟨⟨Z1148,Z5089,Z1148,Z1148⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z5798 u106 106) u120 120),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u60 Z3060 60),Z7532,(R u60 Z3060 60),(R u60 Z3060 60)⟩,(R Z4163 u106 106)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4515 u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1396,Z5438,Z1396,Z1396⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6572,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3493,Z7689,Z3493,Z3493⟩⟩,⟨⟨Z512,Z4686,Z512,Z512⟩,⟨(R u93 Z1536 93),Z5554,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2550 113),Z7003,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3708,(R Z7781 u64 64),Z3708,Z3708⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4834 u72 72) u120 120),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1820,(R Z5671 u100 100),Z1820,Z1820⟩,⟨Z2843,Z7308,Z2843,Z2843⟩,(R Z3998 u72 72)⟩,⟨⟨Z1190,(R Z5111 u120 120),Z1190,Z1190⟩,⟨(R u109 Z2122 109),(R (R Z5848 u106 106) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7566 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4188⟩⟩,⟨⟨⟨Z263,(R Z4540 u120 120),Z263,Z263⟩,⟨(R u84 Z1444 84),(R Z5471 u100 100),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2364 109),Z6644,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3538,Z7709,Z3538,Z3538⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R Z4716 u120 120),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5586,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2589 49),(R Z7033 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3760,Z7808,Z3760,Z3760⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4854 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1936,(R Z5704 u120 120),Z1936,Z1936⟩,⟨(R u113 Z2928 113),Z7363,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4026 u72 72)⟩,⟨⟨Z1217,(R Z5134 u120 120),Z1217,Z1217⟩,⟨Z2209,Z6164,Z2209,Z2209⟩,⟨(R Z3232 u64 64),Z7610,(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4363⟩⟩,⟨⟨⟨(R u103 (R u79 Z341 79) 103),(R Z4583 u100 100),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨(R u29 Z1483 29),Z5502,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6704,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3589,Z7735,Z3589,Z3589⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z4766 u72 72),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R Z1656 u80 80),(R Z5612 u100 100),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z7119,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,⟨Z3829,(R Z7826 u64 64),Z3829,Z3829⟩⟩,⟨⟨Z1120,(R (R Z4883 u72 72) u106 106),Z1120,Z1120⟩,⟨Z1971,(R Z5733 u106 106),Z1971,Z1971⟩,⟨Z2999,Z7503,Z2999,Z2999⟩,Z4131⟩,⟨⟨(R u93 Z1292 93),(R Z5156 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2237 u111 111),Z6416,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z3311 u120 120) u124 124),(R Z7642 u64 64),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩,(R Z4432 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4476 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1360,Z5418,Z1360,Z1360⟩,⟨(R u45 Z2301 45),Z6520,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3417,Z7671,Z3417,Z3417⟩⟩,⟨⟨Z459,(R Z4656 u106 106),Z459,Z459⟩,⟨(R u29 Z1508 29),(R Z5532 u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2521 113),Z6983,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3651,(R Z7765 u64 64),Z3651,Z3651⟩⟩,⟨⟨(R Z905 u20 20),(R Z4820 u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z5656 u106 106),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R Z2786 u120 120),Z7250,(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3883⟩,⟨⟨Z1158,Z5096,Z1158,Z1158⟩,⟨Z2044,(R Z5803 u120 120),Z2044,Z2044⟩,⟨(R u60 Z3067 60),Z7539,(R u60 Z3067 60),(R u60 Z3067 60)⟩,Z4168⟩⟩,⟨⟨⟨Z194,Z4520,Z194,Z194⟩,⟨Z1408,Z5445,Z1408,Z1408⟩,⟨(R u45 Z2332 45),Z6588,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3500,Z7693,Z3500,Z3500⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z4692,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R u29 Z1555 29),(R (R Z5568 u106 106) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2554 113),Z7012,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3716,(R Z7786 u64 64),Z3716,Z3716⟩⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),(R (R Z4839 u72 72) u100 100),(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨Z1826,(R Z5676 u120 120),Z1826,Z1826⟩,⟨Z2850,Z7332,Z2850,Z2850⟩,(R Z4003 u72 72)⟩,⟨⟨Z1197,(R Z5117 u100 100),Z1197,Z1197⟩,⟨Z2151,Z5856,Z2151,Z2151⟩,⟨(R Z3180 u64 64),(R Z7577 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩,Z4327⟩⟩,⟨⟨⟨Z281,Z4550,Z281,Z281⟩,⟨(R u76 Z1451 76),Z5479,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2385 45),Z6656,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3546,Z7713,Z3546,Z3546⟩⟩,⟨⟨(R u76 (R u68 Z606 68) 76),Z4731,(R u76 (R u68 Z606 68) 76),(R u76 (R u68 Z606 68) 76)⟩,⟨(R u16 Z1612 16),(R Z5594 u120 120),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2603 113),(R Z7067 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3774,Z7812,Z3774,Z3774⟩⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z4861 u72 72) u100 100) u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1945,(R Z5711 u100 100),Z1945,Z1945⟩,⟨(R u60 Z2950 60),Z7375,(R u60 Z2950 60),(R u60 Z2950 60)⟩,(R Z4031 u72 72)⟩,⟨⟨(R Z1226 u20 20),Z5139,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2213,(R Z6232 u64 64),Z2213,Z2213⟩,⟨Z3237,(R Z7626 u64 64),Z3237,Z3237⟩,(R Z4383 u100 100)⟩⟩,⟨⟨⟨Z356,(R Z4595 u106 106),Z356,Z356⟩,⟨(R u93 Z1488 93),Z5510,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2491 49),Z6893,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3596,Z7741,Z3596,Z3596⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R Z4801 u72 72),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5623,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2714 113),Z7130,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3858,(R Z7842 u64 64),Z3858,Z3858⟩⟩,⟨⟨Z1133,(R (R Z4888 u72 72) u106 106),Z1133,Z1133⟩,⟨Z1976,Z5738,Z1976,Z1976⟩,⟨Z3018,Z7509,Z3018,Z3018⟩,Z4139⟩,⟨⟨Z1310,(R Z5161 u120 120),Z1310,Z1310⟩,⟨Z2242,Z6444,Z2242,Z2242⟩,⟨(R (R Z3315 u120 120) u124 124),Z7646,(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩,(R Z4443 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4495,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1370,Z5425,Z1370,Z1370⟩,⟨(R u45 Z2308 45),Z6536,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3452,Z7680,Z3452,Z3452⟩⟩,⟨⟨(R Z482 u12 12),(R Z4667 u106 106),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u93 Z1528 93),(R Z5538 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2525 49),Z6988,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3671,Z7770,Z3671,Z3671⟩⟩,⟨⟨(R u84 Z922 84),(R Z4825 u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1773,Z5661,Z1773,Z1773⟩,⟨(R Z2810 u39 39),Z7258,(R Z2810 u39 39),(R Z2810 u39 39)⟩,(R Z3978 u72 72)⟩,⟨⟨Z1167,Z5101,Z1167,Z1167⟩,⟨Z2048,Z5810,Z2048,Z2048⟩,⟨(R (R u60 Z3074 60) u64 64),Z7543,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩,(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4530,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1413,(R Z5454 u100 100),Z1413,Z1413⟩,⟨(R u45 Z2336 45),Z6608,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3506,Z7699,Z3506,Z3506⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4702,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u29 Z1568 29),(R Z5573 u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2558 113),Z7017,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3724,(R Z7796 u64 64),Z3724,Z3724⟩⟩,⟨⟨(R u84 (R u68 Z1027 68) 84),(R Z4844 u72 72),(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,⟨Z1835,(R Z5691 u106 106),Z1835,Z1835⟩,⟨Z2859,Z7341,Z2859,Z2859⟩,(R Z4008 u72 72)⟩,⟨⟨Z1203,(R Z5123 u120 120),Z1203,Z1203⟩,⟨Z2159,(R Z5865 u120 120),Z2159,Z2159⟩,⟨Z3195,(R Z7587 u64 64),Z3195,Z3195⟩,Z4336⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),(R Z4556 u100 100),(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨(R u29 Z1469 29),(R Z5492 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u16 Z2453 16),(R Z6672 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3564,(R Z7726 u64 64),Z3564,Z3564⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4756 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1639,Z5599,Z1639,Z1639⟩,⟨(R u113 Z2614 113),Z7092,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3813,(R Z7817 u64 64),Z3813,Z3813⟩⟩,⟨⟨Z1107,(R (R Z4866 u72 72) u100 100),Z1107,Z1107⟩,⟨Z1950,(R Z5716 u100 100),Z1950,Z1950⟩,⟨(R u60 Z2962 60),Z7390,(R u60 Z2962 60),(R u60 Z2962 60)⟩,(R (R Z4036 u72 72) u120 120)⟩,⟨⟨(R u84 Z1232 84),(R Z5144 u120 120),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2223,(R Z6292 u64 64),Z2223,Z2223⟩,⟨(R Z3258 u111 111),Z7633,(R Z3258 u111 111),(R Z3258 u111 111)⟩,(R Z4408 u120 120)⟩⟩,⟨⟨⟨(R u16 Z367 16),Z4604,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u93 Z1493 93),(R Z5517 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2508 113),Z6948,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3616,Z7746,Z3616,Z3616⟩⟩,⟨⟨(R u16 Z791 16),(R (R Z4806 u72 72) u106 106),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5637 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2748,Z7152,Z2748,Z2748⟩,⟨Z3866,(R Z7847 u64 64),Z3866,Z3866⟩⟩,⟨⟨Z1137,(R Z4893 u72 72),Z1137,Z1137⟩,⟨(R u103 Z2010 103),(R Z5743 u120 120),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z3047 u124 124),Z7517,(R Z3047 u124 124),(R Z3047 u124 124)⟩,Z4146⟩,⟨⟨Z1323,(R (R Z5174 u106 106) u120 120),Z1323,Z1323⟩,⟨(R u60 Z2248 60),Z6468,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3328,Z7653,Z3328,Z3328⟩,Z4451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4506,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1382,Z5430,Z1382,Z1382⟩,⟨(R u109 Z2316 109),Z6548,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3470,Z7685,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z488 76),Z4675,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1532 93),(R Z5546 u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2530 49),Z6995,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3677,Z7776,Z3677,Z3677⟩⟩,⟨⟨(R Z957 u20 20),(R Z4829 u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1791 u39 39),(R Z5666 u100 100),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2831,Z7285,Z2831,Z2831⟩,(R Z3991 u72 72)⟩,⟨⟨Z1173,Z5106,Z1173,Z1173⟩,⟨(R u103 Z2058 103),(R Z5838 u106 106),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7549,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,Z4183⟩⟩,⟨⟨⟨Z247,Z4535,Z247,Z247⟩,⟨(R u60 Z1426 60),Z5459,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2357 109),Z6629,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3531,Z7705,Z3531,Z3531⟩⟩,⟨⟨(R u79 Z557 79),Z4707,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1583 93),Z5579,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2579 49),Z7028,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3739,Z7800,Z3739,Z3739⟩⟩,⟨⟨(R u84 (R u68 Z1034 68) 84),(R (R Z4849 u72 72) u100 100),(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5698 u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2865 u64 64),Z7351,(R Z2865 u64 64),(R Z2865 u64 64)⟩,(R Z4015 u72 72)⟩,⟨⟨Z1210,Z5129,Z1210,Z1210⟩,⟨Z2189,Z6088,Z2189,Z2189⟩,⟨Z3207,Z7599,Z3207,Z3207⟩,(R Z4354 u120 120)⟩⟩,⟨⟨⟨Z300,(R Z4568 u100 100),Z300,Z300⟩,⟨(R u29 Z1474 29),Z5497,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2475,(R Z6688 u64 64),Z2475,Z2475⟩,⟨Z3575,(R Z7731 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u16 Z686 16),(R (R Z4761 u72 72) u106 106),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1650,(R Z5604 u120 120),Z1650,Z1650⟩,⟨Z2626,Z7107,Z2626,Z2626⟩,⟨Z3825,Z7821,Z3825,Z3825⟩⟩,⟨⟨Z1114,(R Z4871 u72 72),Z1114,Z1114⟩,⟨Z1965,(R Z5721 u120 120),Z1965,Z1965⟩,⟨(R (R Z2995 u106 106) u124 124),Z7493,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩,(R Z4046 u72 72)⟩,⟨⟨(R u29 Z1255 29),(R Z5151 u100 100),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2230,(R Z6400 u64 64),Z2230,Z2230⟩,⟨Z3293,Z7638,Z3293,Z3293⟩,Z4426⟩⟩,⟨⟨⟨Z406,Z4614,Z406,Z406⟩,⟨Z1500,(R Z5522 u100 100),Z1500,Z1500⟩,⟨(R u113 Z2512 113),(R Z6958 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3632,Z7750,Z3632,Z3632⟩⟩,⟨⟨(R u16 (R (R Z799 u12 12) u15 15) 16),(R Z4811 u72 72),(R u16 (R (R Z799 u12 12) u15 15) 16),(R u16 (R (R Z799 u12 12) u15 15) 16)⟩,⟨Z1723,(R Z5643 u120 120),Z1723,Z1723⟩,⟨Z2759,(R Z7172 u64 64),Z2759,Z2759⟩,⟨Z3875,(R Z7851 u64 64),Z3875,Z3875⟩⟩,⟨⟨Z1144,(R (R Z4899 u72 72) u120 120),Z1144,Z1144⟩,⟨(R u103 Z2022 103),(R Z5749 u120 120),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z3051,Z7525,Z3051,Z3051⟩,(R Z4152 u100 100)⟩,⟨⟨Z1343,(R Z5179 u120 120),Z1343,Z1343⟩,⟨(R u60 Z2256 60),(R Z6489 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3339,Z7660,Z3339,Z3339⟩,(R Z4456 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4471,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1357,Z5186,Z1357,Z1357⟩,⟨(R u45 Z2298 45),Z6504,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3392,(R Z7666 u64 64),Z3392,Z3392⟩⟩,⟨⟨(R u65 Z446 65),(R Z4652 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1505 29),(R Z5528 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2517 113),Z6979,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3644,(R Z7758 u64 64),Z3644,Z3644⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4816 u72 72) u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1737,Z5652,Z1737,Z1737⟩,⟨(R Z2782 u120 120),Z7240,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3880⟩,⟨⟨Z1149,Z5090,Z1149,Z1149⟩,⟨Z2030,(R Z5800 u106 106),Z2030,Z2030⟩,⟨(R u60 Z3061 60),Z7533,(R u60 Z3061 60),(R u60 Z3061 60)⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4516 u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1402,(R Z5439 u120 120),Z1402,Z1402⟩,⟨Z2329,Z6576,Z2329,Z2329⟩,⟨Z3495,Z7690,Z3495,Z3495⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4687,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨Z1552,(R Z5555 u120 120),Z1552,Z1552⟩,⟨(R u113 Z2551 113),Z7009,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3710,Z7782,Z3710,Z3710⟩⟩,⟨⟨(R u84 Z969 84),(R Z4836 u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1821,(R Z5673 u106 106),Z1821,Z1821⟩,⟨Z2844,Z7312,Z2844,Z2844⟩,(R Z3999 u72 72)⟩,⟨⟨Z1193,Z5113,Z1193,Z1193⟩,⟨(R u109 Z2128 109),(R Z5852 u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7567,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,Z4315⟩⟩,⟨⟨⟨Z267,Z4546,Z267,Z267⟩,⟨(R u76 Z1445 76),(R Z5474 u106 106),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2365 109),Z6648,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3539,Z7710,Z3539,Z3539⟩⟩,⟨⟨(R u76 (R u68 Z600 68) 76),(R Z4718 u120 120),(R u76 (R u68 Z600 68) 76),(R u76 (R u68 Z600 68) 76)⟩,⟨(R u93 Z1594 93),Z5587,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2590 49),Z7034,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3761,Z7809,Z3761,Z3761⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4855 u72 72) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1937,Z5707,Z1937,Z1937⟩,⟨(R u113 Z2933 113),Z7364,(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4027 u72 72)⟩,⟨⟨Z1221,Z5136,Z1221,Z1221⟩,⟨Z2210,(R Z6168 u64 64),Z2210,Z2210⟩,⟨(R Z3233 u64 64),Z7612,(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4364⟩⟩,⟨⟨⟨(R u103 Z342 103),(R Z4584 u100 100),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1484 93),(R Z5504 u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2485 u80 80) u111 111),(R Z6708 u64 64),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨Z3591,Z7738,Z3591,Z3591⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R Z4767 u72 72),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R Z1657 u80 80),Z5619,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2682 49),Z7121,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3830,(R Z7832 u64 64),Z3830,Z3830⟩⟩,⟨⟨Z1122,(R (R Z4884 u72 72) u106 106),Z1122,Z1122⟩,⟨Z1972,(R (R Z5734 u106 106) u120 120),Z1972,Z1972⟩,⟨(R u60 Z3005 60),Z7504,(R u60 Z3005 60),(R u60 Z3005 60)⟩,Z4134⟩,⟨⟨Z1304,(R Z5158 u106 106),Z1304,Z1304⟩,⟨(R Z2238 u111 111),Z6420,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R Z3312 u120 120) u124 124),Z7643,(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩,Z4434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4487 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1362,Z5419,Z1362,Z1362⟩,⟨(R u45 Z2303 45),Z6524,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3422,(R Z7672 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z478,(R (R Z4658 u106 106) u120 120),Z478,Z478⟩,⟨(R u29 Z1509 29),(R Z5535 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2522,Z6984,Z2522,Z2522⟩,⟨Z3653,(R Z7767 u64 64),Z3653,Z3653⟩⟩,⟨⟨(R Z906 u20 20),(R Z4821 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u106 106),Z5657,(R (R (R Z1762 u66 66) u100 100) u106 106),(R (R (R Z1762 u66 66) u100 100) u106 106)⟩,⟨Z2787,Z7251,Z2787,Z2787⟩,Z3884⟩,⟨⟨Z1160,Z5097,Z1160,Z1160⟩,⟨Z2045,Z5806,Z2045,Z2045⟩,⟨(R u60 Z3068 60),Z7540,(R u60 Z3068 60),(R u60 Z3068 60)⟩,Z4170⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4526 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1409,(R Z5447 u106 106),Z1409,Z1409⟩,⟨(R u45 Z2333 45),Z6592,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3501,(R Z7696 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4694 u120 120),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u29 Z1557 29),(R Z5570 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2555 113),Z7013,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3718,Z7789,Z3718,Z3718⟩⟩,⟨⟨(R u84 (R u68 Z1021 68) 84),(R Z4840 u72 72),(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,⟨Z1829,Z5678,Z1829,Z1829⟩,⟨Z2852,Z7334,Z2852,Z2852⟩,(R Z4004 u72 72)⟩,⟨⟨Z1198,Z5118,Z1198,Z1198⟩,⟨Z2156,(R Z5858 u120 120),Z2156,Z2156⟩,⟨(R Z3181 u64 64),Z7581,(R Z3181 u64 64),(R Z3181 u64 64)⟩,Z4328⟩⟩,⟨⟨⟨Z282,Z4551,Z282,Z282⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5480,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u45 Z2394 45),Z6660,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3547,Z7716,Z3547,Z3547⟩⟩,⟨⟨(R u76 Z607 76),(R Z4753 u72 72),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u16 Z1623 16),Z5596,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2604 113),Z7084,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3793,Z7813,Z3793,Z3793⟩⟩,⟨⟨Z1091,(R (R Z4862 u72 72) u100 100),Z1091,Z1091⟩,⟨Z1946,(R Z5712 u100 100),Z1946,Z1946⟩,⟨(R u60 Z2958 60),Z7377,(R u60 Z2958 60),(R u60 Z2958 60)⟩,(R Z4032 u72 72)⟩,⟨⟨(R Z1227 u20 20),(R Z5141 u106 106),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2215,Z6248,Z2215,Z2215⟩,⟨Z3242,(R Z7629 u64 64),Z3242,Z3242⟩,Z4402⟩⟩,⟨⟨⟨(R u16 Z361 16),Z4599,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u93 Z1489 93),(R Z5514 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2505 49),Z6912,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3613,Z7742,Z3613,Z3613⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R Z4802 u72 72),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5633 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2720 113),Z7134,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3860,Z7844,Z3860,Z3860⟩⟩,⟨⟨Z1134,(R Z4889 u72 72),Z1134,Z1134⟩,⟨(R u103 Z2004 103),(R Z5739 u120 120),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z3044,Z7510,Z3044,Z3044⟩,Z4142⟩,⟨⟨Z1315,Z5163,Z1315,Z1315⟩,⟨Z2243,(R Z6448 u64 64),Z2243,Z2243⟩,⟨(R (R Z3316 u120 120) u124 124),Z7649,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩,(R Z4444 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4496,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1374,Z5426,Z1374,Z1374⟩,⟨(R u45 Z2312 45),Z6541,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3455,(R Z7681 u64 64),Z3455,Z3455⟩⟩,⟨⟨(R Z483 u12 12),(R Z4668 u106 106),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1529 93),Z5540,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2526 49),Z6992,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3672,Z7771,Z3672,Z3672⟩⟩,⟨⟨Z927,(R Z4826 u72 72),Z927,Z927⟩,⟨Z1774,Z5662,Z1774,Z1774⟩,⟨(R u103 Z2827 103),Z7259,(R u103 Z2827 103),(R u103 Z2827 103)⟩,(R Z3979 u72 72)⟩,⟨⟨Z1170,Z5103,Z1170,Z1170⟩,⟨Z2049,(R Z5812 u120 120),Z2049,Z2049⟩,⟨(R (R u60 Z3075 60) u64 64),Z7544,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩,(R Z4175 u120 120)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4531,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1414,Z5455,Z1414,Z1414⟩,⟨(R u45 Z2337 45),Z6616,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3527,Z7702,Z3527,Z3527⟩⟩,⟨⟨(R u76 Z548 76),Z4703,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1580 93),Z5575,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2575,Z7019,Z2575,Z2575⟩,⟨Z3733,Z7797,Z3733,Z3733⟩⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),(R (R Z4845 u72 72) u120 120),(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨Z1839,Z5693,Z1839,Z1839⟩,⟨(R Z2861 u64 64),Z7344,(R Z2861 u64 64),(R Z2861 u64 64)⟩,(R (R Z4011 u72 72) u100 100)⟩,⟨⟨Z1204,Z5125,Z1204,Z1204⟩,⟨Z2160,Z5868,Z2160,Z2160⟩,⟨Z3196,Z7590,Z3196,Z3196⟩,Z4350⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),(R (R Z4563 u100 100) u106 106),(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨(R u29 Z1470 29),(R Z5493 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2456 u64 64),Z6676,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3566,Z7727,Z3566,Z3566⟩⟩,⟨⟨Z671,(R Z4757 u72 72),Z671,Z671⟩,⟨Z1641,(R Z5601 u106 106),Z1641,Z1641⟩,⟨(R u113 Z2615 113),(R Z7094 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3818,Z7818,Z3818,Z3818⟩⟩,⟨⟨Z1108,(R (R Z4867 u72 72) u100 100),Z1108,Z1108⟩,⟨Z1962,(R Z5718 u106 106),Z1962,Z1962⟩,⟨Z2965,(R Z7394 u64 64),Z2965,Z2965⟩,(R Z4042 u72 72)⟩,⟨⟨(R u84 Z1238 84),Z5146,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2224,Z6372,Z2224,Z2224⟩,⟨(R Z3260 u111 111),Z7634,(R Z3260 u111 111),(R Z3260 u111 111)⟩,Z4414⟩⟩,⟨⟨⟨(R u16 Z368 16),(R Z4606 u120 120),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u93 Z1495 93),Z5519,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2509 113),Z6952,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3617,(R Z7747 u64 64),Z3617,Z3617⟩⟩,⟨⟨(R u16 Z792 16),(R Z4807 u72 72),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5638,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2749,Z7165,Z2749,Z2749⟩,⟨Z3868,(R Z7848 u64 64),Z3868,Z3868⟩⟩,⟨⟨Z1140,(R (R Z4894 u72 72) u120 120),Z1140,Z1140⟩,⟨(R u103 Z2013 103),Z5745,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z3048 u124 124),(R Z7521 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩,Z4147⟩,⟨⟨Z1327,(R Z5176 u106 106),Z1327,Z1327⟩,⟨(R u60 Z2250 60),Z6472,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3333,Z7654,Z3333,Z3333⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4507,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1383,Z5432,Z1383,Z1383⟩,⟨(R u109 Z2322 109),Z6556,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3488,(R Z7686 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z491,Z4676,Z491,Z491⟩,⟨(R u93 Z1533 93),(R (R Z5547 u100 100) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2531 49),Z6998,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3679,Z7778,Z3679,Z3679⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4831 u72 72) u106 106),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u103 Z1808 103),(R Z5667 u100 100),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u103 Z2833 103),Z7290,(R u103 Z2833 103),(R u103 Z2833 103)⟩,(R Z3992 u72 72)⟩,⟨⟨Z1180,(R Z5108 u106 106),Z1180,Z1180⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R Z5843 u106 106) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7559,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,Z4184⟩⟩,⟨⟨⟨Z251,Z4536,Z251,Z251⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z5460 u120 120),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 Z2358 109),Z6631,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3533,Z7706,Z3533,Z3533⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4708,(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨(R u93 Z1590 93),Z5580,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2586 49),Z7029,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3756,Z7801,Z3756,Z3756⟩⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),(R Z4850 u72 72),(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5700,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2866 u64 64),Z7353,(R Z2866 u64 64),(R Z2866 u64 64)⟩,(R (R Z4022 u72 72) u106 106)⟩,⟨⟨Z1211,(R Z5131 u106 106),Z1211,Z1211⟩,⟨Z2197,(R Z6100 u64 64),Z2197,Z2197⟩,⟨Z3208,(R Z7604 u64 64),Z3208,Z3208⟩,(R Z4355 u120 120)⟩⟩,⟨⟨⟨(R Z321 u15 15),(R Z4572 u100 100),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u29 Z1475 29),Z5498,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2478,Z6692,Z2478,Z2478⟩,⟨Z3579,(R Z7732 u64 64),Z3579,Z3579⟩⟩,⟨⟨Z696,(R Z4762 u72 72),Z696,Z696⟩,⟨(R Z1653 u80 80),Z5606,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2628,Z7110,Z2628,Z2628⟩,⟨Z3826,(R Z7822 u64 64),Z3826,Z3826⟩⟩,⟨⟨Z1116,(R (R Z4872 u72 72) u120 120),Z1116,Z1116⟩,⟨Z1966,Z5723,Z1966,Z1966⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7500 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩,(R Z4047 u72 72)⟩,⟨⟨(R u93 Z1281 93),(R Z5152 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2231,Z6404,Z2231,Z2231⟩,⟨Z3294,Z7639,Z3294,Z3294⟩,Z4427⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4615,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1501 29),Z5523,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2513 113),(R Z6970 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3633,Z7751,Z3633,Z3633⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4812 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1725,Z5645,Z1725,Z1725⟩,⟨Z2769,Z7203,Z2769,Z2769⟩,⟨Z3876,(R Z7852 u64 64),Z3876,Z3876⟩⟩,⟨⟨Z1145,(R (R Z4900 u72 72) u120 120),Z1145,Z1145⟩,⟨(R (R u103 Z2024 103) u111 111),Z5752,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u60 Z3054 60),Z7528,(R u60 Z3054 60),(R u60 Z3054 60)⟩,Z4154⟩,⟨⟨Z1353,Z5181,Z1353,Z1353⟩,⟨(R u60 Z2259 60),(R Z6491 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3372,Z7661,Z3372,Z3372⟩,Z4462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4472,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1358,(R Z5188 u120 120),Z1358,Z1358⟩,⟨(R u45 Z2299 45),Z6508,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3399,Z7667,Z3399,Z3399⟩⟩,⟨⟨(R u65 Z447 65),(R Z4654 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1506 29),Z5530,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2518 113),(R Z6981 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3647,Z7761,Z3647,Z3647⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4817 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5653 u100 100),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R Z2783 u120 120),Z7245,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3881⟩,⟨⟨Z1154,Z5091,Z1154,Z1154⟩,⟨Z2042,(R Z5801 u106 106),Z2042,Z2042⟩,⟨(R u60 Z3062 60),Z7536,(R u60 Z3062 60),(R u60 Z3062 60)⟩,Z4166⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4518,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1406,Z5441,Z1406,Z1406⟩,⟨(R u45 Z2330 45),Z6580,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3496,Z7691,Z3496,Z3496⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4690,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨Z1553,Z5557,Z1553,Z1553⟩,⟨(R u113 Z2552 113),Z7010,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3712,Z7784,Z3712,Z3712⟩⟩,⟨⟨(R u84 Z971 84),(R Z4837 u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1823,Z5674,Z1823,Z1823⟩,⟨Z2846,Z7320,Z2846,Z2846⟩,(R Z4000 u72 72)⟩,⟨⟨Z1195,Z5114,Z1195,Z1195⟩,⟨(R Z2133 u106 106),(R Z5853 u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3158,Z7570,Z3158,Z3158⟩,Z4318⟩⟩,⟨⟨⟨Z270,Z4547,Z270,Z270⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5475,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R Z2381 u106 106),(R Z6651 u64 64),(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z3540,(R Z7711 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u76 Z601 76),(R Z4719 u120 120),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5591 u106 106),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2591 49),(R Z7035 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3762,Z7810,Z3762,Z3762⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4857 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1940,(R Z5708 u100 100),Z1940,Z1940⟩,⟨(R u113 Z2934 113),(R Z7369 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4028 u72 72)⟩,⟨⟨(R Z1222 u20 20),Z5137,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2211,Z6184,Z2211,Z2211⟩,⟨(R Z3234 u64 64),Z7616,(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4378⟩⟩,⟨⟨⟨(R u103 (R u79 Z346 79) 103),(R Z4587 u100 100),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u93 Z1485 93),(R Z5505 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2486 u80 80) u111 111),(R Z6712 u64 64),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨Z3594,Z7739,Z3594,Z3594⟩⟩,⟨⟨(R Z722 u77 77),(R Z4799 u72 72),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R Z1658 u80 80),Z5620,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2708 113),Z7124,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3831,Z7834,Z3831,Z3831⟩⟩,⟨⟨Z1124,(R (R (R Z4885 u72 72) u106 106) u120 120),Z1124,Z1124⟩,⟨Z1973,(R Z5736 u106 106),Z1973,Z1973⟩,⟨(R u60 Z3006 60),Z7505,(R u60 Z3006 60),(R u60 Z3006 60)⟩,Z4135⟩,⟨⟨Z1307,Z5159,Z1307,Z1307⟩,⟨(R Z2240 u111 111),Z6428,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3313 u124 124),Z7644,(R Z3313 u124 124),(R Z3313 u124 124)⟩,Z4435⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4492,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1368,Z5420,Z1368,Z1368⟩,⟨(R u45 Z2305 45),Z6528,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3427,(R Z7677 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4659 u106 106) u120 120),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u29 Z1510 29),Z5536,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2523 49),Z6985,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3654,(R Z7768 u64 64),Z3654,Z3654⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4822 u72 72) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1763 u66 66) u106 106),Z5658,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨Z2796,Z7255,Z2796,Z2796⟩,Z3885⟩,⟨⟨Z1161,(R Z5098 u120 120),Z1161,Z1161⟩,⟨Z2046,(R Z5807 u120 120),Z2046,Z2046⟩,⟨(R u60 Z3072 60),Z7541,(R u60 Z3072 60),(R u60 Z3072 60)⟩,Z4171⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4527 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1410,Z5449,Z1410,Z1410⟩,⟨(R u45 Z2334 45),Z6596,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3503,Z7697,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z542 76),(R Z4695 u120 120),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1564 29),(R Z5571 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2556 113),(R Z7015 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3719,(R Z7790 u64 64),Z3719,Z3719⟩⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),(R (R Z4842 u72 72) u106 106),(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨Z1830,Z5679,Z1830,Z1830⟩,⟨Z2853,Z7335,Z2853,Z2853⟩,(R Z4006 u72 72)⟩,⟨⟨Z1199,(R Z5120 u106 106),Z1199,Z1199⟩,⟨Z2157,Z5862,Z2157,Z2157⟩,⟨(R Z3182 u64 64),Z7585,(R Z3182 u64 64),(R Z3182 u64 64)⟩,(R Z4331 u100 100)⟩⟩,⟨⟨⟨Z283,Z4552,Z283,Z283⟩,⟨(R u84 (R u76 Z1456 76) 84),(R Z5489 u106 106),(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨Z2435,Z6664,Z2435,Z2435⟩,⟨Z3550,Z7724,Z3550,Z3550⟩⟩,⟨⟨(R u76 (R u68 Z611 68) 76),(R Z4754 u72 72),(R u76 (R u68 Z611 68) 76),(R u76 (R u68 Z611 68) 76)⟩,⟨(R Z1628 u64 64),Z5597,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2612 113),Z7087,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3794,Z7815,Z3794,Z3794⟩⟩,⟨⟨Z1095,(R (R Z4863 u72 72) u100 100),Z1095,Z1095⟩,⟨Z1947,(R (R Z5713 u100 100) u120 120),Z1947,Z1947⟩,⟨(R u60 Z2959 60),Z7386,(R u60 Z2959 60),(R u60 Z2959 60)⟩,(R (R Z4034 u72 72) u120 120)⟩,⟨⟨(R u84 Z1228 84),Z5142,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2217,Z6272,Z2217,Z2217⟩,⟨Z3244,(R Z7631 u64 64),Z3244,Z3244⟩,Z4403⟩⟩,⟨⟨⟨(R u16 Z362 16),Z4602,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u93 Z1490 93),Z5515,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2506 113),Z6914,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3614,Z7743,Z3614,Z3614⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R Z4803 u72 72) u100 100),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5634 u106 106) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2726 113),(R Z7136 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3861,(R Z7845 u64 64),Z3861,Z3861⟩⟩,⟨⟨Z1135,(R (R Z4890 u72 72) u120 120),Z1135,Z1135⟩,⟨(R u103 Z2007 103),Z5741,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z3045,(R Z7511 u64 64),Z3045,Z3045⟩,Z4143⟩,⟨⟨Z1321,Z5164,Z1321,Z1321⟩,⟨Z2244,Z6452,Z2244,Z2244⟩,⟨Z3319,(R Z7651 u64 64),Z3319,Z3319⟩,Z4447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4498 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1375,(R Z5427 u120 120),Z1375,Z1375⟩,⟨(R u109 Z2314 109),Z6543,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3456,Z7683,Z3456,Z3456⟩⟩,⟨⟨(R Z485 u12 12),(R Z4670 u106 106),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u93 Z1530 93),Z5541,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2528 49),Z6993,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3674,Z7773,Z3674,Z3674⟩⟩,⟨⟨(R Z934 u66 66),(R Z4827 u72 72),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R Z1788 u39 39),(R Z5663 u100 100),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2828,Z7266,Z2828,Z2828⟩,(R Z3980 u72 72)⟩,⟨⟨Z1171,Z5104,Z1171,Z1171⟩,⟨Z2050,(R Z5813 u120 120),Z2050,Z2050⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7545 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩,(R Z4176 u120 120)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4532,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u60 Z1417 60),(R Z5457 u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2338 45),Z6624,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3528,Z7703,Z3528,Z3528⟩⟩,⟨⟨(R u79 Z550 79),Z4704,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1581 93),Z5576,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2576 49),Z7020,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3735,Z7798,Z3735,Z3735⟩⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),(R Z4847 u72 72),(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨Z1871,(R Z5694 u120 120),Z1871,Z1871⟩,⟨(R Z2862 u64 64),Z7346,(R Z2862 u64 64),(R Z2862 u64 64)⟩,(R (R Z4012 u72 72) u100 100)⟩,⟨⟨Z1205,Z5127,Z1205,Z1205⟩,⟨Z2161,(R Z5871 u120 120),Z2161,Z2161⟩,⟨Z3198,(R Z7596 u64 64),Z3198,Z3198⟩,Z4351⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),(R (R Z4564 u100 100) u106 106),(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨(R u29 Z1471 29),Z5494,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2472,Z6680,Z2472,Z2472⟩,⟨Z3570,(R Z7729 u64 64),Z3570,Z3570⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4758 u72 72) u100 100),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1643,Z5602,Z1643,Z1643⟩,⟨(R u113 Z2616 113),Z7096,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3821,Z7819,Z3821,Z3821⟩⟩,⟨⟨Z1111,(R (R Z4869 u72 72) u106 106),Z1111,Z1111⟩,⟨Z1963,Z5719,Z1963,Z1963⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z7397 u64 64),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩,(R Z4043 u72 72)⟩,⟨⟨(R (R Z1251 u72 72) u120 120),Z5147,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2225,Z6380,Z2225,Z2225⟩,⟨(R Z3261 u111 111),Z7635,(R Z3261 u111 111),(R Z3261 u111 111)⟩,Z4415⟩⟩,⟨⟨⟨(R u16 Z373 16),(R Z4607 u120 120),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u93 Z1497 93),Z5520,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),Z6955,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3619,Z7748,Z3619,Z3619⟩⟩,⟨⟨(R u16 Z793 16),(R Z4808 u72 72),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5639 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2750,(R Z7166 u64 64),Z2750,Z2750⟩,⟨Z3873,Z7849,Z3873,Z3873⟩⟩,⟨⟨Z1142,(R Z4896 u72 72),Z1142,Z1142⟩,⟨(R u103 Z2015 103),Z5746,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z3049 u124 124),Z7523,(R Z3049 u124 124),(R Z3049 u124 124)⟩,Z4148⟩,⟨⟨Z1329,(R Z5177 u106 106),Z1329,Z1329⟩,⟨Z2253,Z6484,Z2253,Z2253⟩,⟨Z3335,Z7658,Z3335,Z3335⟩,(R Z4454 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4510,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1390,Z5434,Z1390,Z1390⟩,⟨(R u109 Z2323 109),Z6564,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3489,(R Z7687 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z497 76),(R Z4678 u120 120),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1534 93),(R Z5549 u100 100),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2532 49),Z7001,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3694,Z7779,Z3694,Z3694⟩⟩,⟨⟨(R Z959 u20 20),(R Z4832 u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5668 u100 100) u120 120),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R Z2835 u120 120),(R Z7291 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R Z3994 u72 72)⟩,⟨⟨Z1183,Z5109,Z1183,Z1183⟩,⟨(R u45 Z2084 45),(R Z5845 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7560 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,Z4186⟩⟩,⟨⟨⟨Z261,(R Z4538 u120 120),Z261,Z261⟩,⟨(R u84 Z1441 84),Z5463,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2359 109),Z6632,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3534,Z7707,Z3534,Z3534⟩⟩,⟨⟨(R u76 Z594 76),(R Z4714 u120 120),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5582 u120 120),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2587 49),(R Z7030 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3758,Z7805,Z3758,Z3758⟩⟩,⟨⟨(R u84 Z1037 84),(R (R Z4852 u72 72) u106 106),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1924,Z5701,Z1924,Z1924⟩,⟨(R u113 Z2921 113),Z7355,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4023 u72 72) u106 106)⟩,⟨⟨Z1215,Z5132,Z1215,Z1215⟩,⟨Z2198,Z6128,Z2198,Z2198⟩,⟨Z3209,Z7607,Z3209,Z3209⟩,(R Z4356 u120 120)⟩⟩,⟨⟨⟨(R Z323 u39 39),(R (R Z4575 u100 100) u120 120),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1477 29),(R Z5499 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2482 u111 111),Z6696,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨Z3581,Z7733,Z3581,Z3581⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R Z4763 u72 72),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1654,Z5607,Z1654,Z1654⟩,⟨(R u60 Z2645 60),(R Z7117 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3827,Z7824,Z3827,Z3827⟩⟩,⟨⟨Z1117,(R Z4874 u72 72),Z1117,Z1117⟩,⟨Z1967,Z5724,Z1967,Z1967⟩,⟨(R Z2997 u106 106),Z7501,(R Z2997 u106 106),(R Z2997 u106 106)⟩,(R Z4048 u72 72)⟩,⟨⟨(R u93 Z1286 93),(R (R Z5153 u100 100) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2235,Z6408,Z2235,Z2235⟩,⟨Z3300,Z7640,Z3300,Z3300⟩,Z4428⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4616,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1502 29),(R Z5525 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2514 113),Z6971,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3639,Z7752,Z3639,Z3639⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4813 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1733,Z5646,Z1733,Z1733⟩,⟨Z2778,Z7207,Z2778,Z2778⟩,Z3877⟩,⟨⟨Z1146,(R Z4903 u72 72),Z1146,Z1146⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z5774 u100 100),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u60 Z3055 60),(R Z7530 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩,Z4155⟩,⟨⟨Z1354,Z5182,Z1354,Z1354⟩,⟨(R u76 Z2275 76),(R Z6492 u64 64),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3375,Z7662,Z3375,Z3375⟩,Z4464⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25954 ok25954)
