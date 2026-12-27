import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s26044 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080956280485314600) (lf 57349) (lf 57349)) (node (lf 12282405043) (lf 7822203208151649861676) (lf 12282405043) (lf 12282405043)) (node (lf 1007709) (lf 140749300662284) (lf 1007709) (lf 1007709)) (lf 136905775440055)) (node (node (lf 909820592747806859) (lf 116561319460928) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1548459) (lf 7822239238048180518958) (lf 1548459) (lf 1548459)) (node (lf 16443613413) (lf 1071965570347876374) (lf 16443613413) (lf 16443613413)) (lf 3350935)) (node (node (lf 88255274414894044026257412) (lf 783720896249823248) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 40136939708425) (lf 900819985864589366) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792478765) (lf 891820483057057848) (lf 68726792478765) (lf 68726792478765)) (lf 3391803)) (node (node (lf 15772016811) (lf 1080981565829988368) (lf 15772016811) (lf 15772016811)) (node (lf 130855441318030) (lf 954875277631717452) (lf 130855441318030) (lf 130855441318030)) (lf 141303419347177) (lf 3285391))) (node (node (node (lf 1597575) (lf 819750800632234030) (lf 1597575) (lf 1597575)) (node (lf 134702322573477) (lf 819749694476828716) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389369933) (lf 7674584203072756809742) (lf 8389369933) (lf 8389369933)) (lf 1693419988130267192)) (node (node (lf 3154239499) (lf 1135017068199903304) (lf 3154239499) (lf 3154239499)) (node (lf 16980091053) (lf 7822338317239982850094) (lf 16980091053) (lf 16980091053)) (node (lf 7986798631) (lf 882795691481956388) (lf 7986798631) (lf 7986798631)) (lf 3457297)) (node (node (lf 88859811120682653817520134) (lf 954858784151683088) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399365) (lf 8855392018564662329398) (lf 14027399365) (lf 14027399365)) (node (lf 132507057823917) (lf 1099009158747635768) (lf 132507057823917) (lf 132507057823917)) (lf 3342661)) (node (node (lf 97318390243469) (lf 6641611585233067819048) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178579145) (lf 1080980466318442580) (lf 132505178579145) (lf 132505178579145)) (lf 7986913395) (lf 3219847))) (node (node (node (lf 13221601413) (lf 819754099167117364) (lf 13221601413) (lf 13221601413)) (node (lf 65424633159703) (lf 9150485875051465343020) (lf 65424633159703) (lf 65424633159703)) (node (lf 942181) (lf 1153051256509267982) (lf 942181) (lf 942181)) (lf 14020088513050675347548)) (node (node (lf 46732801122309) (lf 116561319559252) (lf 46732801122309) (lf 46732801122309)) (node (lf 1630403) (lf 1135002771931267118) (lf 1630403) (lf 1630403)) (node (lf 66528037642313) (lf 1044931881714122790) (lf 66528037642313) (lf 66528037642313)) (lf 3473695)) (node (node (lf 1384489) (lf 954863182198259728) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114947140) (lf 1135017065582231616) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1648379043718709350) (lf 3391829)) (node (node (lf 1360147563759878182) (lf 8855256902879259574312) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 12544200348022960848916) (lf 96766552817672) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 66528305913909) (lf 100059182293008))) (node (node (node (lf 22541129293831) (lf 100060054945846) (lf 22541129293831) (lf 22541129293831)) (node (lf 66524279136309) (lf 1080958476085887020) (lf 66524279136309) (lf 66524279136309)) (node (lf 8929278100447367282850) (lf 936838887815544854) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 140753999085758)) (node (node (lf 19193315342) (lf 136350381572192) (lf 19193315342) (lf 19193315342)) (node (lf 8412670170696942895236) (lf 1116991671687970868) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789159081) (lf 130853695766584) (lf 132506789159081) (lf 132506789159081)) (lf 3391789)) (node (node (lf 128104984289447) (lf 109957605818384) (lf 128104984289447) (lf 128104984289447)) (node (lf 8707854107422429315212) (lf 131948912312384) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1958119) (lf 3490145)) (node (node (lf 8781505959783715618958) (lf 9150503887250951602216) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16577650887) (lf 11811618824) (lf 16577650887) (lf 16577650887)) (lf 9298276040563618513076) (lf 6442999824)))) (node (node (node (node (lf 286727) (lf 900814488306475052) (lf 286727) (lf 286727)) (node (lf 16308953267) (lf 9150368781461153497132) (lf 16308953267) (lf 16308953267)) (node (lf 680011) (lf 747675606019391502) (lf 680011) (lf 680011)) (lf 16577781943)) (node (node (lf 42334217707533) (lf 10939531328) (lf 42334217707533) (lf 42334217707533)) (node (lf 104466222563498) (lf 9150404811357684154414) (lf 104466222563498) (lf 104466222563498)) (node (lf 16443547813) (lf 1044949469739221014) (lf 16443547813) (lf 16443547813)) (lf 3514795)) (node (node (lf 125906229469349) (lf 900814488306286608) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874309) (lf 1080963973643763766) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930637) (lf 140750642249784) (lf 68727060930637) (lf 68727060930637)) (lf 3375425)) (node (node (lf 59926403964965) (lf 136347495694352) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388905489) (lf 963882476886474828) (lf 44535388905489) (lf 44535388905489)) (lf 141303419347121) (lf 3457393))) (node (node (node (lf 1335443) (lf 918829992434565166) (lf 1335443) (lf 1335443)) (node (lf 134153036538034) (lf 8855256905078282829868) (lf 134153036538034) (lf 134153036538034)) (node (lf 16980353229) (lf 7674593210272011567118) (lf 16980353229) (lf 16980353229)) (lf 141303956300009)) (node (node (lf 11745222791) (lf 112161125564492) (lf 11745222791) (lf 11745222791)) (node (lf 1564847) (lf 9150503890549486485550) (lf 1564847) (lf 1564847)) (node (lf 15638257863) (lf 140748494667812) (lf 15638257863) (lf 15638257863)) (lf 3195157)) (node (node (lf 100616656707719) (lf 1135002771930857488) (lf 100616656707719) (lf 100616656707719)) (node (lf 7181279307) (lf 1080963973644025910) (lf 7181279307) (lf 7181279307)) (node (lf 139104127590605) (lf 1153030369411907652) (lf 139104127590605) (lf 139104127590605)) (lf 3293511)) (node (node (lf 130303739076749) (lf 7822203205952626606120) (lf 130303739076749) (lf 130303739076749)) (node (lf 7718215763) (lf 1117010363385905238) (lf 7718215763) (lf 7718215763)) (lf 16443662547) (lf 3441021))) (node (node (node (lf 1543577607) (lf 918833290969448500) (lf 1543577607) (lf 1543577607)) (node (lf 11437512781245968597014) (lf 918828888426643500) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1925349) (lf 936838887815544852) (lf 1925349) (lf 1925349)) (lf 114852565098911132447113276)) (node (node (lf 10182981059645083369476) (lf 1135023667417153620) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 46734412161093) (lf 819754092523339828) (lf 46734412161093) (lf 46734412161093)) (node (lf 108807456308923179341512744) (lf 1044926379994841126) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3195173)) (node (node (lf 31338833174537) (lf 1116992771199516688) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939107644646129676) (lf 1080976068271767616) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1648378493627318318) (lf 3408215)) (node (node (lf 97318524510351) (lf 954855485616947240) (lf 97318524510351) (lf 97318524510351)) (node (lf 16443416773) (lf 108856348950536) (lf 16443416773) (lf 16443416773)) (lf 139104664576213) (lf 10939269136))) (node (node (node (lf 9740061023700435124228) (lf 100066497658934) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 35737953542185) (lf 9298276000423524368428) (lf 35737953542185) (lf 35737953542185)) (node (lf 7047258181) (lf 107763951239190) (lf 7047258181) (lf 7047258181)) (lf 17249050873)) (node (node (lf 303139) (lf 138549404860512) (lf 303139) (lf 303139)) (node (lf 12027664485213765386246) (lf 9150485879449511854132) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9150634525732254580904) (lf 891820490170613828) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408175)) (node (node (lf 127554691580068) (lf 954875276826345488) (lf 127554691580068) (lf 127554691580068)) (node (lf 14027415695) (lf 1135039055815114816) (lf 14027415695) (lf 14027415695)) (lf 62129856946281) (lf 3228003)) (node (node (lf 132503030849705) (lf 9150539916047970631720) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711868629) (lf 17181310984) (lf 16711868629) (lf 16711868629)) (lf 9298276040562678857908) (lf 136347495194640)))) (node (node (node (node (lf 1106053) (lf 94564442988588) (lf 1106053) (lf 1106053)) (node (lf 29140480991253) (lf 7379508371979579588652) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728715) (lf 891790796242731022) (lf 1728715) (lf 1728715)) (lf 2039929)) (node (node (lf 11610988677) (lf 131952334995520) (lf 11610988677) (lf 11610988677)) (node (lf 8389140541) (lf 954858784151830574) (lf 8389140541) (lf 8389140541)) (node (lf 7449944167) (lf 7674593222366639472676) (lf 7449944167) (lf 7449944167)) (lf 3211529)) (node (node (lf 8412526040113757855906) (lf 94564442800144) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12101532530700077023300) (lf 8855337975369133785142) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 110016824881924623630630988) (lf 1044949469739221048) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3506497)) (node (node (lf 11068532857727317475340) (lf 1135043453861691408) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 62128917192777) (lf 1080976068271931468) (lf 62128917192777) (lf 62128917192777)) (lf 132506789224625) (lf 3506547))) (node (node (node (lf 1409359877) (lf 95663954616366) (lf 1409359877) (lf 1409359877)) (node (lf 1499191) (lf 918828887084367916) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 1044931880103510030) (lf 794719) (lf 794719)) (lf 17249018101)) (node (node (lf 1224988445433233416) (lf 1080976068271767619) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 21475369020) (lf 9150539919346505515054) (lf 21475369020) (lf 21475369020)) (node (lf 16577781959) (lf 8707800041680603316260) (lf 16577781959) (lf 16577781959)) (lf 3162391)) (node (node (lf 127005875364007) (lf 954862082686615568) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772262603) (lf 9298239977124063477814) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007368016167084) (lf 1153035867104346182) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3375437)) (node (node (lf 8707709976289488486540) (lf 9297942731852075089960) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916691) (lf 1135039055815114848) (lf 14295916691) (lf 14295916691)) (lf 16309182643) (lf 3383707))) (node (node (node (lf 4764852231) (lf 963869282075697204) (lf 4764852231) (lf 4764852231)) (node (lf 104465887019174) (lf 954857685445673004) (lf 104465887019174) (lf 104465887019174)) (node (lf 1925351) (lf 134148203675668) (lf 1925351) (lf 1925351)) (lf 1153060609204125884)) (node (node (lf 3691175943) (lf 117660831187030) (lf 3691175943) (lf 3691175943)) (node (lf 97926681115941660810297348) (lf 8855256909476329340980) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835915945) (lf 140748628885542) (lf 136904835915945) (lf 136904835915945)) (lf 3211559)) (node (node (lf 57728185999397) (lf 116553870213136) (lf 57728185999397) (lf 57728185999397)) (node (lf 121510062301381) (lf 116554675683392) (lf 121510062301381) (lf 121510062301381)) (lf 16175194343) (lf 3391835)) (node (node (lf 105015240155279) (lf 1134999473396121640) (lf 105015240155279) (lf 105015240155279)) (node (lf 65427317907479) (lf 936838887815544840) (lf 65427317907479) (lf 65427317907479)) (lf 139104933028021) (lf 112155286855696))) (node (node (node (lf 9740205152083120300038) (lf 1116992774085738550) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11511308765289750364200) (lf 7822230230848925761582) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 7315693605) (lf 108856349229078) (lf 7315693605) (lf 7315693605)) (lf 141304157634800)) (node (node (lf 1368227) (lf 1135039058432458864) (lf 1368227) (lf 1368227)) (node (lf 14430052551) (lf 8855355988668131672116) (lf 14430052551) (lf 14430052551)) (node (lf 109412288176133265261412394) (lf 140750777352262) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3391797)) (node (node (lf 3154485291) (lf 1117004865827602448) (lf 3154485291) (lf 3154485291)) (node (lf 16040681671) (lf 8855355999663247949896) (lf 16040681671) (lf 16040681671)) (lf 1657386792662171728) (lf 3211625)) (node (node (lf 131953275027624) (lf 9298122875837170237480) (lf 131953275027624) (lf 131953275027624)) (node (lf 2040023) (lf 17180327944) (lf 2040023) (lf 2040023)) (lf 66528440279127) (lf 138549404860432)))) (node (node (node (node (lf 1597573) (lf 1116987273641484332) (lf 1597573) (lf 1597573)) (node (lf 64325255864341) (lf 810742497369554988) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510321741) (lf 1071934784021905422) (lf 6510321741) (lf 6510321741)) (lf 66528306077753)) (node (node (lf 1171471) (lf 138549404860480) (lf 1171471) (lf 1171471)) (node (lf 12685058221) (lf 1116988373153087534) (lf 12685058221) (lf 12685058221)) (node (lf 7986864231) (lf 936845490522816548) (lf 7986864231) (lf 7986864231)) (lf 3244303)) (node (node (lf 1368103) (lf 810743593928343568) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 8855355989767643299894) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127639757) (lf 1099005860212703288) (lf 139104127639757) (lf 139104127639757)) (lf 3195205)) (node (node (lf 97318390292621) (lf 7822194198753371848744) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716473473078755400) (lf 9298239989218691383372) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 8892402629997261095088) (lf 3424633))) (node (node (node (lf 2483200005) (lf 1116988376039227438) (lf 2483200005) (lf 2483200005)) (node (lf 65424767508519) (lf 1080958476085624876) (lf 65424767508519) (lf 65424767508519)) (node (lf 193520556818524) (lf 140747018272782) (lf 193520556818524) (lf 193520556818524)) (lf 1024123)) (node (node (lf 1543675923) (lf 1135019269370642508) (lf 1543675923) (lf 1543675923)) (node (lf 581699) (lf 9150548926545760272430) (lf 581699) (lf 581699)) (node (lf 66528037642343) (lf 1153035864822644772) (lf 66528037642343) (lf 66528037642343)) (lf 3326231)) (node (node (lf 8486322024707362447522) (lf 1116991671687872528) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1679437) (lf 963880277192015936) (lf 1679437) (lf 1679437)) (node (lf 9298240007367613317292) (lf 1153055658985029712) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3490125)) (node (node (lf 25841409253391) (lf 810740298346299432) (lf 25841409253391) (lf 25841409253391)) (node (lf 1744981) (lf 738668412469018638) (lf 1744981) (lf 1744981)) (lf 66528306159669) (lf 94562496643088))) (node (node (node (lf 11208351879) (lf 1116991674574110772) (lf 11208351879) (lf 11208351879)) (node (lf 135252682399910) (lf 963864884700430380) (lf 135252682399910) (lf 135252682399910)) (node (lf 1990891) (lf 140751447654420) (lf 1990891) (lf 1990891)) (lf 17249001663)) (node (node (lf 1548429) (lf 1135024766928781398) (lf 1548429) (lf 1548429)) (node (lf 125908377247941) (lf 954862082686713908) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835899561) (lf 108863462883384) (lf 136904835899561) (lf 136904835899561)) (lf 3424553)) (node (node (lf 10920940888539839889416) (lf 136347495432208) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 8707854109071898132676) (lf 117654187327552) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16175194287) (lf 3375457)) (node (node (lf 7010555477762724118670) (lf 7822338313941447966760) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12618104422856248672278) (lf 91263223513096) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 139104664461493) (lf 117658683621392))) (node (node (node (lf 11476770955) (lf 112155286831139) (lf 11476770955) (lf 11476770955)) (node (lf 417835) (lf 9150395804158429397038) (lf 417835) (lf 417835)) (node (lf 15906709733) (lf 891820483057057814) (lf 15906709733) (lf 15906709733)) (lf 3260675)) (node (node (lf 29140078370853) (lf 92363272028176) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466154191170060422) (lf 1080962874132398132) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943787) (lf 140753327489132) (lf 16040943787) (lf 16040943787)) (lf 3522871)) (node (node (lf 7181033515) (lf 1080980466318344208) (lf 7181033515) (lf 7181033515)) (node (lf 130855844004038) (lf 1117002666804510792) (lf 130855844004038) (lf 130855844004038)) (lf 132507192107185) (lf 3244397)) (node (node (lf 3557187603) (lf 6641611587432091074604) (lf 3557187603) (lf 3557187603)) (node (lf 136353804878024) (lf 140753326931976) (lf 136353804878024) (lf 136353804878024)) (lf 136905775538359) (lf 783718705078321192))))) (node (node (node (node (node (lf 90117) (lf 1134999476013858856) (lf 90117) (lf 90117)) (node (lf 12148170899) (lf 7895990184446622285868) (lf 12148170899) (lf 12148170899)) (node (lf 778323) (lf 140746884055052) (lf 778323) (lf 778323)) (lf 16577880279)) (node (node (lf 1155085) (lf 117653516058659) (lf 1155085) (lf 1155085)) (node (lf 1564851) (lf 7896026214343152943150) (lf 1564851) (lf 1564851)) (node (lf 15906676933) (lf 1098987168514752534) (lf 15906676933) (lf 15906676933)) (lf 3416479)) (node (node (lf 99517413531813) (lf 810742494416699408) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874311) (lf 918834384642506806) (lf 57729796874311) (lf 57729796874311)) (node (lf 68727060930661) (lf 936856480001851448) (lf 68727060930661) (lf 68727060930661)) (lf 3473723)) (node (node (lf 8633859947400709554314) (lf 1117010363385823248) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 8855392030659290234956) (lf 1712209) (lf 1712209)) (lf 132507057856721) (lf 3309935))) (node (node (node (lf 1204363) (lf 95661806960675) (lf 1204363) (lf 1204363)) (node (lf 134702859460773) (lf 7822239236948668891180) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832804045) (lf 1153011674090078222) (lf 14832804045) (lf 14832804045)) (lf 141303956300021)) (node (node (lf 3154239495) (lf 954875276826345539) (lf 3154239495) (lf 3154239495)) (node (lf 2072765) (lf 7896125293534955274286) (lf 2072765) (lf 2072765)) (node (lf 6912794663) (lf 936838887815708708) (lf 6912794663) (lf 6912794663)) (lf 3490065)) (node (node (lf 100617059377319) (lf 963865983540641808) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638012101) (lf 9298113876334496874550) (lf 15638012101) (lf 15638012101)) (node (lf 139104396091597) (lf 140753461166136) (lf 139104396091597) (lf 139104396091597)) (lf 3162439)) (node (node (lf 130304007577765) (lf 6715398561528040243240) (lf 130304007577765) (lf 130304007577765)) (node (lf 131955422757064) (lf 1117009263874277460) (lf 131955422757064) (lf 131955422757064)) (lf 7852679219) (lf 3375485))) (node (node (node (lf 13221798021) (lf 98966985769012) (lf 13221798021) (lf 13221798021)) (node (lf 11437233557518980268054) (lf 9298059827641410191404) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 876647) (lf 1153055654555844622) (lf 876647) (lf 876647)) (lf 14020088513050675347516)) (node (node (lf 1243022085866012676) (lf 1080980466318344259) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1663171) (lf 9150666020136072118318) (lf 1663171) (lf 1663171)) (node (lf 66528037642281) (lf 1107982276497424422) (lf 66528037642281) (lf 66528037642281)) (lf 3490079)) (node (node (lf 31338833174565) (lf 963870381587218448) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344237589254090412032012) (lf 954875276826345536) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 13503521126143666995246) (lf 3424597)) (node (node (lf 1360147563759878158) (lf 9150404808059149271080) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 12544308438262509879316) (lf 78069083783176) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 68727329169461) (lf 100066497314832))) (node (node (node (lf 40133315338247) (lf 918834384642531382) (lf 40133315338247) (lf 40133315338247)) (node (lf 35737953558569) (lf 1116987273641721900) (lf 35737953558569) (lf 35737953558569)) (node (lf 1876069) (lf 96768163627030) (lf 1876069) (lf 1876069)) (lf 17181884606)) (node (node (lf 19193905174) (lf 136347495694403) (lf 19193905174) (lf 19193905174)) (node (lf 8412670172895966150788) (lf 1135006070465888308) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835670185) (lf 134152230699064) (lf 136904835670185) (lf 136904835670185)) (lf 3457325)) (node (node (lf 128104984289445) (lf 1080973869248479248) (lf 128104984289445) (lf 128104984289445)) (node (lf 8707854109071898083468) (lf 136347495694400) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16040911023) (lf 3514795)) (node (node (lf 8781505959233624260750) (lf 9298077839840896450600) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116164807) (lf 107763951239176) (lf 135804116164807) (lf 135804116164807)) (lf 9298276040563618382004) (lf 13087014928)))) (node (node (node (node (lf 548871) (lf 954857684640227372) (lf 548871) (lf 548871)) (node (lf 8929043885775664726162) (lf 9297942734051098345516) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12765696389844770111562) (lf 96766552883214) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 16577650871)) (node (node (lf 42334217674757) (lf 6442999872) (lf 42334217674757) (lf 42334217674757)) (node (lf 1548349) (lf 9297978763947629002798) (lf 1548349) (lf 1548349)) (node (lf 15369543845) (lf 140751447654422) (lf 15369543845) (lf 15369543845)) (lf 3547567)) (node (node (lf 99517413499013) (lf 918828887084204048) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120437257) (lf 1116992771199598646) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930605) (lf 1044943972181000248) (lf 68727060930605) (lf 68727060930605)) (lf 3408193)) (node (node (lf 59926403915789) (lf 138546787385360) (lf 59926403915789) (lf 59926403915789)) (node (lf 62128917192781) (lf 8855401037858544992332) (lf 62128917192781) (lf 62128917192781)) (lf 132507057660081) (lf 3482023))) (node (node (node (lf 1597587) (lf 918829986596020270) (lf 1597587) (lf 1597587)) (node (lf 134152566751396) (lf 9150404810258172526636) (lf 134152566751396) (lf 134152566751396)) (node (lf 1810637) (lf 1153012773601722382) (lf 1810637) (lf 1810637)) (lf 17249018103)) (node (node (lf 95667109314694) (lf 112156629106755) (lf 95667109314694) (lf 95667109314694)) (node (lf 175926223011896) (lf 9298077843139431333934) (lf 175926223011896) (lf 175926223011896)) (node (lf 15638257831) (lf 7674728330355460833316) (lf 15638257831) (lf 15638257831)) (lf 3277077)) (node (node (lf 127005875314855) (lf 819754091852234768) (lf 127005875314855) (lf 127005875314855)) (node (lf 5167996939) (lf 1116992771199860790) (lf 5167996939) (lf 5167996939)) (node (lf 139104127590573) (lf 1153035866970128452) (lf 139104127590573) (lf 139104127590573)) (lf 3342663)) (node (node (lf 6936768500368374268044) (lf 7895990182247599030312) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5704933395) (lf 1135024762163822678) (lf 5704933395) (lf 5704933395)) (lf 16443662515) (lf 3473789))) (node (node (node (lf 2617319431) (lf 918833285130903604) (lf 2617319431) (lf 2617319431)) (node (lf 11437512780695877238806) (lf 8855355984270085161004) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1990885) (lf 11811618836) (lf 1990885) (lf 1990885)) (lf 141304224719085)) (node (node (lf 1243039680132456452) (lf 117654187327523) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 55531042086981) (lf 7379517383576880857140) (lf 55531042086981) (lf 55531042086981)) (node (lf 108807751456828358694338600) (lf 1062940778772758566) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309861)) (node (node (lf 57728185999399) (lf 1135007169977434128) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827939109294114897932) (lf 1117004865827602496) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16175194347) (lf 3424599)) (node (node (lf 105015240155303) (lf 963862685005905960) (lf 105015240155303) (lf 105015240155303)) (node (lf 1098999269653364932) (lf 747687700647411720) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 139104664576181) (lf 4496818192))) (node (node (node (lf 9740205138888510980100) (lf 100062001127478) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 66524816023605) (lf 6715425586424339398702) (lf 66524816023605) (lf 66524816023605)) (node (lf 7047258149) (lf 108863462883350) (lf 7047258149) (lf 7047258149)) (lf 17249050865)) (node (node (lf 319523) (lf 138546787385411) (lf 319523) (lf 319523)) (node (lf 12027736542807803314182) (lf 7822338320538517733428) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9150666052579047833768) (lf 1044942877501489220) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3440943)) (node (node (lf 127555161366694) (lf 963882476215304208) (lf 127555161366694) (lf 127555161366694)) (node (lf 16040730823) (lf 1135043453861691456) (lf 16040730823) (lf 16040730823)) (lf 62129856946257) (lf 3309923)) (node (node (lf 132503030833321) (lf 9298113868637915480104) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761493) (lf 107756703383560) (lf 1761493) (lf 1761493)) (lf 2023543) (lf 136350381572112)))) (node (node (node (node (lf 1138821) (lf 107213927219244) (lf 1138821) (lf 1138821)) (node (lf 64324987412517) (lf 7527082324569524437036) (lf 64324987412517) (lf 64324987412517)) (node (lf 14765670602) (lf 936826793187524622) (lf 14765670602) (lf 14765670602)) (lf 66528440393833)) (node (node (lf 13758472325) (lf 131948912074816) (lf 13758472325) (lf 13758472325)) (node (lf 4094074925) (lf 963865983540789294) (lf 4094074925) (lf 4094074925)) (node (lf 7986815079) (lf 8560036937906308562980) (lf 7986815079) (lf 7986815079)) (lf 3293449)) (node (node (lf 8412490009117514285188) (lf 1080958476085461008) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12101532530700077006856) (lf 9150485880549023481910) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 139104396091627) (lf 1098992666072973368) (lf 139104396091627) (lf 139104396091627)) (lf 3522881)) (node (node (lf 11068532865973856059404) (lf 6641602578033813061672) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 53331750363153) (lf 1117004865827766348) (lf 53331750363153) (lf 53331750363153)) (lf 141303419117745) (lf 3211639))) (node (node (node (lf 2483101701) (lf 107214061436974) (lf 2483101701) (lf 2483101701)) (node (lf 31339772796967) (lf 954857684640202796) (lf 31339772796967) (lf 31339772796967)) (node (lf 778327) (lf 1107982274886811662) (lf 778327) (lf 778327)) (lf 16712114409)) (node (node (lf 1225023080250851340) (lf 1117004868713644108) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 21475369016) (lf 9298113871936450363438) (lf 21475369016) (lf 21475369016)) (node (lf 16577781927) (lf 8781587017975575740452) (lf 16577781927) (lf 16577781927)) (lf 3211543)) (node (node (lf 127005338427527) (lf 963869282075574288) (lf 127005338427527) (lf 127005338427527)) (node (lf 13758980235) (lf 9298276005921082507318) (lf 13758980235) (lf 13758980235)) (node (lf 8855504637150434525356) (lf 1153049061244076102) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3391821)) (node (node (lf 8707709974640019669132) (lf 810740296198815784) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309215443) (lf 1135043453861691488) (lf 16309215443) (lf 16309215443)) (lf 1108019665060905138) (lf 13087014947))) (node (node (node (lf 2617434119) (lf 98966986031156) (lf 2617434119) (lf 2617434119)) (node (lf 1107989974220161190) (lf 8855392013067104190508) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1990887) (lf 17180327956) (lf 1990887) (lf 1990887)) (lf 1153060608667254972)) (node (node (lf 5838659591) (lf 1080981565829988419) (lf 5838659591) (lf 5838659591)) (node (lf 97926681115943859833552900) (lf 9297978767246163886132) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136905372803301) (lf 1153035864956862502) (lf 136905372803301) (lf 136905372803301)) (lf 3260711)) (node (node (lf 57727112224777) (lf 117653516058640) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724033677) (lf 1080980466318344256) (lf 114912724033677) (lf 114912724033677)) (lf 132507192058031) (lf 3440987)) (node (node (lf 96218744414351) (lf 900812290893873192) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426780905495) (lf 1044925280483049480) (lf 65426780905495) (lf 65426780905495)) (lf 136905641205941) (lf 116559171977232))) (node (node (node (lf 9740205152083120300036) (lf 1135007172595253302) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 499763) (lf 7896017207143898185774) (lf 499763) (lf 499763)) (node (lf 7852564549) (lf 114354578456598) (lf 7852564549) (lf 7852564549)) (lf 3162371)) (node (node (lf 1400995) (lf 1135043453861691459) (lf 1400995) (lf 1400995)) (node (lf 15503909063) (lf 9298077846437966217268) (lf 15503909063) (lf 15503909063)) (node (lf 16040960235) (lf 140751448440912) (lf 16040960235) (lf 16040960235)) (lf 3424565)) (node (node (lf 3020251147) (lf 1135019264605519888) (lf 3020251147) (lf 3020251147)) (node (lf 13624729743) (lf 9150503904843137646664) (lf 13624729743) (lf 13624729743)) (lf 1657386792662138960) (lf 3309929)) (node (node (lf 131953275011240) (lf 1080956277062631464) (lf 131953275011240) (lf 131953275011240)) (node (lf 1745097) (lf 140750642249736) (lf 1745097) (lf 1745097)) (lf 66528440148023) (lf 138546787147792)))) (node (node (node (node (lf 1138823) (lf 1135001675037114412) (lf 1138823) (lf 1138823)) (node (lf 64324987297813) (lf 8855247897879028072492) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389402717) (lf 1098956382188781582) (lf 8389402717) (lf 8389402717)) (lf 1693419988264583272)) (node (node (lf 1140973579) (lf 138546787147840) (lf 1140973579) (lf 1140973579)) (node (lf 1548469) (lf 1135002771931004974) (lf 1548469) (lf 1548469)) (node (lf 7449927751) (lf 1044931881579905060) (lf 7449927751) (lf 7449927751)) (lf 3375377)) (node (node (lf 30239724216359) (lf 819750793317302288) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399367) (lf 9150503894947532996662) (lf 14027399367) (lf 14027399367)) (node (lf 139104127639725) (lf 140753058463800) (lf 139104127639725) (lf 139104127639725)) (lf 3227973)) (node (node (lf 130304007577771) (lf 7895981175048344272936) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027432137) (lf 9298276018015710412876) (lf 14027432137) (lf 14027432137)) (lf 9445818464107209818288) (lf 3449251))) (node (node (node (lf 4630683653) (lf 1135002774548742190) (lf 4630683653) (lf 4630683653)) (node (lf 65424767508503) (lf 1116987273641459756) (lf 65424767508503) (lf 65424767508503)) (node (lf 1585320401457348688) (lf 1153030365788028942) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1007731)) (node (node (lf 14161436819) (lf 963886874261880899) (lf 14161436819) (lf 14161436819)) (node (lf 614467) (lf 9298122879135705120814) (lf 614467) (lf 614467)) (node (lf 66528037642341) (lf 1153049058962374692) (lf 66528037642341) (lf 66528037642341)) (lf 3359007)) (node (node (lf 8486285992611741450374) (lf 1135006070465789968) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928551710789) (lf 109957605818432) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 1153056758496673872) (lf 1957999) (lf 1957999)) (lf 3539277)) (node (node (lf 61026049810471) (lf 819747495453573160) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995510293) (lf 11812167736) (lf 51132995510293) (lf 51132995510293)) (lf 68727597867093) (lf 98959536447504))) (node (node (node (lf 13355835527) (lf 1135006073083625524) (lf 13355835527) (lf 13355835527)) (node (lf 1107989974220161190) (lf 8855401020266358947884) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1925283) (lf 140753863868436) (lf 1925283) (lf 1925283)) (lf 17248936127)) (node (node (lf 1810573) (lf 131952334995552) (lf 1810573) (lf 1810573)) (node (lf 8412670172896167502018) (lf 963869282075672628) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108474212521) (lf 114361021104184) (lf 128108474212521) (lf 128108474212521)) (lf 3457321)) (node (node (lf 10920940896786378424328) (lf 138546787123216) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8117504253868195217548) (lf 1080981565829988416) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1958123) (lf 3408225)) (node (node (lf 8781505959783715651750) (lf 7896125290236420390952) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038389123694614) (lf 891803990382395400) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 139104664330421) (lf 117653516083216))) (node (node (node (lf 13624254603) (lf 112161125400640) (lf 13624254603) (lf 13624254603)) (node (lf 1414197357230571562) (lf 9297969756748374245422) (lf 1414197357230571562) (lf 1414197357230571562)) (node (lf 16443580645) (lf 936857579513495574) (lf 16443580645) (lf 16443580645)) (lf 3293443)) (node (node (lf 55528894341157) (lf 963862685005709328) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 1116991671688233012) (lf 1646665) (lf 1646665)) (node (lf 1071986469458493610) (lf 140753461706862) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3178809)) (node (node (lf 11745468587) (lf 1117009263874179088) (lf 11745468587) (lf 11745468587)) (node (lf 114362766901390) (lf 1135017065582428232) (lf 114362766901390) (lf 114362766901390)) (lf 141303419363561) (lf 3162479)) (node (node (lf 7717953587) (lf 6715398563727063498796) (lf 7717953587) (lf 7717953587)) (node (lf 778333) (lf 140753863868424) (lf 778333) (lf 778333)) (lf 16712130791) (lf 92369916002344))))) (node (node (node (node (node (lf 155653) (lf 810742501865848876) (lf 155653) (lf 155653)) (node (lf 16308936883) (lf 783720899605282860) (lf 16308936883) (lf 16308936883)) (node (lf 778315) (lf 9003074034455920082956) (lf 778315) (lf 778315)) (lf 16577880247)) (node (node (lf 24740152582155) (lf 117653516083264) (lf 24740152582155) (lf 24740152582155)) (node (lf 1564843) (lf 819750796135940142) (lf 1564843) (lf 1564843)) (node (lf 15906676901) (lf 1107994367903711254) (lf 15906676901) (lf 15906676901)) (lf 3449251)) (node (node (lf 125905692598437) (lf 819749693805658128) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120453641) (lf 954863182198341686) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129722662989) (lf 1044942872669356088) (lf 62129722662989) (lf 62129722662989)) (lf 3506491)) (node (node (lf 1417261) (lf 1135024762163740688) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 9150539935839179931724) (lf 53331750395977) (lf 53331750395977)) (lf 132507057856689) (lf 3342703))) (node (node (node (lf 1335435) (lf 95668450885678) (lf 1335435) (lf 1335435)) (node (lf 103366241173668) (lf 7896026213243641315372) (lf 103366241173668) (lf 103366241173668)) (node (lf 16980353237) (lf 792724803412082702) (lf 16980353237) (lf 16980353237)) (lf 136905775554793)) (node (node (lf 9961448974183116652550) (lf 954875284275494988) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12819292335) (lf 918829987938271278) (lf 12819292335) (lf 12819292335)) (node (lf 16040927463) (lf 1044925280483213348) (lf 16040927463) (lf 16040927463)) (lf 3522833)) (node (node (lf 96218610196615) (lf 95663954444304) (lf 96218610196615) (lf 96218610196615)) (node (lf 15638077641) (lf 963870382258569270) (lf 15638077641) (lf 15638077641)) (node (lf 139104396091565) (lf 140753863868472) (lf 139104396091565) (lf 139104396091565)) (lf 3227975)) (node (node (lf 103915728511117) (lf 783718698434543656) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728595) (lf 1135023662652194900) (lf 1728595) (lf 1728595)) (lf 111830139851395719213236274) (lf 3391869))) (node (node (node (lf 1105927) (lf 98960543318068) (lf 1105927) (lf 1105927)) (node (lf 11437512781245968695334) (lf 7822338316140471222316) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 106994141370981130044981282) (lf 1153056754067488782) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14020088513050675216444)) (node (node (lf 1243039678052057092) (lf 1117009263874179139) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1728707) (lf 9298239972726016966702) (lf 1728707) (lf 1728707)) (node (lf 62129453998121) (lf 140749300875302) (lf 62129453998121) (lf 62129453998121)) (lf 3522847)) (node (node (lf 22542605918217) (lf 100062001020944) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827885064449117683724) (lf 963882476215304256) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1648379043718709294) (lf 3539285)) (node (node (lf 1360147563759845390) (lf 9297978760649094119464) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 12544308438262509764628) (lf 140747017928712) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 139104933028083) (lf 100060054863888))) (node (node (node (lf 40133315338245) (lf 954863182198366262) (lf 40133315338245) (lf 40133315338245)) (node (lf 66524816023607) (lf 1135001672419639340) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315726437) (lf 891803990382395414) (lf 7315726437) (lf 7315726437)) (lf 17181819070)) (node (node (lf 19193905166) (lf 136352529055840) (lf 19193905166) (lf 19193905166)) (node (lf 1630279) (lf 7896107282434980642868) (lf 1630279) (lf 1630279)) (node (lf 9150666052579048063176) (lf 135251742343224) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3506477)) (node (node (lf 96768366002340) (lf 1117002666804314128) (lf 96768366002340) (lf 96768366002340)) (node (lf 14027415751) (lf 138546787385408) (lf 14027415751) (lf 14027415751)) (lf 1958063) (lf 3539297)) (node (node (lf 97318524526761) (lf 954855486422417448) (lf 97318524526761) (lf 97318524526761)) (node (lf 135254360342726) (lf 108863462883336) (lf 135254360342726) (lf 135254360342726)) (lf 9150688575524852891828) (lf 131952334995472)))) (node (node (node (node (lf 286739) (lf 963864884029186092) (lf 286739) (lf 286739)) (node (lf 1482805) (lf 6715425585324827770924) (lf 1482805) (lf 1482805)) (node (lf 1810643) (lf 78069083848718) (lf 1810643) (lf 1810643)) (lf 135805189939383)) (node (node (lf 11610988683) (lf 13087014976) (lf 11610988683) (lf 11610988683)) (node (lf 4362575925) (lf 900815587818078254) (lf 4362575925) (lf 4362575925)) (node (lf 9003074085041038983332) (lf 792724804888477732) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3383707)) (node (node (lf 125906229502117) (lf 954857684640038928) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 1135007169977516086) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722466349) (lf 1098987168514752568) (lf 62129722466349) (lf 62129722466349)) (lf 3440961)) (node (node (lf 11068316684945203691532) (lf 1117024657037197328) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 53331750395921) (lf 9150548943038434689100) (lf 53331750395921) (lf 53331750395921)) (lf 141303419314385) (lf 3539313))) (node (node (node (lf 7158066364012550996100) (lf 95663954444323) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1098981675319574692) (lf 9297978762848117375020) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2072797) (lf 96766553161742) (lf 2072797) (lf 2072797)) (lf 16712130793)) (node (node (lf 44531361898505) (lf 112163273048140) (lf 44531361898505) (lf 44531361898505)) (node (lf 175926223011896) (lf 954858784957300782) (lf 175926223011896) (lf 175926223011896)) (node (lf 16577847527) (lf 7674737337554715590692) (lf 16577847527) (lf 16577847527)) (lf 3293461)) (node (node (lf 127004935774343) (lf 98960341893136) (lf 127004935774343) (lf 127004935774343)) (node (lf 12175328511995280900106) (lf 1135007169977778230) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 139104127393965) (lf 1153049061109858372) (lf 139104127393965) (lf 139104127393965)) (lf 3457353)) (node (node (lf 8707709976289488486564) (lf 783718700582027304) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430150867) (lf 9298239994716249522262) (lf 14430150867) (lf 14430150867)) (lf 16577880275) (lf 3506557))) (node (node (node (lf 4764803079) (lf 918841538447507508) (lf 4764803079) (lf 4764803079)) (node (lf 135801968418983) (lf 9150503889449974857772) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876163) (lf 127555160834068) (lf 1876163) (lf 1876163)) (lf 1153060609204256988)) (node (node (lf 3691175955) (lf 117658683703382) (lf 3691175955) (lf 3691175955)) (node (lf 46734412128261) (lf 7822239241346715402292) (lf 46734412128261) (lf 46734412128261)) (node (lf 132506789404873) (lf 1071947978161717286) (lf 132506789404873) (lf 132506789404873)) (lf 3326245)) (node (node (lf 57727112241161) (lf 109955995140112) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082829) (lf 1135019264605519936) (lf 114912724082829) (lf 114912724082829)) (lf 16175194347) (lf 3539287)) (node (node (lf 97318524477583) (lf 92365419708456) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761367) (lf 96768029392904) (lf 1761367) (lf 1761367)) (lf 139104933028069) (lf 109955995164688))) (node (node (node (lf 79791760605864921497911300) (lf 107214598307894) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 66524279119913) (lf 810743594733699118) (lf 66524279119913) (lf 66524279119913)) (node (lf 7852630117) (lf 114361021104150) (lf 7852630117) (lf 7852630117)) (lf 17249018097)) (node (node (lf 352291) (lf 138551552344160) (lf 352291) (lf 352291)) (node (lf 98531217821732469624815622) (lf 7896125296833490157620) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052578913616040) (lf 140750643134532) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3457327)) (node (node (lf 127555161366692) (lf 112156629106704) (lf 127555161366692) (lf 127555161366692)) (node (lf 14027382927) (lf 7822338331533634011208) (lf 14027382927) (lf 14027382927)) (lf 62129856913489) (lf 3342691)) (node (node (lf 97318457409704) (lf 963862685677174824) (lf 97318457409704) (lf 97318457409704)) (node (lf 16711868617) (lf 127550328602632) (lf 16711868617) (lf 16711868617)) (lf 66528440377431) (lf 136347495456784)))) (node (node (node (node (lf 1204357) (lf 1080958476085649452) (lf 1204357) (lf 1204357)) (node (lf 31339638464533) (lf 7822230229749414133804) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810525) (lf 1044913185855029262) (lf 1810525) (lf 1810525)) (lf 66528440393785)) (node (node (lf 13758734477) (lf 136350381572160) (lf 13758734477) (lf 13758734477)) (node (lf 8389107765) (lf 95663954591790) (lf 8389107765) (lf 8389107765)) (node (lf 7047274567) (lf 1153012775078117412) (lf 7047274567) (lf 7047274567)) (lf 3326217)) (node (node (lf 8412526037914533249156) (lf 1116987273641295888) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912455614661) (lf 7822338321638029361206) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507057873101) (lf 140751447654456) (lf 132507057873101) (lf 132507057873101)) (lf 3547567)) (node (node (lf 11068532865973856010252) (lf 6715389554328785485864) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 62127843385361) (lf 1135019264605683788) (lf 62127843385361) (lf 62127843385361)) (lf 9445818464107210014928) (lf 3252619))) (node (node (node (lf 4630585349) (lf 1080959579020197934) (lf 4630585349) (lf 4630585349)) (node (lf 31339772796951) (lf 963864884029161516) (lf 31339772796951) (lf 31339772796951)) (node (lf 1585320401457348688) (lf 140749300678670) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 17249018089)) (node (node (lf 1225023080250851336) (lf 1135019267223158860) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1597507) (lf 963865984212058158) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 9002947946860493013028) (lf 15503777959) (lf 15503777959)) (lf 3277079)) (node (node (lf 127005875298439) (lf 98962489376784) (lf 127005875298439) (lf 127005875298439)) (node (lf 1925323) (lf 918844280247222336) (lf 1925323) (lf 1925323)) (node (lf 9298240007368015970476) (lf 8707908152260916215888) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3440973)) (node (node (lf 8707709976289488437388) (lf 7527082322370501181480) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134419) (lf 9298276037806919712880) (lf 14430134419) (lf 14430134419)) (lf 2007157) (lf 92369915805712))) (node (node (node (lf 4764917767) (lf 98962489499700) (lf 4764917767) (lf 4764917767)) (node (lf 135252682399922) (lf 9150539918246993887276) (lf 135252682399922) (lf 135252682399922)) (node (lf 1892547) (lf 936856480001851412) (lf 1892547) (lf 1892547)) (lf 1139544861982818492)) (node (node (lf 5838921751) (lf 1117010363385823299) (lf 5838921751) (lf 5838921751)) (node (lf 117111747322053) (lf 900818886352961588) (lf 117111747322053) (lf 117111747322053)) (node (lf 132506789388489) (lf 1153049059096592422) (lf 132506789388489) (lf 132506789388489)) (lf 3309863)) (node (node (lf 57728185999369) (lf 6442975248) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306155323533) (lf 1117009263874179136) (lf 130306155323533) (lf 130306155323533)) (lf 1974511) (lf 3539291)) (node (node (lf 131403384971431) (lf 8855337967672552390696) (lf 131403384971431) (lf 131403384971431)) (node (lf 12618104422856248672326) (lf 140748494503944) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 136905641074869) (lf 116553870237712))) (node (node (node (lf 9814001136676590682123) (lf 1135007169977540662) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 499755) (lf 810743596881182766) (lf 499755) (lf 499755)) (node (lf 7852564517) (lf 134148203675670) (lf 7852564517) (lf 7852564517)) (lf 3195139)) (node (node (lf 1466531) (lf 810740295393411088) (lf 1466531) (lf 1466531)) (node (lf 14430036103) (lf 954862083492184116) (lf 14430036103) (lf 14430036103)) (node (lf 15906726091) (lf 1071984266475061352) (lf 15906726091) (lf 15906726091)) (lf 3359031)) (node (node (lf 7181017131) (lf 963886874261880848) (lf 7181017131) (lf 7181017131)) (node (lf 16040681615) (lf 9298077857433082495048) (lf 16040681615) (lf 16040681615)) (lf 1657386792527921232) (lf 3342697)) (node (node (lf 1466419) (lf 1116985074618466344) (lf 1466419) (lf 1466419)) (node (lf 2040021) (lf 140751447654408) (lf 2040021) (lf 2040021)) (lf 113038991888536552793096246) (lf 138551552344080)))) (node (node (node (node (lf 1204359) (lf 1135001672419401772) (lf 1204359) (lf 1204359)) (node (lf 93091568025198314593337380) (lf 9150395803058917769260) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241820749) (lf 1107963581577740302) (lf 6241820749) (lf 6241820749)) (lf 13872496543863466164280)) (node (node (lf 1140973575) (lf 109957605818435) (lf 1140973575) (lf 1140973575)) (node (lf 16980091061) (lf 900815589428756526) (lf 16980091061) (lf 16980091061)) (node (lf 7449927719) (lf 1098975077108449316) (lf 7449927719) (lf 7449927719)) (lf 3408145)) (node (node (lf 88858040197222780681601030) (lf 95661806960656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107132035271) (lf 9298077847537477845046) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104396091621) (lf 1099008059235991608) (lf 139104396091621) (lf 139104396091621)) (lf 3260741)) (node (node (lf 95119232770189) (lf 774711501327269928) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948557) (lf 963886874932985940) (lf 16174948557) (lf 16174948557)) (lf 9445818464106941382832) (lf 3539321))) (node (node (node (lf 4630814725) (lf 1135002771931029550) (lf 4630814725) (lf 4630814725)) (node (lf 30239992635415) (lf 1135001672419377196) (lf 30239992635415) (lf 30239992635415)) (node (lf 193520556818512) (lf 1153035863346249742) (lf 193520556818512) (lf 193520556818512)) (lf 1007723)) (node (node (lf 14094319763) (lf 116559172075604) (lf 14094319763) (lf 14094319763)) (node (lf 680003) (lf 1080959575597514798) (lf 680003) (lf 680003)) (node (lf 66527500738601) (lf 1153055656032239652) (lf 66527500738601) (lf 66527500738601)) (lf 3408159)) (node (node (lf 8486322021408760414342) (lf 100059853537296) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928820162629) (lf 1080973869248479296) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856929839) (lf 1153055660595642472) (lf 62129856929839) (lf 62129856929839)) (lf 3293521)) (node (node (lf 61026049777679) (lf 7822239234749645635624) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135043605) (lf 140750642700356) (lf 64327135043605) (lf 64327135043605)) (lf 68727597867061) (lf 98966985670672))) (node (node (node (lf 13356032135) (lf 1135006070465912884) (lf 13356032135) (lf 13356032135)) (node (lf 35737953558581) (lf 9150548925446248644652) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990851) (lf 96768029392918) (lf 1990851) (lf 1990851)) (lf 16577847487)) (node (node (lf 1810621) (lf 131948912312387) (lf 1810621) (lf 1810621)) (node (lf 7822338331541218279556) (lf 98962489475124) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136905372803273) (lf 127555160834104) (lf 136905372803273) (lf 136905372803273)) (lf 3522857)) (node (node (lf 97318121824421) (lf 918844280247222288) (lf 97318121824421) (lf 97318121824421)) (node (lf 8707800064226900869260) (lf 1117010363385823296) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040943791) (lf 3440993)) (node (node (lf 8781442908838841073806) (lf 918826689403387944) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134471) (lf 1044926379994693640) (lf 14430134471) (lf 14430134471)) (lf 134705544077493) (lf 6442737680))) (node (node (node (lf 11476787339) (lf 112155286855744) (lf 11476787339) (lf 11476787339)) (node (lf 1564861) (lf 819750793988456494) (lf 1564861) (lf 1564861)) (node (lf 15638241477) (lf 1044943972181000214) (lf 15638241477) (lf 15638241477)) (lf 3318163)) (node (node (lf 88255274378863047984037892) (lf 92365419511824) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453701) (lf 1135006070466150452) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 140753864360052) (lf 1941613) (lf 1941613)) (lf 3309881)) (node (node (lf 15772000427) (lf 1135023662652096528) (lf 15772000427) (lf 15772000427)) (node (lf 130855844003982) (lf 9298276015816687157320) (lf 130855844003982) (lf 130855844003982)) (lf 132507192074417) (lf 3211631)) (node (node (lf 3691405331) (lf 783720897457799212) (lf 3691405331) (lf 3691405331)) (node (lf 761939) (lf 1152999579327774732) (lf 761939) (lf 761939)) (lf 16712130775) (lf 92369916264488))))) (node (node (node (node (node (lf 155655) (lf 94568939257900) (lf 155655) (lf 155655)) (node (lf 12282388627) (lf 8855220876281263800364) (lf 12282388627) (lf 12282388627)) (node (lf 1007711) (lf 738668406630432782) (lf 1007711) (lf 1007711)) (lf 16577781975)) (node (node (lf 42332338626571) (lf 6442975267) (lf 42332338626571) (lf 42332338626571)) (node (lf 1466539) (lf 8855256906177794457646) (lf 1466539) (lf 1466539)) (node (lf 16443547845) (lf 140750776483862) (lf 16443547845) (lf 16443547845)) (lf 3482023)) (node (node (lf 99517145063557) (lf 94562295316496) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259986953) (lf 100062001102902) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722662957) (lf 1098986069003108408) (lf 62129722662957) (lf 62129722662957)) (lf 3350935)) (node (node (lf 24741897609229) (lf 131948912312336) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418185) (lf 9298113888429124780108) (lf 62127843418185) (lf 62127843418185)) (lf 141303419347153) (lf 3408241))) (node (node (node (lf 1597579) (lf 95662008434734) (lf 1597579) (lf 1597579)) (node (lf 1098981675319574692) (lf 819749696624312364) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810645) (lf 747675607227482126) (lf 1810645) (lf 1810645)) (lf 16712130805)) (node (node (lf 11745222795) (lf 963882476215304259) (lf 11745222795) (lf 11745222795)) (node (lf 1564855) (lf 8855355985369596788782) (lf 1564855) (lf 1564855)) (node (lf 16577798375) (lf 1098968476816965668) (lf 16577798375) (lf 16577798375)) (lf 3178773)) (node (node (lf 127005338443943) (lf 1116988373152940048) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 9298122883533751631926) (lf 1663051) (lf 1663051)) (node (lf 132507057627309) (lf 140753998102584) (lf 132507057627309) (lf 132507057627309)) (lf 3260743)) (node (node (lf 130304007577741) (lf 7527055300772736909352) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 1080981565830070358) (lf 5839167571) (lf 5839167571)) (lf 16577896691) (lf 3416479))) (node (node (node (lf 1006706695) (lf 107214463828020) (lf 1006706695) (lf 1006706695)) (node (lf 11437512781245968695318) (lf 7896125292435443646508) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1892581) (lf 114354578178068) (lf 1892581) (lf 1892581)) (lf 14020088513050138345532)) (node (node (lf 1243039680132456466) (lf 1135023662652096579) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 1613893) (lf 9298276001523035996206) (lf 1613893) (lf 1613893)) (node (lf 66527500509225) (lf 891803990382542886) (lf 66527500509225) (lf 66527500509225)) (lf 3178789)) (node (node (lf 57727112241189) (lf 1080963973643681808) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947084) (lf 112156629106752) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1648379043718676526) (lf 3359063)) (node (node (lf 97318524510375) (lf 918826688061112360) (lf 97318524510375) (lf 97318524510375)) (node (lf 16443416787) (lf 91262015422472) (lf 16443416787) (lf 16443416787)) (lf 136905641320629) (lf 4295254032))) (node (node (node (lf 40134926016521) (lf 963870381587324982) (lf 40134926016521) (lf 40134926016521)) (node (lf 66524279136297) (lf 9150666019036560490540) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852597349) (lf 936839987327189014) (lf 7852597349) (lf 7852597349)) (lf 16510730430)) (node (node (lf 157236471185422) (lf 138546787385379) (lf 157236471185422) (lf 157236471185422)) (node (lf 12027736550504451858498) (lf 900818887963639860) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 9150666052579048063144) (lf 17181311032) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3359023)) (node (node (lf 1044931881915957412) (lf 1135017065582231568) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 16040730827) (lf 1117024657037197376) (lf 16040730827) (lf 16040730827)) (lf 1974385) (lf 3195235)) (node (node (lf 132503030849709) (lf 8855392010868080934952) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430150857) (lf 127555160834056) (lf 14430150857) (lf 14430150857)) (lf 9298262528114529304756) (lf 131948912074768)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94568939520044) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339638579221) (lf 810742495222071340) (lf 31339638579221) (lf 31339638579221)) (node (lf 1810635) (lf 882783596853772302) (lf 1810635) (lf 1810635)) (lf 9150697582724241866934)) (node (node (lf 13758472331) (lf 131948912050211) (lf 13758472331) (lf 13758472331)) (node (lf 4362575917) (lf 918829986595995694) (lf 4362575917) (lf 4362575917)) (node (lf 1892455) (lf 747687701855387684) (lf 1892455) (lf 1892455)) (lf 3178761)) (node (node (lf 6641602578041397330052) (lf 963864884028997648) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729796874249) (lf 900819987475267638) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792233005) (lf 140750776483896) (lf 68726792233005) (lf 68726792233005)) (lf 3473729)) (node (node (lf 11068532865973856059428) (lf 1135039055815114768) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 62127843418129) (lf 9298122895628379537484) (lf 62127843418129) (lf 62127843418129)) (lf 141303419314353) (lf 3424627))) (node (node (node (lf 872488965) (lf 95668451147822) (lf 872488965) (lf 872488965)) (node (lf 134153036538020) (lf 900814488306450476) (lf 134153036538020) (lf 134153036538020)) (node (lf 6510338135) (lf 936845489046421518) (lf 6510338135) (lf 6510338135)) (lf 141303956283625)) (node (node (lf 44531361882121) (lf 1080976071694614604) (lf 44531361882121) (lf 44531361882121)) (node (lf 175926223011896) (lf 8855392014166615818286) (lf 175926223011896) (lf 175926223011896)) (node (lf 16040911015) (lf 8560226089090658467876) (lf 16040911015) (lf 16040911015)) (lf 3326229)) (node (node (lf 100617059360903) (lf 918833285130780688) (lf 100617059360903) (lf 100617059360903)) (node (lf 1679563) (lf 9150666024534118629430) (lf 1679563) (lf 1679563)) (node (lf 9298240007368016167116) (lf 1153055658179723332) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3342667)) (node (node (lf 8707655931444491223180) (lf 8855220874082240544808) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16309199059) (lf 1117024657037197408) (lf 16309199059) (lf 16309199059)) (lf 16577880243) (lf 3539325))) (node (node (node (lf 1543626759) (lf 954862082686738484) (lf 1543626759) (lf 1543626759)) (node (lf 135802505322663) (lf 9298077842039919706156) (lf 135802505322663) (lf 135802505322663)) (node (lf 1876131) (lf 17181310996) (lf 1876131) (lf 1876131)) (lf 1153060609204256956)) (node (node (lf 5838659603) (lf 117654187327555) (lf 5838659603) (lf 5838659603)) (node (lf 97926681079912863791333380) (lf 819754094670823476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789404841) (lf 1098969576328593446) (lf 132506789404841) (lf 132506789404841)) (lf 3162407)) (node (node (lf 31338833158153) (lf 112155286831120) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886871693) (lf 963886874261880896) (lf 130305886871693) (lf 130305886871693)) (lf 16175194343) (lf 3359067)) (node (node (lf 131403519221927) (lf 1080956277062369320) (lf 131403519221927) (lf 131403519221927)) (node (lf 65426781003799) (lf 90163711868936) (lf 65426781003799) (lf 65426781003799)) (lf 139104933028053) (lf 112161125400592))) (node (node (node (lf 9740205152082650513412) (lf 1080963977066709046) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 66524816023593) (lf 7527082325669036064814) (lf 66524816023593) (lf 66524816023593)) (node (lf 7315693637) (lf 17181310998) (lf 7315693637) (lf 7315693637)) (lf 141304224751857)) (node (node (lf 1351843) (lf 1117024657037197379) (lf 1351843) (lf 1351843)) (node (lf 12027736550504384708614) (lf 918833286473154612) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449976939) (lf 1044943977013116998) (lf 7449976939) (lf 7449976939)) (lf 3506479)) (node (node (lf 1400875) (lf 1080976068271767568) (lf 1400875) (lf 1400875)) (node (lf 16040730767) (lf 918844281589432392) (lf 16040730767) (lf 16040730767)) (lf 62129722695761) (lf 3178857)) (node (node (lf 131953275027628) (lf 8855401018067335692328) (lf 131953275027628) (lf 131953275027628)) (node (lf 1761481) (lf 134148203675656) (lf 1761481) (lf 1761481)) (lf 66528440377399) (lf 138546786885648)))) (node (node (node (node (lf 1335429) (lf 1116987276527599660) (lf 1335429) (lf 1335429)) (node (lf 64325255864357) (lf 7896017206044386557996) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510321749) (lf 1062927584632946702) (lf 6510321749) (lf 6510321749)) (lf 66528440295481)) (node (node (lf 918828891447050372) (lf 136347495456832) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8389107757) (lf 1080959575597252654) (lf 8389107757) (lf 8389107757)) (node (lf 7047274535) (lf 96768029556772) (lf 7047274535) (lf 7047274535)) (lf 3391755)) (node (node (lf 8412526040113556504708) (lf 1135001672419213328) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512069) (lf 918834385984782390) (lf 13490512069) (lf 13490512069)) (node (lf 132507057873069) (lf 1062977062656868408) (lf 132507057873069) (lf 132507057873069)) (lf 3178821)) (node (node (lf 97318390292645) (lf 774711499179786280) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192721) (lf 9150666036628746534988) (lf 62128917192721) (lf 62128917192721)) (lf 9445818464107210014896) (lf 3342711))) (node (node (node (lf 2483134469) (lf 1080959575597277230) (lf 2483134469) (lf 2483134469)) (node (lf 31339772698647) (lf 94564442964012) (lf 31339772698647) (lf 31339772698647)) (node (lf 1585320401457348688) (lf 1107963581578018830) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1153058410315284712)) (node (node (lf 1225023080250834952) (lf 1135019264605519939) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 565315) (lf 8855401021365870575662) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 9076734923155465437220) (lf 1908841) (lf 1908841)) (lf 3293463)) (node (node (lf 6715398561535624495238) (lf 1080962874132037648) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663115) (lf 954873077803057216) (lf 1663115) (lf 1663115)) (node (lf 9298226494919463764140) (lf 1153049061915164752) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3457357)) (node (node (lf 1433647) (lf 7822230227550390878248) (lf 1433647) (lf 1433647)) (node (lf 8929188018558074372242) (lf 11812167688) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 66528306159701) (lf 94568939094032))) (node (node (node (lf 4765048839) (lf 107214464090164) (lf 4765048839) (lf 4765048839)) (node (lf 135252212596902) (lf 9298113870836938735660) (lf 135252212596902) (lf 135252212596902)) (node (lf 1892515) (lf 1044949469739221012) (lf 1892515) (lf 1892515)) (lf 17249001711)) (node (node (lf 10256777044238822162438) (lf 1135024762163740739) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 125907840344261) (lf 918833285130879028) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789388457) (lf 107763951239224) (lf 132506789388457) (lf 132506789388457)) (lf 3326247)) (node (node (lf 10920724715757726105608) (lf 131948912050192) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 130305886822541) (lf 1135023662652096576) (lf 130305886822541) (lf 130305886822541)) (lf 16175194287) (lf 3318163)) (node (node (lf 131403384938639) (lf 9150485872852442087464) (lf 131403384938639) (lf 131403384938639)) (node (lf 12617996332616565440534) (lf 96768163627016) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 139104664461525) (lf 116561319460880))) (node (node (node (lf 9597722763) (lf 109955995164736) (lf 9597722763) (lf 9597722763)) (node (lf 1007677) (lf 8855247898978539700270) (lf 1007677) (lf 1007677)) (node (lf 6778560549) (lf 17180327958) (lf 6778560549) (lf 6778560549)) (lf 3219847)) (node (node (lf 1351717) (lf 819747494782369808) (lf 1351717) (lf 1351717)) (node (lf 15503777927) (lf 963869282746941492) (lf 15503777927) (lf 15503777927)) (node (lf 15906726059) (lf 140753059053672) (lf 15906726059) (lf 15906726059)) (lf 3424567)) (node (node (lf 3154468875) (lf 116554675683344) (lf 3154468875) (lf 3154468875)) (node (lf 16040648847) (lf 1080973869248675912) (lf 16040648847) (lf 16040648847)) (lf 132507192107241) (lf 3359083)) (node (node (lf 3691421747) (lf 1134999473396383784) (lf 3691421747) (lf 3691421747)) (node (lf 2040009) (lf 140753058463752) (lf 2040009) (lf 2040009)) (lf 16712130803) (lf 774711505823563816)))) (node (node (node (node (lf 1335431) (lf 810743593928343587) (lf 1335431) (lf 1335431)) (node (lf 93091568025198314593337364) (lf 9297969755648862617644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8389369941) (lf 140747017994254) (lf 8389369941) (lf 8389369941)) (lf 1693419988264583224)) (node (node (lf 3154255887) (lf 109964249792584) (lf 3154255887) (lf 3154255887)) (node (lf 1548461) (lf 9298059828740921819182) (lf 1548461) (lf 1548461)) (node (lf 7986798663) (lf 140749300858916) (lf 7986798663) (lf 7986798663)) (lf 3440913)) (node (node (lf 88859811084653856798556166) (lf 918829986595848208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 954863183003811894) (lf 15638012103) (lf 15638012103)) (node (lf 132507057823949) (lf 140753326932024) (lf 132507057823949) (lf 132507057823949)) (lf 3293509)) (node (node (lf 130303739125901) (lf 9297933724652820332584) (lf 130303739125901) (lf 130303739125901)) (node (lf 16174948553) (lf 8855401042256591503444) (lf 16174948553) (lf 16174948553)) (lf 1990771) (lf 3187075))) (node (node (node (lf 11074117765) (lf 1135014320159031342) (lf 11074117765) (lf 11074117765)) (node (lf 65424633258007) (lf 900814489917128748) (lf 65424633258007) (lf 65424633258007)) (node (lf 193520556802128) (lf 1153049057485979662) (lf 193520556802128) (lf 193520556802128)) (lf 2072701)) (node (node (lf 46732801122323) (lf 116554675683395) (lf 46732801122323) (lf 46732801122323)) (node (lf 1614019) (lf 1116988373153349678) (lf 1614019) (lf 1614019)) (node (lf 57731139051561) (lf 96768163774502) (lf 57731139051561) (lf 57731139051561)) (lf 3440927)) (node (node (lf 8486322024707295297670) (lf 918834384642424848) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551661581) (lf 1117002666804314176) (lf 59928551661581) (lf 59928551661581)) (lf 62129856897071) (lf 3375445)) (node (node (lf 1360112928808026126) (lf 819747497601056808) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 12544308438262509879364) (lf 78066802081800) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 66528306044981) (lf 107214463729680))) (node (node (node (lf 108862792384647) (lf 100066497396790) (lf 108862792384647) (lf 108862792384647)) (node (lf 31339772813353) (lf 9298122878036193493036) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990819) (lf 891802890870751254) (lf 1990819) (lf 1990819)) (lf 17181884654)) (node (node (lf 14765490316) (lf 131954482479200) (lf 14765490316) (lf 14765490316)) (node (lf 8412634141899923931268) (lf 1080962874132135988) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803241) (lf 129754184122424) (lf 136905372803241) (lf 136905372803241)) (lf 3375405)) (node (node (lf 128104447402149) (lf 954873077803057168) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898132620) (lf 1135024762163740736) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040943791) (lf 3473761)) (node (node (lf 8781505959783715651726) (lf 8855355982071061905448) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16577650899) (lf 140748628738056) (lf 16577650899) (lf 16577650899)) (lf 9298276040563618513108) (lf 10939531280))) (node (node (node (lf 13624270987) (lf 116553870237760) (lf 13624270987) (lf 13624270987)) (node (lf 1548467) (lf 7527091332868290822190) (lf 1548467) (lf 1548467)) (node (lf 15638241445) (lf 1062958370958917654) (lf 15638241445) (lf 15638241445)) (lf 3326211)) (node (node (lf 88255274414891845003001860) (lf 1134999473395925008) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259987013) (lf 9298239976024551850036) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129722712141) (lf 140753998577782) (lf 62129722712141) (lf 62129722712141)) (lf 3359035)) (node (node (lf 11745452171) (lf 117654187327504) (lf 11745452171) (lf 11745452171)) (node (lf 130855843971214) (lf 7896161338824648720460) (lf 130855843971214) (lf 130855843971214)) (lf 141303419363505) (lf 3244399)) (node (node (lf 7717969971) (lf 7527055302971760164908) (lf 7717969971) (lf 7717969971)) (node (lf 761931) (lf 1062946278478807052) (lf 761931) (lf 761931)) (lf 16712130743) (lf 107213658783784))))))
set_option maxRecDepth 524288 in
private def p26044 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x370e2d3848708c11ad617686b501ad369e02480d7000a01ba393c03500dd132e17d8317099611a465546b58d6a1c9a176c49f07a60bb23b9cda7009a1dcc6e0c06f04b31d5c349425784ae0a0c12c4dbf88f618cc2744dbd8bbe081429c4db781d636da6ddc7950d3136e663e806e9b6f125c02981208da703ac05c82370242035c36986b58f021ad2117c107045708bc13f822a8ef301743bc4db58aaa197a6c6c2a91b1936ce148828d051e287a6d8c2a70cc536be2ff831c821f03bc01f810e8bd310c460545e3865e0dea29cc5e90896178a29ac539089214d26d6c639084202244eb850f032636ae3d586e38f161b8a6d4c5bd0b822d5a03fc37f06f201fc0554da7892a132a6d2c1710385368e24581169b43169c24385e083170a9412840fd81d200dc0c580fc9b3f01dc0554d4d80ee025a09fc0f1096604fa37bc79b0ded35261d785b280db01340364c8984720482643c01f08c132162518c8385720baa640c201051131fe07884af08c131f66a6868e98f731ec49d85bb126131ee2de85c112f91b263648c798f421a4239ec7570e7901b615c82eb00da1c8c639c79f0d1d31c61df87a90e871e6c3a14c6d8aca02ac1bd4c6b88c216b42094c6781d200dc235810098bf0c8c2724c47894a139a3d2c00f0d8e1e7c33946838f4a1a0c3ad84388f331ea430f86858d0a1e6260ec2910c85306620d8640859f0adc16742e785720b9a60bc79f0e451bee07480fc8c8718e432146418c7219022d4c5a908251b3e13886cf0f3e1bea609c5db0ca130461c680b298170ffc21c435b88460b541ad4c098c16198a603c5d70b9211824ebc2970a1e191a3b8c43b07ff0ac41a5c7610ec61c421a2c34507fe0d2a366c41708691ab621085091a9119f61ec86778e961afa33ac4290ca50db619a855b0cca0a1427d43698ca2194c2d3848108c10d363488321801e19dc33a431580f60d3404b400b8bee198a004c2a90ccd001e0578049009a011c0038c7b182200241b78c8080130124003804d008a012c6328c6b008e30440e68d9d18fa03c40578c7b00c6020c004861118e2186430b800b1906321c64285930ce212cc1d1864b027e0da43058d7d07920fe2005c61100920134022804b18ca011c60881cd1b3a31f430c8c83190e0c842c9867118f218fc3258c7f067e13bc2b4800a80130124003804d008a012c6328c6b008e30440e68d9d18fa12440578c7b00120c54643431d854e198218ac59303e100260248007009a01140258c6518d6011c60881cd1b3a31f40578c7b00c2018c004800102ba317c23584cb0ee219dc36480fd030a062c0f7858b18fd001e05780610092012c0238045062a31b46338c1301e212d46ce813b191205746308c7308d6311c00480070002085407f86cb01860c6e33e86ac862b0124025804718120c54024804706da0dac60c4315896a0124023804518160c546ce831d06da0c6a18ecc0b008a03c425a8315027605746ce806100c60124023800900020db460a8c07092211ac26587710cee1b2407e8185031607bc2c58c16862b302c25a8049008e01140e683150c221b34091831d0637305418d8c0c863b164418e84ea86370b0430b8c1d06361c6e1f082f88d9b184425a80f1027a058460a871b18190c5660581cd096a01840318045062a048c160831b05f20fc44eb4315981612d4078806100c601240238045062a04f40b0815d182a1b346034d9d81e212ac0b0813a83a701f40e980aa888317d422084ca9b37108c1af4c698402094a607c29105610d4610c8cb4862b0b04024804d008e011407884b51b1604f4607831505f20d946cd81e906a20f761ee8412981f303c63442238442088c1444d818846104a60dc7a10d510d461a883a298130db4604471b8c2e186460e8c1b0b4e0f8430746cd892211a400480010e36132c044877501fa1a0634086cc8397072c0e382888d77360435d4c13982607346334d939b261aea605c049008e302c6ce468d8d761a343ac843a9b3b01240268c6a9b3731ac605c36d1815366635d868d0eb210f2607c1cd181d365e078813e9b2b05ec0f281de9b271ec43ac4d9182f6077a6c7cd83087536362b286649b1703c425a813e9b1319ac5b24d7b8cd22d9238dc4911af51aae35580c88a231e04355400b8016000423782cf0e3614426c3c5a70bbd1de625a813c8e371de43ca871a9b0b1d643a3c7b10e8d1b863d386e09b07351c3ad4d818f621e8a6bfc66b0cda2daa3a5c6850e951c7e38f87570d9535f621483609af7002c0008469059e132c6bcc7190f421dc26bbc5bd052a19126bac4c301f2326a6b9c4f30a611e26379879b0f5113b60bd81da89d713ac22384ec8d0f1a1c3c44d71850e078a6b7c0f301ea0a226b6c17b036135ae150852d0ca935a634386a10165359e6aa82ac8d471c4405986898d121a8a6b2c103053206aa6b1c291051e290a6b0c70b0de31e9c3784d5f85860b142094d5d874e0f0a3c3c7870ae9356e1008d5982f60a641444d578c7209ac2de82ad0c8635566a3870a9aa70a640d981b11aa3040c0f84d4f83ee091a6a6c79f0d9d1c4e04180b28d171a2c38946ed8f161bb2373c7b10dcd352e08381689a9315c432387878f0e351e3d387a49a8b0ac40728d438e1235063d886ba8d871d8c361443f8862038a21ec43f07f610f269fc33506f1) (q (ReplayFast.packedGroup 6 0x318403682bf096e0be424784b1096a32dc12b8c9102d208ec03886d300e60f3c1e883f5137e26f420b843709370efc24bc75b08df1e9c3a04351857e000c30c8617196a32dc6e583e109620be2175cbd1000611bc24b83cd07c232dc6308ca30c2e08ec175849306a10b4615b82d0892f125c24c8bd0892f328c24b8de717a1125e5e884970933012463044978d261d5c36a86950e0e1dd423782c10006318424c84971922017425a849b05f232dc24984ca892f03ac24b8db8893711bc2588c6109321a5438387750582000c02e82f9099612446eb44998d261d5c36a86950e0e1dd416080030c22186430b8cb5196e32e425884990b3e08c46598db70922324402e82f9062e32ac23484c90ace15a46448cb0839313dc0e4446f995a2f44026846f0e0e1a5424f44998006184430c860f0b4e32d2237c72b0006110624a8c8286a31dd43cb844085d71c1c34a86b91b4d0486053802c80e7328c160800318c201b417c84b1096a32dc12b86170476270a036c00300ba372c6488dcd196901ae2b28008801b1c640374003995e01cc0068c9119462f44025806d195e01ac02d800308f632d40908cb700e23122090ccaf08f232c46518c61001a324411b8c210292012c6eb80eb093a06f4277812106a21522001cca317a201b40358c61001a324411b805b1842052402580eb195e12a400182fb09d213940b285670afa16146598cb1093a06f4277849b024101ae0068c9119462f44657806d09520b0400182fb05f20f34175806b196a11bc38d8cb688df052402584a10c2a1c92035c06d00060bec65784a9001a11ec27484e500d60592006c6a917a232bc036805d194612a400182fb05820be41e6871b196e318411d8049193211bc0b08dcf0d1e13ac6df8cb31956161465a82b71962168430a8499001901c610c861500e11abe197841280db01b4354c073195d01c60a482390d9e01c22a1c4450ed215043ca877e80db01b45e8449b8a860d4636b87070f0901b6656849b192231846578003060232ac65181491ba6128c02b8dbb0da21e84354806d18921b4c05c83cd07a632dc2538ae506a2030a24dccaf0956000c17d8c9902c213a423e8cab06022f421e4c7b10dfe09ea006c4ef0bea1e4c3cb87a10e0e1d9c35c8445001a035a064c23b079201b465a86af0b42185438387970be901b61dc83c9189232d405c80c88007000c036805d17a201146488ca318c2126c250849d1bae32da35ac4a91bb9126e0a4823701d6126c090406d800601b465746ab853208b2052c0a518e50c8e38386b880db2f446568c6100da328c0228dd306460fdc1f783f3195631f46e98ca3057201142558c4901721aac65b83d304761ad2355cc4919463714572871d196a1e0410c83bd0d5537166248ae5196a11cc1de82d095cb11ec2d385e50bbe183c100829d044901b66308bd1195a01b465180451ba62b9463ecc91029201bc63e8dba95cb328c2558dbf196a3264624822b0432374431683f1196e0f4c572406d828231845e88ca3008a374c03786930eae1b540368dbb846e1a5a001c00317a11de607887788e4b01c42d085f51bbe1b5a170c2bf05c102960528dbb0e491ac625384e680c31e7c3584003995e0184001446f8952118c0b08dc50d1e11ba6dcc2370241367615f80411bd511be658846f19551a66197837c80c301cc030407181d601c224fc04d1bcd126e6e98db885d708dc6304061893e0bac24f80610282326424d831f1ba1126e6e78cb3095603c40a0813b036e32b434c8de3093637bc658449f893e012c0238d9d1921374603584ea893f374c24f8dd11959367664c8d9d184137466ea806e9b3b07346ce449f9ba6127a176c2b904820bb434b8dc79b8e1ca224fcdd1196e0134391849e9bdf1ca427787570f06152224fc49f190537b6025806e9bd70d5c16f4de9809201ba6e8cdd11bd1377623e8ddc9bcb0f8c2094dd19bca32440258dd11bcd372664287239b921c8a6f2cde51bd332b438dc2c1094e0c7c38d4de5809a37946f3cdd300dd379602686950e0e1cac64c8de39b9e32cc639c49b19051dee639877a839307240cd807d030537862fb84609b8b05842c284e6849f0934127828880db37146484003995e000c0364ddf8e0e1e5a6ecc7a10ece1112644c64b0ce11a6623c81411bb104f6078813c800701cc001468f89520c6423e84e88007000c0a0831f09d601ac64c42eb9922052465140738c6a32e2001c003194501ae2c78cb8800732b402682b9028205246488c9901e212ac09d8dcf039a06dc6598c2109360bac39187250f3e1e543478699014a000c035407189423222000c071000201ca6eec31909c9376e15b803505a137662738581197101b66578dd900d931e60c082888e3331e438c4dd998c201240388dd58d1e1e7c35884a905820c7c17c83e1196e31846ea823b1945375625482c1063e0be46308049079a035c05c8c4880db01b4656469781d6128c09040758d2e01d2036cdd31baa32dc24f806c9bab375424d8dd78b3e32ca6eac06d1ba700c46244dd18d2a1c1c3958c849b9f073c6ce4dcd846e186410c86cf1b6d372e0088021090e0f241704dc98f3e1a3c03741a5834a06641444dc78eae1b523b7cc170edd37160b08c9881930864064459f8cae32e2174c2b905d109c624981550bea09c42cf820d0bc9) (ReplayFast.packedGroup 6 0x1bca6ffc4231bfb0cbc3a74dc180ae01c2643c39b0bc5173e2e786508e3f11dc38f40c980ae032238fc03d0e3d1d5e0108c868e3f0b3c38f86fa89471d5c6e086ca8193128c064475788ee1d5a6fdc5a708c111a623482ce9bf3363c3234df7807e12140d481129beb350c15744b580ba12d26f9c6e30e1d37c616083789bdf15640ed4c7f81de00b2034c69100d109662798c7e81fb11e42c1832509c9000607e86cb04b200026e5c4311b9537ae16083809827109414e8c128a3f048c0b545158a2a147c2304c658cde31926f3c66f054610b46db86530b8a377a6f1c2af0dee1c326efc51d0a2611826eec5cb0bb211826ebc453088e17926eac1e90246062c0b582870af6076a6e9c43d0166374635287649b9f019c05b42e1890e0b846e6c09301bd372e07281959b2610e20c8c19504ea06426ddc1e91b75371e04c83809b8b01b41c04dc3873a1a625f9c30b06122fda187cd2b17e60c3c6964dbb824607726dcc12904ad36de15186509b5b10b46324da79b7a08926d1c28f18f9049609281649b3b04a40b241e185ea0e020eec1e1050a07726c5c66d0bfa36d26bbc5fd00d51b6620c8d8f0db12c4e091825695d3182c12a4acb96262ba41328aca962709ac12e8b1299fb14e467e41b5824606d40ed479784d61e5a205c68b081535ae25b861a9ab70aa43324d498dce06fa660c489022532e62598138996f106c36b4cb582e21b72659c3b5017904de02c81369963337c3258ce281030cdc0404caf8842191a656c5ad076d32ae1e486df031d328e2e882269933327c67c8111890a04423c4c789043932461a384050869322613c821c990b07dc130821c99071224242865498fb05c40c94c738a1e10840804c658546194a630c4210db1317e33685571b5d312629c8d249843148428b846098230a542e18644981308045edc10304492f460818164979308041144bc79ace1912572cd550c8d0d063b983408f1707dc14a878b0c89275e21980d50be6039c12389c38dee1afa4dec13907a215841bf44af895e04e23d8c207076202f23d3c14519811e86345879c8f3f130c2ba479b8206089a3cbc5c10c3d1e5608d82448f27016401647918a121902356c38f0d591e3e29286528f171e2410f4785850e06b23c0c41f0b7619123bfc405068d1dde3a183be8eeb07dc1e447738d721eb23b7c48902211db63d586a9068d076609181d88ed7022404f80e5182215f634986c080ab15f43b5805700aa2f1a3b5c57d17b6014c5e4457d8092012c0268c64822b11ec08a444988920a220ebc05903ad0006000806e8447070c376857c822b12942bd862f09cd01f6009807d0446045237fc0590dfd13e601f81128917122c02182e2889313e40c1400788b211242f24001800e0002038c49100e1151e1b984128a8b11ec31784e48887151422185468ed311dc16747678602320a3b1c33109f51d861008254896b12d409d47578076085407f475584020a9412a4753853235b23a8c47f02251d3e1d684128e43108c03946818e421a0407f4741827a04ec08a827102250d8e245811286bb0d74207836283af075c2578d968dff075c37f47398b8a118239bc4390b3e1d6a399c20104491cbe1048d488e5b0604230472988220df2392c4f90e3701e40c14715865e0d622b6c2a7051101c6641856d00e11c1631a87048e0f08dc24c47058b1e13aa381c33301011c066a080e2899311a426444998926371c24c40c98192124a08fc41106f5032639580c9023d1bfe257813a801f030c288800e8dfb12d417c46f989520be237ac40f06f51bce18387728d5b18e435646dd852e36b236dc2bf1b850bb602b82ec8db318e44eb464988fa317a080c6390c9103a6074810081ff03a407f42d3856e0b4a08ec25d1a9d03ae075811c823f03ac08f46d78c7235da322c6390c890bbe15c82ee8c8f18e432346d38e2a1be2368c7150db91b1638a86c48d4b1c5435246cf8ec61d8235cc7630e71127e383849e8d2b1c1c34a44a18eae128235bc7570e511aa63c587368d431e2c39646978f161b6a349c78b0d4119ce3cd86728d1f1e6c379467f8f361b622cfc7a70b3d13de3d384f680eb1e9c03a467b8f4e1cca278c7b109e116863d885a08cf31ec437a44cb8f3e132a2d2c7910b4919ce3c785a489e31ddc27844458eda111230bc76b0889102e3aa840a8beb1d4c20545a18e9e102a2cfc75108150cb6397832c84f71c1413d457d8e0609ea27bc70104f5003e33c800e899719cc00744a18cf6003a24fc67f001d126602b869688e303bc6d140fd88e203f2249c0571909074e02c81d2830703cc0c1413b81e204ea09cc0f10271045e0778116822b03bc08a411181de0442089c0ef022504de078813685bb0afc16e42e3857e0b8a17cc2c105f1082e07a820a876f0b141db42df857e0b7a16dc2bf05b5072607981c8891f0a9c60443d180ba362a1e7c4291ad506d6143828504a506be0d7828103690d462ac859885d7120c6ce4271854a356a064c7070dad01ce197835e80e31dbc264406d88220f92001c00317a201b40aa8ca280db2f4424c8ca317a2312401882eb05f6000c1868cab060e32b41a88c61017201b41e683e1196e124c11d80c901ae1ae435b87070eae1e5c37e85f50b4232d42438cb90c6209c2036c2eb05f6000c5e88307195a328c624830d1956))) (q (ReplayFast.packedGroup 6 0x33ec31e82250b6a122432184fd0ad2203c67b81030d61140e14882b10e16351c5d78e1707e62e8216bc67105223b2432e84ad0d020ac43858d4714a232bc28181ef05ae203a281c65d095a294414882b10e16351c14c8d6f0a0607c46b981a5051218ec0be819b0b4e3b4a734cb931c2e2e02281c2991ade35cc144817d0a0638862d382289ae712b410283ef0c1d294614882b10e16351c5d78b291c2e09945d08ce71cd207ba340cec9095a197429d8671040218147668e2103de38c41488caf05ae33e4285846394c6385c1f98a5085af0bec29a8d7308c6121416b84790d01388610082991ade0a240be8e210a053b4e2da8caf0c8a105420f8d5f1caa11842ee8b808a0712b414882fb1da238c42814ed1853208a236dcd5f08c1140e65785b50db6190c3228503082a357c230810d08f61a02766cabd181e1c243738ecd14c205c4767c09f03853b3614c828902fa236c765c10d04493b2629d8671052236c415887090e1635043738d470cc60a0c1428ec9195e3b2c0f7880f1ae6120431e4ecb8532354414c829105621c2c6a3863d0b6a0894321810309fa12bc0d88ebe9d932ebc55e8b2904ca027c0708d2704820712763c4231abd3b165028e5315493afe58b8aa51d7e2772761c9ad04c62a122eac5b50baa191420f8ba09d832af459489f31d7f046c75ec263197d3aee75c8e229d27289c7498a589d733634315806a9d6f0a1c140872c9bd70b0c6f54eb584060eda759c287050208a2407ccf919ce142c513826514c516ce10285b28ed3203c40984608d03327c6738ced19ee1da401e81510d01236e46d88df08c13ac62858a489d5f0a6421380df035208aa756c5d304553aae2fe80089aab32bc6aa8e1e8ea70cd427d407782f60a6427681df0ea606b4078807700b2040c08587411ab21154754c20300593a9e43682630ffd3a9614c8d591ade08142304ea3837e08f40704ea18552143c0448c610dba1e8c3d5816f04f219e434986e305360a240c88201160e01ac2f582451d1e051404c80b09d3f169c0354e9d865e1d2a74dc2f10c1d3a666fb822c9cc718247314e97865e1d2c72a4e8583b63a140ef433386620ccc0c14e958962183a749c0d501c50f8e0048413096216b41f1860e9d230aa430486050e5b35bc39682889d1f07d414382450232078a746cabf14c62e4c0b885509d171c4c06f4e899d0e394c1598b9317021c2c6a38e169d0f0a445318a511ace385a742c05902793a0e4ce8e5313b90d8e1b1822c849315541cf8889111a0db46da86650b2a17ac15384d5099a2c1c230811b0c062d6421980d501ca270c1244e8182de06ca6c8c2a91b2139fe10282889cfb10844544e7b813e039273cc70b1a8e1c246a083ef07e639dc70b8b1f1cea2e7273bcb2b175239d606a80e09ce7027c55f4e718896111c3074e079c0e1912721ce43045939be21380de9be30b0c6f84e6d80820b8a735c11b19890b5616a83589cd30a6421380df034a08141f3860e9ccf158c2304e659c62191a731c60508c1396657e83f715f62b741488e589cc336340f745518a1e154272fc66d1b1939762ff806a9cb7155c27081e90b313966607870b1a8e1e041f98af49caf10cc0724e55873601ca0d8c29f012a06c22cbc55703ce165a729c29118c239463d7868b0561393e2708e3c9c9b035421980e28f0f14241c78787195d392e100818a995f14246574e49821205b23c2c1eb0f09391e29d81c09c8b11842fc813104a5390e14381b2835f06bc0d9817b03e13906112860181ee06422fcc5f90c0211822a8c089032515362a6855108c138fe14d80de9c7b07ac71dc10302d938e614c81e7021a05ec0d64dc186063702000c0370001029620b83c280a301440524071860601c2574c5d517910b8624382e08ecf01343b3479b854e2ba231ec29b045118ee14c879a89e318f427845a58c761692339c63b0ce50cb615d832c9c6b079471a4e1b853a386a3b4c03d0ed131962168c649823107c6084c73852e31ca6abc2911aad1bce24286f286c7010c1b14db7885a36da37ec05d0df911c602184709c6f0a8c32a85290a32104c1d984609c6b0aa42b1812709d938ce20c838b08753226644818c9c631ebc3458c0e9c5f0a742ed82288317048c0c54e2d851e0aaa170c2db08560b82715c4b107c60be22a9c55308c208146ac4e2984061e4a2a9c1270aa613b2713c2250b02386221fc43101aa0f6421f83fd032938966bb8e238ce23632710c201053209c46a8cd51044919f633e80e29c3f098c159457d81ca15f405a4e1d813203920ecc2a503b1386e2e8864e9c330a1c13f810303591e4e0ed81df00ee1e4a3c2c29902061e143cd4e1785221e0270ac5610bf6197a709c383016538461c780b28eff02cc34d869d1a8219ec3bf80e49c17305c3534e0380b204fa700ce0116751d2e701837c87b71d2c1ed4e01929a09f47058e01071a2cd4707c42b01bd383629686749c170aa4546894d013e10c407286c10d2602cc0418d410eb209f4703843a9c13156c2304e07882a037a346c68d01c938161ce80729c030aa4546894d013e2cec21880e50d821a4c700894d05520e0c1cb838d167a2cd42aa8dc3065e380e6cf805b06f1380604180b31299378615485570cc109ee2fd8de0846705c4155827b046606fa379c03f0352045a235c03308d6) (q (ReplayFast.packedGroup 6 0x1d2c19783371d063a2404b8011020e04fc03f83eb0df205a2727c4df03d935ce11e83c8837706ec6b98e498cda36d26b9c1bb052235cc04c84d505561c2c3338dc31a8e0a0c31e85b50c8a108471ec09f154935ce14881bb05620a44384870b1a82351c39e86450b6a18f4672c2830ccd1e161158e190b6a13f432141bb852206ec2fe8ccb0f0a027c5428ab51d86333606a843319870aac6a180e28f0b06ec66585f70bfa17ec33685eb0c7e083416b829119860a6414887850d361c241558ea7199a2c3c59289bf00ce10cc2be80b10712020c7078b16999b0a44155829904c61ff4610836d0cca11841418eca8f0b35043c28cc705ce2c92665c4df1c79331e33c86e70236098c7714cc3950a2ad476180d51ae60aaa4f2c36d04f5275e08181668f0b0b9c4f641bb8c7e083416b829105621c243858d411a8e06ec5428abf1c2e2ab44eb80e301aa1e124ebc4330f0b0fac55a41bb813e0a44158870f0d2e1c2c6a387091a8217ac39e86470c8a13f42da822b0f0a03dc40781bb137e2c3c59589bd80ce131c0ad41bb8c7a07d43848679048a04640dd473d87f603920ddc70b1a8e1c2433c8299052218e431e822b03ea06ec3ca81a11cde279236ec1eb1c31048616b8e590492048235fce5d1c451a06100879b16b205c431d86bd05cd048609083f71c4513be04f80e1037e090411b8ce48243048451b8b610a162a540b8863b0dd213bc29d8ece8c770a5c37081930aa2020c5a385418536383a277ca9502e21b745a3829b0856037c1cd8e9c82430484138846384021e6c5ac8433054e2a5404f80e50d821bb473485ff04a6092e08c81c50a76199a090c4630aca118c03582a909c205ec5838889111a17ac7128d8d16b219c4311843301aa137407186bf0dee02a40f18119049607d46ac40a981520482270c2031ab1118e14c8a95013e118c2ad856109c213bc08183f70ce2198c141822489df14ec54a8b07139a07c4257811b197e330c0e2823b0dde1b0c07044e18a762a5458384ef0232071437786c301ca10cc1f78b5888c7118c32f83f70ce1118e5838a95013e0a64231866505062f6c58389cd03e215045b185fb027213822a0c26719cd118e2f586710bfa18a45ac843301aa039436086bf0dda1bdc2a081190236118c4e64541837e09e412544ef9112223432b84e1020605a426d8461040a169c31d44e1952a27340f88e6a89bb042c11544bd99a6322c11b8d1488c7040c0b4435b985a04dc65f424985ae223472c824906b6118c2ab849384020a6c31e822509123a44004446384021e6c5ac82a7146e2a540b8809f0866039436086ed07b706fc08c825086b70b5c1248a371cb20e7c2aa835b1b1a01ac33683db139a13840f48e5b1c9205ac0938ecd0a6e116474d8d3e87b72c1c6c6866d16c615541338ecd1d422d1a1adc555073e2c1c51b8a95196a2d1c1978dc306f2026417282f116b20fdc3a5843301aa2d8c1ad80e50be62d4435f83a707b50e6607b822484933964743824885cf027c72b424985ae22244468e59073e155412484dd0cda36d470a85950bee3082124c2490aaa0aa4764806a84932c1c72789cd16c6099c1cf8a95013e046c18c8cbf05ce163c2c2824885cf393c4e68b6304ce1554666839f0ace332424884bd05ce13bc66585890cca0a0c1cc42e79116221c17d85410efa1e0c6ec86b703fe275c5ac82e705e2331a18cc13713790b5e72c82d708c63b5c1cf855506320fdc24984d5052239e415844d59ce60994266c09f1509124e14d8ee101be1d2c19783f31d110c6616b8e5908c63b5c2aa839f1be2393c18c880f09ba19b42ca8db50a2e148413d886904c61ff218cc3f708c6396416b8ed7053215541cf83191b6a1994141839909aa1334673858506da18f411285a701de3b421ccc2990b3a16540d182248633393c2aa839f0ace0bec34085810b1e133466f8ce119b604e42778cbf093a15043c186b70e7a124c1cc8cd9067a0c6466b46819c9e0a642aa839f1d8e02641be837f081e1a0406f8667050608940d08df70b313b1e1488e7905551a061788555073e37c432c84b11d8e1a02407cee5101e27d2772c26f04c62caa4f2c9f51c2e2792771c79504f206fa710cd9f00223532340c29b051235bc340819704491a060be829b0aaa0e7c7108c210d0211820ddcce1197e06ec1e44ee18856109c7444bff8a1e02245ff4ed19da2118476fc5df084e357a76ec2991db706741124ed98532148408681b29daf0a441cf855505621c2c6a38ed5854e37c43338201053618f46b782250b6a12243228e63082a0cd4769c74b01bd3a1e1fb8e6985320a9c100863d05120894086819d01be109c2ef860504a9352660781711a921c22281c5df0451118e16b8e590a06118c148806b0552155c76482b10e16351c1cf8e871ca63b341f98e689d9b0cbc21583e306f13a1e5138a6304ca0fcc743407783ce38e403b4ec983ce05ec27684b31c9e3a12763c2050c1d35ce6a180e0901f09944df44638a063964138806b08c6394c407446385220ac43858d4708c535466a182b099831384528c1e90a3d203e3028201053618f411284891d22177c76388ac8d630a6c31e80df044a024c660468189aa1662281ce5f05af0a4472c8ebb07ee19c416b865f05621994385828304fa0a9c6a385030d0235440f746818522) (ReplayFast.packedGroup 6 0x1ad466f850d154a04541bd81410132032235ac29b085a037c04184fd0e790dee55e86550b6a0dec66d839b153a1304310437b99be0cbc1c1856f06f60d6435a8cdc8193020c61680b31b3e016c02c839519b2032465f4115865e024c55e89ad098633742758751073608ac08a874a8d2f020c04f82e7185a038405980b11b3e016c05c80490062336406183051c160ba2192c39b1d2d092e14d842d01be0234048824b101e0994081886d10d21a5a125c2b30e1e1a4c14d842d01be02440468e590106092c4178833157a2a941c780b311ce2af4552838f03e201fc66d84c307460c9466e424b85661c34342870f0d261c24373829b1cb2027c0598e070206089411582830b6a188430f84b70bd6092c0b44e0783e230b409b8ebf071e3b02629c5eb0ccd239e0818697844a08ac1418287040a080c2ec864b005a00bc3ab812d866a156c27d402f8ac204b47638666801f01ec14d8005041a2cb447388eb17662b045d8867104ca0acc384870f1a821a4c629809f01c20334068800f172a39640f78e06801f0e3c05980b5005e021c007407b8536001434b842d01be3a743358db71cb636b42e585d90a2601ea768c28f02e2368c76886de80f73b4c11280ef007e353404b802700f611842a78db509620e0274ec697198f149437bc66b1b591bae7688708848b2b0471489f7198e1c24155827504e606fc37586f71d3a0912769c2831d351a5e5608b2d1766099415987090d2e299414781711da3350404f87958632101c0724697965a0994159870f0d2e1c246a0879515822cb414d822501ee040c71489f702ae019c5bd82e707de2eaa3cac6791a822b0447688e903ea0a0c10282e71756155433385eb0c0e1e5461086dd13ed3b3e2198d4486d3357c1b44ecb80d63a14764c4b303b51cf60c8864b0e793b1e25381689d8b17ac0354e07965a381c5d94ec3965209945d74ead83e2339a753c1790a7a070a751c64b04553a86081822a998f331c74ec5eb1b693a6e2aa86649d1b2b043cd8bab1d170ac43848e899a820b9a743c66b1b193a0e3358bb29cb7148c33a4e2993ee046c56047858aaa1d2a3bec0b307061d2a315c09f153901fe04f89ac800b18fc0028ebb00fd0b5e035862b0ce1001614d807f0c7e0014100863d044a122416b42df81be00fc0c5811285af156403581bb0c0a3b7c748415b8712032e1648344800b01fc16f863f041a0b5c00240c785060a1c71440058ace06dc106855702b607a46c68e490cda0a44158870b1a8e031c7298b93000a2c5a063ca2714c600161328e1719c2312c221877d1836032c00280c682b70a44158870f0e1a1a5c3428d8d00d619b42f5880f0f0a394c7248e831726056c5b74e499b1a19b42ab839d1d991e164ce8a3f14c6056e03384c702b6187407b8e5a8e7b03dc11545d58e160ac226ec0f51d510cfe0f3817b0552155c6f08e85096613b216fc63f041a0b5c39e82991cb20e8c03f82a91ab209c4148833f05621c2c3878d470d261e1472486f905be32bc58b89dd16de098c1ca8cda867f0a44158863f00fe1cf414c8e5904e2079410682d707460a44385870f1a8e1a4c71186f905be32bc58b89dd16de098c26283951b1a01ac3148d1085bf0e8c1488b7713e62ca45c885d504c6019c210838909ba02dc32382df067e340a73cc38916ed39263388e488f0b040c3c2473d80fe0aa42ab807709fa079c2ab8d9101320a4415887090e1635046a3873d0c8d35ce100863c9a9308ec637460182fa0a2218ccd410dce3a8c1e4407f863201fc10082a705220ac4384870b1a821b846a3829b0c7a0a2411285b502de03dc322841507f6037c041818d01ca027c502407f863201fc14882b10e161b846a38d49053639ac657809f140a2a94285842b0c86037c2da80830c0208aa6a4c07f05220ac438786930e16351c18c863f041a0b5c14d8d49195e35cc285864707f635126b9ca3f14920e542158e8a9a930a4415887091a8218e455e8b2914c203840b88d731a9139762858171031d381e1328ce686330c6410082a705320a44158870b1a8e18f414482250b6a0674703431980fe397418c4e6b813e2af272ec29905220ac43858d471cb2027c55e8caf1549396604a8e0e863301fc31f820d05ae0a4415887090e1635046a3873d0c8e191427e85b50c7a08ac143810303e206c41d183191cb23b0272dc5b5045539666578ebe9c93203c673407f8aaa01fa709ce691bfb19b46d7c5ff1b611be60868eac80ff01fc0dd8daf0df2080431e829b044a122415382910c7e199c30285df0562109c385870f01be351c34980831c263b526d7c07f037618fc73441bb8cda36ba03fc1bb00fe1be604c8dc3013e3b1203fc63f041a0b5c0dd8291053601fc51382b1150a05c438586e10aa21be458b407f852201fc1584d699ad21b0203fc07f1c921c3c349829b052239641328ee101be020c05983830cce1d2c141832f066e089401f809680ff0a4415887091a8201fc2fe8dfd1cea2ad26fec07f0bfa19b43858d470e12350414d82910cca0a0c31e82250b6a174c07780e505ce0fec468810104f613f41b6407f8e16351c3848d4105360a4472c8e1704ca01fc7708a05155a31840728aa5086637f455a4e598e161b8474686f9873a0cbc2158ed280ff17ac3848cc70e1e1a4c14d82651dc2037c04180b30706)))) (q (q (ReplayFast.packedGroup 6 0x2224446809900b2029c07286bd1a8e18cc28b4bc19d5619c46ad4791806e0b5c2b284ec8c670a6472c42d7806e0b5c6c6451797be2d1c2da84210f210b5e01b81e705ad04e60338c30826f05ec14c81030a2e06b209ac56500d612cc7424037806e001414c8c6300fa040c3998005006e318c03e8103152a22244468299013e08ac72c822502da2d1c1028e19095630846cb8b6100b20e3c617863301f901f654a8889111a0a644e681370402027c31e8601044a043403e81351bf6095203ec13b095601f45e04137952a273409c81370956027c5e04c63800a318c6338b0698c700dc5e88005152a00dc4e6811b197e099c5b18e1b18c530c60908b3a97832f046188c2c98a7177c1134c47865e0e02618c155186101f603e80aa982b311c2738c0d894e199a5efc299045608a40858ea8953b2a745ef4bc389ce311c2538660977f14ec6294463876e104a124ce151c1219920cbcc39046e307a01bc0371c0e001410681f108c609241008299044a065c1444249952a027c4e68b07027204dc255824916c6386c5df8c0d02aa3052124c26704922f0a231c005006e07c42318e13160d118e0028037139a07c454a811b013e381c0028299041a39642318b469c3703541f88b5888c7118c124c24900ce2cea231c24916760e242be843316b2362c2318b629c1733445ef814f1929118e13384c719a2163c6644037800a07ac01b8463160d00de0028a95013e040c703820d024200da043c53b0cc900de0028b6116760e5444588871c0e0a640c2820d045616d472c8b470746108428480030c821e8c3d58d410d261a1c07080b30aea03340688087006d154e04885529c0f00145b24c67840209422a9c299011a3aa4112451798ce145c2a94275855209d26f9c4fd0ae92c3e5948b0f09822caa633c5211c711e9604881aa806f319c01b87a49b9f0a9c30587509aa70a9c74d4cd9812a312e2158072953b2f540a38bf691cf0a44322480f8c16199a3a8c5550ccd1cf62e884cf8cde36da093c1e9024e133c0b5470783c605740ef4631853a18c2375c70905651b76292866f1c35124e29286dc801f0fdc1d14005801e00142ea84928c6310b411580df035219522eac6691b19124e0028d8d000a003c3368eba85bf158c00442758ac615747524005801e0014122c2010489092e2e8863c848b0a9c2ff8254800b003c00281d58ba219a46db4005801e00145968ac103aa09d453241d5800a2b04596829b1cb21be404f81d5048a092c297845109e6199414182250206068c4fb8e2902723af2125c005053639645ca8ac1013e07541228bb1071e2cb416f8083049602ca16fc29b05be354a122cb2d199627dc131824483ab0014560809f053639645ca86f9165a19b45d8838f049602cc04182df1aa614bc2798631165a18f411582830206068c33389f71972075216fc6f911da23a45968287050a05f4112827b0206065c33389f7095e07567148ebc80b70424115400f800a0a6c00782010c7a0894244805b04e2075421682de83ab080414d82a50512089431e848911da3a4412981d5092501ee6d1828f0dc2175202dc005001e01ec02d4399851e05c41588df3031901ee100829b044a10b406f803f054e1e6c1448edd00f21c9404b83330e960e6c12886fd03a60e0202dc2011cd229941478e8c801f016c6c6800e80b70e6414d842d01be020c002800f00b60aa46b786eb0aca01ac6af873d0e0e1c24385870f1a8219e4370869300f6135435a875114c501ee1548607096601ea3a8c5eb055229845248a270ea20e3c13286070c0602cc04c8e8f0e5a176432a848504591c1e1588707051e298a03dc29b0e121c2c6a086e10ea20a3c407809903c60a1c03d480f8e1e1a4c3848d4101ca02cc2198ba70eff0e3c5c4475194b210cc749473d80d61594041842d05363b34197873d06aa0f8c34d86930caa03241c08d410e1e377404c87070c0e39da39ec5651d9a0cbc1c183e31b8e02ca383c2b3056209941478a268dd70a6c34bc42d01be024404682a909c205ec14d8d6f085a15946af802d01521e4c0f181a70266135632a80c91bb90e66002800f1c46016e6c68e830cd6016a064c1810ea501de1c48dce80b70a6c59682a90aae099415987090e161c3c6a086790dc21a4c02d8a65051e01ac72485eb172a022403b80991d1e01ee144816f0732063203bc0e1016603541c48bab07de2dea02dc557055223b447481e71ab201dc2768205184212cc035400f853601ec007842d01be020c0648c131b5a13f402d8b2b175e2afc7398ba306f62e4c72c8ed114c50dee1c7841d0efd016e007807b019236b414d842d01be0dec0f786971dca135461a8d9f1c42016c02c835519e231bc6628be919e60c143834697801e01ec064837b03de339a1bdc00f00f603246db8dad053610b406f808d0122146c0d381a919ce203c132822510da21a414182031bba00bc01640c9853610b406f808301922cac5d78abf1ce6092c059838f172639645318275851e05c437582b084971a6c3498d410dce1c3c07082b3056208dc13a81be81930a6c21680df0106092c0f780c91d8613541328a85144e0a3c0b882b10e121c2c38786e70dc21a4c0e18c7d0ad602ca064c2b30e121c2c387870d1a821b84349868501910456286879e81930a6c21680df041a312c34b8abd140a) (q (ReplayFast.packedGroup 6 0xbe1478192800b03f4002802f0c760014369802f001630c4444888d085a03f426a863d045e08ac1418287040a080c05481090ad6031c381c15d03c51356444888d053a176c2e585d90c962d442b584d500d6181c2f58b5901aa1d4a31dce4b160d13d627a8380805f002c61880051112223414e80fd005e18ec38181f3085a0a7427c87730d6219523b9c205050e0a0c2ec856b1d951c0e3698005001618fc6c446d39b1a03f235ac29d04511ac66fb822a8d3f006c00880968c77080427c4537853a176c212865486c70d143b98c60846b159476641c78ab2370a090c29b06c60f2a005c0fd02420a94100800b000a0a6c4468889181a319c10082a518f204c40e38e7f08c108862878b9082ff05fc047870283130624321418788f22f0a090c0fd030e388c00280fd001607a44e6818716c62d940178a37041a048459d84c71b1a39242c985890b1e2d1c28783891a69061e75c80fc826b1164228860e8017381c002800b01fa00bc51b829b054a080463c8e4b181a089435881130a6e2d1c01f8bfe8017381c11a800b0f3603f400281870aca223409a4187805e001451b8b61052e0a1c0fa863901fa0834110812116760e542b28b071782077c5ac809901aa038462e86bd0d8213dc3498187016508d607e829b0f3631e431c800b005e001431e8a37160e2d842da8c0d044a0a5c285853101ee337c144816f0c76063c65586bd0dc608d43d58bd901c5049e369879c8017002c3cd80fd000a22342ab8127026b0a1c0ed80f50d3e04d2093c0fd050e223410280f50442155c0ed8d5b0d6a04d201bc4b30c1d002e3cd800b053635bc07e8c79005e001431e888d181a3a7c09385de80170a6c6b780fd18f219b400580050c7a223401b4127824e1b7a3cdc2a901f91ac621586b08dbf0a6c27c8e6e8d6b05b42c084d70192049a089c225181a044a093c12708c11a7e31e82870406077c11780a88ad7157c733454187c60e02277c03f04550dee215829b1b990cce1d683cb07ce0baa192c3b5082503f63d3802f01fa2f5c334866b03de1e6c0b88c31085a0a6c0028b61013e13bc5a8832506f608041538b470ad60a2434d86df066637ea277c005013e10b414d85db0caa1ad436f86e51a821a241738dab16b237fc5a34325800a2c1c3d3802f01fa2f5c334866b03de1e6c0b88b61013e22244468c31085a0a6c5a8837b168e0cbc20984ef064a04e42b0863d1c6e081475a4325865e2d8c0418c2f0e96199c32a8325070617ac2da8b3b0166130434f86850c3513be04f80830cb619643a5838301661a6c6a086e709dd0d6614782b086670ccc2a08083011e1c94059818308a20d622b5c6e707b50d6627e83830ad615bc1ac864919e90dee286837a9bf70a6c0418e408dfb0e6c37e4dc78232391a1bdc08906f536ae0448e1099b722a4456802c98c7357c21588ac89f3303427c822497af2f5c07e8db71b5a304c6188005111a22245a88b61027230ba618c42d1c7d30be54a809f09fa020c1bd8b47065e0d543a54bd7800a03f46d685130536396c6db85d90b9610b4017888d1112118474d82830536037c7108bd70a9e3a6c6da8283096208941bf8381020e0c5207ec00501f93036112848904511a06242822a81fb00bc6068b6103de2a5404f802f146e2d942858171041a048431d868116761af43748b07072a0b9c07084ef037e2d6408c811b046e17f430389cd19be336c07e816a981b2d940178a37152a32d45a3842b0536037c5efc555065e0e743a54bdd8cf611bc1a18409077d2f661fd810097af37dc1124bcb88563812390c39d0e411e9e0028a948f3700bc0028a368ce7166c72785948ba713042ba4551852e31cc6d58550810f1b9c04381c287b317cc1d380d507b11296100879a869b0d34037435b8236099c1ad4151890211ec2ca407d97b22f2c0a88bdc806f174c230827b0a9e1982017c02f1d4201f2017c037053201f4081802f0d2e146c2ec85cb000a22344448e3508c1124e2528c0c805f00dc2ed842d00fa040c14c8005111a22245a88a950c66089406f8b47013e0a0c14384930106154c5b0837b09fa00bc09c86728f4b19ec349834701660c9c6e34793868e10241e147918be61d4e1d3867d886619f234bc17b03ca06b209cc55b027119ce3a98ddc8c6312dc0b445178a2e326c3d38be68a2f145c0a68153191901f601b82990d2e00dc03e8cc703e101f601b8631000a00dc03e867311122234270817b0532176421684bf01be09d43c94673855201f63398037000a273454a807d18ce2c1c08d8cbf04ce2d8c33fc5d10c6119ce1538037000a19cc4e68b07152a046c5b18267013e0d6a339c28305321744114457d9d4606b22a1cbe9198a051464f4517979a051c5eb448b85c6122c02081aa897f0a6408587a4838b069c06f4159997e06f467041578cca198c2ad8e62827315846ee40b5834608aa01bc0b5055200da05ac03705060a645ed8005139a001401b8e07041a048459d8a95054e2c1c08d8139013e222c4438283053218cc31e8b47044a16d41c480f70afa02d4201869b0d3e3504373867f01c207140df815702b208ec11a849102f2131425f86730a850b5e61081378ea6118201bc03704e200dc2b280051c0e00dc3c882d70a2e0b5c01b817b000a1e44444888d026e04d228bc17b03be2d845e08b590866) (ReplayFast.packedGroup 6 0x9341278bc5034a066c5fe8c41015e000461e830706d630ea02acc3919560a9c332404b809614ec758855b06ee0dbc32e8e47027e07bc08e816102c601546558bf91a2a300c0578bf080ab05041188e631d1a11f426d805502ba087c7558d2b00062fd46988c59060200d4251415d9a2a343c5f8830504710476025855b095a07bc08e848f0c06380c0ae8248823b012c2ad836f0cba14ec76b81ef053e04fc2f582591956082c5fc8e831a2a300c144811d015e07245fb42599d62391c14f8e63020a05a40e9c1d3049d012e09f8665054e32ac6918e0319a212740f78185028209640b184a719522fc402580330896183c1e6879b1a4a11d437d86c7182e0bbc1f08d0e889700cc253844b0b4e139469282fb08ea01bc36486fa84b304fc33282a71956348c7018cd103de050468d82590c061344692846707c20fbc6878b0f1b8218da268c15d0bc1096609f8665054e32ac68d8d231c0607bc2f58e83023a15a45ec8d1e846f39cc11b42499c8e3b54230423999a212646874237975e2bec5318abf04462eca09fcd8d027e0504673823719fe36bc11c8c351a92133211cccff0cbe075c1b78377198a33cc678823909320e54594423784b204fc67385ff0bfa17ec11b8c351cd6065c26884e309b218ac1ca8cf3074610ac1978c6b0ab6311c1e8824889a333dc0b58c3507a233c45f4830707ee18aa11bc0991c063a0c662823718dd0966002813f054610b46db8dad0b9a17143128daf0db6279409f84d104b2065c37a4259985a30cc32f8d5f0ab609642308c25047221a24f2ce471c2a1bd632f8d5f1c11189621682a30c4a1b6e0b686f301bd0926316816a827f363409f411d9dc204720aec10502d104fe09f815d1b5e133473581ef053e092427181610c560e5472c83a31a2a34ec11c8cd28c6f0a7c76f84bc849339ac14f863707ee0fd43158e5905c20e541d18d3717ea0c346954197813e20ba0aec13f1b5e057474f8c39188a0fc4741823b183d05760ae800503de36bc723836f03ae38542ad819709b209242168db70b8a1b6a124c29f07e2396474183f5097a327c5b08af917623b045d04197827e36bc0ae81d706de00140f7829f0c6e0fc41fa85b51cb207140b48e8301ee12f464f8b6115f22ec414887a6827f057429d800503de0a7c6d7865d0bee35bc0e28eb113ca065c12484d902d20a7c32e813f07a200741058e8d034a037c1fb83a30de9279632e8d6f0bee075c0cb824909b205a20aec15d0cbd18461468d4482bb07bc6d7815d013237ac0cb862d02d20f44623800f06fd11ae1d1837e832f03bc08281a313c905766d781ef038a17f430881411d0637c40cb8c2b02c205741e88c3f178a308c2358c3a9be336bc0f78e471c063a343168df0993f0e3c64f4df182d204140d183f706da0e8c6f8827a9dc303545d34edf9cb20e8a741cb07165a0a4474144498046081c2244edd8ee626fc4dc825d1399327e64f8b949d63318c47688df1d62223264fcb4715de3b045c0411d96522d845d8829102392fe61ba80db034a104c05d820a823b2d8408e8af897ef2fdc5fa856f17f12f0e6628ce70282050c0a58c9f178633da763ccbf1d8e325a5e1c47f17853b5e011801d015531ae6af8c6a999309a41368b6297db33240a28bec9dab1d5c01380aa9da7027c53a4ed18a5617343274ecd81f2325a763c14517c1087e10f8b60841716bc1054ec383ee091a760c29104ba3afe6b38c109d7b1dcc6734c99884e0a7c04880de838b36b421682a10389190e6a3850b1932190c10d8c4e9d7716ec57a4eb9837a331210fcaf904d62eba0b9c28d043d02160b980850325355e2858d569d6b069c0f74eb185221ab2755c38f1d4b0e545b74ea3851a0ac274fcdad054610b40e281ee9d3b0a4432344b1896231aa74bc3a71d270b241df4e8f82e20a4c27b41b18a4e06c272ec295020103f607e837c97b3068c0b446e98f4630445ff418f8dc213dc109818e8447142c0b882970c72088c0e186e90dde1b846a386c31cba03941098bd89d1b0a7c72c422184422e54532850d1761088611085091d6108861108a609c1b0a847064e839d9e2c92740c2a10b8a194273bc25d1be939a61508288823b097408e4e67890e17920b3c10502cd393e07b8e809c8f009400f80aa9c830a9c6fd855b0ccd38e629f84b90ae538de2f9861e9c53146c2958e629c3717ac30f43db84f207d41ed4e1387ea19c2703c5c1174937ee2308e630ac2199a66fc25d055532ae6558add19be2b3a655cdfb19be32aa6fdcb6304c22c1a6f1c20904a536ae0fb821c9b13079409182a509d933d61468cf48f4f07dc12e87a69a870a5465745cf884a173a69ac20704a933d613582ae99bf09741328afa995709ac5954c5d8ad2187239cc6a3056518c607b86308dfb09ec2148738839f0cbc0e78c470dfa0df2407c4fd0b6a195239cc5290b9a193233ac2a7101d16fe21486750ca2146429487388b7316e42df84449863350c7264c2f8e1238b20ecc1d9050e062a5ffc3f516a12f5e103818a810f05c40434bc18aca36424e1c6bb0dad04766f1811c848f035421982471386038a3d3c2ab1ac2087200dc01b03051e6e23d85e08ee71dcc5678269160d1dce12f826315b91d4e04f8ac08da700fc112463b8bb61ac429b45418aca150226ac28f031d03f61c082f10745))) (q (q (ReplayFast.packedGroup 6 0x2bc72689ca86cf0dac1b3841b1361067e14382830e9e0db41c0416b8aaa370c14d8e6f0cda0df41bf833705de025c6c883d102d6275c0818e2682d7155414d8e6f07d605ac2cc81a9033e0dbe112828306d90bbe14d8e6f0da60fac141828706d908860b184271abe0a6c73781210cd619b42aa82ef082608841d8839d06ea32641b782a906e50dd66a683c709dd0bbe14d8e6f084e357c19782ef19320dbc15484e106e735bc054436f8132367c02c8bd106b7372c20d841915562e6c58e835b13c50bbe1978d4d1c420fac36982a900d60a1c1028ec90c1d0bb620d8419169908861bc837307c61d2a0b1c5550442058c2c9837d066e103c1bf858f1b86048414d82ed03d607a41e880df1a96025a176c5550442058c2c9837d081e0dfc6f58121053619ac33680df05de06640d082ed044a154c14182f506db199c73f8e9485df0dfc3bc81ed055201ac17781e2863f0e4c5ba41bd853635bc754828882c70a6c335866d02c606f4081822b044a38642908dbc837b08842aa81631b2219ac6e181c5024219b418f8383073e163421e8dcb0eca1a2c0e2836b06da027c53e8a99037a26921b6c8f912b224f40dec26703790dae1b385e905220c144d84367981e0c1404f88fe863f155414d837d06fe103c06f831f02d6166218fc29b0a4206a46d386b082d712a418f84e91b7e11fc11541638aaa088414d866b0cda058c154806b05de077a0b1c367070616341cf8555044204840b18107853605b40b5810707a20e04207831501bd058e21e87650d1619ac2aa8dc3038a19b46e5836b015e058c1b681bd87f206f41e88cb91b890db613389a5013e23e20deccbf19c22f8466e814d037a26921b5c5e906b20a44182899e86cf15541108dc3053619ac336837d081e0cdc06f80970da613bc6de848108f61662176c0ef01ea0bb21afc527073a3362182c2b31c3e09bc59943038522394447342fd898e1882177c28703ad0bb622f844f18a5096670b82911acd09361978e4908562f7c1af424388621a3211cc0991b9508de6fa80e484430a6c04c81210cd6088472482368443088404c866b046f07146e54231945a288c70b8a2a84472edc1e4422197be383a10fc76503a71a2c15941c58836106420b8b86830703946a086ea82430a6c2aa8201054e0a246b786670c0a182411081d3024218040e241218aaa370c14d8e6f02421a7c10f4121884e357c14d82a704020a2473780790aaa199c6b78411066a398c0c185dd1b7604820e9c20103a60942110c555054e199c335866d04020a6c0eb421f8aaa0a9c33386091b9e0e041be839f05f1085e208838083af08a42d381c9981a140a0e2c29b1cde109c0ce8d5f045a177423041b98d9e10f20d2c28f0522245a0cdc393071a2dca0cbc42f07a9061e01f816c82c719b46bf8a3b12b22a6465a8b4a827f27f414b8a9a8277117422a860e815f29f4586893d160632d45104087870e174a03fce1500fe14641b6407f8b7e1bf413e866280371204299400b9a8219e41e480e10372090a000c0050002002c1538edd05523ab2005c01b00161dcc000807e8017006c005829f000236340f886631b5e2f0c0e98ce7186a3324769401b800227344dc801b137e097403fcd8d1d59006e4dc89cd051a123c4f684331b1a01fc6a2400b800207cc057800b00360a2c1518ebd010d02be00081f30016006c14582a3010e36343328daf0a7608dc2618cf7178613ac0c386ff096a321c0cd4087939a26e44ce89f70562190c3854055825e095a00dc01b1ade002c00081f31b1a1994331853b0ab6158402b8ebd1372267403f89ad044627da00dcd6f001600040f98d8d0cca198c6d7853b0ab6158402b823700aa2f0c09d801b049d01564e689b9133a355c4fb400b80022d844f98af914c209a471687091b1a2af473580868003001409f8001015e002c6db8dad090216d42168d5f054636340a08cab034a198c32f82850ab615840e28c35032e13347358ed300aa301c23081f7051a0ab42d4870b06e20d9c19786f119e233cc299821d02c60e3c0c2848b0e3e33b20e2c3750b5209220d2c481085a0a8c2d385e501be1bcc0b684a707e613920cdc22119f1002e09f8001015e002c08eccab19cd02be15386630cca18242ad80af054610b46b78368815f0a9c332853b1b1a000409f8eb119ce02bc61a8197023a055c769829b04023032057c001054e199433186090462363409f814106de0ddc6798cf102c6126466281291b3e30040578be882c70c0c17e8cf70c9233b202bc42d06d1000600081c51cc100060058d8d03de0a7c00080571cd61d4c76982950cbe14ec3568e591c7905861488d4480af04fc00081410cbe198c1538cab1872349c0eb836f06ee334468a8d0f00ae058468d816319522fc401983051b91058618182ed18ed057627e8cd880033634000404b8096381c57e404b8b7a3aea000c13f03de002c0008e6b1ce6065c3a98ed3052a16f408e8d250a72012c2d385e1088e0fac307404b827e34940c28141054e1814332853b0ab63ac43568e63020a1e6c025411d9ce609ac02ac09f1529012e68d8d25195213046d0871f1a11000609f804b187232ac24786050002058c3cd8c231886085c57e8add15ee0a447674001827e07bc02580550a763ac461c8cab053e30fc1538d6f02ae041461181690282) (ReplayFast.packedGroup 6 0x1174476888d00321ffc37a820d04d200ac1fa88c10bce170c628402b8dea083444688ed089a117415f82c511ca17841968415083e0f2c46040198dea23b44468019005607ac1b0832d11ca137c16082bf07ee0bfc44f436185860afc20a8421115a149c1b0432d84d60ad614882ab9ace1b5a107c70b1c5900ae409888d041a23b4226845d057e0b1472988ad08560d643858d47182223041fa85e10795006610788130056008400c80270ec623b41558cdb1ca62232155c33918c5083e10783f707ea23043f188df113e0e54033802b0042006415f80271d1a336c1d182c918a9083e3f1800103b31d8c33841018aae077a075c2a301bd019e3f1888d089a008400c80270dea00140ec80671026045c075826b042a09a4107825d11ca1ffc43683f111a2040441980ab05ce027c35e8bb91d1d04060918b130c5a05a2075c88d0fc61bd40ec8067102600142268019022e0a343d982b5057e0aac384870b1a821b843788d4707120fc41fa88d1118210cc1738e4d017e03041d380e5013a026c24f84a10daa040447682a3085a037c04180eb077a1bf2075c86d1066140c07c87ff01d6048c5898627199d040631c841f0b86040463985a10a020cb21c4c7d711190766002888d089a0b0422e82bf07ee0fbc1f988e511a223042f2826b0b8231d46868d0707a60eec3b1860111d9019e37a87e3111a227c74688ad0fae0fc41fa88d1118210cc16483a7083a019c134821904ba1ffc1df886d0e7e350407282e7013220cc0f281d880cf227c3f188ad07120b0415f8beb1a02340c183847f00ce0e8c26f87fe8faf227c3f180050dea1134160845d057e2394135876311da17842de8bef1a0e0c0468647bf83ee09843ccc5f3048d1de61488bc68ee70a5475f4763885a357a3a9c8a50fae1d4c4404757909a211c3df8753871a1d3e0dc8c0e8e830e5c21d4361812a0d82393c75b1a8e304238fc38d0875053e218814e8dff0a645ed46fd8432086c65046f58fc6001442b46f38aaa0de2169c3bd05a5120e07884610eae00643a042ff89060bfa377c18701bd1bae2ed8bc8898f0a5c285841b0c8d131626389f5175e13145bc44c7898e27cc26089d2898f130c2638b7685a300f416846db800a23f2364c38d172d1b1e02486b089630b04258400d801a376a358c30d0e4d1ab61c5850909b51a36346898f0a1e25ba346c50d0a1625ca33cc397013e190a32ec4310ee1192614b850b09b5190e218841b0d19190621884da8c6f0994155462b865e36020a1ce0b0292050c5ea40e9807a03a2312c62512c60e144b7462587260e345b8460f87220e5c4ae42678986099c31046018f32239a19dc5bb084218e41d3842f0d9a1d643ad846f1a8e0efc320833b0b41031e102856b018d174e148850b15ca0d622e6c5d108f916fe2b885a98d0e1d7a2d3c26b08d101fe334807e8adb0d640dcc1b90e21157e15486608a3314643b145538a52175c32a448389060c341838ce8862f0f2c18b82ea87b310cc1ec453385423b42290c29b15d103262af80c884671bbc11945038526322221fc5f3087d136e20d8df889b30a946ea44d1852e1912254c2010951133663089068993027c6e544a983ae0952251c29906af03bc07a8224829f053c21d413781ea04da0c3c357030d04de1438205026d126620c841713b1122e1868cd6890733ac1808cee88ff34141808d0a8087010c16e42d788c205f416b42ff97ce2f8c17f8be488fb0a7432a4469843e10f2233c023002a025a1f1c0ef07c5118e216865488ab106c20c89e288970a6c73743e381e606b21e3c419082e2d0a1bbc419082e2a821bac3830132090a1b9c4c91af211a205ec3b501790dbe20c841712d10bbe1778964820f106c20b8b568087010c083436d853a377432a436b84060814231435b85361374114433781de03c40b4419981de0662177c38512e1004e20d841912e50046009801101550b6e1c68b34849b11bc1df4221854e319a0cfcb0d1c9a2d7a0ccc0f102c9065624182da830f120c736416b854e18146f1416381aa052a0a7cd9301c5052e218819501c5051e100856c824310bc21c407d8242052c0a7814702a601f20a5c12102aa052c03e414f979e0534647412182422fb40a1814f00f904866528c9302922f4a083c2990082390a05ec2030179017e335866d0aaa0a6c09081631cde017c2c48593049a05ac0cc81a1020e0dfc1f5836e820f0a6c0b18e6f00be19ac09085930b120934083416b853639bc2aa816b06fa0dfc19b82ef012d05ae14d8e6f020f020c04c83f31b96106c20c897316ea0e4c6e940af851e0a4440d405f8aaa08846e18163084e357c14d8e6f01060484335866d02d60e0c1cf858d015e32646c8810708220d941f5818700be38ec1ad8cb9033e199a1b3ce4d14f90c1620d88e6833f10f43b2868b0ebe1a4c3ac8d41033e38041828953062b393449e4305813e02dc03389a4833f0d9c15882910609061e046829b030e0a0c11280bd18fd061e046829b1ade06f40ce8552820f0a6c2138413033e0f1c31e40af8242058c110829b02d616342aa8dc31cde19ac33680af020e061c18a41078aaa19b4335812102c608846e1816b0b1a02bc213838107c6041a057c29b1cde0e0c21386df05060a1c33381df1972067c18a803f0a2e0fac1ad843d0eb21d946a0868b06ce)) (q (ReplayFast.packedGroup 6 0x384218824110d102ae73b8e4c805309740fb81728043027c121400f80420a8407980f5051202ac0148db71b5a149416a80eb0e3220e41548eb5001e33ca16ac0f301ea0a2415482a708b6113c22f84a30bca237c04183eb05a900a601082a1015603cc07a828905520a9c335866901d6020c251845b08ae113c00b801f0052117c012882119b6214c444882f11b632ac1c7828d013e1a8c15642d59042214c43488e10f7e233206dc871056502ae15080f301de14b404a81b28043005c01280eb012e0cbc06d80d908ae113c22f85431cb6148c337839d0e2a02ac0cc82d506a2008427442d581d6005c01280970a8602ac06c8e5b03a215ec0cc80f101de145c5b841d188b6115c227845f0492370a055c017004a03ac04b80d91cb6257400f857f1b860744055402185aa008402f80048a8725742a182a903dd150e4ae82a9033203ac06d80d90a852dc65d887fc8a87005c0128097065e25742a18db70caa0d545b94543802e009404b895d01e203bc5b880010a862ec63fd87f70ff22dde2188b75851e14625b8c32f01062dc45b9c65b0e952dc622b80f101de0e0c1cd85450a2e1ff459787f890830e0c21e476b88621daa12fc25f1086098c420415982b230b2572c29d06ad21c6572887104ba2162389c0990e252cc621887f10fca0a443a786ad07061a643e748af87061a6441c4821904210c441c8b710f9120e61c68397115d20864108835904a2cbc3e4482188622dc45978835105220e4598882096e31f943f587c30f9e2cc6132821f1c652cbe4468b0f813e35a2574c263055d2b96135826510811aae07a80ef0d5528ae12e87788c03107c2dd86009453106c19642ab84d60aaa4f9c41b060a27966c1812093c70e440dc425381e203d4153825293b310c439a479181aa1e424ebc41b0871270630f87a1056522ce15480f101e637ba424c3e106fd136e14b850b0722136a1d0c8b310910b561d082d4916716f445946298c52094a0a4c0f9179a325c0a48c8c937f238442985bd11d126763f587f10b7a1ef24b7c0f101de3b1a4b1c25d0565097e12f826910bd25761518d6e902f03c407a82a704a11c0638483fb0e01201640b88050b7a206a27dc60b00d5103e289866504fa0a14329840f09f50c76419831c91db181c32f48e58aae199a346c68d1216244c284891691bf3a3406f842d0a5d23661788c8691a3035413085f31a9d21be1a18409078114666a88e7a8303060428c41a7834e251a3fac42d01bd069e3fa8b31034e03ae21680ea8feb2c2459481a70522106c3a7888111720e0c27e8c4b1631069e5948b09034e0b0c59841a9883617a20d3c947165210c406c80db161221bc3fa8a291d1a024458c8419071a22e421d8243051a1d9404f8ad10d162a1c15981a70b9a0324597836d04de38d44e041a78a56069c0d48019044923262ed8eaf0a6d1fd64a38b0916520a3c1ac87110d9e22e458c87f507e62c44460c393087922e620c838d0cb922b620c850f11010f16164841d0789229623d8d8686b710bc39a4023804600741ad489f8c0e180c230488d886239ea440c2911cc921b6151842d1b991fd659083cf0bfa28a21e7c32f054610b429683cf012a39541708d7c8bfb105c2e2c28f0bd1125e2fe85c50f1e197a053c3a7086e125c1e1408182f602340538080803710b46d68db7095a006a3c7c5610ab6118238cc0010fbd114e2ed83330a6d1146228820108a6111c3fa44ad85423a0429986530a361182171c4ad0ca613cc1b442d188ee1e3c38c82d0818f0cd42ad837c808301040c382e3090e195200cc019018d0d6e00c835a85af006416b436d80320db209bc019026d137600c84dc837b00640de407f803201fa42bc0191c51213600c8dfa908f0064720456b803215aa09cc0190271153600c854c82af00640ab40a9803202a213ac01904e91cb600c872c907f006475b48338032398a409c0191d2109ee00c827a8fff006461047f5803239122fcc0190bf11f8e00c8de68faf00646ef4515803214523d9c0191bb91e6e00c8c0688c30064230402d803200b23c7c0331bd11d8e20f83028c5f18bc3cd47579d1e1c2a3a9c3970ee10a0614382810449183e07c81908043061c733865480330064218860f087a1d646a080e50132008239fc26f05651cd620b84388deb0a34605462d8ba208aa2efc23906fd11763a18734889b0e5c2344389872e06e21bac41b0c590d861cb843c804300846f541d9986a3ae467d41538836134209dca9d028a054c66a40278132374a010c01906c2183c00c8027089a11740ec80210aca0e246af8763084e177c1d1843d06ea1d643ad8d411a8e0fbc37a8c110eae18f410082830276198a37ac6f50fe916fe2df843c8dfb2fcc18746f591b20b9c41f41d98032009c0ec46f38ba235ca36acd6901c91aa61488cae8c5b0a44605462584ba0a34666460f87060082161c41b05830a442f4402787ee0d8401083890745008616080210586009c63683788bcf18941c5860e8bc310dc1cac6a90ebd0d863b18389072a0d821bac75311910406154810086c30b04161855507020dd41b0434b86960aba23fc05f1d350f4e3358d52877b099415943bb8a4636b21cac41b083222e21c4c42b1abd0d8616082c30de50b162928c64857f148c63240678b823572015c2a10f1d00663b18067089a) (ReplayFast.packedGroup 6 0x3c409d851701b2115c0a0844f09ce16040d68357002e1fac3de87b704de3b3200bc01f01e204ec077851701b2117c07a87c9001e226400b827d053e0a6c40388430c5e03e464b8c9d04be18a40a140178276050400b80f5012a044c00f80f1027603bc04a88070292210a04ac7c9001e007c078813b01de145c06c845b089e03cc1f181ab0b020254297414d81f2140a06cc0d90277007c0cc813a828722542de8842827704ec00787b48277200c3fd87fd08aa04ec3fb85d3100210c4148801f01e20ac43848d4101ca02643da85190ff215540ee413b803e220427e829f07c5046e2c785851b59037618786fd1a6e0c345fa40d981e203bc0a18cd1195205145f840af88422202012c13b153a32540a68cba803f046c0578d8d0b1203d422b844f08be0aa4396817303ce116c06e80d91c0a007c44487691ca622a200fc11b015e03d422b844f08be0aa439680dd1b1a162406c8e050b26079c077801f0f92201c375887b071a000a00fc11b015e03d422b844f08be0aa439680dd1b1a162406c8e0501e6009400f8017037a19b40b981e704820a2c3858d47060a094c402428b815e03d422b844f08be0aa4396828b0561094e1828c61074105ce057811b03ce07a41208457089e005c079801f08be03d407780250fe2200c40d82a911d21cb46c685890b2606f406e80d910b603e40018393071a228472a88b48237046c12080af02e61fc447882530552149a129c899103608d61cb856c8237046c3e4811b112205cc057823503ca201c124c4310c9108d605782a90a4e07ca08dc173015e090422d8457089e117c07a82a90e5a149c06e80d90a62046c3f2874f070601cc41c411b83a21edc285811a83a30e5c3a741738e3209043ef800510a623a444482910ce2094c434825d0ee622f41f480ab1199046e31d87c8815f02bc293845f089e116c22b824903a2046c12080f1046a196c32c84a3066e1f7c417888910d2214c04f825d184e05cc61b433788be113c22d84570492138c308874f115e2cc211ac0af023607c40e882410e320cdc11a80950c661a5c27e84e309ba184644887c90cf22092271c4310fe2226441d885b013e184211ac45b089e14bc34b80831042138c2f388350e9e1fc4597883a83a31a8c057411b815e07ac0e887fb104a1f2422d8457089e117c124809f046a046c42f86a3854e149e14f8d6e846b1f240788c2b0b2630a4444838d046a21ea0e8c0af03d6090414f82351ade0a9c3e9829105621c246a081d10f9e1f0c2108e4d06061f642da8d8b0d561a8a0e8c241015e07ac14f8d6f054e1f4c14882b10e12350411a8527060616d435581d1111a22e441441d1905e26fc17381d08fa71fc441d880310e6027c1318183086223a2293c41b1cf908d604a85270d2d02be22f844f08b6115c1248241046a20fc0578899100e2094218809f083605c43b5888d10f61b046a086ed0eb2070c21d853b07061a62057c241046a20fc05788710fa620ea438c2350836090405785e8909b303c3848d41111920fe3f887b70f921e9e20d82970bd108d641f81ef048208d43d3483f83de163c19b81ec902f15546e147d3886214623d3c45b08ae113c22f87df11d220bc3b48cb5115119261cb86488e03106c6c78c10846b116c22b844f08be0e746c6855504921a620e8cd8b1199036e20d805f01b61c2c6a383051d3a201428783a1046a0742375c01701e6007c01281e905521fec0de80f910851b1e14c81468613341c68c83091a251a8e3f587f10f7a267413587788d2f03cc077829f036518ee3ef84dd88362202120c4dd001e1f2412087bd051a094c3e180ab07e21f6226ec00f0f921f7c21884dd0fa6105c605828d15ca1ef226ec00f0fd603d471787bd04d60acc3848d4107d6205c3ec8e4d0f8504160828696895f12bc65c865e8217042c26e4553875e18aa1b1c50f06c5118e0f38d6c806b0a8c231400d806a00322a6c3590e02174a292c26b069512ce14687a688a7109422942d380760b4a0aac1550d8d090614e824084a717fc129440f8cd6103a011c2a911c9005600a802289330a7437544778852154a074c47701d10b5e142883e831f0a4c0c742338e2208ca0cac29b09f1010e0ca804283b3153416b41cf839a073a0dcc2a7109901de044807682af0a9c0ab40098012060444f40578832015c0dc81d907d6276a0ecc455082a015c0ec89ef1d1a0e5c4e5856d133507661f581b9882e272420b8455093210544f383971d1a15b44cc405788aa003c20c81b909320a8c075854313c218ec4ef866b0aaa36d46d68d8d081e015c259852503da38840ec89a68c77106424c89c708aa03ac1cb85a70c7626d22a1c6690b9d06e60dc8455082e0a8c1fd852d13ce0e5c2a1866913d2272421e85a70eca26dc345863306b226622a1ce0d1332272414785191b1a26a2296c66b1cb506e622a81b9082b148c37b41b99d1a115420a82a30aa614b40dc800f087a1d646a0888d1c9a150c4dd89a50c4f01ac2b281811065150e1ac82b1132a0a3437589928a5b0e4c1cb83f313a9115620d852d13e223fc22a83fb13a23a344cf828f0a320ac44d887091a8203947268099138a071c35f452d8836105c4f58dff08a906c60bd81b086970d2c21c435185520a2217cc6270cbd0b5617c837e848303d40778ca282e70acc3848d410306))))) (q (q (q (ReplayFast.packedGroup 6 0xaac6ff85148557238c44582910fc20014155885483bb015c0ee82b9113608ec44542b98572235c475843107d2231c20b84ad074309dc2f442b9857208ec3f043498132236215cc2b9047622ac467800510aa116c6ff88be85730ae41a0c23b119d0ae61a0823b1b1623720eec6691b6e16d415185cf06920adc15e81dd0572233c45d88a7082e0efc706874508ae203215ccdb7057236b20eecdb71b5a12040ee8884869319a419c82a3085a36b46db85cf0dde0f5c15c88cf0862138a15cc48103b90936078866f1c2908ee218845e80af08ec1d080570fc2093444582b90e120014751885485730fec3f082bd057235043a382e707aa3b14418424d91560d246a0843305ce09344184349885a0adc15d87310a2e0d0c1a4838f09fa1bdc46e424d857a0ae4126405784760e8415e82bb085e102c25180eb0106113c43e88630a4e2cbc4158057087213cc3ac88b10b4209dc3a94057885e113c43182bd05720f3c24c884b051a10f43ac87650e8e1a2c0cb82af0bd609a458980568a4f0e5c1e988b089e710bc15e82b908721d643a381970bd619ac6da44a38476102c21783a1071a118620c82b705761182205c42f07420adc15d87d10832102c230c4a301d5102e1c587e7085e113c1e987c4874313cc28a83a1085e11821d0c4f30fc222ac205800508660fd41d0440b911618e447180050866102c13588548a2f020c04480df053e2042279c7f3116e23ac20c842f071a0adc15e82b90576145c21b87590eb61d1c33d8197068617ac044881d053e037c21384f3118d145e4758419085e0e3415b82bb0945145620d842111550f5e1e788bf083a22aa1e7c4170832228a1d0c8bf0742215211dc23b079e10bc22f83d71d1a0f3c21787f311362074147844f10ea145c31583b10a29145e44d85530a3220f403586bf0c12036c39045159136024c28a8519107914562b280a91b861afa230c63909590f5e1e7842f056e0af415c8461118e1fcc20b844f10ea13cc28a85eb10ba065c14d8bc907ae1d2228ac417056e0af415c84f30bd6065c3a4846f077e17fc2e088f289e7105c21784390eb23504446806b10791186217845f85760af431c841b0b3e1d6c4eb43cf8fc210cc47582bd05723a344458811052214641e7835888b7107c23043a18c720adc15e82bb083e170c1d0423b8476222c3f082a30a5a000433488e3057a0ae4219800510aa09ac14682b30a320f3e3848831049b1d1c22f806a84770a8c215823b0f96093443f80df010614b44498397165e05fc413424d882e10bc15182b7057a0ae42968893072e10d43ac875b0ebe1d1c2378687032e0efc2da80351b6e13f433488970c2615d211dc2a304760f3c296842f05460adc15e88c3082e093439a84f30eb619a4237845b1b6d125e24d8438879f08ec15183cf0a5a1f9a1e7ce8d085e0a8c2968815051e14640bf8836847708ec74683cf072e0fcc21e87650d161d7c3508e8d06b214542318808879f1ee41ac87110d9e10f41c883f30f9908ee11d824d079e1f5411a880a849b10bc15b82bd082e1cd424b85030eb61854126423b885e0adc15e823b0fda1f5433484170e6a36dc3ad83d78b6a093211dc42f057a0ae415d8397089a10f43ac87650e8e1a2c0cb83d7056208ec13b828d0b42105c4628865048a213a28ace8d07ea15b440c4503857a0aec21c834b0eb209dc2d044f58836279436b44f38a5a23ba271c2b7057a0aec5de8736896311dc1714041854610b402080ea895b0af415d87368947020c2f08342892f0af415c81971b0a0d6a228c88b08a2238a22ec34308ba0f02231c2b70572130418843318662007a230c2b7057a30442e18c7088bf17ac1ea445584be36d2205c2bd05761084205845486830a44210834088b716d41df4341856e0aec1c78509068232ba22bc68b06b1115614882ae860716ec1814451856e0af42dd841f18e2385a227c2bd057203541eb874d0d8a39321f1c5f301aa19f21d0c7770be90db60028954833b112c14d8edb0dbd025e0ce809686d300144c543578a6e176c74c427f82f609fc10381ad08c600fc00b4337866e34b41808d32866f0c341838d28863f0c7c5ca42f7961e39ea0bfc32f054611dc43684250826154c0ab81810762007c054817f188e0bdc00b41b5854a06d2025c04b15f62e8c2e18bb2863b0a0c6b8430f9be600d2057c509015d003e27984f48013003c00442e3801e189a145c00f063909ee007878e84bf003c44f4253801e0b8a120c00f0959006e007801a83bb003c24b41d9801e114200cc00f003106f600781d88373003c1b6407f801e01fa0d5c00f09610666007885682e7003c0dc4159801e211a0abc00f0ad504e600781388293003c0ab40a9801e02a20a1c00f106504ee007827a81eb003c3ff40f3801e17e2078c00f0fc503be00787d681b7003c28a40d9801e1eca04ac00f0f3500b60078368803f003c2304017805a003e007801f0536005a00fc01f12de04ea00bc00f04fa005c00f80f1027603bc28b80d901ea09bc134825f0c522162007c01f01e204ec077851701b218d404a801f01de03cc078813b0a2e036422b8141089e139c2c081ad0af60d5c6b788b3054e097c007882f1c8e0562007c2a7003e115c078813b01de145c0a0844f09ce22cc00780d90af6163400b80db0fa5025607780f3003e) (q (ReplayFast.packedGroup 6 0x167a2d1c09101d5167e154828901ca02640358565006e078a251c2ab0945165e039856b885a11ee334847a8a5f09ec3a544df94ba0a3c26f4505872e1064044850d0a0238cc202834708ae1cea280c4570ec9139e044850d0325137e45c8b8c89a714ac28d801e89472cbc549446d897614142ba41c79d1a140a0d8ce350aae0aa426f866d0b2e19842fb80f4806f093c2d78036820314342b8407380e62eac5af81b100e6040452f84e708bd06c6039810108be297c5d58b5f046a2eb2080c0731756071c251843103ce05ec080809901ca35043ac843103ce117c0d8846d171d128e039845f1756071c55d84a3093b22346a08759086211b620c871e838f3a34039845f171e2eac20c8bad072e2d7c21882431c66026404f876515761a2c15981c70d7e2c9a0e3c26313e207945e0414d84da0532039c45f093a01cc236800515ee0a4415887090e1635046a38c11173a134c72f8ba9065a0fec21080e5171202640e344d39c263632256c4d714a11276039846d093a2ad218cc171013e097418c8c2e893b117c0028af705220ac428c870b07f6351c1968c1117520fd45ce4483873a118a236c2c300e511162188438852f0cbc0e1c06b195a104a085c4a10a5d01ce039845f16b2106c0858b5d1c46070c51a8297086211845a7814515b61b5c3d686cf07e6134c21d41c388be01cc5ac810b16ba388c0e185151689070e1c6841b086210ec3ad8d470dae2b6c0a2c2a908fd042e0398e5f021504ce36784388217042c5ac845f16b610c43248e8d1469042e0398e5f08be2d645a2838d00e62d6c28484310c8238cc3248643052a1d6c3af8a3501322b6c6a3868702f630642b880810df216d429d863d04560a0c102810b0206077c0f181a302660324241407388be2a4c5ac888d1a821d6436086ed0d261af46a386e1013e10c42b58639095a28d414b8171038606fc27b849d08560a5c20d88830c8a191c21d846d0b4613f42808383072611140398695010606340588145006637b2256c4ad06be15aa0b3c1eb02cd1616261826d0c4115b614b84608ad7117c5ac8a93168a106c2a5c38d004112b6256845e8a8f0e5c3bf44ad895a2d622a0c01d076d0d3604184fd00f5015e02b834c8a63015c2dc449f80ae127a265c057099514be02b86168a4f015c6ec444580ae1112250c05709410c8602b83208a2f1ca41d880a8831f351c31c818f183914560f381b0891b03dc2464503872e0e345c544f3852a1ab2273c431051e0d6445c870908b62e3a271c099102d134e1c98b3888c719b423144ad952619e45ad44a386be2e3a13fc0f504fd087620383c91c9e087224bc6830dad11863c08d830e69117e4bf843108c225fc24b89530cd2260c22f8cc713020a84746896b083238cc1c5865d0eca0a343458933056609bc13288fb1812250a24bc46108be38344b58cc7130238cc3b2868b08be11846d6852b085a11ec0a4898312860ef44a9447b9c2a0902231cdb50aaa17dc70a80f5037a134c2ca446188c225fa113c10d044d1186230898482bb0e0c0ae446188360b044a9445f88c225fc22f89850546254c487846313020d6438487111a821b3c0728e33013225ac39a897508ee154c315827b10821ca2231c45f130a243c4a9866b1b5a13f46c68923055601ea22fc45f08c310c44bf445f92fe254c487841b0ba6260422f88ad12d5117e607870908b7350422ace1d102d114e20c85e888a319ac015440f854e182c15c440b884a025432643e98b6a2f221f3c2a70c0a199a1ebc3b30b650f3e2a5840e86670cd420942bd8c16008a15dc2f1065e0e6c1bc42b78ce20002155c08301d500a66b0802884a7129c0ee84e6830f0a8c170818701d508ee216832f08260ed417a80eb011f023c04980168453195c12941dd88f611e401a4187830e00d20e9c54707c9015e02b81dd047608a447588cf11c6074c1fd88e305562374216888b057603ac15b83d708a60ccc1468854856f238c15d8e8d0fc2204414781830a320264418832f09f615020e9c88b0556237415d82b7057a074c1e78855051a0ccc45f85c1077d0cce157870d0d0a0ccc2da862109820f9c44e433381d610b419980348743182c1d08674879f00143f042bb84ca09ac43584a510a90aae44582a3056e0af4296866b08160f5c6db848f117e16d443583bf04ca074e0e987448453015c0ee823b04520aac479889707d6231415d88ef0cd636b4289851d08a90aee2188417095a09dc3a987ec855708a402b81dd04760aac20c84170576114443f83cf054614b446187d5089a09941358865094a0fa2228c3eb0451113e135844c881719ac6d68db70a2602541a0c54f11d90aee20b8419116e37fc46342ab8452015c0ee823b0556226c1a0826504d621d4252885c855708a415582bb108a1f2c21884390eba372c342809f104e13ec03588610bd6098430f85c107d621fa1d0c37107c90aee3e5843108721d7c6e586a10132027c41382a908fe224c1cb846310ee118446c887c85570af415d843107421cda114c05703ba08ec46b88d5054622143ed82ab068209ac1148850868310c4281422985460adc15e826510ce080424c8229117616d421884968557106420b88a7117614b4469844d04ca09ac433849910a108ee1a0823b05550fa64278dff10950ae633186670aaa19c2155c451117e) (ReplayFast.packedGroup 6 0x10e31985e707460fc433880431a29005e00b8e8d0745005e01383f1053e3a341b785e7002e10f43ad8d47043210b411483e10bbd005e01383f106de179c21e875b1a8e086421680eb011a024410f801705ea0f9411c811e843f0ed419283e519660dc467242198ce214e469c8c7b0a8d057e132877880c7018c12688f480c709a4131892a804f0fc403180eb01220234216815f004e0bd41ee8371002e128c333402780c603ac0af8cc71d1a0fbc2f383a301060f94013811e82bf018c6638e8d07de179c1d180eb010610b414f822907c2009c1bf41558a36001c01a410d885a0a7c09c8561006a134c11483d680c70fac0314065872e1b22031c29f021a018c1ca8065038a05546e780e90862372c21c809f0eb61d946a3868b0976239c2b88a8904ba29e20aac1c5053e373c07484c902a32a6453e826114d903a602f847f1b6a0a0c0eb406586be018e0a88e8d1c4a018c1cb838d0b2d018e08686711d1a38940a8848f087a1d646a080e90a720f341f783a31596322c5fa8c591a72019403180b90432030c353806101ae22341328a7881d304343388e8d01d105463388e8d0abe054429c856f080e34e20a8c10d0ce23a342af80e99c4a010e106848f030a0f341f783a30086322c5fa8c591a5602e4024803101861a9c60d831b00c21a4436580d702aa03a425e8d370006057c257410d821a05441af821f038a11120a8ce8d0b3d043608685390ade3a34692867107de0b6c689859319c5043614f8633038a02f42be859f00be155423f8db511da0a0c14285eb0c0606f40868ed9045a020c02385b5114a054424382f507060e7c4e087790a620cdc5be459f889a38942cb838d08d1165e5cc884d154d15f605e8633053e15f402f855508fe36d44768283050a180c0de810d1db208b40418047114a054424382f507060e7c29883371c0115f6338855f080e34522b8c6d7052216ec31b8acc8adf15bc5708b6b0b862d522b7cda915c616ec56c455f872e0e345a4454992a2256c608892c8a8f14fc4c844df853e02f426f453f927230444bd45338a76311a170c41b082e25f2021c29f05c2010a298c43d1ba202da16dc39305b5130e2698034897f0e5c597412582f607946b28125097e130a092c1e502060492293ce311821141e132844c8a070e5c57844df81be011e0468046840f081c73444c3811a005a25dca8b12c629ea25ccb4d1686304456b44a3850632ca203c3ef07450e560f3817b0552155c01186750c06181c74280f506fb04140de432387de179a18cc97107162632140c2611c35093612e88f683f70a042be41f9828637820e3c5c10c41014e1358e2c807b00f4039841500a62e245ac845f007a01cc6638a590112071c7438ab4838f331c52c800515ee09345d4826b1c5a1c2c3708da309fa1bda0dfc533027505d620c82c9086e04661ca834480a7014c01e841500e5014e029803d023201cc22f8e8702ea0e340df417582ea06fe5238b77154505d620c837c8233331c03940bb882e10645bf4053807a01cc20a807308be2d146638a350cd61dac2cf40478122005a01ec073085a0a8c01e845f000a2bdc0008ba716b219a45d4826b05661c2c387870d0dc21a4c343868500a62ad4154806b0aca17ac08c8a59008e0cbc0bf8413173a0a5c05d85c1003a1fd4144861d00de020c0b78099005e15bc0594047800a2bdc13582b30e1a1a1438786870d261c2c33d86e1085a0a8c1468b890a8e022428684e7038e02dc05985750ae20d140ba8047097215243bd86b0823317ac01e8ba900e610b4151845f174e3a340bd85471cd2071c01b89ed03ca13b2029c00515ee09ac15987091a821c3434286e70e160a344658519013e101c75380e109463a3452c81711d1e369418c81bf03ea07ec0fc853f164a046402980d7054e096c35983230bd6149c29884bb0c39128e0028af704d60acc3878693171211ee1558e10848304c463440fb8a0e03ec0c841cf839e078a0e3c4c30f3e203c30e403d80e6117c01e83970a06071c5ad8a5b08620a3c25182b102fe1c445cf86cf0e6900f623d845f048200f403984df14b60a3c32e88b9082e2e2c0bf8b9e89bf11ec2b2806b08be090401e8073085a0a8c21884df065e05fc2098297003a1fd4041806f0a87026436a406f80de1a6226fc45f00e6363433484df0a8608d45234543886222e42828e33051a1d9450b868b056609941378a251c96266a23dc241007a117c23d84a394b62ddc55b447b80e6117c11a84a314050df6121865d013e0a3c501424180e610b41be824105520a8c0bd828908be01ac2b280370fea078c0418026848319a429982411d02055c2fd855e86fb00f4039842d08be0df4746847b17162adc20c802088f73a34151847b1546128e1558b2e88f710c420c88b91c66090c1468765013e1a2c55c8a73056609941378a83181226aa1bec47b00e500f60398b5b08be165c51a84a3036e117c039854316ba10b4151806b0aca00f45a2832f02fe104c14b801d0fea020c6e9809906fa01be623839b1c5500f6218841901121434719875b0ebe1b8433d86930d0e06441a38345016602dc2b88575010e1e7c01e8329013a12e4037877b0a91150e21882a30cd2150c5a7841708761d646a0888d0b3f3634549459780e610c45ad82a308be165c251817b1d1a2d1471987591a82))) (q (q (ReplayFast.packedGroup 6 0x13da199c44d06c209943b2868b08190bae1bb835d0bd21e44147807913f5044e089892706c21d94319868b0a39044e0758429053a044c1f985db0a6e11dc1aa82eb069e0f2c1d7852e822718cc075837b08520a741c48201028e044c392871b0666105c490823514010cce1538dcb013208843b0812900de0cca1c4c431065e104c1d283e313f6246c540828f02b3105c3a94097807a24741cb843d0eb235047268a7d02b201e6100829d01d6051c11286d300f2025a0acc91d072e10f43af86930852080448e829d01d618cc31e8147181a020c2e587250e3602cc04c81590666311c037805d044100ce0198ac5002e24a41c4850286bb2a444908aa10a0a2802019c3eb094a0d74218837708721d943458017081a372c0a5804f019a00cc54b8359140d00ce3b2868b0a461d9434583bd0ebe1a1c349875b0cf61b844118a91123a27f4547855f0112026c28680cb032202dc3cf803300ad0d7625283eb08620d7454b8ac3155e2a1c20b826506960a3c3198a0686bb12941f58431002e0d7448e8927123624044908265051e123a1aec01708620e5c21e87590eca350434580e501320d74291ca990a3b0d64504435d872e10f43b2868b0ebe1a1c28e835906b9147646c8397151a13042b9823b0a6513fe54d841b0d0613fa281ca9b06b2282a27fca97098e27f2206c40d14f913de06a814e894f106c20b8ab2827f10c409f4437882e17a2206c35913f504fe54c8a91153604fc23041bd871a140a05acc13053202d40de440b8cd6304a05ac5db016a14da1d6c3ad16050cee1c6833a87b30e4c21b435d894a141c4fd4331853a017c72d42d987e200f2145c6090c0a036c145418983ee0a4c38581890de236aa093c8d1024e38da0c4c6390e121c2c1e48d4703110a2e1ae8d9b05b20cc202cc05906fd09f629585d700690606291866b079e14b4205827d0a9e19842538594812b19ac1e7828b012904c610086b5053a0aa42ec85cb07ae055c63481810262036213dc4770d32154c13d43d7885208a40c0814284670c841198afa83d7194432984810291002615483d90cce158c2ae81eb01b214a41eb800887b30a8c21686030c0e08a400481810a5207aa139c03f02d9091e1398246807f0a8c2168c83007d098e1ec86771ce902561e7866b0816025428e826301dd0d06335834108190cfe1e7866b1b62182419f41bf8cd206fa1a8c42506a1089e10082a10c12050c06c822682fb0e54096c17d025913c60258cfc8643332413589f486230c44026806881970e1c0654069864201a217ccd410f29006e3348e1505f2156c00d44d583ea091a0dfc2a91ab6198c2ae81be846f09ac11b43298d7639320bcc3290a7a13fc0bc84f08943091c1398cc288eb30c41ac4351872a1952131c1430e5d08ce13789b8841f09bc15641fd89560d42017c4fd010600ba07fc60f04d21b8410740a384de0962045c6390b66143c0b882910d7a350436186e11a8e13dc3848233005e135463981fd1c5a028c050808b08ea128413186cb01fd16ce12e81f70eae38b217cc2f91b6d0416150852b0209081e0bd82a5040d167e14f8026888f2d0c3c88b4a862f1ca418b428b888e0a2a12dc2a70cce371c12d43958b92175c0b9433f8c0a050c07783948517153c14541f9879e19ac0fc851d0ca506ee1c58770836319b42ab81b103760cfa2cec2e507a9166e153847e8a3700d4295851b03321cbc0b9436b86d60c9c39b4599811214342ba86310321165e1438254891f105c1a542bd891e0af4338457d851e0a345094571851e0a3448140fd8aca03f22a3c38d0db114fe091816889cb0c9c04c853b01f91336266895a89bf0a9464044bd84be008a25dc6870f3d04561c58114895f14341c584af0dca31f2257c4190d9e1ae46484411870a0e344b3439f8a760d1c19380fc863310641cf42f185e214ec08b406580ca0c621abc29d06ad029e21780a6874310441d041bf8cd206fa0cec287033911ce00b803c83b30a940ec42d388e60b4a119c28f0465128e1478d66814f105c053401b81e2006a249c0171215121e20d8486881b19ac1e7840c890f0a441a5440d853a121c06c840d0c9e1474077825f0b65121e14e80d90ca111e620c841717050b2e2848e9c82170b34165810a880f2a2c1228a7a87cb142426e43ad961a3184510439f8db2318428784050ed90e5614e85d90c9d0de626082c90625045e3ad87a50ebd00fe08b803f01d50dc6249835084ff05ec13f435183ba139219bc59d0b360dfc23c82f105e613a218dc09d0136128213fc12f05120826104813104fd07ee20c8417170906f608181fa82cf059c128820903790a161cb838d154d059e26b8166849b1e2472e422d911a2a6a10fc88d152d08660418dd283d710a40dc400982ae0022086c2610c3d03d6197839d06f103a60f38bc0811b373c2aa817b00460aa40f386030c0e3a140de80f5011902b66798c35015a2fa2046c1eb09ae1662036c2a1084a0eb4301860709a60ccc04a865480870e4c1cb8b10802f0fac00b402782f60d4200bc3f1004e0a7c00b8cc701d20b84218843905c21d6c3b28d470d161524021899119ea24ea021c53f18f6239a00bc3ef002e18cc1d1806d0c06181c021842d021a134c26f81b905ea34fa021ce25008501b631983a300d6010c216810d01d6137c3a582f500d9) (ReplayFast.packedGroup 6 0x1d4c13b856500d616847388135064e06ac1c041d182be07fc02d80eb010600f40988117082e07445aa4117886210e43ac8d411c9a1d7c3498747127a069c5828397074e02cc04c856500d617ac0cb82e5188e2c0c286811683ff016c0af803d147605d45108131826201e202dc23900b6057c25280090b8a105c20c847903f60dbc2838b1480b708e425282a9086207fc0eb86710872356c331875b0eba15742f58d470d0a097c11f85b500b6036211fc8e714d228b4132861e83ff00240ff8417083229120ffc00903fd08e60af8009047108f627285be84730f1c0ff40fd929e0e2c2868347064e03f20ffcdcb01320fbc1d18565109201aa0ebc41b082e295a0e8c17516090706218813e83730b842f441a588ea2cca0bec2c3145905d606a83e307fa052a0acc0d5198503660af8159028a03ac21681f3032a0a0c14382051d96158c2ae815701b21a040dc404d809a1c8c3b3415f828a388a0acc20102b20a7427c80ea82b3080414d875509f2112c0eb413f92b205644ad40f5882e0d6c1d3849a81af12ec3af40bd8b8e1cb205cc32f073a03d43a582f301b63812008c03d07e2035c0898011017a11cc1a084190a9602e205ec0d7022602f423983eb086204fc20b836f16ea291209fc4c90b8a124a06bc3eb017a044c00883c7027e035c2a5847312b210c40acc9070ada254209fc3c706820406264895a81af0f1c264894e817b00f4008811301ae0cc4218835f1bfe02f420d841705c22dd452b40d780220fac1988107017b02f41ce829b0856037c04782f50472178a008c03d07e20042061c397004101862db83a90bde07fc2d24011822600f400b81ef00c2030c29a867119f21a3404f8c350022353422581c502ea0082061c01707d603ac0418e21064610c400b8b2f06de10ec3ad875f0cf61a1c06184a502b1030e4ab8907129e14341cf810080c30a6c01e80bd0856037c047813f1bfe19c46378c4f008a00f400b806102ea05f417080b9834a17a2030c0b901060ce45978cf305c20d4c1218ced014200ec06186a70a220184265871d01ae1f1c3f787e905a6057a09fc29b0856037c041801707d604fc0ba817d038224344bc807b072213f44af82bb027200d20e0c431002e105c605828f12260e4421880171816372c147809911b224220bec95712a20e4420b894d0692372a0bac4311cf60e5c6a087090eb2059c1ac873514a5059e39a8b52827f0fac14d842b01be020c2188017165e129409f81590802105c4bd890d128205c41ac828f00f60994384870d079213f466186e70d0a08f411f8035038216d462e897882b310ec3b88765051e1a2c48a83bd120904fe1f580bd053610ac06f808f12a2105c121832f047602640f085e302720d5401a4113806629b4019813f022624640ac8a77058a29ec148835f117229ba0acc033123200cc1cb874f14f604fc2b58112827f00cc5368033027e0b0c53d413f806627e40898919051e00cc21888b914de0afc1fa8a7702b229c2089c03314da00cc53c8919022627e4218829f027e29ec20d829108c2121c3a98a7104ca09bc53b842714d626842aa80df054e1ec433380470c1204a40b3413f8066246408989f914f20a7c2398017103e3a342168a6f08320e346e5814b0242027404d80cf01aa1d6c3af876514d61a4c34581eb0e7e04fc53881498a36192c0be413f88de0ee41d382ab016e00c402b813385f60fe2018c2cd00620f02089c03314f229b4019843106b20a3c384871111721d1c3678a6f0e6a29c46ff8a73087e275c1b08a6b14f6025453b405f872e13da019c03300be0b0c08983f51521044e1f88a9306b61d646a08e4d048a29f204bc3e9060901ce1c2817480bf017c1fa803280bf017c23980330cfe3a3449484a715560e340a780d5080d017e01983f50066017c39e8a9b14160a3c25385e880bf017c0ea8ab280bf017c0ea8a0a80bf105c218805f0ba218b4075803501ee020c27e819102661b9202fc431153624a4562828f0ea500ce019805f05862a6202fc09700be00cc218841b08721d6c6a383050b6a18f4141847e80bf00cc04b84310c7e106c21c875b1a8e1d646a0811300e616d42ee84d113fa11cc7268a7d00be0522039c29b07d62f241b38072822718fc09f8a911d1a11cc48e833b151d025e019809715322b0c0e88926812f106c04b82c1152d025e218841b08721d6c6a3829b0c7e025c5e485b5060a306427f85090c662a3a04bc431083610e43ad8d47098e1d646a0863f012e18cc2398e4d14fa0b2c53f4097886213fc1998900806700cc0898097158e2aec1ae83fd07c60baa1aec14b01aa0bae2cd8a8a812f025c14e840b0a5a0dda04bc2eb0296102c19f8cc7007a035404b42eb95260bac3ac835b08162a42175cd411c9a0cfc53e411380660d0454d80171252282c14788b90bd22aac6ff84a6812f27ec2fe8a80806700cc04b8671158e2b1454d829b12521134132826f151626c40a481090e65025e218803d012e2a5c56181130872052c3b280d50d16069c39f8359040226bc37f8a0682270ff420b83e3155e12640d34097807a025c08982eb155210640a580d500f22a22175c03d085a0bac03c88c908620ddc21c876506ba1a2c39f435d807a052c06a843112362a044d18753074e1bfc13b836a85d70bac24c8333123e246c20c834f8716)) (q (ReplayFast.packedGroup 6 0x273a117c07f007a1d646a0842f1cf61d7c349875b08de0e5c1148a911532208c089841700ce030405f813301d62a34041839b016602dc001809b013a03e402b422988561abc0358565052e0074075871300dd015601e875b1a8e1b843ac8d41023e00444ab892d098e3934149895b127a00fc151822908ee1ec4075808f0106015448e81ef02e236740c680f911f101561eb805484531d646a0875b1a8e255c263895b00fe256401e8e4d127a0a4c370842b12a2170407a82c701d6020c099894d07361c5427e852918fa0b8c48e422193ae2d020dcc107024106ae07c826d1379059e1b08166830312dc29f413187e6253208fc11f02620604110823103720fcc1148415035506e608f8181044210c400881b91b6619c428c8239045e36345054239802236cc50d8a1f08361d4a0dcc11f026206041188431002218fc11c828d0a320ac43848d41037108e61b08a1a846310c400887590eca35043458e7b05620a346d9817f022506ae46081aa845f106c514875314cd08a600888c114210606098811f0022240c2188181044224545148cf5122e1c241518d4101ca10f404c838304f508861fa8131823e0884117843104520a3428c82b10e1235040728099026108be21587590eca35043458431111a039404c82b1065e1abc14681130aca01ac10b85ad00de37942a0422980221cd450a4221823e24342188735030300442b883fe823f0a3c218811f06b2146438487111a821b3c0c089d7037310c407280991bfe205c01e8e4d06c210f40d38383041e1afc56241818862047c1ac87091a82039404c87110d9e0a3c28c813188560d8439a843d0706205c55785650e521aba08fc1311bfe04c40dc8431002214044eb803d086210ac21c843d07fa0e0c0c081750d5e083c49d894b19ea0a9c38482b91a821d1c2f580e507aa0264172811e841f154c19782a301d605fc23b852e83030e0c4c88181131a0e441f98964826306e40088501026210c421c8735087a0b844bd8931054633d4296870912f235041c880e50692257a098c03d086210ac008843906b610f4170897b126204c44a08383054633d415387091a821b9c07280990d5e1ca42b28229089224841db81710b62096a0dcc28f00fe06e41ac87090e22350436782c307ea10c428c820f007a35dc1f684a707b22a7a107ce4d06b62c8c55981ff98be1afa0f0c19b129506e61fa807f051e06e20ecc72706b5075e5708adb02ea2b220d5ca411452290a0d2c2691d99066e12e815882fb066c177415388220c7c4b9412987d600f2084ca311d1e2a3a06ccae30972318450740d7851e083a04bc01d0aca02a419781e08087025c366403387621aba00ac50d0716035c21a40118086083400a8011085e00cc08480d907ea05f206cc0d9041a0a6c08480150066004421784c9029610e406a875b0eca351c345835912b624f41f4815281b3083400a80330086004412280d88213010c1068015002200cc2e880eb0e7a00d4379808307ea13f40948417021201ec4a884bf16a5042648684bf14a5025e2d485748087010c1068109002a00442178033012e106c14d844b010606ac0d2873301ee0e644ad8b2f072607461f98b40834b10bc1e6805f034a0a3c0ba8519129506ae48b8a3d0a322cbc1c983f31ac5025e021820d002a00cc008842f099210e40a5875b0eca03546a3868b0536025c1ac895b127a0fa42684097920a241c04b891680b71aec17340438212112c041853709fa083400a80110066010c03d805b02ea256459783f307262cfa02dc499127a2cbc1f983931601010e084844b0106083400a80110066010c0ba8915165e102c02d40438932241459783f30816010a094c42f099210e40a5875b01aa1b8449e8da312090426094820d002a00442178033021205f60eb810716ea0b82084c20d002a00cc0088109040204a4217843909921d9409f868b0c7a0d642da89f3122d055e00e8ed700dd04a614e820d002a004401981090252105c0ab80eb0e66020c07b839912a22cbc1cb833f16a5055e0948419082e083400a80330022243452282e701d635040418759065e2cbc1b083830f0a294a094c20d002a00cc00881091b96026410080eb085a18f403c8221054e065409c86af0ec204a40374109885e042420b81ff026225045ba8b04826311d40ba8b54821310bc0a584390992036406a876508ae24f206cc4c902960354482405f96be017c5b54019947628840ba8a34802b00541fa801880bf05d458640198032057a02dca67072e245200cc01507ea00542ed80d9045e38bc1158eb305060814101810902ae02a43834015828a016c05e801900be005401e81310b8a106c20b8475164504c602d801500be02f400c803d03ae052c06a817c822f28e45108a31069e28d202fc05b002a041c14d83f1007a02f402f8431022e10e404187590eb6037c6a08d47085639341d6405f9472241c02f8a20817b0aa414d820103b22f2460680bc80330fc402d4015885a03ac2e8862d0496173427780151d6612146fb82050506055c05487030031016e0af81ab03a2016c098803d0b8a105c23a8941046a069a0d5c1d100b610c40d581d70872052c3ad8d4701b200f406a8e4b046106ae0e8805b085a04c401e81ab082e07fe52a8175144506ae21884391b96052c3ac809901aa288c48281a7074e) (ReplayFast.packedGroup 6 0x2b7c0eb81130a1a005402181811365062e21683c7002224b44ab82930a1a0e2c1558347095e03ac193891d08ce070a0b3c43108721d7c349875b0dc21d646a0803d12b22b840328b671c9a02242a582930a1a139c5858a990b7e02cc0b782a70a760264035824f03c504ce03d804500d200444a7815302660fbc2188b430e6a1d74342875f0d0e0f1c2648a8f00222cd416d8e8716862d2c56b85c116921304154861b177e15ca099cb4b08622d0c39a875f0d261d6c23786e1078e253c2648a8f054600442168ad70b8221e401e844700ce03d458180c1017e03ac0fc80831692157c05980fb01360274265871702660b3a0a9c2ed15ae2d2c5a68431092d025e04b8b3d15aa14341c585c10f2505462f58d6a826334bc2388cbc824f170413081268213170474b406980f6011400881091462283c20c8431120e0e3421d875b1a8e01a451e8c1107ea28ca084c109026231843d686cf08321112098c0690212106403d895b08620e3421d87590ebe3504349815113a204c45868e4d05b1054603b83f7168104c6218841912b60e3421d875f0d0e1d6c370854b1536048c2cc8c5f16d104661c581191c65042603d80450862253c0988b4d0c922d240848dfd16050426218894f169a19245a4863900222b5c0848d8b007904260fb8e4d0d7a397c084413187ea01ec022894f078e13242ea8a8e80f70114008807b02a2059c0a9813082cf10c420c86f508320544218807b0022240c50e838d0a9610ec12181130eca0264345873f1326059c01e83bd09f628320b3c07b0022054450e8175141a1594091831d0315054e0a8843100f60114008890b0afa284c526851919ea27fc38886cf06c23a1c525415180f605440228153083210c421c801102a236cc1ff4153802236cc218890b149e213420d89ff0ea6397c525415182a20a34229807b008a10c40a8828d121614642ea89fe82a30044022807b14261064481854b0baa044a098ca13149e28a4526407b826201ea04bc419070a0b2404b875b086a1014201845c812f19ec237886e80f701ec1f58151008a025a0a8c07b07d610c4147804502a217141b785191d0e0dda0a8c15100f60114008815307de171420b81fb08f22db44f18cf482a70a3c21b8aea82a30fc403d40298052337a063c42f0a4901ee098807a817325cc28c8aaa80f701ec0a880b9008a00443d380c7173609ac23483f302a5031e14781a915e501ee0a880b9051e011400882a301d600f4041842f041e388415887090e2235043678e4d00f602540b3407b885e0a3c0dc81e100f61464142843c80f725c448f85a700f60e0c27e80c706a1083e7438011008a054405c803d085e03ac15184270372083c1ac87090e2235043a386cf01ca02641b08b970b4e0484035856507060ff42f5859d06fd083e147842f033607844b8826b0b4e060c1c18099018e15941bf8395062e0d420f0cb1b127e113c58c41b995e208d4497418d83c224ea0b3ca7f0a3224fa0a8c3f50173011404b8131017102ee1e7866b1b6e375c0168db4817302e4218828f008a00440a880bb171a14945764151808a10c4147801102a2302c1bb851906dd0546151842d0b8a105c0fd8aeb02ea09ac58a81f9170611341b741318832171208fc9790a322aba05cc04500d2025e0e285c480d3011400d4055858625ca022c011023e0114507843100aa28f414a8069007a025c1f58a3308c2362c51d409780d200f4022811f00aa28f44838a390cf238944fe4069808a047c02a8a3d0022283c0ec84f514660fd451d4055823e01144838415147201541f58a33082e030c04b89fc80ab047c0228907082a28e41cb807f054610c400c843d0eb2350473d89fd0962011408f89070862105451c8397087a1d646a08e7b13fa1d7c3498228808b10ac02a806900aa1054022811f007a10bc05c83f3026223041104131885e275c4ad40b9807a10540dc405580aa011408f83eb017210c40b340b993b2254202ac045023e00f4217835b00aa02e4460813107e62cf43248b408263041c3a08b528173255c4ad895109b604c202ac045007a0d6c08f80b900aa0d845a940b986b6254402ac43d0706083a022c42b008a0154034c6af0aaa373c1d98e490171015602287591a8200f42178454808b1d6c6a387591a82047c02a804500d2389410f84c7045901a602280550eba1a143ac8d41023e00441f583f100d22b7c10f8b5316ce01ac27d85c10bd6043458440698eb235042188e7b07d60fc411d875f0d0e0e5c03484fb0cea2a6429d857307de1304546406988621d7434287591a8201a404b8a91022605442e0862101ca130404c88d91519025e21586af07be01aa034ca990aca3874623404580aa1d6c6a3846f0dc21d646a0811f085600444ab892d0f8e131c218829312b60fac03f895112b2105c2e0832f0d5e0c941d283c3018202fc07580830126023c0228097123a07bc0b8818d01ca03e410880a100d2088a02ac7591a82047c01e842f00aa08bc73d8e4d0462192410f86bf161108e608386450b862d4a118ca9b0d7e2c32117c055007a10bc3ac8d41023e10ac008803f1cf6393403f822f0066083c0bf80eb011e0e6c10f8a9903de044c53e8d9d09d635d44d2422f80fe00f43ac8d411c9a1d74342842b045e2b7c10f8b0916a62d9c03582970b8217ac5eb861f04da)))) (q (q (ReplayFast.packedGroup 6 0x9c03585650176026410c80ea809b0f1c2648175085a11442af81210eba1a143ad846f0eb21d1c6a08a8f14fa087c54882a70b820e9c07a81090b0a0b344d280eb0106011c2f5861b032e12540268530808f34d46dc8046802b025401e842d0f8e253c00181750832114449e812112ae1d6c3ae846f0d0a024c4a885c1014a04242c288f9009e24740f28014809f03d416683a7083204843ae86850eb21d1c6a0838b02f2395c0a7804f0142127c395808501d317b42f8810a81733a340014095802e000a049c00302ea011449e407f8c56363403585650ce20e7472480930515017e001801700be0a7c2cf8e23006f0aa42ab809b006e01aa02fc09500be000c00b803d1d1a13d40ec80b900fe0fcc0be40b9956221344bd409580be000c00b803d09ea256454c8e8d00cf12745a5405f8006017c1468017007a10bc04a899103362ccc03384191d1a2e6a033c2a70a322b1c2cf8753176a159404080670135025602f828d002e00f413580b9020210647468973012a113404c80e91731040600b8101007902e6146842f0202106474680b882030a34063405f81fa2a6c154801700be167c14f806b0aca1afc01b809a81fb0404079ce8d05d9024e049851681db11cc00140db911a13246a0841b0eb20d8457f400f840209541288201044a30340818143096a003c09640d9873a15546da8e150ce617dc06d40c18832105c57540bb806e0c72059c12b01e6095a053c0211585026e0f384ec812f2a6c3808a90812b10c411b407f883601a6146865c808b0a84212814903d500c626082c900d200c4022407b84020a9c12a8199025a089a018c41d0061019e09780668067108c019401b80fe006a039c11314e901a61c3837880cf079c1044057883e0c0a01bc287006d01460ba894a808b0c44189401984da0bf200ac51f02a22c4a001c05107d6014400a807b0022283c0348a3b086201145188907071a106421d875b1a8e32dc51e803f0eba1a142a589fd00320a9c04a83f3147228ec51783a30982000c03583710bd6315c10d861a80a301ec00a8431008a28c420c8011141e28cc0288907071a152c38089fd1d0e28f2028c07b002200545078069147628cc2e08431008a28c420c8a3907161b343ae8685120e152c4fe805100d613ec2f5810d1441014600a807b008a28c420c8a3308620044507806914720e2c3808a3d14761b34483854b13fa00fc3ae86850b82045c03585eb0c3e186c13684b70a7e265a00ac01507d6019c02b841900a2152c1c6843d0ebe1a4c044831900e60054034807b007a05d404b8a9b00be155c154866509b2274403b81d0812f02543358d8d14f9019e00a83eb002a01ec02b805101120e3418c83b900e6019c5b48011007e10f43ac8d41043e1d7c3498069007a05d458483f3054e2cf403b89cf06e214fa033c38d087a1d7c343875b0cf602242868115068a374c298846d010e019a028c07300ae106400a807b002224b4218829308721d6c6a384cd01d6020c0288957025205d404d4051883210c421c875f0d0e1d6c33d87590e8e3504286838b095e0d1c48e840906560fac01e806b0bd60f5404385bf00a20392039c057083200541dc806900f600444ac8ae1086210e43ac807316ce04a46a0843112b2151c5b58e4d012a2c2a039c419086210e43af86870eb61b841c680890a1a183c08c81910aea14c418682d10295015e00a806900f601140088b4b02a6015c0948175012a2c0a02bc045002a004403d806902a603ac34f8083129e2d2c2af8dd301320fac4a7855f01062cbc547803d02ea2c0c2b2806b0c12010e1f983a305a9005603d8045078e01a40088133008600540e0856f01120e3418c843d16ae1d6c5ee82c907de2d0200ac069002202ec008803f008604cc03d8045078e01a4039843108721d6c3af86e10cf61a4c04b82fb014e02241c680c100ae2d4c2868015023202dc05980fb00cd015e008804500f610c421c875b0cf61d7c34980c105260e34044875d0d0a11bc3ac8d410b822f7416680a500ae087c27d806b0502069a052c5c1075602fc05240c1871a022456f850d068e08f405940a7878e10c421c875b0cf61d646a0892d12ae0a4c0758083095e247470e80fc812f0f1c21884390eba1a143af86870eb611bc2f383a30006029c04b8b3716a614340434097811210c421c875b08de19ec04b803901820a4c2e080bf17ba0b2402b8b3c8183022456f8ad50a1a056a053c92d12a225344ab85c109820f1410a81c680e70f1c4ac806516aa2d9c21880890876143403985bf05e22cfa021c13300f601141e38069002200f421884390eb61b84378846f1a8e3184021813f0ade03645b58b5701120e342a580f5014e017c14980bf02122a6c1668b4100ae2da4660814d13a1010e0348011008602ee151842d0175026e1e9893c80870044022807b00d204cc1fc82fb05460f1c21884390ebe1a1c349875b0cf6059c021895116a602241c6850d002a0d1423680b70166019e04e800c8087004403d8069008a0f1c099803f07f20bec1518167086210e43ae86850eb611bc33d87590e8e350401e83a70316010c14985c100ce030405f8057043e223c72b809b013a01ac24f85eb0e56021630d8441032d015e1c6808908721d7c349875b0dc2143400a84e7016e02cc04280ed013a015a021c54b071a) (q (ReplayFast.packedGroup 6 0x1df200bc09f04c50056001800112a9004e0018b4716c22a541c782f68023000c5b28b4712aa2a5404f842d05460b9c00d86c116c61a4c3df8b0703d619ac23d8b60801f0a7c040855903ce0a9413f809a8007000c007814500060044319801502260084009884d002e00840098291083600dc0018011001e017c008804f08e5004e01b80150226004c001801108e6003c24e888d1a821d641ad804d0dba024a026cb9b08162e12009c03700060044239800f002e013436e801302c6252a026c99100060044239800f0e7a0134027c163129100de0108003002211cc2178375002e000c0088473002a044c0278037093a05d458e404f80060044239801700a200de001800f198e0042010c003002218cc00a811300060044239842f002e008420d804f006e0fd403287591a82223418a404f8042106c00b80150226000c0088473099205d449e403780ce2562010c0150226000c008800f198e03f200bc0030b36003a001c0210006003c0d8801700630a7c01b859e804300540898003004200c4007804f06be12744268af2809f000c00a81130042013c018c003002a24b407984c88043331c007401f8aca0aa4765400f803e004400782a909c2167c0928271004200440bd82a902be363403585650df217ec3118e850456068c09b4021803e004400782a909c2167c00b82990cfe168c0548054803f000c2398015004224dc0078015003e008457f841b0d7e2b4406a8e8d037a053a010c00308e63a34018842f002a008420d82910d5a1d4c4974021885e007c007801515e638cc3ac8d410d7e3934569401f8172003c00a8095003e2bc449b838d0041007e00182a300f639bc041800f012a00c413e859f0baa0a8c01e842f00d6011402a85af026a026400f8e350306018c1cb86d480f7003c2cf85d50546005406080951b96026402ac06b0aca02ea018c01500622b8c20d843115be003c4968397049210ec507875908e6350472686bf159100c600a8adf001e00544968397012a008600181bf0109003e01080150226003c0018473006201ec02a884d111a12746a0875906b618cc049c3f5170d0156001807b0c6601ec01884730042003c02a82c3131d0156009809307160152049c4310e9e10ec3ac8d411c9a09144a5407b8062003c00a811301b624dc49d83e509ba1d3c0ae892e806315ac010c0150226003c0018021006218cc06d804f858624ea018c00308e600c409084190836004c1b08b988063044c001847300621d643b28d410d160b9c7268c0f056626444a5826f04021bfc47f40318062106420d8af280630484018875b0186351c49786a9127500860018e8d004100c62648936804300540018473004210640188af108f22e5c24c8175034d00c60898003054211cc018804d111a0e5c6cc404d88320dbc4b8849902ea24fa018c419086224bc060809f072e1b540418e6e80430054089800308e6003c09087591a820b9c7268021126e01ec4a34021802a044c21887591a820394050800308e6038c0678e4d05ce1d94345875f0d0e1a843ad846f00421d9434584310eb2350407280a108e6038c0678e4d05ce1d7c350875b08de01e44648949127e25043e0873f07160e9c01888f7009e16d475040218566005400184730f7624bc49c892b07161cfc0228931074e00c402785b50c320c3a007c04d000603cc00a81130992003c00a80030c6624b2007c015009a000c076842f02260bb401080c3129e256c71987591a82003a026c01b017200540898003009a03f423980f302421d646a08021001f0a7c2398015022619e47268dcb125a24f404c82a7001d013602680c7002a044c00184730126157c21e8e890eb1013600a8113000611cc1e3804d002a05d4264892d00f224f2034c4830cda397c06c405f88e610bc0538462802b01a404a801500be0a3404b803d085e000c00d835f08c60714053c3830ee1025e001803d1d1a10bc02f828d002a006c0e2809703b2066c0538b210d7e047a053c28d0ea613cc4b44097802a006c0e2842f00be0a3410680970d7e06343a9819b034d025e0e2842f012e263c28c8ac4812f1d4c0dd897280d30fd400a402192ae2a5c2af802080bf00541fa8015003602e4083843100be019604a803d06b610ec4a8838d1685017e04a8431020e005410687590eb635046a384b90a920e3402f8e5f0042025a02fc431020e017c35f819f052a13cc11c405f843e350c0618a9a802b02e400a805f014e031c0018cc7012a00f4217828d00ca10640cd80451635019600a806500d1031e001843108e6331c7468b67169638cc3ac8d411c9a011458540a78172025400a81fb00be031c0018cc7131a019404280a6809b01346638002818f025401e801503f6017c2b381210eca1a2c751804c814b01ac30286090aca0a8c0aa8027040e06646c484c3028602ec0548489012206ba026c09500ca2d2c4ac8003093a021454c40158172000c0268095007a005402f80a504d61134216845102ea01140d340a580be013400a8095007a0a340ba80c70832011449f404d8006025401e842f002a09ac146805f085a1144026844d08f20d2a026c42f04d60a341b7834a802b000c026805f0172005404a803d085a11442af843d0eb205d46a084311cf602140228a7c809b000c05c805f002a10b4228855f012a00f402680858546) (ReplayFast.packedGroup 6 0xbc032800319560034027800300d617ac743828d05460aa41e6843303360abc5958a2716521c2c3868d450dc21a1404c879700aa2c7c144817f02de139c58b402f800600340178b6517662994219826b1c5a1c24387870d1a821a4c34280e5013201ac2b286bf1b76370c2f589f7172a1e5c03b8ba507e62dea017c03f0086000c219800d054610b40fc82a9079a01ac2f58053175e2984135835903061c2c38680990dc21a1402a879718f20a245d0816f1cde00bc1a84053800600340358433051a0a8c21681f900020aa41e68d4505620264384805510260a240ee816f0a7e000c2b2828d064207cc6708cdd1776325c2b483c9042632c2021c003001a0a8c21681f916c210cc1e6806b0c1201a4029817f1cde2d1c041838f0a861a7c2b2804280d3000c51b8b6116c607cc4e682531ae9014e0358605085a2f5c1db8413066a05cc0ee853e804300840294065965a1efc5d94053801a000c655859f053e0f3402a8099009e0acc3848d411cad013e0018b070f7e2d8a010c00d0042011600786be8067000c4c5898912aa00cc02287bf128901160018911054610b400681f9130e000c4c480530e1a1a1438586e1001a0aa4146826b054610cc1e6806b0bd61e5c4bb817f1cde25b404181830a1a064c04c816f00aa0a22019c00312aa0a34219802103362512010c00d079a005e743804501490036001800d0042000c006801700660014001800d002e013c0198065128a03540408911010a000c4aa87dd1c9a022c034896c810b000c48889550a9a261a040c00312aa18cc4b680030522393435e8d411a8e1c243548ae9130e332c47e406583aa00da027c003002e0034019829b0a422f2437985b5006e001400189550ec625da01bc00306d100ce001893515ba0b9c6a08709181e000c57e8add0cd2013c03240178006003400b802180e600144924017801a005c0198003004200dc03dc05b000a01e6001829100cf26244a2843304ca0562010c00300be0084031898b12ee01340758537069a2442031c00300090136001898b131225144bb80b501d609942f984d506ad00860018afb126a2b3c65585f3048e0082019c0030066005c006804d006e0a6c39980f700b60014001829b122225dc0338e6e80b7000c1b64037800600dc56e404d806618fc153800d00be00dc10086c700c61bfc0ce403780060a4474589348067005c0068079006618cc01b403380060a7c57e8af5198e3a3473780830065005e006804d00b6000c57d8935002e2b3a026c04d001a01e402f80030c7e0ee402b829b0402051c0e484590e36037c21580051222394c4b64079801a017c032800305361ccc07b8369000a03ac488806781060e62032c003143224d41478e8a809b00340268051000618fc1dc82a700c6015c56e4063853e12a202bc00300ae2bea02fc00312aa001456e404d801a0134028c05100b7000c00289890f222512028c00315f61e44567404f800624d457e8cc7000101360068e8d000600dc0268cc715f901360018037126a2be457e8aef013e0b9c360869308f500de001807906d100ce001893515f22bbc04f838f08661b52006c03307ea0032008ce8d12210036001800d002200dc2938aac806f004401b8433001a0a5428c403780060044006852712ed00ce0068011006600dc0018433052a0134001829504d60cb428c82af08421c2422d8aa4806f000c0068011006600dc4c4800d0022000c312832d128a1084153896d0ea22f7c1ce828a806f000c2198295006e013c28c8aac809f000c2198295083e0cb4026c519157d00de001863f131225dc13581270c0225142f582a7057100ce001863f0ce200044c389891aae0cb448884211d1a25b2008c00d0066000c4aa800317fe000c0088a948067000c5b18003001a2a544aa8033146e000c04f863905ce1efc35e86c1160e3a3c37682a707b500ce001800d152a25547468b4705ce10844e1401b9d1a2d1a008c05b182100360018033003600340088ac1006e2afc15f84cf18ca03c41628aa5090213f42898a050112189407f8a85016626b201bc003054610b43df8a850cd607aa019c00300362492010cdf505cd006e0018011051a006c0088021051a3a2a010c00d002219ac151842d000618940f58944801b000c0068ac100220034146800300373a2c4c5400d8022006c001828d124a10cc15886251a8a1c2c387870d150a0274370867b0d261a1c34280eb000624940008669157e0a9c55e82a3041a020c0108aad0f6201140f7803f140a00345528477011e367460a8d751359003607d850d071e021c3078345001a02da010c003124a00043348abf04d60a9c55e820d0b821e5c31085850bd612dc4d6804703de09ca00dc01100060a342198519003618944a2401b851a10cc28c82a3085a07ac001898708660a8c146820d0cd20ac44c487090e161c34135846f0d0a330c0c180cf01a6028400d81ef007e2444010896d006e25dc73780330106023c1cc8d9d01f223f201bc0030b8218842c284b702da23f2010c28d05621c2c370850d0556368a00dc0030fba3a34022896d12ee10740bc83a70f2e170407483be8023000c5b28011000610541e68955152a00541738d7b0d822d8c34986ed0f7e2c1c00182a7152a255404f82a308563a3419786af146e369429d83e70cce055c1db8e6f0106))) (q (q (ReplayFast.packedGroup 6 0x660018b3b15ce09ac5bc401587a201646cb4013800600fc29c804b081e32ac67140018006001401e83eb0016004c00a8001126a26244888977130e09ac2e083590f42003a009c003000a00f41f7800b0ce200fc00984c503e613ac00bc00319ba326c6268233042a2b72009c03f085a004c0f782a906e205a40e6806b0aca0f841ef86af08d5004e0b281fd02d9002e002803d07e2002a008c00301ba00944e9400d87d6012c624400b801a002c14f8005007a0af40bd8d8d1c4a01ac0f3808d0c0e180c00f858706f90036008842d0026000c0058e8d000a00f414f8cc7004e13ec0358cab00da181c301820b07de010426184d30bca00741d18545020a122409e84c500fa34146888d17067a2772005c017001a00641af800a8037000c278400b8006005c0068019000a00f46e783ef001632ac00d800300e62afc5528ac108420ad200dc003053e027c15981830e121c2c1fd86f11a8e006c737804b0a72239c6928ce315fa2cb42c4828d03ee087200dc00305661c3c349870b1a8e020c048873901620fac16e804b0a72239c683830b16f5002e0018cab152a221c56e8b65168e2d8c5838b3b0c720a542de842103ee1e2c32287a30f5235043ba800b0d1e1d0c73d817701a2033464284030072132c3538e9301890036746800c8027000c015400d8006004c663800d1956001401e801701d6000c0c2808307d6006c55f8b93175e027c1c787388037000c159870f0e1a1a4c3438685003601cc4168aa5155a2af4542828d0b820e3c25980290e7211b401c80bf06361b2c2c286fa8037000c04f873907de006c7528b908037000c7088e788027000c663800d000a00f400b8b63160e03ac0018b4716c20e3c54a809f110e020c0098e1107d610141fd869b0d3a1a943448b511a8205e433d878d00c203841a18e39019a0344085817700e90036002803d085a0fac66386750c160a9c0aa83a10ac2104c1d984d3098605cc24485970019005e0018005007a24d44aa898904d600444c5832d04b210844bb8dff12d900460018955126a26241358005007a331c4c38cf50e1a1a141f589770b82003e00183ef0c4213044b0400d853e06cc0d6804703e10016001800f000a000c007800d002202f44a280d512aa006c48880170a9a397c4c3401b8006003c0028003001e00344aa8011017a251406a8433002e3a344b6801b01ce026414886f9055206c413a8d95130e355447e401b80061af46a386a90362261a00bc017006e003a00bc00f03aa0046001800f000a000c0078011006e006c00689551312005c1008e4b0dbe23f405189768037000c008800f053600340bd84df00f600da00cc003056d005e001807912a90046007820d001a18fc075805f0022005c1008e4b0329005e001800f0c7e018c0088911051e019a008c00f00c60834006827100a20132007c00d002e397c008800f00062b3c06a843315f617cc56e8cab0941003e001801115ba000c008800d0866005c0078a1906b21c246a080e501323a1c40b8afd1ca62bba007c00d001e005e0018011001a005c00c8acf15ba000c7268d410baa1c246078afc8033005c00685d50d7d005e001801115f624d4000800d079a2b7433882a90866006450c817b1cd2005c0fa8acf19561e6200cc00305520a8c2168af9051e0d646a2870b01321b84035856500aa0a240b784e715de1abc0bf8cad003a01ba008c003001a00bc00d8011003200840188515052a10cc0cd8a2706b21c2c6a38c1107ea2c7a018c1b100060a54219819b162e394c5134021801a0084215803100060aa414a8433033601ac35785651652289c1ac81610a161c2c04c818f00de085c0b7805d03c500c6746802180060a54219819b165202bc58b40198022003462f804e8023003400880191c92000c00c801b005e0a5401085bd01562caa010c003005e006c00c8cab0042000c14a8031008a0ab40c48b168063000c5138a630be63b0a00cc00d0022006400d805300060c8421984e3030500660018011003600bc00c85bd172600c47298a628033000c0198011003600bc00680210086014c19080451726277400c8b6f0006006c017877307e62e02022c4a318c1010e001829514c629241358421178d00ce0018011003600bc14a898912da16f421080030c8a1ebc345800d001e244406b805311f90046001801b005e18fc3388001131216f4008896d008a108451589448023000c31f8671000226244c38d570021006e00680431cbe000c00d804312aa00bc14a8639001a00540278b0703ee00cc37482a9079a35041e48e7502de02642b281cf03bd00ce0018a3716c218fc5a38535011232bc1c7878706c61eac25b82c70dc601ac06480330c46123409d404f805e011631f86bf0019006e021802f001a06c4001800d052a2d84022801b00062c1c1948cae808b18fc0224043809e000c017863f00862d8c2de8955001a00c451b8053139a332407c806500d22d1c03f8539194d00660d580190da21e72034c2950842143c2a88279049901960018a3702221dbc087806517962d1a032c50f01123012029c557055207a409181b502d6076c30484ad05ad00c600683cd0061010e3388014806702242868190805f00bc00680330086000c146843303fe066c59640438baa0032015c02b000100ce00185d516c900be01980210006) (ReplayFast.packedGroup 5 0x38fc1f580830036000c01182b30e161c3433d868500120064319801d001613f4065800c80170014216800703aa005423e85b5001d002600381d5003e000415987090e161b84041842d051e05c46d182f909fa143404c847d003a04e40138c468007001c00281d5002a002400e80030e1e1c343438685001600642868087001b0fbc008400b800a001c00682a903aa00546ac800b040a005c26185b504cd000e00383590e7e00640058002800b001422f40118022018c00340218042001c002834108bd008600380630041009e21486af05ea0ed40474001804e000425280050079009e013805b004e00ac0138063002900ae1328063004900a6152860d0481000e00186da804f000c655402580062512011c003124900860018986803f000c4aa401d800625b200dc00312ed00660018910802f000c47e401580062622009c003131500460018960801b181c16f400b80161bfc1018124800f001401e83f10003000c0058005007a0fac00080130022001c29c804b001a0b1c00b400d80060fac025853907de003400c8d2f17f60c2c69c859100350036001800c800f000c00880130002001401e83ef07d6002c21682a301d6061c6db8dad0776046c0038dd70aee160c0168dbf002a06d408e40159c420054056801c802b000c6848d15015a2fc418589608023000c0098005007a0fbc1f580110a72012c00a82c70006012c29c800b002f349462d8131042a2b7457a805715f9005669280191a5e34f41868bfa8023004c0008005007a0fbc1f5800b085a0a8c01f81871b6e36b40038dd701de00b41d985ab002a005c00f858b0396004200fc02105fe0f742ac836503a60cda00bc02503da005c5f0848b004100560b685790cbd004e0018001000a00f41f783eb0026009400f8705002a14e40258ce2803f000c00980250002001401e83ef07d6002c00f8539009634645f78027004617ac1f08d0d060e2cec4e08b78804f07b46714025800608cc5b18add04da2732010c003167628fc57381a513a500562c081dd006a375c2744013800600042b38005007a0fac0058141002607a42c4858f0afe164c00a8169003e14e4025867519560f4468c8c7517de34746908d131a1a11940248070803f19ac0004015800600fc2388539009619d46558d191a0e314468e8d210612344c248803b067a0dca009c001000a00f41f5800b0026000c26c8cab007a00540b684d70b02032425e4015800615640db8567007e11c429c804b18ea2fbc6838d210046012422183e10f06343435b830105d1004e0008005007a0fac005801302ca05b4255858d0af619d400a401d800624d44aa826b1311)) (q (ReplayFast.packedGroup 2 0xa43964001800e002c00980eb0106000c24c801b05361ccc07b8009000a000400f80230732006474681a107de00740208cd705920042005c0050012007c000801504b20fac00d4003800a0fc4001801b07d60012001c0030026007c0008259002900261f880048007001c0ea8021085a009400f8001000a) (ReplayFast.packedGroup 0 0x700c6001c14d80030402001431e8c0d0016004c2e58001054a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26044 : (runProg 6 (evenMask 217) (s26044,get4 s26044 0) p26044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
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
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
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
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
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
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h31 h64 h76 h78 h80 h103 h108 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s26044 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4298,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1281 93),Z5424,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2300 45),(R (R Z6981 u24 24) u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3034⟩,⟨⟨(R Z244 u77 77),(R Z4528 u96 96),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1486 93),Z5525,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2553 113),(R Z7366 u75 75),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3328⟩,⟨⟨Z908,(R Z4799 u72 72),Z908,Z908⟩,⟨Z1822,(R Z5653 u96 96),Z1822,Z1822⟩,⟨Z2743,(R Z7688 u92 92),Z2743,Z2743⟩,Z3591⟩,⟨⟨(R u93 Z1083 93),(R Z4890 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z5797 u112 112),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,Z2877,Z3823⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4374,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1342,(R Z5443 u96 96),Z1342,Z1342⟩,⟨(R u45 Z2337 45),Z7087,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨(R u15 Z314 15),Z4582,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u93 Z1535 93),Z5552,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2590 49),(R Z7512 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3395⟩,⟨⟨Z960,(R Z4819 u72 72),Z960,Z960⟩,⟨(R u108 Z1855 108),Z5689,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2773,(R Z7727 u92 92),Z2773,Z2773⟩,Z3641⟩,⟨⟨Z1133,Z5327,Z1133,Z1133⟩,⟨Z2068,(R Z5843 u112 112),Z2068,Z2068⟩,(R u49 Z2895 49),Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4422,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1380,Z5470,Z1380,Z1380⟩,⟨(R u49 Z2492 49),(R Z7166 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3179 u64 64)⟩,⟨⟨Z479,(R Z4656 u112 112),Z479,Z479⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5579 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2645,(R Z7572 u24 24),Z2645,Z2645⟩,Z3464⟩,⟨⟨Z989,(R Z4842 u72 72),Z989,Z989⟩,⟨Z1945,(R Z5715 u96 96),Z1945,Z1945⟩,(R (R Z2808 u39 39) u63 63),Z3708⟩,⟨⟨(R (R Z1170 u24 24) u31 31),Z5359,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨(R Z2158 u44 44),(R (R Z6736 u24 24) u68 68),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z2962,(R Z4001 u72 72)⟩⟩,⟨⟨⟨Z147,(R Z4471 u96 96),Z147,Z147⟩,⟨Z1417,(R Z5499 u112 112),Z1417,Z1417⟩,⟨(R u113 Z2521 113),(R Z7312 u75 75),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31),(R Z4698 u112 112),(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31),(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31)⟩,⟨Z1762,(R Z5605 u96 96),Z1762,Z1762⟩,⟨Z2673,(R (R Z7639 u24 24) u92 92),Z2673,Z2673⟩,Z3528⟩,⟨⟨Z1022,(R (R Z4863 u72 72) u112 112),Z1022,Z1022⟩,⟨Z1975,(R (R Z5743 u96 96) u112 112),Z1975,Z1975⟩,(R u127 (R u103 Z2830 103) 127),Z3762⟩,⟨⟨Z1199,Z5387,Z1199,Z1199⟩,⟨(R u108 Z2223 108),(R (R (R Z6818 u24 24) u68 68) u92 92),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z2994,(R (R Z4031 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4331,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u93 Z1293 93),Z5428,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2306 45),(R Z7055 u75 75),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u127 Z3043 127)⟩,⟨⟨Z263,(R (R Z4534 u96 96) u112 112),Z263,Z263⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5529,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u113 Z2557 113),(R Z7371 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3337⟩,⟨⟨Z924,(R Z4803 u72 72),Z924,Z924⟩,⟨Z1830,(R Z5659 u96 96),Z1830,Z1830⟩,⟨Z2748,(R (R Z7696 u64 64) u92 92),Z2748,Z2748⟩,Z3614⟩,⟨⟨Z1102,(R (R Z4895 u72 72) u112 112),Z1102,Z1102⟩,⟨Z2043,(R Z5802 u112 112),Z2043,Z2043⟩,Z2881,Z3829⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4386,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1356 u74 74) u92 92),Z5450,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u109 Z2363 109),Z7099,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3083⟩,⟨⟨(R u103 Z345 103),(R Z4602 u112 112),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5556,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2604 113),(R (R Z7521 u64 64) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3413⟩,⟨⟨Z970,(R Z4824 u72 72),Z970,Z970⟩,⟨(R u45 Z1879 45),(R Z5698 u112 112),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2777,(R Z7740 u64 64),Z2777,Z2777⟩,Z3649⟩,⟨⟨Z1140,Z5333,Z1140,Z1140⟩,⟨(R u45 Z2089 45),(R Z5854 u112 112),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u113 Z2927 113),Z3876⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4434,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1385 u31 31),(R Z5476 u112 112),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u113 Z2507 113),(R Z7207 u74 74),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3183⟩,⟨⟨(R Z483 u12 12),Z4668,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1723,(R Z5587 u96 96),Z1723,Z1723⟩,⟨Z2651,(R Z7582 u92 92),Z2651,Z2651⟩,Z3489⟩,⟨⟨Z997,(R Z4846 u72 72),Z997,Z997⟩,⟨Z1949,(R Z5721 u96 96),Z1949,Z1949⟩,(R (R Z2813 u39 39) u63 63),Z3718⟩,⟨⟨Z1177,(R Z5366 u96 96),Z1177,Z1177⟩,⟨(R u108 Z2176 108),(R (R Z6770 u68 68) u75 75),(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z2978,(R (R Z4006 u72 72) u96 96)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4494 u112 112),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1424,Z5506,Z1424,Z1424⟩,⟨(R u49 Z2525 49),(R (R Z7333 u24 24) u75 75),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4702 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1787 u39 39),Z5614,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2678,(R Z7643 u24 24),Z2678,Z2678⟩,Z3538⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z4869 u72 72),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R u103 Z2007 103),(R Z5748 u96 96),(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2841,Z3769⟩,⟨⟨Z1234,Z5400,Z1234,Z1234⟩,⟨(R u108 Z2271 108),(R (R (R Z6828 u24 24) u64 64) u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z2998,(R Z4037 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4351 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1315,Z5433,Z1315,Z1315⟩,⟨(R u109 Z2322 109),(R Z7059 u75 75),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3052⟩,⟨⟨(R u78 Z290 78),(R Z4538 u96 96),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u29 Z1504 29),(R Z5535 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2576 49),Z7493,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3352⟩,⟨⟨Z931,(R (R Z4808 u72 72) u112 112),Z931,Z931⟩,⟨(R Z1839 u44 44),Z5668,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2755,(R Z7706 u92 92),Z2755,Z2755⟩,Z3618⟩,⟨⟨(R Z1118 u24 24),(R Z4901 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2047,(R Z5807 u112 112),Z2047,Z2047⟩,Z2885,Z3840⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4403 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1360,(R Z5455 u96 96),Z1360,Z1360⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z7112 u24 24),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,(R u108 Z3090 108)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4607,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z5569,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2615 113),Z7541,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3422⟩,⟨⟨Z980,(R Z4831 u72 72),Z980,Z980⟩,⟨(R u109 Z1905 109),Z5703,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2782,(R Z7775 u64 64),Z2782,Z2782⟩,Z3671⟩,⟨⟨Z1145,Z5338,Z1145,Z1145⟩,⟨(R u109 Z2116 109),(R Z5864 u112 112),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u113 Z2939 113),Z3881⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4447,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1407 u75 75) u92 92),(R Z5489 u112 112),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u113 Z2511 113),(R (R Z7245 u74 74) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3207 u125 125)⟩,⟨⟨(R u15 Z529 15),(R Z4676 u112 112),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1736,Z5594,Z1736,Z1736⟩,⟨Z2663,(R (R Z7587 u64 64) u92 92),Z2663,Z2663⟩,Z3500⟩,⟨⟨Z1004,(R (R Z4852 u72 72) u96 96),Z1004,Z1004⟩,⟨Z1961,(R (R Z5733 u96 96) u112 112),Z1961,Z1961⟩,(R u103 Z2819 103),Z3735⟩,⟨⟨Z1182,(R Z5371 u96 96),Z1182,Z1182⟩,⟨Z2208,(R Z6798 u68 68),Z2208,Z2208⟩,Z2985,(R Z4015 u72 72)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4502,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1437 u12 12),Z5514,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u49 Z2529 49),(R (R Z7344 u75 75) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4714,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1796 103),Z5621,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2705,(R (R Z7659 u24 24) u64 64),Z2705,Z2705⟩,Z3564⟩,⟨⟨(R u29 Z1044 29),(R Z4873 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2015 103),Z5757,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R (R Z2864 u24 24) u64 64),Z3794⟩,⟨⟨(R (R Z1252 u72 72) u96 96),Z5406,(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R (R Z6838 u64 64) u68 68) u92 92),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3007,(R Z4042 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4359,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1323,(R Z5438 u112 112),Z1323,Z1323⟩,⟨(R u45 Z2331 45),(R Z7064 u75 75),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3067⟩,⟨⟨Z300,(R Z4546 u96 96),Z300,Z300⟩,⟨(R u93 Z1531 93),(R Z5539 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2586 49),(R Z7504 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3385⟩,⟨⟨Z936,(R Z4813 u72 72),Z936,Z936⟩,⟨Z1847,Z5676,Z1847,Z1847⟩,⟨Z2768,(R Z7720 u92 92),Z2768,Z2768⟩,Z3633⟩,⟨⟨Z1124,Z5320,Z1124,Z1124⟩,⟨(R Z2051 u39 39),Z5812,(R Z2051 u39 39),(R Z2051 u39 39)⟩,Z2889,Z3860⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4410,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1369,(R Z5460 u96 96),Z1369,Z1369⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z7127 u64 64) u92 92),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u1 Z408 1),Z4616,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5574,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2633,(R Z7545 u64 64),Z2633,Z2633⟩,Z3430⟩,⟨⟨Z984,(R Z4835 u72 72),Z984,Z984⟩,⟨Z1924,(R Z5711 u96 96),Z1924,Z1924⟩,⟨Z2786,(R Z7816 u64 64),Z2786,Z2786⟩,Z3677⟩,⟨⟨Z1160,(R Z5347 u112 112),Z1160,Z1160⟩,⟨Z2136,Z6115,Z2136,Z2136⟩,Z2950,(R Z3991 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4458,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1411 u75 75) u92 92),(R Z5494 u112 112),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u113 Z2515 113),(R (R Z7271 u64 64) u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u127 Z3244 127)⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4688,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1755,(R Z5601 u96 96),Z1755,Z1755⟩,⟨Z2669,(R (R Z7634 u24 24) u92 92),Z2669,Z2669⟩,Z3510⟩,⟨⟨(R Z1012 u24 24),(R (R Z4856 u72 72) u96 96),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z1971,(R (R Z5738 u96 96) u112 112),Z1971,Z1971⟩,(R u103 Z2823 103),Z3758⟩,⟨⟨Z1195,Z5383,Z1195,Z1195⟩,⟨(R Z2212 u44 44),(R (R Z6807 u68 68) u92 92),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z2990,(R Z4026 u72 72)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4517 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1477 29),Z5518,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2549 113),(R Z7353 u75 75),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3323⟩,⟨⟨Z894,(R (R Z4788 u72 72) u96 96),Z894,Z894⟩,⟨Z1815,(R Z5643 u112 112),Z1815,Z1815⟩,⟨(R u113 Z2720 113),(R (R Z7681 u24 24) u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3579⟩,⟨⟨(R u29 Z1057 29),(R Z4885 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z5780 u112 112),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,Z2870,Z3813⟩,⟨⟨(R u29 Z1260 29),Z5418,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R u108 Z2289 108) u112 112),(R (R Z6877 u64 64) u68 68),(R (R u108 Z2289 108) u112 112),(R (R u108 Z2289 108) u112 112)⟩,Z3029,Z4258⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4306,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1286 93),Z5425,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2302 45),(R (R Z6991 u64 64) u92 92),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u127 Z3037 127)⟩,⟨⟨Z247,(R Z4529 u96 96),Z247,Z247⟩,⟨(R u93 Z1489 93),Z5526,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2554 113),(R Z7367 u75 75),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3331⟩,⟨⟨Z920,(R Z4800 u72 72),Z920,Z920⟩,⟨Z1824,(R Z5654 u96 96),Z1824,Z1824⟩,⟨Z2745,(R Z7689 u92 92),Z2745,Z2745⟩,Z3594⟩,⟨⟨Z1091,(R Z4891 u72 72),Z1091,Z1091⟩,⟨Z2030,Z5798,Z2030,Z2030⟩,Z2878,Z3824⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4377 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1351,Z5447,Z1351,Z1351⟩,⟨(R u109 Z2360 109),(R Z7094 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3079⟩,⟨⟨(R u15 Z317 15),Z4595,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5553,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2591 49),(R Z7514 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3397⟩,⟨⟨Z967,(R Z4820 u72 72),Z967,Z967⟩,⟨(R u108 Z1858 108),Z5691,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2774,(R (R Z7729 u64 64) u92 92),Z2774,Z2774⟩,Z3642⟩,⟨⟨Z1134,Z5328,Z1134,Z1134⟩,⟨(R (R Z2082 u72 72) u112 112),(R Z5844 u112 112),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,(R u49 Z2902 49),Z3873⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4426 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1381 u31 31),Z5471,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u49 Z2495 49),(R Z7171 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4659,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5581,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2646,(R Z7576 u24 24),Z2646,Z2646⟩,Z3465⟩,⟨⟨Z991,(R Z4843 u72 72),Z991,Z991⟩,⟨Z1946,(R Z5718 u96 96),Z1946,Z1946⟩,(R Z2810 u39 39),Z3710⟩,⟨⟨(R (R Z1172 u24 24) u31 31),Z5360,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨(R Z2159 u44 44),(R (R Z6737 u68 68) u92 92),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z2965,(R Z4002 u72 72)⟩⟩,⟨⟨⟨Z148,Z4479,Z148,Z148⟩,⟨Z1418,(R Z5500 u112 112),Z1418,Z1418⟩,⟨Z2522,(R (R Z7320 u24 24) u75 75),Z2522,Z2522⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31),(R Z4699 u112 112),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31)⟩,⟨Z1763,(R Z5606 u96 96),Z1763,Z1763⟩,⟨Z2674,(R (R Z7640 u24 24) u92 92),Z2674,Z2674⟩,Z3531⟩,⟨⟨Z1028,(R Z4864 u72 72),Z1028,Z1028⟩,⟨Z1976,(R (R Z5744 u96 96) u112 112),Z1976,Z1976⟩,(R u127 Z2831 127),Z3763⟩,⟨⟨Z1200,Z5388,Z1200,Z1200⟩,⟨Z2229,(R (R Z6819 u24 24) u68 68),Z2229,Z2229⟩,Z2995,(R (R Z4032 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4343,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1304,Z5429,Z1304,Z1304⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z7056 u24 24) u75 75),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(R u127 Z3044 127)⟩,⟨⟨Z266,(R (R Z4535 u96 96) u112 112),Z266,Z266⟩,⟨Z1500,Z5530,Z1500,Z1500⟩,⟨(R u113 Z2558 113),(R (R Z7376 u64 64) u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3339⟩,⟨⟨Z926,(R Z4804 u72 72),Z926,Z926⟩,⟨Z1831,(R Z5660 u96 96),Z1831,Z1831⟩,⟨Z2749,(R Z7699 u92 92),Z2749,Z2749⟩,Z3615⟩,⟨⟨Z1114,(R (R Z4896 u72 72) u112 112),Z1114,Z1114⟩,⟨Z2044,Z5803,Z2044,Z2044⟩,Z2882,Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4387,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1357 u74 74) u92 92),Z5451,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7106 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u108 Z3084 108)⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4603 u112 112),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),Z5557,(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u113 Z2605 113),Z7523,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3417⟩,⟨⟨Z971,(R Z4826 u72 72),Z971,Z971⟩,⟨(R u45 Z1880 45),(R Z5699 u112 112),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2778,(R Z7747 u64 64),Z2778,Z2778⟩,Z3651⟩,⟨⟨Z1142,Z5334,Z1142,Z1142⟩,⟨(R u45 Z2090 45),(R Z5855 u112 112),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u113 Z2928 113),Z3877⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4435,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1386 u31 31),Z5477,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u113 Z2508 113),(R (R (R Z7227 u24 24) u74 74) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3195⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z4673 u112 112),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨Z1729,Z5588,Z1729,Z1729⟩,⟨Z2652,(R Z7583 u92 92),Z2652,Z2652⟩,Z3495⟩,⟨⟨Z998,(R Z4847 u72 72),Z998,Z998⟩,⟨Z1950,(R Z5722 u96 96),Z1950,Z1950⟩,(R u127 Z2815 127),Z3719⟩,⟨⟨Z1179,(R Z5367 u96 96),Z1179,Z1179⟩,⟨(R Z2187 u74 74),(R Z6793 u68 68),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z2979,(R (R Z4007 u72 72) u96 96)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4495 u112 112),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1426,Z5509,Z1426,Z1426⟩,⟨(R u49 Z2526 49),(R (R Z7334 u24 24) u75 75),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4703 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1788 u39 39),Z5618,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2679,(R Z7646 u24 24),Z2679,Z2679⟩,Z3539⟩,⟨⟨(R (R Z1040 u68 68) u92 92),(R Z4870 u72 72),(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨(R u103 Z2009 103),(R Z5750 u96 96),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2843,Z3773⟩,⟨⟨Z1240,Z5401,Z1240,Z1240⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z6829 u68 68) u92 92),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z2999,(R Z4038 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4352 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1316,Z5434,Z1316,Z1316⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R Z7060 u75 75),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125)⟩,Z3054⟩,⟨⟨(R u78 Z291 78),(R Z4539 u96 96),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u29 Z1505 29),(R Z5536 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2577 49),Z7495,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3357⟩,⟨⟨Z932,(R Z4809 u72 72),Z932,Z932⟩,⟨(R Z1844 u44 44),Z5669,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2762,(R Z7709 u92 92),Z2762,Z2762⟩,Z3619⟩,⟨⟨(R Z1119 u24 24),Z5314,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2048,(R Z5808 u112 112),Z2048,Z2048⟩,Z2886,Z3852⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4404 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1362,(R Z5457 u96 96),Z1362,Z1362⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z7116 u24 24),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,(R u108 Z3092 108)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4610,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z5570,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2616 113),Z7542,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3424⟩,⟨⟨Z981,(R Z4832 u72 72),Z981,Z981⟩,⟨(R u109 Z1906 109),Z5705,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2783,(R Z7786 u64 64),Z2783,Z2783⟩,Z3672⟩,⟨⟨Z1146,(R Z5341 u96 96),Z1146,Z1146⟩,⟨(R u109 Z2121 109),(R Z5866 u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2942 u125 125),(R Z3954 u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4450 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1408 u92 92),Z5490,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2512 113),(R (R (R Z7247 u64 64) u74 74) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3208 u125 125)⟩,⟨⟨(R u15 Z530 15),Z4679,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1737,Z5596,Z1737,Z1737⟩,⟨Z2665,(R Z7611 u64 64),Z2665,Z2665⟩,Z3503⟩,⟨⟨Z1005,(R (R Z4853 u72 72) u96 96),Z1005,Z1005⟩,⟨Z1963,(R Z5734 u96 96),Z1963,Z1963⟩,Z2820,Z3737⟩,⟨⟨Z1186,(R Z5377 u112 112),Z1186,Z1186⟩,⟨Z2209,(R Z6800 u68 68),Z2209,Z2209⟩,Z2987,(R Z4022 u72 72)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4506,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u29 Z1469 29),Z5515,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2530 49),(R (R Z7345 u75 75) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3317⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4723,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1808 103),Z5623,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2708 113),(R (R Z7666 u24 24) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3566⟩,⟨⟨(R u29 Z1050 29),(R Z4874 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z2016 103),Z5758,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R (R Z2865 u24 24) u64 64),Z3799⟩,⟨⟨(R (R Z1253 u72 72) u96 96),(R Z5408 u112 112),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R (R Z6847 u64 64) u68 68),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,Z3009,(R Z4043 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4362,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1327,Z5439,Z1327,Z1327⟩,⟨(R u45 Z2332 45),(R Z7065 u75 75),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨(R u15 Z302 15),(R Z4547 u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5540 u96 96),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2587 49),(R Z7506 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3392⟩,⟨⟨Z941,(R Z4814 u72 72),Z941,Z941⟩,⟨(R u108 Z1849 108),Z5677,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2769,(R (R Z7722 u64 64) u92 92),Z2769,Z2769⟩,Z3635⟩,⟨⟨Z1125,Z5321,Z1125,Z1125⟩,⟨(R u103 Z2057 103),Z5814,(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z2890,Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4414,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1370,(R Z5461 u96 96),Z1370,Z1370⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7144 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u65 Z452 65),Z4651,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5575,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2639,(R Z7556 u64 64),Z2639,Z2639⟩,Z3460⟩,⟨⟨Z985,(R Z4836 u72 72),Z985,Z985⟩,⟨Z1930,(R (R Z5712 u96 96) u112 112),Z1930,Z1930⟩,⟨Z2787,(R Z7817 u64 64),Z2787,Z2787⟩,Z3679⟩,⟨⟨Z1161,(R Z5352 u96 96),Z1161,Z1161⟩,⟨Z2154,(R (R Z6451 u24 24) u92 92),Z2154,Z2154⟩,Z2958,(R Z3997 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4462,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1412 u75 75),Z5495,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u113 Z2517 113),(R (R Z7291 u64 64) u74 74),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R u127 Z3246 127)⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4694 u112 112),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1759,(R Z5602 u96 96),Z1759,Z1759⟩,⟨Z2670,(R (R Z7635 u24 24) u92 92),Z2670,Z2670⟩,Z3512⟩,⟨⟨(R Z1015 u24 24),(R (R Z4857 u72 72) u96 96),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1972,(R Z5739 u96 96),Z1972,Z1972⟩,(R u127 (R u103 Z2827 103) 127),Z3759⟩,⟨⟨Z1196,Z5384,Z1196,Z1196⟩,⟨Z2215,(R Z6809 u68 68),Z2215,Z2215⟩,Z2991,(R Z4027 u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4518 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u31 31),Z5519,(R (R u29 (R Z1483 u13 13) 29) u31 31),(R (R u29 (R Z1483 u13 13) 29) u31 31)⟩,⟨(R u113 Z2550 113),(R Z7362 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3325⟩,⟨⟨Z901,(R Z4793 u72 72),Z901,Z901⟩,⟨Z1818,(R Z5644 u112 112),Z1818,Z1818⟩,⟨(R Z2731 u125 125),(R (R Z7684 u24 24) u64 64),(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3581⟩,⟨⟨(R u93 Z1070 93),(R Z4886 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z5781 u112 112),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,Z2871,Z3818⟩,⟨⟨(R u29 Z1261 29),Z5419,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2297 45),(R (R Z6882 u64 64) u68 68),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u127 Z3030 127),(R Z4270 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4318,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1287 93),(R Z5426 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2303 45),Z7028,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u127 Z3038 127)⟩,⟨⟨Z250,(R Z4531 u96 96),Z250,Z250⟩,⟨(R u93 Z1490 93),(R Z5527 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2555 113),(R Z7368 u75 75),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3333⟩,⟨⟨Z922,(R Z4801 u72 72),Z922,Z922⟩,⟨Z1825,(R Z5656 u96 96),Z1825,Z1825⟩,⟨Z2746,(R Z7691 u92 92),Z2746,Z2746⟩,Z3595⟩,⟨⟨Z1095,(R Z4892 u72 72),Z1095,Z1095⟩,⟨Z2041,Z5799,Z2041,Z2041⟩,Z2879,Z3825⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4378 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1354 u74 74) u92 92),Z5448,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u109 Z2361 109),(R Z7095 u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3080⟩,⟨⟨(R Z323 u39 39),Z4596,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1590 93),(R Z5554 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2602 113),(R Z7516 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3399⟩,⟨⟨Z968,(R (R Z4821 u72 72) u112 112),Z968,Z968⟩,⟨(R u108 Z1861 108),(R Z5693 u112 112),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2775,(R (R Z7731 u64 64) u92 92),Z2775,Z2775⟩,Z3645⟩,⟨⟨Z1135,(R Z5329 u96 96),Z1135,Z1135⟩,⟨Z2083,(R Z5845 u112 112),Z2083,Z2083⟩,Z2916,Z3874⟩⟩,⟨⟨⟨Z88,(R Z4427 u96 96),Z88,Z88⟩,⟨(R Z1382 u31 31),Z5474,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u49 Z2505 49),(R Z7172 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4663,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5582,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,(R (R Z7577 u24 24) u64 64),Z2647,Z2647⟩,Z3467⟩,⟨⟨Z992,(R (R Z4844 u72 72) u112 112),Z992,Z992⟩,⟨Z1947,(R Z5719 u96 96),Z1947,Z1947⟩,(R (R Z2811 u39 39) u63 63),Z3715⟩,⟨⟨(R (R Z1173 u24 24) u31 31),Z5361,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨(R Z2162 u44 44),(R (R Z6747 u64 64) u68 68),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z2973,(R Z4003 u72 72)⟩⟩,⟨⟨⟨Z154,Z4487,Z154,Z154⟩,⟨Z1420,(R Z5501 u112 112),Z1420,Z1420⟩,⟨(R u49 Z2523 49),(R Z7323 u75 75),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31),(R Z4700 u112 112),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31)⟩,⟨Z1765,Z5611,Z1765,Z1765⟩,⟨Z2675,(R (R Z7641 u24 24) u92 92),Z2675,Z2675⟩,Z3533⟩,⟨⟨(R (R Z1036 u68 68) u92 92),(R Z4865 u72 72),(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨(R u103 Z2004 103),(R (R Z5745 u96 96) u112 112),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u127 (R u103 Z2833 103) 127),Z3764⟩,⟨⟨Z1228,(R Z5398 u112 112),Z1228,Z1228⟩,⟨(R (R Z2241 u75 75) u111 111),(R (R Z6820 u24 24) u68 68),(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,Z2996,(R Z4034 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4347,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1307,Z5431,Z1307,Z1307⟩,⟨(R u109 Z2314 109),(R (R Z7057 u75 75) u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3045⟩,⟨⟨(R u78 Z281 78),(R (R Z4536 u96 96) u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u29 Z1501 29),(R Z5532 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2574,(R Z7489 u24 24),Z2574,Z2574⟩,Z3341⟩,⟨⟨Z927,(R Z4806 u72 72),Z927,Z927⟩,⟨Z1834,(R Z5661 u96 96),Z1834,Z1834⟩,⟨Z2750,(R Z7702 u92 92),Z2750,Z2750⟩,Z3616⟩,⟨⟨(R Z1116 u24 24),(R Z4898 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2045,Z5804,Z2045,Z2045⟩,Z2883,Z3832⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4401 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1358 u74 74),Z5452,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z7107 u24 24) u92 92),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R u108 Z3086 108)⟩,⟨⟨Z360,(R Z4604 u112 112),Z360,Z360⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),(R Z5567 u112 112),(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2612 113),Z7531,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3418⟩,⟨⟨Z972,(R (R Z4827 u72 72) u96 96),Z972,Z972⟩,⟨(R Z1894 u39 39),(R Z5700 u112 112),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2780,(R Z7758 u64 64),Z2780,Z2780⟩,Z3656⟩,⟨⟨Z1143,(R Z5335 u112 112),Z1143,Z1143⟩,⟨(R u109 Z2110 109),Z5858,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2933 113),Z3878⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4436,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1401,Z5478,Z1401,Z1401⟩,⟨(R u113 Z2509 113),(R (R Z7232 u24 24) u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3205 u125 125)⟩,⟨⟨(R u15 Z524 15),(R Z4674 u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1730,Z5591,Z1730,Z1730⟩,⟨Z2660,(R Z7584 u92 92),Z2660,Z2660⟩,Z3496⟩,⟨⟨Z999,(R (R Z4849 u72 72) u96 96),Z999,Z999⟩,⟨Z1954,(R Z5723 u96 96),Z1954,Z1954⟩,(R u103 Z2816 103),Z3724⟩,⟨⟨Z1180,(R (R Z5368 u96 96) u112 112),Z1180,Z1180⟩,⟨Z2189,(R (R Z6794 u24 24) u68 68),Z2189,Z2189⟩,Z2983,(R Z4011 u72 72)⟩⟩,⟨⟨⟨Z164,(R Z4496 u112 112),Z164,Z164⟩,⟨Z1428,(R Z5510 u96 96),Z1428,Z1428⟩,⟨(R u49 Z2527 49),(R (R Z7335 u24 24) u75 75),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4704 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1789,Z5619,Z1789,Z1789⟩,⟨Z2680,(R (R Z7651 u24 24) u64 64),Z2680,Z2680⟩,Z3540⟩,⟨⟨(R (R Z1041 u68 68) u92 92),(R (R Z4871 u72 72) u112 112),(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨(R u103 Z2010 103),Z5754,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2846,Z3774⟩,⟨⟨(R (R Z1248 u72 72) u96 96),(R Z5403 u112 112),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R u108 Z2276 108),(R (R Z6833 u68 68) u92 92),(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3002,(R Z4039 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4355,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1321,Z5436,Z1321,Z1321⟩,⟨Z2329,(R Z7062 u75 75),Z2329,Z2329⟩,Z3056⟩,⟨⟨(R u78 Z293 78),(R Z4542 u96 96),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u29 Z1507 29),(R (R Z5537 u96 96) u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2578 49),(R Z7500 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3359⟩,⟨⟨Z933,(R Z4810 u72 72),Z933,Z933⟩,⟨Z1845,Z5673,Z1845,Z1845⟩,⟨Z2763,(R (R Z7711 u64 64) u92 92),Z2763,Z2763⟩,Z3620⟩,⟨⟨(R Z1121 u24 24),Z5315,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2049,(R Z5809 u112 112),Z2049,Z2049⟩,Z2887,Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4406,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1363,(R Z5458 u96 96),Z1363,Z1363⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7117 u24 24) u64 64),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,(R u108 Z3095 108)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4614,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1659,(R Z5572 u112 112),Z1659,Z1659⟩,⟨(R u113 Z2617 113),Z7543,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3427⟩,⟨⟨Z982,(R (R Z4833 u72 72) u112 112),Z982,Z982⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5708 u96 96),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2784,Z7803,Z2784,Z2784⟩,Z3674⟩,⟨⟨Z1147,Z5343,Z1147,Z1147⟩,⟨(R u109 Z2122 109),Z5869,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2946,(R Z3986 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4451 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1409 u75 75) u92 92),Z5491,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u113 Z2513 113),(R Z7249 u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3209 u125 125)⟩,⟨⟨(R u15 Z531 15),Z4683,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1749,(R Z5598 u96 96),Z1749,Z1749⟩,⟨Z2666,(R Z7622 u64 64),Z2666,Z2666⟩,Z3505⟩,⟨⟨Z1009,(R (R (R Z4854 u72 72) u96 96) u112 112),Z1009,Z1009⟩,⟨Z1966,(R Z5735 u96 96),Z1966,Z1966⟩,(R u127 (R u103 Z2821 103) 127),Z3741⟩,⟨⟨Z1187,Z5378,Z1187,Z1187⟩,⟨(R Z2210 u44 44),(R (R Z6805 u64 64) u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z2988,(R Z4023 u72 72)⟩⟩,⟨⟨⟨(R Z218 u13 13),Z4507,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u29 Z1470 29),(R Z5516 u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2531 49),(R (R Z7350 u75 75) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3319⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4786 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1809 103),(R Z5633 u112 112),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2713 113),(R Z7674 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3572⟩,⟨⟨(R u29 Z1051 29),(R Z4883 u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 Z2019 103),Z5759,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R (R Z2866 u24 24) u64 64),Z3800⟩,⟨⟨Z1254,(R Z5409 u112 112),Z1254,Z1254⟩,⟨(R u108 (R u76 Z2284 76) 108),(R (R Z6862 u64 64) u68 68),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3023,(R Z4044 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4363,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1329,Z5440,Z1329,Z1329⟩,⟨(R u45 Z2334 45),(R Z7066 u75 75),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u15 Z305 15),(R Z4571 u112 112),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u93 Z1533 93),(R Z5546 u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2588 49),(R Z7509 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3393⟩,⟨⟨Z957,(R (R Z4815 u72 72) u96 96),Z957,Z957⟩,⟨Z1850,Z5678,Z1850,Z1850⟩,⟨Z2771,(R Z7724 u92 92),Z2771,Z2771⟩,Z3637⟩,⟨⟨Z1127,(R Z5322 u112 112),Z1127,Z1127⟩,⟨(R u103 Z2059 103),(R Z5838 u112 112),(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2891,Z3864⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4415,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1374,(R Z5462 u96 96),Z1374,Z1374⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z7151 u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u77 77),(R Z4654 u112 112),(R (R (R Z455 u74 74) u75 75) u77 77),(R (R (R Z455 u74 74) u75 75) u77 77)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5577 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2643,(R Z7565 u64 64),Z2643,Z2643⟩,Z3462⟩,⟨⟨Z986,(R (R Z4838 u72 72) u96 96),Z986,Z986⟩,⟨Z1936,(R Z5713 u96 96),Z1936,Z1936⟩,⟨Z2791,(R Z7841 u64 64),Z2791,Z2791⟩,Z3694⟩,⟨⟨Z1167,Z5356,Z1167,Z1167⟩,⟨Z2156,(R Z6567 u64 64),Z2156,Z2156⟩,Z2959,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4463,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1414,Z5496,Z1414,Z1414⟩,⟨(R u113 Z2518 113),(R (R Z7308 u24 24) u75 75),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z4695 u112 112),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1760,(R (R Z5603 u96 96) u112 112),Z1760,Z1760⟩,⟨Z2671,(R (R Z7637 u24 24) u92 92),Z2671,Z2671⟩,Z3515⟩,⟨⟨Z1016,(R Z4859 u72 72),Z1016,Z1016⟩,⟨Z1973,(R Z5740 u96 96),Z1973,Z1973⟩,(R u127 Z2828 127),Z3760⟩,⟨⟨Z1197,(R Z5385 u112 112),Z1197,Z1197⟩,⟨(R u108 Z2217 108),(R Z6812 u68 68),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z2992,(R (R Z4029 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4519 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1484 93),(R Z5521 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2551 113),(R Z7364 u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3326⟩,⟨⟨Z906,(R (R Z4794 u72 72) u112 112),Z906,Z906⟩,⟨Z1819,(R Z5645 u112 112),Z1819,Z1819⟩,⟨Z2734,(R (R Z7686 u24 24) u64 64),Z2734,Z2734⟩,Z3586⟩,⟨⟨(R u93 Z1077 93),(R Z4887 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u103 Z2027 103) u111 111),Z5786,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,Z2873,Z3820⟩,⟨⟨(R u29 Z1266 29),(R Z5420 u96 96),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2298 45),(R Z6900 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u127 Z3031 127),(R Z4294 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4326 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1292 93),Z5427,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2304 45),(R Z7054 u75 75),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u127 Z3042 127)⟩,⟨⟨Z251,(R (R Z4533 u96 96) u112 112),Z251,Z251⟩,⟨(R u93 Z1493 93),Z5528,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2556 113),(R (R Z7369 u64 64) u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3335⟩,⟨⟨Z923,(R (R Z4802 u72 72) u96 96),Z923,Z923⟩,⟨Z1828,(R (R Z5658 u96 96) u112 112),Z1828,Z1828⟩,⟨Z2747,(R Z7694 u92 92),Z2747,Z2747⟩,Z3613⟩,⟨⟨Z1101,(R (R Z4894 u72 72) u112 112),Z1101,Z1101⟩,⟨Z2042,Z5800,Z2042,Z2042⟩,Z2880,Z3827⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4379 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1355 u92 92),(R Z5449 u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7096 u92 92),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u108 Z3081 108)⟩,⟨⟨(R u103 Z342 103),Z4599,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5555,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2603 113),(R Z7519 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3412⟩,⟨⟨Z969,(R Z4823 u72 72),Z969,Z969⟩,⟨Z1871,Z5696,Z1871,Z1871⟩,⟨Z2776,(R (R Z7732 u64 64) u92 92),Z2776,Z2776⟩,Z3647⟩,⟨⟨Z1137,Z5331,Z1137,Z1137⟩,⟨(R u45 Z2084 45),(R Z5853 u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2921 113),Z3875⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4428 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1383 u31 31),Z5475,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u113 Z2506 113),(R (R Z7180 u74 74) u75 75),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z4667,(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨Z1712,Z5584,Z1712,Z1712⟩,⟨Z2648,(R Z7579 u92 92),Z2648,Z2648⟩,Z3488⟩,⟨⟨Z993,(R Z4845 u72 72),Z993,Z993⟩,⟨Z1948,(R (R Z5720 u96 96) u112 112),Z1948,Z1948⟩,(R (R Z2812 u39 39) u63 63),Z3716⟩,⟨⟨Z1175,(R Z5364 u96 96),Z1175,Z1175⟩,⟨(R u108 Z2165 108),(R (R Z6766 u68 68) u75 75),(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z2976,(R (R Z4005 u72 72) u96 96)⟩⟩,⟨⟨⟨Z160,Z4491,Z160,Z160⟩,⟨Z1422,Z5503,Z1422,Z1422⟩,⟨(R u49 Z2524 49),(R Z7324 u75 75),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u31 31),(R Z4701 u112 112),(R (R u15 (R Z750 u13 13) 15) u31 31),(R (R u15 (R Z750 u13 13) 15) u31 31)⟩,⟨(R Z1786 u39 39),(R Z5612 u112 112),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2676,(R (R (R Z7642 u24 24) u64 64) u92 92),Z2676,Z2676⟩,Z3536⟩,⟨⟨(R Z1037 u92 92),(R Z4866 u72 72),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u103 Z2006 103),(R Z5747 u96 96),(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z2840,Z3767⟩,⟨⟨Z1231,Z5399,Z1231,Z1231⟩,⟨(R u108 Z2270 108),(R (R Z6823 u24 24) u68 68),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z2997,(R Z4035 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4350 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1310,(R Z5432 u96 96),Z1310,Z1310⟩,⟨(R u109 Z2315 109),(R Z7058 u75 75),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3049⟩,⟨⟨(R u78 Z282 78),(R Z4537 u96 96),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u29 Z1502 29),(R Z5533 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2575,(R Z7490 u92 92),Z2575,Z2575⟩,Z3351⟩,⟨⟨Z930,(R Z4807 u72 72),Z930,Z930⟩,⟨Z1837,(R Z5667 u112 112),Z1837,Z1837⟩,⟨Z2754,(R (R Z7704 u64 64) u92 92),Z2754,Z2754⟩,Z3617⟩,⟨⟨(R Z1117 u24 24),(R Z4899 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2046,Z5805,Z2046,Z2046⟩,Z2884,Z3837⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4402 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1359 u74 74) u92 92),(R Z5454 u96 96),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u45 Z2383 45),(R Z7110 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3089⟩,⟨⟨Z366,Z4606,Z366,Z366⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z5568,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2614 113),Z7540,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3420⟩,⟨⟨Z979,(R Z4829 u72 72),Z979,Z979⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5702,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2781,(R Z7767 u64 64),Z2781,Z2781⟩,Z3670⟩,⟨⟨Z1144,Z5336,Z1144,Z1144⟩,⟨(R u109 Z2115 109),(R Z5863 u112 112),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u113 Z2934 113),Z3879⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4443,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1404,Z5479,Z1404,Z1404⟩,⟨(R u113 Z2510 113),(R (R (R Z7237 u24 24) u64 64) u74 74),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3206 u125 125)⟩,⟨⟨(R u15 Z525 15),(R Z4675 u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1735,(R Z5593 u112 112),Z1735,Z1735⟩,⟨Z2661,(R Z7585 u92 92),Z2661,Z2661⟩,Z3498⟩,⟨⟨Z1003,(R (R Z4850 u72 72) u96 96),Z1003,Z1003⟩,⟨Z1960,(R Z5732 u96 96),Z1960,Z1960⟩,(R u127 Z2818 127),Z3733⟩,⟨⟨Z1181,(R Z5369 u96 96),Z1181,Z1181⟩,⟨Z2205,(R (R Z6795 u68 68) u92 92),Z2205,Z2205⟩,Z2984,(R Z4014 u72 72)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4498,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1431,Z5512,Z1431,Z1431⟩,⟨(R u49 Z2528 49),(R (R (R Z7342 u24 24) u64 64) u75 75),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3301⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4711,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1791 u39 39),(R Z5620 u112 112),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2682 49),(R Z7654 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3542⟩,⟨⟨Z1042,(R Z4872 u72 72),Z1042,Z1042⟩,⟨(R u103 Z2013 103),(R Z5756 u112 112),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2852,Z3793⟩,⟨⟨(R (R Z1251 u72 72) u96 96),Z5404,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R (R Z6836 u68 68) u92 92),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z3003,(R Z4041 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4358,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1322,Z5437,Z1322,Z1322⟩,⟨(R u45 Z2330 45),(R Z7063 u75 75),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3061⟩,⟨⟨(R Z296 u72 72),(R Z4543 u96 96),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1509 29),(R Z5538 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2579 49),(R (R Z7501 u24 24) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3363⟩,⟨⟨Z934,(R Z4811 u72 72),Z934,Z934⟩,⟨(R u108 Z1846 108),(R Z5675 u112 112),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2764,(R Z7718 u92 92),Z2764,Z2764⟩,Z3632⟩,⟨⟨Z1122,(R Z5316 u96 96),Z1122,Z1122⟩,⟨Z2050,Z5811,Z2050,Z2050⟩,Z2888,Z3857⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4407,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1368,(R (R Z5459 u96 96) u112 112),Z1368,Z1368⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z7126 u92 92),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,(R Z3100 u92 92)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4615,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5573,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2628,Z7544,Z2628,Z2628⟩,Z3428⟩,⟨⟨Z983,(R Z4834 u72 72),Z983,Z983⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5710 u96 96),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2785,(R Z7807 u64 64),Z2785,Z2785⟩,Z3675⟩,⟨⟨Z1148,Z5345,Z1148,Z1148⟩,⟨Z2133,(R (R Z5983 u24 24) u68 68),Z2133,Z2133⟩,Z2949,(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4452 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1410 u75 75) u92 92),Z5492,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u113 Z2514 113),(R Z7266 u74 74),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R u127 Z3242 127)⟩,⟨⟨(R Z536 u12 12),Z4687,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1750,(R Z5599 u96 96),Z1750,Z1750⟩,⟨Z2667,(R (R Z7633 u24 24) u92 92),Z2667,Z2667⟩,Z3506⟩,⟨⟨(R Z1010 u24 24),(R (R Z4855 u72 72) u96 96),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1969,(R Z5736 u96 96),Z1969,Z1969⟩,(R u127 Z2822 127),Z3756⟩,⟨⟨Z1193,Z5379,Z1193,Z1193⟩,⟨(R Z2211 u44 44),(R (R Z6806 u24 24) u68 68),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z2989,(R Z4024 u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4515 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1472 29),Z5517,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2532 49),(R (R (R Z7352 u64 64) u75 75) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3320⟩,⟨⟨Z883,(R Z4787 u72 72),Z883,Z883⟩,⟨(R u103 Z1810 103),(R Z5638 u112 112),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2714 113),(R (R Z7677 u24 24) u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3575⟩,⟨⟨(R u29 Z1056 29),(R (R Z4884 u72 72) u112 112),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z2022 103),(R Z5779 u112 112),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2867,Z3801⟩,⟨⟨(R u29 Z1255 29),(R Z5410 u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R (R Z6873 u64 64) u68 68),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,(R u127 Z3026 127),Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4369,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1330,Z5441,Z1330,Z1330⟩,⟨(R u45 Z2335 45),(R (R Z7067 u64 64) u75 75),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R u15 Z308 15),(R Z4572 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5549,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2589 49),(R (R Z7511 u24 24) u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3394⟩,⟨⟨Z959,(R Z4817 u72 72),Z959,Z959⟩,⟨(R u108 Z1852 108),(R Z5688 u112 112),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2772,(R (R Z7726 u64 64) u92 92),Z2772,Z2772⟩,Z3639⟩,⟨⟨Z1131,Z5325,Z1131,Z1131⟩,⟨(R u103 Z2062 103),Z5839,(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z2893,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4416,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1376,(R Z5468 u112 112),Z1376,Z1376⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z7162 u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3158⟩,⟨⟨Z469,(R Z4655 u112 112),Z469,Z469⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5578 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2644,(R (R Z7567 u24 24) u92 92),Z2644,Z2644⟩,Z3463⟩,⟨⟨Z988,(R Z4840 u72 72),Z988,Z988⟩,⟨Z1943,(R Z5714 u96 96),Z1943,Z1943⟩,Z2794,Z3707⟩,⟨⟨(R (R Z1169 u24 24) u31 31),(R Z5358 u112 112),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨(R Z2157 u44 44),(R (R Z6732 u68 68) u75 75),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z2961,(R Z4000 u72 72)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R Z4470 u96 96),(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1415,Z5497,Z1415,Z1415⟩,⟨(R u113 Z2519 113),(R Z7311 u75 75),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨(R u78 (R (R Z722 u74 74) u77 77) 78),(R Z4696 u112 112),(R u78 (R (R Z722 u74 74) u77 77) 78),(R u78 (R (R Z722 u74 74) u77 77) 78)⟩,⟨Z1761,(R Z5604 u96 96),Z1761,Z1761⟩,⟨Z2672,(R (R Z7638 u24 24) u92 92),Z2672,Z2672⟩,Z3527⟩,⟨⟨Z1019,(R Z4861 u72 72),Z1019,Z1019⟩,⟨Z1974,(R Z5741 u96 96),Z1974,Z1974⟩,(R u103 Z2829 103),Z3761⟩,⟨⟨Z1198,Z5386,Z1198,Z1198⟩,⟨(R u108 Z2218 108),(R (R Z6817 u64 64) u68 68),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z2993,(R (R Z4030 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4527 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1485 93),Z5523,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2552 113),(R Z7365 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3327⟩,⟨⟨Z907,(R Z4797 u72 72),Z907,Z907⟩,⟨Z1821,Z5648,Z1821,Z1821⟩,⟨Z2737,(R (R Z7687 u24 24) u64 64),Z2737,Z2737⟩,Z3589⟩,⟨⟨(R u93 Z1082 93),(R (R Z4889 u72 72) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u103 Z2028 103) u111 111),Z5796,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,Z2875,Z3821⟩,⟨⟨(R u29 Z1267 29),Z5422,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2299 45),(R Z6977 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u127 Z3032 127),(R Z4296 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26044 ok26044)
