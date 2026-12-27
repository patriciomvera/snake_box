import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s34604 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 9076536757075279380502) (lf 57349)) (node (lf 7969822186296669536392) (lf 15033172035) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953559221) (lf 900806795214782494) (lf 12953559221) (lf 12953559221)) (node (lf 8389402717) (lf 15838961772) (lf 8389402717) (lf 8389402717))) (node (node (lf 40133852209159) (lf 3391821) (lf 16509747280) (lf 40133852209159)) (node (lf 1368201) (lf 7379517363785671557136) (lf 1368201) (lf 1368201)) (node (lf 8486466154191170060422) (lf 7527091332868290822190) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 1130531064315183192) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 702640711203520528) (lf 882806687403638840) (lf 1171471)) (node (lf 1417361) (lf 8264952076524132401176) (lf 1417361) (lf 1417361)) (node (lf 130306960629957) (lf 918834387863830582) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994218402152620) (lf 8560262102494514708488) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 810733705035423890) (lf 900814488306475052) (lf 140753461166160) (lf 810733705035423890)) (node (lf 7010591510958326464662) (lf 7084369465202851627036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 16845438984) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1112522164304265398) (lf 8560027918612425900046) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1597579) (lf 3326245) (lf 11006509092) (lf 1597579)) (node (lf 103914386137229) (lf 7379382255796850196496) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292335) (lf 6715398563727063498796) (lf 12819292335) (lf 12819292335)) (node (lf 1843423) (lf 1130512369127571492) (lf 1843423) (lf 1843423))) (node (node (lf 110511187370117) (lf 3391835) (lf 17181818990) (lf 110511187370117)) (node (lf 3020251147) (lf 8855355968876922372112) (lf 3020251147) (lf 3020251147)) (node (lf 48933166948361) (lf 112161863598126) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 630578719991365640) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938911371) (lf 702645109250031640) (lf 9002983986652628320312) (lf 96217938911371)) (node (lf 12148170899) (lf 7896125281440327368728) (lf 12148170899) (lf 12148170899)) (node (lf 130856783528078) (lf 918839885421969472) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129856946257) (lf 107761535320076) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118207768879251) (lf 819754099167117364) (lf 1153056760107286632) (lf 118207768879251)) (node (lf 4362543129) (lf 8855355975473992138780) (lf 4362543129) (lf 4362543129)) (node (lf 5973401625) (lf 1130494775330652172) (lf 5973401625) (lf 5973401625)) (node (lf 1007731) (lf 134150351650836) (lf 1007731) (lf 1007731)))) (node (node (node (lf 10000343173) (lf 3522869) (lf 17181229094) (lf 10000343173)) (node (lf 999903581552459926) (lf 6641539514444890226704) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 565315) (lf 819749698503360556) (lf 565315) (lf 565315)) (node (lf 123709958095064) (lf 1130538757541249062) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 24740152582155) (lf 3211625) (lf 8707691955289546227748) (lf 24740152582155)) (node (lf 11611234469) (lf 8264843990133075312664) (lf 11611234469) (lf 11611234469)) (node (lf 119310502109321) (lf 819754096549871668) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 91268592222216) (lf 1908841) (lf 1908841))) (node (node (lf 9731956873) (lf 810737553593761820) (lf 1062957271447371844) (lf 9731956873)) (node (lf 101716973740181) (lf 6715326497336932417564) (lf 101716973740181) (lf 101716973740181)) (node (lf 712787) (lf 8855401035659521736776) (lf 712787) (lf 712787)) (node (lf 7986913395) (lf 9076536751577721241612) (lf 7986913395) (lf 7986913395))) (node (node (lf 7896026205551489900690) (lf 900825483422752832) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1007677) (lf 8264916051025648255006) (lf 1007677) (lf 1007677)) (node (lf 123159866687640) (lf 1130537656821645332) (lf 123159866687640) (lf 123159866687640)) (node (lf 3187075) (lf 891794095449096212) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3178821) (lf 134153572876356) (lf 4764852231)) (node (lf 12148056197) (lf 94567664025616) (lf 12148056197) (lf 12148056197)) (node (lf 1026932878649893058) (lf 112161729380396) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892547) (lf 1130538759554515012) (lf 1892547) (lf 1892547))) (node (node (lf 86321394720901) (lf 3424633) (lf 8781623046772594769956) (lf 86321394720901)) (node (lf 11745419407) (lf 7895981166252251250712) (lf 11745419407) (lf 11745419407)) (node (lf 1663115) (lf 963869284625989684) (lf 1663115) (lf 1663115)) (node (lf 15772246187) (lf 8707691939896383438856) (lf 15772246187) (lf 15772246187))) (node (node (lf 1946329107) (lf 13087506460) (lf 8707908146763358076998) (lf 1946329107)) (node (lf 9002857884217955877012) (lf 94568469331996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254343) (lf 8855446079352376918102) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443654324) (lf 91268994875406) (lf 16443654324) (lf 16443654324))) (node (node (lf 10330573028832560988180) (lf 1080976071694614604) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1466539) (lf 8855247890182446678046) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 12349038648) (lf 1810643) (lf 1810643)) (node (lf 3326217) (lf 108861718052886) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 828744800177422358) (lf 77978150488493595035746308)) (node (lf 253979) (lf 131954482577520) (lf 253979) (lf 253979)) (node (lf 12685058205) (lf 8855355976573503766558) (lf 12685058205) (lf 12685058205)) (node (lf 761885) (lf 16846323828) (lf 761885) (lf 761885))) (node (node (lf 9740205138888510980100) (lf 3539277) (lf 134154915053656) (lf 9740205138888510980100)) (node (lf 15637733513) (lf 100065222246416) (lf 15637733513) (lf 15637733513)) (node (lf 57729259987013) (lf 819750798014988334) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 140754334449752) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603750411) (lf 918841536031588368) (lf 891813886658396216) (lf 25840603750411)) (node (lf 16174653585) (lf 8264961083723387158552) (lf 16174653585) (lf 16174653585)) (node (lf 1062970472097464516) (lf 117659958689846) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080994217999302828) (lf 1153049057083326472) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1237015) (lf 1080958476085649452) (lf 9076843038133824847960) (lf 1237015)) (node (lf 9076653869361651826838) (lf 819740902410338332) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 1130511267736879112) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986815065) (lf 675621313334919188) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1089541) (lf 3260711) (lf 134151425392676) (lf 1089541)) (node (lf 990895282651873428) (lf 5829873768000938803216) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1441187619047702584) (lf 8855220876281263800364) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826975) (lf 1130531060825522212) (lf 1826975) (lf 1826975))) (node (node (lf 13490069641) (lf 3375457) (lf 6789149506826970382372) (lf 13490069641)) (node (lf 11611234443) (lf 1008885489690476560) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 117659421818926) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 81372987424776) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745353871) (lf 900803493190197272) (lf 1153049060304551992) (lf 11745353871)) (node (lf 8929043885775664726162) (lf 8265105198911463276568) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843418185) (lf 963875881695756352) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792662138960) (lf 127552744914956) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 100615582834823) (lf 1008905283517022260) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953526455) (lf 8855401011470265925660) (lf 12953526455) (lf 12953526455)) (node (lf 729161) (lf 1130537656284774412) (lf 729161) (lf 729161)) (node (lf 14020088513050675347516) (lf 6789140490831622602772) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11074117765) (lf 3359035) (lf 118759604551736) (lf 11074117765)) (node (lf 319523) (lf 8855148803294062952464) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 8265006130714777223212) (lf 1614019) (lf 1614019)) (node (lf 140752589652184) (lf 1130522266074546232) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 24740957921293) (lf 3195245) (lf 7305793448880598712356) (lf 24740957921293)) (node (lf 15906218149) (lf 6420178589958019465240) (lf 15906218149) (lf 15906218149)) (node (lf 972888033719779464) (lf 8265006135112823734324) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13282160193960349040712) (lf 9127460872) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1543675923) (lf 900805692213452828) (lf 1153040265016705092) (lf 1543675923)) (node (lf 103916265447589) (lf 7895918118056491204636) (lf 103916265447589) (lf 103916265447589)) (node (lf 1089988771729391762) (lf 1080973870054113352) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662515) (lf 8560172032700990390284) (lf 16443662515) (lf 16443662515))) (node (node (lf 1253401) (lf 105561438289955) (lf 1253401) (lf 1253401)) (node (lf 1007679) (lf 6715398556030482104350) (lf 1007679) (lf 1007679)) (node (lf 778333) (lf 1130504671606538262) (lf 778333) (lf 778333)) (node (lf 3260675) (lf 1044916484390387732) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 118760544075846) (lf 9597689991)) (node (lf 30239724199943) (lf 8855220860888101011472) (lf 30239724199943) (lf 30239724199943)) (node (lf 1026932878448541828) (lf 117659287601196) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925283) (lf 1130533262130511942) (lf 1925283) (lf 1925283))) (node (node (lf 112710479126669) (lf 3187075) (lf 9003056033251550101540) (lf 112710479126669)) (node (lf 131403384938639) (lf 94568200896536) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 1080962874937835572) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722662957) (lf 8560172030501967134728) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 29139004465157) (lf 864780749256523806) (lf 1153055658313941062) (lf 29139004465157)) (node (lf 31339772698647) (lf 7895990175650529263644) (lf 31339772698647) (lf 31339772698647)) (node (lf 103366625961301253300994070) (lf 131955757547606) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023543) (lf 9530114062) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462613) (lf 112158508154947) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227824150015983770) (lf 819742001921966110) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827027) (lf 16845930564) (lf 1827027) (lf 1827027)) (node (lf 3375377) (lf 129752439291926) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 140747555340310) (lf 1335429)) (node (lf 1269907) (lf 1015843) (lf 1269907) (lf 1269907)) (node (lf 4362592303) (lf 8855401012569777553438) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 16846340214) (lf 15101305037) (lf 15101305037))) (node (node (lf 84122371432583) (lf 3391829) (lf 134155988795496) (lf 84122371432583)) (node (lf 15637880997) (lf 864770301614358544) (lf 15637880997) (lf 15637880997)) (node (lf 44535120453641) (lf 864786794288775214) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547845) (lf 140753058881640) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365067) (lf 1080971122617221136) (lf 972878680488017976) (lf 87420906365067)) (node (lf 16174817425) (lf 7896071238244798824472) (lf 16174817425) (lf 16174817425)) (node (lf 1062970472097415308) (lf 7527172407557188288576) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13503521126143666995246) (lf 6051198665889813790732) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 47832447000599) (lf 13087637548) (lf 9076897081329353392216) (lf 47832447000599)) (node (lf 31339772813337) (lf 8855301932278463594524) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973401673) (lf 1130531058946473992) (lf 5973401673) (lf 5973401673)) (node (lf 7852597305) (lf 101165002326036) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 4630585349) (lf 3391789) (lf 107763280150566) (lf 4630585349)) (node (lf 10551816850382935736334) (lf 6715317483540607893520) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 175926223028280) (lf 7527082324569524437036) (lf 175926223028280) (lf 175926223028280)) (node (lf 12986944728738600517712) (lf 1130538757407031332) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9597722763) (lf 3490145) (lf 8560036937906308562980) (lf 9597722763)) (node (lf 1417261) (lf 9664692240) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485861384) (lf 1080959576402952238) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 8559955857719852957704) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361898509) (lf 963877532842246168) (lf 1153056756886061112) (lf 44531361898509)) (node (lf 64324987412517) (lf 8855446045267516456984) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843418129) (lf 1080969472007602240) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194349) (lf 17181016076) (lf 16175194349) (lf 16175194349))) (node (node (lf 118208171532435) (lf 12080930868) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288703129) (lf 123155772080156) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510288921) (lf 1130512367651176462) (lf 6510288921) (lf 6510288921)) (node (lf 141303419248833) (lf 7231952420594004721684) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 134152767569976) (lf 13221798021)) (node (lf 1400995) (lf 6641602564839673528336) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 7527172396562072010796) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 1130537659237564472) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42333143932933) (lf 3342703) (lf 7969885242734605287460) (lf 42333143932933)) (node (lf 8707709974640019669132) (lf 7895918115857467949080) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 8855337974269622157364) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 130851011411976) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013707411) (lf 918841536836894748) (lf 9076897070334237114436) (lf 12013707411)) (node (lf 134702591025301) (lf 6420241642551826022428) (lf 134702591025301) (lf 134702591025301)) (node (lf 7852302357) (lf 8855401037858544992332) (lf 7852302357) (lf 7852302357)) (node (lf 8389566579) (lf 972854491232206860) (lf 8389566579) (lf 8389566579))) (node (node (lf 31337759301641) (lf 12886237248) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548467) (lf 8855220868584682405918) (lf 1548467) (lf 1548467)) (node (lf 761883) (lf 1130531059885998102) (lf 761883) (lf 761883)) (node (lf 3449251) (lf 8707836061681529323540) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134610055) (lf 3227975) (lf 134153707094086) (lf 10134610055)) (node (lf 10847144912192639614982) (lf 7084360451406527102992) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12027736542807803314182) (lf 131952938975276) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876069) (lf 140750777180230) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835717) (lf 3416479) (lf 9076897052742051069988) (lf 112711552835717)) (node (lf 16174669997) (lf 8264925054926368129048) (lf 16174669997) (lf 16174669997)) (node (lf 100344827939109294114947140) (lf 7527136373262611120182) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792233005) (lf 7969885227341442498568) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 86321931657363) (lf 86869740642334) (lf 1108004263508508752) (lf 86321931657363)) (node (lf 65425170161703) (lf 95667980976156) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610110881991) (lf 15033401440) (lf 122610110881991) (lf 122610110881991)) (node (lf 13798700558169410289718) (lf 134149948997646) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 119309428007063) (lf 13691805772) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362575901) (lf 7896071241543333707806) (lf 4362575901) (lf 4362575901)) (node (lf 1728715) (lf 1269840) (lf 1728715) (lf 1728715)) (node (lf 3522833) (lf 17181098006) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 91270471270436) (lf 1335431)) (node (lf 10478164980977407000588) (lf 5756068777307456864272) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228243487) (lf 123155906297886) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 1130494776941264932) (lf 6510338135) (lf 6510338135))) (node (node (lf 84122371432581) (lf 3359063) (lf 135255768875116) (lf 84122371432581)) (node (lf 1908873) (lf 8265042144118633463824) (lf 1908873) (lf 1908873)) (node (lf 48933703852101) (lf 900815591307804718) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449944167) (lf 1130538762775740532) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731956871) (lf 10939924496) (lf 1107986671322398776) (lf 9731956871)) (node (lf 3557187603) (lf 105563317338136) (lf 3557187603) (lf 3557187603)) (node (lf 16040648847) (lf 900825486912454720) (lf 16040648847) (lf 16040648847)) (node (lf 16175194287) (lf 8707538819708075819020) (lf 16175194287) (lf 16175194287))) (node (node (lf 84023517546404981246148614) (lf 918829992434565166) (lf 1153051262549065832) (lf 84023517546404981246148614)) (node (lf 3825655833) (lf 8265042150715703230492) (lf 3825655833) (lf 3825655833)) (node (lf 6510288983) (lf 1130538755527983112) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338057388088) (lf 118757188632596) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 2483200005) (lf 3359023) (lf 129753513033766) (lf 2483200005)) (node (lf 86441664369572064459407374) (lf 702640715028725776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559225) (lf 7084369473998944649260) (lf 12953559225) (lf 12953559225)) (node (lf 1585320401323098192) (lf 1130522264866586662) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 13624270987) (lf 3195235) (lf 7231952429390097743908) (lf 13624270987)) (node (lf 11068316684945203691532) (lf 6715317487938654404632) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107668906183) (lf 7379517383576880857140) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 7305586267904576503816) (lf 16577781959) (lf 16577781959))) (node (node (lf 1225023080250851340) (lf 10201096216) (lf 8707755023276515573828) (lf 1225023080250851340)) (node (lf 64325255864341) (lf 10201563160) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192721) (lf 8855355999663247949896) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419347177) (lf 7305649320498383061004) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118209782210711) (lf 12215148598) (lf 118209782210711) (lf 118209782210711)) (node (lf 516157) (lf 6420241643651337650206) (lf 516157) (lf 516157)) (node (lf 119311441666201) (lf 1130504671472320532) (lf 119311441666201) (lf 119311441666201)) (node (lf 141303352131776) (lf 9002839851673342902292) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 2617319431) (lf 3473729) (lf 13153992772) (lf 2617319431)) (node (lf 10773348923200854310916) (lf 7527046280379342618640) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681079912863791333380) (lf 7896125292435443646508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 138001863278660) (lf 1876163) (lf 1876163))) (node (node (lf 95117487743115) (lf 3506547) (lf 9002902910864219226148) (lf 95117487743115)) (node (lf 11142328850567594852390) (lf 6420241640352802766872) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1679563) (lf 918833288352202804) (lf 1679563) (lf 1679563)) (node (lf 7449960491) (lf 7305658325498614562824) (lf 7449960491) (lf 7449960491))) (node (node (lf 7748434236364146507923) (lf 85770229014556) (lf 1062958370958999622) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 7527046286976412385308) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308436063285182484) (lf 1008918475039309900) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 958517) (lf 8560262104693537964044) (lf 958517) (lf 958517))) (node (node (lf 48929945329673) (lf 1080973869248479299) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564851) (lf 7379508364282998194206) (lf 1564851) (lf 1564851)) (node (lf 778267) (lf 16845668388) (lf 778267) (lf 778267)) (node (lf 3178761) (lf 1153049057888632852) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355901063) (lf 3408201) (lf 15570108496) (lf 13355901063)) (node (lf 1368229) (lf 8855247882485865283600) (lf 1368229) (lf 1368229)) (node (lf 15503794375) (lf 8264952088618760306734) (lf 15503794375) (lf 15503794375)) (node (lf 7047258149) (lf 138005084799056) (lf 7047258149) (lf 7047258149))) (node (node (lf 7527046280383705464964) (lf 3539325) (lf 140748629082150) (lf 7527046280383705464964)) (node (lf 12953444497) (lf 6715425574329711493144) (lf 12953444497) (lf 12953444497)) (node (lf 100344827939107644646129676) (lf 105565330604086) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057823949) (lf 972852292208951304) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 99516339658901) (lf 783720904101576748) (lf 1108013059601662032) (lf 99516339658901)) (node (lf 135802102669463) (lf 8264952078723155656732) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 1130480481410842632) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805928259766) (lf 6789140487533087719438) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 119309428007049) (lf 14362001475) (lf 119309428007049) (lf 119309428007049)) (node (lf 8389107765) (lf 105563719991326) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956932425629850) (lf 16846094424) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277079) (lf 7305649325995941199894) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 155653) (lf 3490073) (lf 1153011674626949142) (lf 155653)) (node (lf 972878684850667656) (lf 15033983072) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953559213) (lf 109961766567966) (lf 12953559213) (lf 12953559213)) (node (lf 6510321693) (lf 16846258284) (lf 6510321693) (lf 6510321693))) (node (node (lf 40133852274697) (lf 3440973) (lf 2097232) (lf 40133852274697)) (node (lf 1908903) (lf 7527091316375616405520) (lf 1908903) (lf 1908903)) (node (lf 1646665) (lf 7896026214343152943150) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 1130537661385048152) (lf 15906709733) (lf 15906709733))) (node (node (lf 17043571204107) (lf 878287698908119056) (lf 7969876246530466807864) (lf 17043571204107)) (node (lf 1974445) (lf 810731504132325400) (lf 1974445) (lf 1974445)) (node (lf 121509793800333) (lf 112162400469046) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855504637150434525356) (lf 8707836055084459556872) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 810731505810817156) (lf 918828892922937388) (lf 1108019656671526992) (lf 810731505810817156)) (node (lf 9076653869361651925158) (lf 7379517370382741323804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 1130493675550572552) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986913385) (lf 9002749776382260445198) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1335443) (lf 3162407) (lf 118758262374436) (lf 1335443)) (node (lf 121506572181645) (lf 7526956208386795044880) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819292319) (lf 7084333445201925619756) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 972867689868099620) (lf 15101321375) (lf 15101321375))) (node (node (lf 13490004101) (lf 3440987) (lf 135256305746036) (lf 13490004101)) (node (lf 7181017131) (lf 918813497142902800) (lf 7181017131) (lf 7181017131)) (node (lf 57729259970569) (lf 8265105211006091182126) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 8559919828922833928200) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671480971) (lf 734173610880778264) (lf 9076770962947600744504) (lf 10671480971)) (node (lf 16308936883) (lf 8855355973274968883224) (lf 16308936883) (lf 16308936883)) (node (lf 130856783495310) (lf 112163071557696) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129856913489) (lf 108861046964236) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 87421443301511) (lf 864790095440904244) (lf 1153052362329145452) (lf 87421443301511)) (node (lf 106115288719541) (lf 918820094212669468) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288969) (lf 1130504670935449612) (lf 6510288969) (lf 6510288969)) (node (lf 2056435) (lf 135249863294996) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 107764488110136) (lf 11074084997)) (node (lf 999903581552459918) (lf 7084261372214724771856) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 581699) (lf 100067101294636) (lf 581699) (lf 581699)) (node (lf 1153045214564942040) (lf 1130511270958104632) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 24740957888523) (lf 3228009) (lf 8781478931584518651940) (lf 24740957888523)) (node (lf 11611234445) (lf 702645113075236888) (lf 11611234445) (lf 11611234445)) (node (lf 128106595131529) (lf 100067638165556) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584161895) (lf 101164197019656) (lf 7584161895) (lf 7584161895))) (node (node (lf 9731940489) (lf 819744752848519196) (lf 1098986069003206724) (lf 9731940489)) (node (lf 134702591025331) (lf 7084261378811794538524) (lf 134702591025331) (lf 134702591025331)) (node (lf 942163) (lf 117661166649416) (lf 942163) (lf 942163)) (node (lf 111830139851395719213236274) (lf 8707691942095406694412) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 7896026202252887867526) (lf 918839888039215168) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516147) (lf 8855211861385427648542) (lf 516147) (lf 516147)) (node (lf 119311374549144) (lf 1130538756333289492) (lf 119311374549144) (lf 119311374549144)) (node (lf 3195139) (lf 8560181044298291658772) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3195205) (lf 135253084520516) (lf 2617434119)) (node (lf 99517413499013) (lf 6641611572038928285712) (lf 99517413499013) (lf 99517413499013)) (node (lf 918844288368394372) (lf 8265105209906579554348) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892515) (lf 138001997496390) (lf 1892515) (lf 1892515))) (node (node (lf 95117487743109) (lf 3449251) (lf 9002983975657512042532) (lf 95117487743109)) (node (lf 16040452263) (lf 8264916047727113371672) (lf 16040452263) (lf 16040452263)) (node (lf 1679437) (lf 117659824472116) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 7305793433487435923464) (lf 1941613) (lf 1941613))) (node (node (lf 29139004497941) (lf 774706001822973982) (lf 1153049061244076102) (lf 29139004497941)) (node (lf 9002857885867424645268) (lf 6715398554930970476572) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 1008923972597448790) (lf 48934106488855) (lf 48934106488855)) (node (lf 134706416615604) (lf 101164599672846) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10330573028832560988168) (lf 1080976068271767619) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1466523) (lf 810734802667208734) (lf 1466523) (lf 1466523)) (node (lf 1810635) (lf 16845832248) (lf 1810635) (lf 1810635)) (node (lf 3178765) (lf 10066984982) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1106053) (lf 3473693) (lf 1153029266813255702) (lf 1106053)) (node (lf 221203) (lf 16107462768) (lf 221203) (lf 221203)) (node (lf 12684992669) (lf 918821193724297246) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 16509747227) (lf 8389369933) (lf 8389369933))) (node (node (lf 9740205143286557491204) (lf 3178833) (lf 135254426697816) (lf 9740205143286557491204)) (node (lf 1515685) (lf 7527136352371890192400) (lf 1515685) (lf 1515685)) (node (lf 40136939708425) (lf 100067235512366) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 1130533264412213352) (lf 16443613413) (lf 16443613413))) (node (node (lf 25840603750407) (lf 963849490866397200) (lf 7969885253729721565240) (lf 25840603750407)) (node (lf 1581201) (lf 819738703387082776) (lf 1581201) (lf 1581201)) (node (lf 990904631520952460) (lf 123157516910646) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1957999) (lf 9003074032256896827400) (lf 1957999) (lf 1957999))) (node (node (lf 30238650343447) (lf 94568939749420) (lf 1153049062452035672) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 100066027552796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 1130512367248523272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986815033) (lf 8559964871516177481748) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 872488965) (lf 3309863) (lf 135250937036836) (lf 872488965)) (node (lf 990895282651873420) (lf 6346382602065745772560) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1441187619047702584) (lf 783720901484331052) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 1130533259848810532) (lf 1843297) (lf 1843297))) (node (node (lf 13490135177) (lf 3408225) (lf 7231871364596804927524) (lf 13490135177)) (node (lf 11745452171) (lf 123154966773776) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745161) (lf 8855446057362144362542) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927463) (lf 6789068426640514777096) (lf 16040927463) (lf 16040927463))) (node (node (lf 6420178585566483398790) (lf 918823944382414872) (lf 9003074058645175894072) (lf 6420178585566483398790)) (node (lf 1482805) (lf 8855401009271242670104) (lf 1482805) (lf 1482805)) (node (lf 44535388905489) (lf 117660629778496) (lf 44535388905489) (lf 44535388905489)) (node (lf 1657386792527921232) (lf 129751768203276) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 118207768879239) (lf 1008913530995081268) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719513) (lf 963856090486456348) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973286937) (lf 1130538755796418572) (lf 5973286937) (lf 5973286937)) (node (lf 14020088513050675216444) (lf 7969732111551181389844) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13221601413) (lf 3391803) (lf 127555697705016) (lf 13221601413)) (node (lf 417827) (lf 711647914283483152) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 8855301941074556616748) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 1130531062167699512) (lf 843877) (lf 843877))) (node (node (lf 42333143965709) (lf 3162479) (lf 7969876235535350530084) (lf 42333143965709)) (node (lf 12684992653) (lf 6715326495137909162008) (lf 12684992653) (lf 12684992653)) (node (lf 1044945627757707400) (lf 864790092823658548) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638257865) (lf 118756383326216) (lf 15638257865) (lf 15638257865))) (node (node (lf 3422724115) (lf 900827138327379996) (lf 1153049061109858372) (lf 3422724115)) (node (lf 103916265447573) (lf 8855148809891132719132) (lf 103916265447573) (lf 103916265447573)) (node (lf 7852466245) (lf 131954818023496) (lf 7852466245) (lf 7852466245)) (node (lf 16577880275) (lf 9002893890470824935436) (lf 16577880275) (lf 16577880275))) (node (node (lf 13745439023113) (lf 105564056027200) (lf 13745439023113) (lf 13745439023113)) (node (lf 417835) (lf 7084333437505344225310) (lf 417835) (lf 417835)) (node (lf 761939) (lf 1130512368188047382) (lf 761939) (lf 761939)) (node (lf 3293443) (lf 1098959680724140052) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3342661) (lf 127556637229126) (lf 10134560903)) (node (lf 10846928735012479320070) (lf 783705508321542160) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630279) (lf 8855446056262632734764) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 1130534361642156102) (lf 1990851) (lf 1990851))) (node (node (lf 112711552868493) (lf 3219847) (lf 9076843009546522525732) (lf 112711552868493)) (node (lf 1433773) (lf 7084333434206809341976) (lf 1433773) (lf 1433773)) (node (lf 44535388872717) (lf 131953475846196) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 8707745983091911983112) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1946329093) (lf 918821190502998046) (lf 1044953867785797712) (lf 1946329093)) (node (lf 65424767508519) (lf 8264925057125391384604) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151126) (lf 14362312790) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896951) (lf 127552879132686) (lf 7986896951) (lf 7986896951))) (node (node (lf 119307280507029) (lf 112163273277516) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548349) (lf 100066161770526) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 13288824902) (lf 1827019) (lf 1827019)) (node (lf 3408145) (lf 130851950936086) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 8707908120375079010326) (lf 1597573)) (node (lf 1269899) (lf 1335420) (lf 1269899) (lf 1269899)) (node (lf 4362592287) (lf 963857189998084126) (lf 4362592287) (lf 4362592287)) (node (lf 15101304989) (lf 2097179) (lf 15101304989) (lf 15101304989))) (node (node (lf 10268778631) (lf 3424597) (lf 135255500439656) (lf 10268778631)) (node (lf 15637717129) (lf 105562780467216) (lf 15637717129) (lf 15637717129)) (node (lf 57730333745223) (lf 105564793733166) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547813) (lf 1130537662727225452) (lf 16443547813) (lf 16443547813))) (node (node (lf 96216999387275) (lf 79173159247888) (lf 1044936275599687736) (lf 96216999387275)) (node (lf 1080969475363537040) (lf 8265006119719660945432) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 16040681671) (lf 7896107289032050409536) (lf 16040681671) (lf 16040681671)) (node (lf 13503521126143666995246) (lf 8559955859918876213260) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 47832447049751) (lf 810743601377476654) (lf 1153055659521900632) (lf 47832447049751)) (node (lf 3825655861) (lf 864776898684125212) (lf 3825655861) (lf 3825655861)) (node (lf 729175) (lf 1130533257969762312) (lf 729175) (lf 729175)) (node (lf 7852466233) (lf 107762072190996) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1409392645) (lf 3457325) (lf 108862791794726) (lf 1409392645)) (node (lf 10551960965571011592206) (lf 7084252365015470014480) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223011896) (lf 8855247897879028072492) (lf 175926223011896) (lf 175926223011896)) (node (lf 1585320401457348696) (lf 1130504672680280102) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11476770955) (lf 3514795) (lf 8781397866791225835556) (lf 11476770955)) (node (lf 59926403964965) (lf 5829873772398985314328) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502125765) (lf 131953073193006) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577847527) (lf 9002677715489687502856) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898505) (lf 83571205759000) (lf 891820483728162884) (lf 44531361898505)) (node (lf 64324987412501) (lf 123155503644696) (lf 64324987412501) (lf 64324987412501)) (node (lf 62128917192777) (lf 131954281152576) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363561) (lf 6125057699778824273932) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118209782145171) (lf 12080144436) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416622745) (lf 1080949680798302236) (lf 12416622745) (lf 12416622745)) (node (lf 5973286937) (lf 16845537300) (lf 5973286937) (lf 5973286937)) (node (lf 17248944352) (lf 7305739396888977145876) (lf 17248944352) (lf 17248944352)))) (node (node (node (lf 1105927) (lf 3375425) (lf 135252279214136) (lf 1105927)) (node (lf 1466531) (lf 6715389541134645952528) (lf 1466531) (lf 1466531)) (node (lf 5167980613) (lf 8265042159511796252716) (lf 5167980613) (lf 5167980613)) (node (lf 1892581) (lf 1130538758749208632) (lf 1892581) (lf 1892581))) (node (node (lf 42334217805837) (lf 3408241) (lf 8560181053094384680996) (lf 42334217805837)) (node (lf 1433647) (lf 8855148807692109463576) (lf 1433647) (lf 1433647)) (node (lf 7181279307) (lf 900818889842688052) (lf 7181279307) (lf 7181279307)) (node (lf 16175145161) (lf 134149546344456) (lf 16175145161) (lf 16175145161))) (node (node (lf 14161191059) (lf 1080949679992627228) (lf 1153055658179723332) (lf 14161191059)) (node (lf 103915996881045) (lf 6641602571436743295004) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262711205956) (lf 963882478765523020) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 1024117) (lf 1044912086343876620) (lf 1024117) (lf 1024117))) (node (node (lf 48929945346057) (lf 12885450816) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548459) (lf 783713204902936606) (lf 1548459) (lf 1548459)) (node (lf 778323) (lf 1130537656955863062) (lf 778323) (lf 778323)) (node (lf 3482023) (lf 9002983966861419020308) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208351879) (lf 3260743) (lf 135253218738246) (lf 11208351879)) (node (lf 12282355879) (lf 7379508356586416799760) (lf 12282355879) (lf 12282355879)) (node (lf 98531217821732469624815622) (lf 11543740460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315726437) (lf 140754334302278) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552966797) (lf 3441021) (lf 1153055656032239652) (lf 112711552966797)) (node (lf 1581231) (lf 8855220865286147522584) (lf 1581231) (lf 1581231)) (node (lf 100344237589254090412032012) (lf 8265006136212335362102) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016824881924623630434348) (lf 8560181037701221892104) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 99516071190675) (lf 10940039198) (lf 140751984590928) (lf 99516071190675)) (node (lf 65424633159703) (lf 7084360458003596869660) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881943) (lf 16107143280) (lf 122610110881943) (lf 122610110881943)) (node (lf 135805995245751) (lf 135249460641806) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 101715094446217) (lf 117656066375715) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389140541) (lf 8265006123018195828766) (lf 8389140541) (lf 8389140541)) (node (lf 2056403) (lf 2056272) (lf 2056403) (lf 2056403)) (node (lf 3391763) (lf 6125057705276382412822) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 101166076067876) (lf 1597575)) (node (lf 10478164998020038606868) (lf 6346364587667236257808) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575607) (lf 1080950780309930014) (lf 12953575607) (lf 12953575607)) (node (lf 6510338079) (lf 1130504672546062372) (lf 6510338079) (lf 6510338079))) (node (node (lf 9731907717) (lf 3408215) (lf 17181802604) (lf 9731907717)) (node (lf 15637880969) (lf 8855337954478412857360) (lf 15637880969) (lf 15637880969)) (node (lf 57729796874309) (lf 109962840309806) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 140754334695542) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938927759) (lf 9664225296) (lf 140749837041720) (lf 96217938927759)) (node (lf 7717953587) (lf 8265042148516679974936) (lf 7717953587) (lf 7717953587)) (node (lf 130856783528134) (lf 109964048269376) (lf 130856783528134) (lf 130856783528134)) (node (lf 1080995317913796782) (lf 90169349013516) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 84023517546408279848181766) (lf 1008901984982138926) (lf 1153052362060709992) (lf 84023517546408279848181766)) (node (lf 35737953542169) (lf 900805695703154716) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287348761) (lf 140747891343368) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693417238545760312) (lf 127553281785876) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 4630683653) (lf 3457327) (lf 130853024677926) (lf 4630683653)) (node (lf 105014031999119) (lf 85771570872336) (lf 105014031999119) (lf 105014031999119)) (node (lf 17248559293) (lf 7527091331768779194412) (lf 17248559293) (lf 17248559293)) (node (lf 141302345490649) (lf 1130531060959739942) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 7305739405685070168100) (lf 7453250302387237781643)) (node (lf 11068532865973856059428) (lf 7084252369413516525592) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 119310502125705) (lf 7527091336166825705524) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 675614716265152520) (lf 16577781927) (lf 16577781927))) (node (node (lf 1225023080250834952) (lf 13087473688) (lf 1153030369411907652) (lf 1225023080250834952)) (node (lf 64324987297813) (lf 6346391615862070296604) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396716473473078755400) (lf 918844283468480584) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175177961) (lf 7969732107153134878732) (lf 16175177961) (lf 16175177961))) (node (node (lf 118209782145159) (lf 12214362166) (lf 118209782145159) (lf 118209782145159)) (node (lf 499763) (lf 7084324430306089467934) (lf 499763) (lf 499763)) (node (lf 123709622395033) (lf 1130512368053829652) (lf 123709622395033) (lf 123709622395033)) (node (lf 141303352131776) (lf 7305793440084505690132) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 4764803079) (lf 3506497) (lf 118760409858116) (lf 4764803079)) (node (lf 10773348927598900822020) (lf 8264916043329066860560) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125907840344261) (lf 8265060173910305767468) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 1130531062973005892) (lf 1876131) (lf 1876131))) (node (node (lf 112709673787531) (lf 3252619) (lf 9076689887159191650340) (lf 112709673787531)) (node (lf 11142328850567594852366) (lf 6715389545532692463640) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15772262603) (lf 112162266251316) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 7305739390291907379208) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220629) (lf 107212853706780) (lf 140750776565830) (lf 1220629)) (node (lf 9002857885867424759972) (lf 8264916049926136627228) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262308438036) (lf 123158993305676) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 8389566517) (lf 1153051256375050252) (lf 8389566517) (lf 8389566517))) (node (node (lf 48932092846101) (lf 109959484866627) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564843) (lf 7527082316872943042590) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 16845684774) (lf 680011) (lf 680011)) (node (lf 3211529) (lf 90170020102166) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3424585) (lf 15838576720) (lf 13356032135)) (node (lf 12416508069) (lf 810727106085814288) (lf 12416508069) (lf 12416508069)) (node (lf 13490512007) (lf 98967723868206) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 138005219033168) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046286980976582794) (lf 3383707) (lf 1153049059096592422) (lf 7527046286980976582794)) (node (lf 16174817455) (lf 7084360455804573614104) (lf 16174817455) (lf 16174817455)) (node (lf 100344827939109294114897932) (lf 7896107283534492270646) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057627309) (lf 1044909887320621064) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 99516071190661) (lf 810742501865848876) (lf 140753058463824) (lf 99516071190661)) (node (lf 135801968418983) (lf 8855247889082935050268) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 1130481580922486792) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805928128694) (lf 7231862345302922264590) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 828746454143238280) (lf 14362894422) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094009373) (lf 7527172388865490616350) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 15570526312) (lf 1810525) (lf 1810525)) (node (lf 3326231) (lf 7969732112650693017622) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 155655) (lf 3375389) (lf 7305658333195195957270) (lf 155655)) (node (lf 972878684850651272) (lf 131952335093872) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953559197) (lf 7896125284738862252062) (lf 12953559197) (lf 12953559197)) (node (lf 761933) (lf 16846274670) (lf 761933) (lf 761933))) (node (node (lf 9739988966106397196292) (lf 3457357) (lf 127557845188696) (lf 9739988966106397196292)) (node (lf 12416508041) (lf 8264961079325340647440) (lf 12416508041) (lf 12416508041)) (node (lf 44535120453701) (lf 8264961095818015064110) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443580645) (lf 1130538760896692312) (lf 16443580645) (lf 16443580645))) (node (node (lf 25839664226315) (lf 711647910458277904) (lf 8707746009480191049784) (lf 25839664226315)) (node (lf 12953428113) (lf 98966247473176) (lf 12953428113) (lf 12953428113)) (node (lf 130305886822541) (lf 8265105215404137693238) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994218401956012) (lf 1153040260990173192) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 810733704834072708) (lf 1008900885470511148) (lf 8707908156658962727000) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 7527091322972686172188) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 1130494775062216712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986913369) (lf 1153051256509267982) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1597587) (lf 3211559) (lf 127554355527716) (lf 1597587)) (node (lf 846763051944411276) (lf 8855121781696298680336) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819226783) (lf 7895990184446622285868) (lf 12819226783) (lf 12819226783)) (node (lf 1827031) (lf 1130522264732368932) (lf 1827031) (lf 1827031))) (node (node (lf 10268844169) (lf 3539291) (lf 17181868148) (lf 10268844169)) (node (lf 7181033515) (lf 112159850332176) (lf 7181033515) (lf 7181033515)) (node (lf 57730333810761) (lf 8855401021365870575662) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798663) (lf 8707493781512778776584) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938911367) (lf 774708756306296856) (lf 9003056044246666379320) (lf 96217938911367)) (node (lf 12282388627) (lf 918817895189413912) (lf 12282388627) (lf 12282388627)) (node (lf 1071978770662473870) (lf 8265105220901695832128) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129722695761) (lf 9395896332) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 100615985504407) (lf 918833290969448500) (lf 1153055660864077932) (lf 100615985504407)) (node (lf 12416639157) (lf 112160655638556) (lf 12416639157) (lf 12416639157)) (node (lf 794713) (lf 1130512367516958732) (lf 794713) (lf 794713)) (node (lf 2056427) (lf 17181081620) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221568645) (lf 3408183) (lf 108863999754296) (lf 13221568645)) (node (lf 8191210140077751713934) (lf 7526983229984559317008) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 614467) (lf 7527136367765052981292) (lf 614467) (lf 614467)) (node (lf 140752589668572) (lf 1130512370469748792) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 42333143932939) (lf 3309929) (lf 9002839860469435924516) (lf 42333143932939)) (node (lf 12684992677) (lf 85772107743256) (lf 12684992677) (lf 12684992677)) (node (lf 128107668906121) (lf 7379562419573154644020) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584161893) (lf 107761266884616) (lf 7584161893) (lf 7584161893))) (node (node (lf 79724123619464) (lf 864780749122306076) (lf 140750642348100) (lf 79724123619464)) (node (lf 99517816152213) (lf 7379409283991684235292) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309215443) (lf 1008916276016054344) (lf 16309215443) (lf 16309215443)) (node (lf 16577896691) (lf 882782498147827724) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026205551489900678) (lf 1008911880586788928) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516139) (lf 774706005648179230) (lf 516139) (lf 516139)) (node (lf 1008925627905540248) (lf 16845553686) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3219847) (lf 1153030366190682132) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3227973) (lf 17181474884) (lf 4764917767)) (node (lf 8412526040113556504708) (lf 7084333429808762830864) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 8855401020266358947884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 1130522267014070342) (lf 1990891) (lf 1990891))) (node (node (lf 112709673787525) (lf 3506553) (lf 9076770951952484466724) (lf 112709673787525)) (node (lf 16040452239) (lf 8855211858086892765208) (lf 16040452239) (lf 16040452239)) (node (lf 59928820162635) (lf 1008905280899776564) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129722712109) (lf 882780299124572168) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1946361877) (lf 810737553727979550) (lf 1153051260267364422) (lf 1946361877)) (node (lf 1499191) (lf 7084333436405832597532) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 123159664394326) (lf 65426780905495) (lf 65426780905495)) (node (lf 134706416615604) (lf 107761669537806) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10330573028832560971784) (lf 1080976073842098252) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2056371) (lf 98966650126366) (lf 2056371) (lf 2056371)) (node (lf 2056413) (lf 13154607172) (lf 2056413) (lf 2056413)) (node (lf 3211535) (lf 118757322850326) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 1153030366324899862) (lf 1138821)) (node (lf 1286299) (lf 16107044931) (lf 1286299) (lf 1286299)) (node (lf 1564735) (lf 112160789856286) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 16510050422) (lf 6241755165) (lf 6241755165))) (node (node (lf 9740205143287027277830) (lf 3244369) (lf 17181638744) (lf 9740205143287027277830)) (node (lf 1351817) (lf 8265006115321614434320) (lf 1351817) (lf 1351817)) (node (lf 48933703852103) (lf 7527136368864564609070) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676933) (lf 1130537662458789992) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961376916589078724614) (lf 1008913528579162128) (lf 8560181064089500958776) (lf 9961376916589078724614)) (node (lf 1974465) (lf 100065759117336) (lf 1974465) (lf 1974465)) (node (lf 1062962225558880396) (lf 131953610063926) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856929839) (lf 1153051256106614792) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 47830836387863) (lf 94566322036780) (lf 9003074076237361938520) (lf 47830836387863)) (node (lf 1515577) (lf 7527136358968959959068) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 137997836746760) (lf 1777753) (lf 1777753)) (node (lf 7986683961) (lf 90169885884436) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 1409359877) (lf 3326247) (lf 17181212708) (lf 1409359877)) (node (lf 8117414155484147122316) (lf 6420169578360718196752) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047702584) (lf 95669054717996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 53332555800657) (lf 1130534359360454692) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 7379382255801213173892) (lf 3440993) (lf 7305658340891777351716) (lf 7379382255801213173892)) (node (lf 15772016811) (lf 1080943083728535568) (lf 15772016811) (lf 15772016811)) (node (lf 99135754527527676485877828) (lf 1008901982364893230) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577798375) (lf 7305577260705321746440) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187857) (lf 918817891968114712) (lf 9076897063737167347768) (lf 1187857)) (node (lf 31339638579237) (lf 963853891463200792) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192781) (lf 1008911877969543232) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107241) (lf 134149814779916) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118209782161559) (lf 98966986260532) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639129) (lf 117658213859356) (lf 12416639129) (lf 12416639129)) (node (lf 729113) (lf 10403037198) (lf 729113) (lf 729113)) (node (lf 14020088513050138345532) (lf 8560027921910960783380) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11074183301) (lf 3440955) (lf 129754720993336) (lf 11074183301)) (node (lf 1351843) (lf 86871082516496) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 864785694777147436) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 1130533261190987832) (lf 876645) (lf 876645))) (node (node (lf 42334217707533) (lf 3244399) (lf 8560172045895129923620) (lf 42334217707533)) (node (lf 15906218125) (lf 7084261376612771282968) (lf 15906218125) (lf 15906218125)) (node (lf 1044953874296258696) (lf 105565196386356) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789388489) (lf 127552476479496) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 82814444134824463330082835) (lf 918823944650850332) (lf 9003074065242245660740) (lf 82814444134824463330082835)) (node (lf 134702859493557) (lf 711654511353249820) (lf 134702859493557) (lf 134702859493557)) (node (lf 5973254165) (lf 13422788680) (lf 5973254165) (lf 5973254165)) (node (lf 2007157) (lf 891789697402585100) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301653) (lf 105561438314560) (lf 31337759301653) (lf 31337759301653)) (node (lf 94905178124558540946620442) (lf 7895990176750040891422) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761931) (lf 85222218137622) (lf 761931) (lf 761931)) (node (lf 3326211) (lf 140747421122580) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3162439) (lf 129755660517446) (lf 11208302727)) (node (lf 10847144912193109418018) (lf 95667175669776) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12027736550504451858498) (lf 1008900882853265452) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1990819) (lf 1130537660177088582) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049477) (lf 3375485) (lf 9076861023945032040484) (lf 95118293049477)) (node (lf 12953444525) (lf 7527055291976643887128) (lf 12953444525) (lf 12953444525)) (node (lf 59928820162573) (lf 12080611380) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930605) (lf 1153029265873731592) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3557007381) (lf 1080950779504255006) (lf 1062968266563715152) (lf 3557007381)) (node (lf 65424767508503) (lf 8855220867485170778140) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748167) (lf 1080987064193646688) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 129751902421006) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094462601) (lf 13691543628) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362575925) (lf 7379562407478526738462) (lf 4362575925) (lf 4362575925)) (node (lf 2056415) (lf 13288562758) (lf 2056415) (lf 2056415)) (node (lf 3440913) (lf 134150485868566) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 1153049058022850582) (lf 1138823)) (node (lf 1286173) (lf 1015875) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 117658348077086) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 2097307) (lf 14832738461) (lf 14832738461))) (node (node (lf 110511187370119) (lf 3473749) (lf 17181769832) (lf 110511187370119)) (node (lf 1515657) (lf 7527172381168909221904) (lf 1515657) (lf 1515657)) (node (lf 48933166964745) (lf 7896107279136445759534) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369543845) (lf 1130537662861443182) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731956875) (lf 107212048400400) (lf 1062950674377605176) (lf 9731956875)) (node (lf 1466419) (lf 8855301930079440338968) (lf 1466419) (lf 1466419)) (node (lf 13624729743) (lf 8265042170506912530496) (lf 13624729743) (lf 13624729743)) (node (lf 16175194347) (lf 82472767504396) (lf 16175194347) (lf 16175194347))) (node (node (lf 84022336846697872777953286) (lf 819750800632234030) (lf 1153056759033544792) (lf 84022336846697872777953286)) (node (lf 35737953558553) (lf 105563585773596) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973401625) (lf 1130534357481406472) (lf 5973401625) (lf 5973401625)) (node (lf 7047159865) (lf 108861583835156) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 2483134469) (lf 3506477) (lf 11140726822) (lf 2483134469)) (node (lf 10551960982613777399830) (lf 7379400270195359711248) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575609) (lf 810742499248603180) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457348688) (lf 1130511269750145062) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13624254603) (lf 3539297) (lf 9002758795676143108132) (lf 13624254603)) (node (lf 59927477723173) (lf 6346382606463792283672) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595147973) (lf 11677958190) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 82472499068936) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361882121) (lf 10200834072) (lf 7969885260326791331908) (lf 44531361882121)) (node (lf 31339638464533) (lf 1080947481775046680) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750363153) (lf 12885917760) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194345) (lf 6789140486433576091660) (lf 16175194345) (lf 16175194345))) (node (node (lf 100615985488007) (lf 900819991971561526) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526425) (lf 131951865233436) (lf 12953526425) (lf 12953526425)) (node (lf 123709622509769) (lf 1130493676355878932) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248944320) (lf 828743700665794580) (lf 17248944320) (lf 17248944320)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 17181376568) (lf 1006706695)) (node (lf 1351717) (lf 7084324422609508073488) (lf 1351717) (lf 1351717)) (node (lf 6778626117) (lf 8855337969871575646252) (lf 6778626117) (lf 6778626117)) (node (lf 1925349) (lf 140754334187576) (lf 1925349) (lf 1925349))) (node (node (lf 81000834017446539126980612) (lf 3457393) (lf 8707755005684329529380) (lf 81000834017446539126980612)) (node (lf 61026049777679) (lf 711652312329994264) (lf 61026049777679) (lf 61026049777679)) (node (lf 5167996939) (lf 109963242962996) (lf 5167996939) (lf 5167996939)) (node (lf 1080992019110461640) (lf 135249057988616) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14161207443) (lf 1080971123422527516) (lf 972886377069412422) (lf 14161207443)) (node (lf 134702859460757) (lf 6715389547731715719196) (lf 134702859460757) (lf 134702859460757)) (node (lf 12544200349672228290580) (lf 117661435084876) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 8389566517) (lf 1062926485121794060) (lf 8389566517) (lf 8389566517))) (node (node (lf 48932092846103) (lf 13087801408) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548443) (lf 95668115193886) (lf 1548443) (lf 1548443)) (node (lf 778315) (lf 1130538756467507222) (lf 778315) (lf 778315)) (node (lf 3514795) (lf 8707908119275567382548) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 3293511) (lf 17181491270) (lf 13355835527)) (node (lf 100617059360903) (lf 7527082309176361648144) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504384708614) (lf 7084360467899201519662) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852597349) (lf 138003205521488) (lf 7852597349) (lf 7852597349))) (node (node (lf 6346382602072256233604) (lf 3473789) (lf 1153056755543883812) (lf 6346382602072256233604)) (node (lf 1433745) (lf 783709906368053272) (lf 1433745) (lf 1433745)) (node (lf 100344827885064449117683724) (lf 8855301946572114755638) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 110016824881924623227781164) (lf 8707754990291166740488) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 99516339626131) (lf 10603749406) (lf 1062977062656868432) (lf 99516339626131)) (node (lf 93696104730989123407855654) (lf 7379508363183486566428) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 137997836312584) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805189939383) (lf 17181032462) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 119307280490633) (lf 117656066375747) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094074925) (lf 8855301933377975222302) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 14496784472) (lf 2056395) (lf 2056395)) (node (lf 3178773) (lf 6789140491931134230550) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204363) (lf 3195173) (lf 107763145932836) (lf 1204363)) (node (lf 10478164998020038606860) (lf 6420151563962208682000) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575599) (lf 131951999451166) (lf 12953575599) (lf 12953575599)) (node (lf 6376054815) (lf 1130511269615927332) (lf 6376054815) (lf 6376054815))) (node (node (lf 110510650499205) (lf 3424599) (lf 134156391448686) (lf 110510650499205)) (node (lf 1044936279761125512) (lf 900799098633388048) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535120437257) (lf 8265060175009817395246) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 76974940848136) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671497359) (lf 13087408144) (lf 8560262128882793775160) (lf 10671497359)) (node (lf 7717969971) (lf 900803496679899160) (lf 7717969971) (lf 7717969971)) (node (lf 122059348295822) (lf 7896125303430559924288) (lf 122059348295822) (lf 122059348295822)) (node (lf 1974385) (lf 91268860657676) (lf 1974385) (lf 1974385))) (node (node (lf 87421443301523) (lf 1080959579020197934) (lf 9076897090125446414440) (lf 87421443301523)) (node (lf 4362543157) (lf 109961632350236) (lf 4362543157) (lf 4362543157)) (node (lf 5973401673) (lf 10403020812) (lf 5973401673) (lf 5973401673)) (node (lf 2056315) (lf 129752305074196) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630814725) (lf 3391797) (lf 134151559610406) (lf 4630814725)) (node (lf 855771350710796430) (lf 6346391609265000529936) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17248559289) (lf 7896026213243641315372) (lf 17248559289) (lf 17248559289)) (node (lf 141302345474265) (lf 1130534359494672422) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1155085) (lf 3342691) (lf 7969822192339821985828) (lf 1155085)) (node (lf 11068532865973856059404) (lf 7379400274593406222360) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595147913) (lf 7896026217641687826484) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 1153003977105915912) (lf 15503777959) (lf 15503777959))) (node (node (lf 79724190736521) (lf 711654507528044572) (lf 972885277557784644) (lf 79724190736521)) (node (lf 93091568025198314593337364) (lf 6420178592157042720796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396716465226405969936) (lf 112163608428616) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17248952557) (lf 8560027917512914272268) (lf 17248952557) (lf 17248952557))) (node (node (lf 6715326495144419672198) (lf 900825483422728227) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499755) (lf 7527046288075924013086) (lf 499755) (lf 499755)) (node (lf 123159866687688) (lf 85222083919892) (lf 123159866687688) (lf 123159866687688)) (node (lf 141303352131776) (lf 882786896194338836) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1543626759) (lf 3522881) (lf 127556503011396) (lf 1543626759)) (node (lf 88255274414894044026257412) (lf 8855211853688846254096) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 112713432342661) (lf 8855355984270085161004) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 1130533261996294212) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049483) (lf 3277175) (lf 8560262117887677497380) (lf 95118293049483)) (node (lf 11745452199) (lf 7084324427007554584600) (lf 11745452199) (lf 11745452199)) (node (lf 13758980235) (lf 8265105214304626065460) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 828737103596027912) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944596496403) (lf 10940022812) (lf 8560262136579375169606) (lf 15944596496403)) (node (lf 9002857885867424759956) (lf 8855211860285916020764) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308438262711091220) (lf 131955086458956) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 16443654372) (lf 82472901722126) (lf 16443654372) (lf 16443654372))) (node (node (lf 48932092846089) (lf 13422362691) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564827) (lf 7896017198347805163550) (lf 1564827) (lf 1564827)) (node (lf 104576584825608356753915930) (lf 12348489755) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3260681) (lf 101165136543766) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1122313) (lf 3457353) (lf 15972810832) (lf 1122313)) (node (lf 11208532105) (lf 98965710602256) (lf 11208532105) (lf 11208532105)) (node (lf 15503909063) (lf 7084369475098456277038) (lf 15503909063) (lf 15503909063)) (node (lf 7852564549) (lf 17181139024) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046286980775231620) (lf 684626310546522128) (lf 1153055656166457382) (lf 7527046286980775231620)) (node (lf 16174669969) (lf 7379508360984463310872) (lf 16174669969) (lf 16174669969)) (node (lf 130305886871749) (lf 8265042165009354391606) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 1062924286098538504) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516339626117) (lf 819749701120606252) (lf 1099008059235991632) (lf 99516339626117)) (node (lf 135802505322663) (lf 810733703155580956) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068487) (lf 1130485978969063432) (lf 135804653068487) (lf 135804653068487)) (node (lf 1112522164304265398) (lf 7305649321597894688782) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 972861642219094152) (lf 1080987066810892384) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8389107757) (lf 7896107270340352737310) (lf 8389107757) (lf 8389107757)) (node (lf 794717) (lf 16846225512) (lf 794717) (lf 794717)) (node (lf 3375385) (lf 8560027923010472411158) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 548871) (lf 3391773) (lf 1153012774138593302) (lf 548871)) (node (lf 237595) (lf 131949717749827) (lf 237595) (lf 237595)) (node (lf 12685058221) (lf 8265060166213724373022) (lf 12685058221) (lf 12685058221)) (node (lf 1024093) (lf 16375832692) (lf 1024093) (lf 1024093))) (node (node (lf 79791760533807327459983364) (lf 3490125) (lf 129756868477016) (lf 79791760533807327459983364)) (node (lf 15637880999) (lf 819734305340571664) (lf 15637880999) (lf 15637880999)) (node (lf 48933166964805) (lf 8855256906177794457646) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241477) (lf 140751985139800) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603766799) (lf 900799095143686160) (lf 9002893914660080746552) (lf 25840603766799)) (node (lf 16174817453) (lf 7084369463003828371480) (lf 16174817453) (lf 16174817453)) (node (lf 130306960629901) (lf 963870384137617462) (lf 130306960629901) (lf 130306960629901)) (node (lf 1067481769849749676) (lf 8707908112678497615880) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 810733705035423876) (lf 1080958479508570156) (lf 9003056061838852423768) (lf 810733705035423876)) (node (lf 9076626847213796245654) (lf 8264961085922410414108) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 1130504670667014152) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986913337) (lf 82473304375316) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 130852890460196) (lf 7158066364012550996100)) (node (lf 990878240020267148) (lf 83572547584016) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581121) (lf 8264925065921484406828) (lf 1581121) (lf 1581121)) (node (lf 14967038111) (lf 1044925283906158628) (lf 14967038111) (lf 14967038111))) (node (node (lf 110511187435657) (lf 3318163) (lf 17181884534) (lf 110511187435657)) (node (lf 11745468587) (lf 117657408552976) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852041) (lf 963865986091106350) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798631) (lf 78074452492296) (lf 7986798631) (lf 7986798631))) (node (node (lf 10671480967) (lf 810737553325326360) (lf 9076843020541638803512) (lf 10671480967)) (node (lf 16308953267) (lf 112160387203096) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395977) (lf 8855401031261475225664) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657386792662171728) (lf 118756651761676) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 118208171548823) (lf 918841538447507508) (lf 1153056760912593012) (lf 118208171548823)) (node (lf 101717107974297) (lf 8265105201110486532124) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510288921) (lf 1130533258238197772) (lf 6510288921) (lf 6510288921)) (node (lf 14020088513050675347548) (lf 6125057704176870785044) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 12348686392) (lf 10000375941)) (node (lf 303139) (lf 8264852992934283558928) (lf 303139) (lf 303139)) (node (lf 680003) (lf 7896071249239915102252) (lf 680003) (lf 680003)) (node (lf 140752589668568) (lf 138001057972280) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 24740152582149) (lf 3342697) (lf 9076626836764408348708) (lf 24740152582149)) (node (lf 11611185293) (lf 6346391613663047041048) (lf 11611185293) (lf 11611185293)) (node (lf 1044953874296258756) (lf 7527136372163099492404) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584161865) (lf 108860778528776) (lf 7584161865) (lf 7584161865))) (node (node (lf 1204243) (lf 864776894858919964) (lf 8560262135479863541828) (lf 1204243)) (node (lf 134702322573461) (lf 7526983236581629083676) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134419) (lf 123158724870216) (lf 14430134419) (lf 14430134419)) (node (lf 16443662547) (lf 7969876222341210996748) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026205551422750854) (lf 1080969474624847936) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516123) (lf 94568603549726) (lf 516123) (lf 516123)) (node (lf 123159866572952) (lf 1130494776001740822) (lf 123159866572952) (lf 123159866572952)) (node (lf 3227907) (lf 972858889278717972) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4765048839) (lf 3260741) (lf 13288210502) (lf 4765048839)) (node (lf 1368103) (lf 8264925050528321617936) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 963864886579478572) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925315) (lf 1130531063107223622) (lf 1925315) (lf 1925315))) (node (node (lf 95118293082253) (lf 3539321) (lf 8781695104366632828964) (lf 95118293082253)) (node (lf 131403384971407) (lf 774702707113295896) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551710789) (lf 123157382692916) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792478765) (lf 7969876220142187741192) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3556974613) (lf 819744752982736926) (lf 9076897071433748742214) (lf 3556974613)) (node (lf 31339772796967) (lf 7527055294175667142684) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151174) (lf 1080981566635507798) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443539636) (lf 108861181181966) (lf 16443539636) (lf 16443539636))) (node (node (lf 84122774184073) (lf 112161125793868) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056347) (lf 7084369466302363254814) (lf 2056347) (lf 2056347)) (node (lf 1810587) (lf 13154345028) (lf 1810587) (lf 1810587)) (node (lf 3244303) (lf 127553416003606) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 1062931982679932950) (lf 1204357)) (node (lf 1302683) (lf 16107724912) (lf 1302683) (lf 1302683)) (node (lf 4362592311) (lf 8265105202209998159902) (lf 4362592311) (lf 4362592311)) (node (lf 8389369885) (lf 16509788278) (lf 8389369885) (lf 8389369885))) (node (node (lf 9740205143287027277828) (lf 3375445) (lf 129757942218856) (lf 9740205143287027277828)) (node (lf 1908901) (lf 8855301925681393827856) (lf 1908901) (lf 1908901)) (node (lf 57729796874311) (lf 7896071250339426730030) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 1130538761970434152) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961448974183116652550) (lf 1080943082922860560) (lf 1153030368606601272) (lf 9961448974183116652550)) (node (lf 1974417) (lf 7527136356769936703512) (lf 1974417) (lf 1974417)) (node (lf 1062970472097464460) (lf 12214829110) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856897071) (lf 78074720927756) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 30238247673863) (lf 11544059948) (lf 1153051261475323992) (lf 30238247673863)) (node (lf 35737953558581) (lf 7896071240443822080028) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288983) (lf 1130522262853320712) (lf 6510288983) (lf 6510288983)) (node (lf 7852597337) (lf 91269397528596) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 2483101701) (lf 3375405) (lf 101166210285606) (lf 2483101701)) (node (lf 1302559) (lf 6641530507245635469328) (lf 1302559) (lf 1302559)) (node (lf 175926223028284) (lf 7084360466799689891884) (lf 175926223028284) (lf 175926223028284)) (node (lf 12986944728738600517712) (lf 1130537657895387172) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1006739467) (lf 3473761) (lf 7969741127546529169444) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 131951059927056) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135164195684672269221896) (lf 123156980039726) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 666607517010395144) (lf 15638257863) (lf 15638257863))) (node (node (lf 9346855575561) (lf 918841536568459288) (lf 1153055657374416952) (lf 9346855575561)) (node (lf 29140480991253) (lf 117657945423896) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395921) (lf 123158187999296) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419363565) (lf 135249326424076) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 100615985488019) (lf 12080021539) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526453) (lf 8855446047466539712540) (lf 12953526453) (lf 12953526453)) (node (lf 6510288969) (lf 16845488142) (lf 6510288969) (lf 6510288969)) (node (lf 114852565098911132447113276) (lf 8560036929110215540756) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221666949) (lf 3473723) (lf 130854232637496) (lf 13221666949)) (node (lf 1368227) (lf 6420241635954756255760) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 105564659515436) (lf 1728707) (lf 1728707)) (node (lf 843843) (lf 1130534360702631992) (lf 843843) (lf 843843))) (node (node (lf 24740957888517) (lf 3285391) (lf 9076680879959936892964) (lf 24740957888517)) (node (lf 130303739076749) (lf 7526983234382605828120) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874296242312) (lf 8265042163909842763828) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16175145189) (lf 129751499767816) (lf 16175145189) (lf 16175145189))) (node (node (lf 10134659219) (lf 918820090991370268) (lf 1153051260133146692) (lf 10134659219)) (node (lf 101716973625493) (lf 86871887822876) (lf 101716973625493) (lf 101716973625493)) (node (lf 7852466197) (lf 8265105227498765598796) (lf 7852466197) (lf 7852466197)) (node (lf 958579) (lf 9002902897670079692812) (lf 958579) (lf 958579))) (node (node (lf 48929945346069) (lf 12885426211) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564861) (lf 8264925058224903012382) (lf 1564861) (lf 1564861)) (node (lf 1007709) (lf 1044920335768289302) (lf 1007709) (lf 1007709)) (node (lf 3350935) (lf 8560262109091584475156) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3211591) (lf 130855172161606) (lf 13355786375)) (node (lf 10847144907794593103878) (lf 6715425569931664982032) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027664485213765386246) (lf 123156845821996) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8929278100447367282850) (lf 1130538759688732742) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112710479093893) (lf 3391869) (lf 9076870031144286797860) (lf 112710479093893)) (node (lf 11745468561) (lf 7895990173451506008088) (lf 11745468561) (lf 11745468561)) (node (lf 59928551661581) (lf 7379562420672666271798) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 891787498379329544) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 83417800140907063963435012) (lf 86869740380190) (lf 1098997064119550032) (lf 83417800140907063963435012)) (node (lf 65424633258023) (lf 783712105391308828) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748119) (lf 131956428636256) (lf 119311441748119) (lf 119311441748119)) (node (lf 65427854778423) (lf 130851414065166) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 119307280507017) (lf 13690830915) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362575917) (lf 7527136360068471586846) (lf 4362575917) (lf 4362575917)) (node (lf 1826971) (lf 16845946950) (lf 1826971) (lf 1826971)) (node (lf 3457297) (lf 135249997512726) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 1153055655092715542) (lf 1204359)) (node (lf 10478020865789331144716) (lf 1597564) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228309023) (lf 8855446048566051340318) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 2097403) (lf 1826911) (lf 1826911))) (node (node (lf 13490004103) (lf 3539285) (lf 134156257230956) (lf 13490004103)) (node (lf 1908921) (lf 7896107262643771342864) (lf 1908921) (lf 1908921)) (node (lf 57729259986953) (lf 8265042160611307880494) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 1130538762373087342) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365063) (lf 9663963152) (lf 1098979471933440056) (lf 87420906365063)) (node (lf 3691421747) (lf 864774699660869656) (lf 3691421747) (lf 3691421747)) (node (lf 14966907023) (lf 8855337980866691924032) (lf 14966907023) (lf 14966907023)) (node (lf 16175194343) (lf 675616915288408076) (lf 16175194343) (lf 16175194343))) (node (node (lf 84023517546408279848181778) (lf 864786796906020910) (lf 9003074085033454960744) (lf 84023517546408279848181778)) (node (lf 4362543159) (lf 7527172387765978988572) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348809) (lf 1130537656016338952) (lf 53332287348809) (lf 53332287348809)) (node (lf 1693418338862694456) (lf 9932767252) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 4630618117) (lf 3522861) (lf 127554489745446) (lf 4630618117)) (node (lf 10551960982613777399822) (lf 8855139796094808195088) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17248559295) (lf 98967589650476) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457315920) (lf 1130512369261789222) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 11476787339) (lf 3162467) (lf 9076545771971115532324) (lf 11476787339)) (node (lf 59926403915789) (lf 6420169582758764707864) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 7084369478396991160372) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 6124994647185017716744) (lf 16040911015) (lf 16040911015))) (node (node (lf 1224988445433233416) (lf 10939990040) (lf 8560181070686570725444) (lf 1224988445433233416)) (node (lf 64325255864357) (lf 131951596797976) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843385361) (lf 8265060189303468556360) (lf 62127843385361) (lf 62127843385361)) (node (lf 17248952559) (lf 7231862344203410636812) (lf 17248952559) (lf 17248952559))) (node (node (lf 118208171532423) (lf 1008906383028650038) (lf 118208171532423) (lf 118208171532423)) (node (lf 864792845495992472) (lf 10469998620) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709622509721) (lf 1130494775867523092) (lf 123709622509721) (lf 123709622509721)) (node (lf 17248813248) (lf 8560117993903508357140) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 1543577607) (lf 3440961) (lf 108864805060676) (lf 1543577607)) (node (lf 10773348927599370608674) (lf 7379472327789397770256) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 5167947781) (lf 109962706092076) (lf 5167947781) (lf 5167947781)) (node (lf 1990885) (lf 1130512371275055172) (lf 1990885) (lf 1990885))) (node (node (lf 86321394720907) (lf 3482023) (lf 8781541981979301953572) (lf 86321394720907)) (node (lf 11142112669538808283150) (lf 86871619387416) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12175328511995280900106) (lf 8855355988668131672116) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449976939) (lf 17180983304) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161436819) (lf 89620667662364) (lf 1044943972181082182) (lf 14161436819)) (node (lf 134702322458773) (lf 7084324429206577840156) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262711205908) (lf 8855446073854818779212) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 958565) (lf 1098955282677628940) (lf 958565) (lf 958565))) (node (node (lf 31337759285257) (lf 918844280247222339) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056381) (lf 7084360459103108497438) (lf 2056381) (lf 2056381)) (node (lf 1007711) (lf 11007123492) (lf 1007711) (lf 1007711)) (node (lf 3547567) (lf 9003056024455457079316) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 3342663) (lf 14496235600) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 8264952072126085890064) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430052551) (lf 7379508373079091216430) (lf 14430052551) (lf 14430052551)) (node (lf 7047258181) (lf 138004279394384) (lf 7047258181) (lf 7047258181))) (node (node (lf 7526974222789667537028) (lf 3506557) (lf 1153022670817132582) (lf 7526974222789667537028)) (node (lf 1974447) (lf 95667712540696) (lf 1974447) (lf 1974447)) (node (lf 100344827939109294114947084) (lf 864791192335286326) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873101) (lf 1153030365385375752) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 86321931657349) (lf 13087522846) (lf 1099005860212703312) (lf 86321931657349)) (node (lf 93696104730989123407855638) (lf 7527082315773431414812) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 138004682096667) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805928259798) (lf 6125057700878335901710) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 119309428007061) (lf 14362632278) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094074909) (lf 864777998195752990) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 14496522328) (lf 1663131) (lf 1663131)) (node (lf 3162391) (lf 7231862349700968775702) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335435) (lf 3309861) (lf 108862657576996) (lf 1335435)) (node (lf 85837127663780156267462668) (lf 6641512492847125954576) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575583) (lf 10604216350) (lf 12953575583) (lf 12953575583)) (node (lf 15101321431) (lf 891802896575283236) (lf 15101321431) (lf 15101321431))) (node (node (lf 10268778629) (lf 3359067) (lf 135255903092846) (lf 10268778629)) (node (lf 3154485291) (lf 109960827043856) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 918829989817319470) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986864231) (lf 7305541231908302716936) (lf 7986864231) (lf 7986864231))) (node (node (lf 11745239183) (lf 734172511369134104) (lf 8707836081472738623544) (lf 11745239183)) (node (lf 12282405043) (lf 109961363914776) (lf 12282405043) (lf 12282405043)) (node (lf 130855441318030) (lf 8855355995265201438784) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129856946281) (lf 101164465455116) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615582834835) (lf 11678277678) (lf 1153055660595642472) (lf 100615582834835)) (node (lf 3825639449) (lf 7896125283639350624284) (lf 3825639449) (lf 3825639449)) (node (lf 48934106505241) (lf 9396248588) (lf 48934106505241) (lf 48934106505241)) (node (lf 1024123) (lf 130851816718356) (lf 1024123) (lf 1024123)))) (node (node (node (lf 9463472261) (lf 3424565) (lf 135251071254566) (lf 9463472261)) (node (lf 999886538786652302) (lf 6420178585559972954128) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1153027620231151800) (lf 8264961094718503436332) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942040) (lf 1130537658029604902) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 15944059559947) (lf 3178857) (lf 8560118002699601379364) (lf 15944059559947)) (node (lf 90673421238057828838834188) (lf 7526974227183351070744) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107668906181) (lf 8264961099116549947444) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 90169080578056) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731956877) (lf 774708756574732316) (lf 1044942872669454404) (lf 9731956877)) (node (lf 93091568025198314593222676) (lf 6641539521041959993372) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 8265105225299742343240) (lf 1728595) (lf 1728595)) (node (lf 17248952553) (lf 8781388846397831544844) (lf 17248952553) (lf 17248952553))) (node (node (lf 7895918115861830975622) (lf 900825489529700416) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499739) (lf 7895981169550786134046) (lf 499739) (lf 499739)) (node (lf 1008925627905540248) (lf 1044920335634071572) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3162371) (lf 8560172037099036901396) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 129755526299716) (lf 2617368583)) (node (lf 12148121765) (lf 774698309066784784) (lf 12148121765) (lf 12148121765)) (node (lf 125907571875973) (lf 918828890305691692) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990887) (lf 1130537660042870852) (lf 1990887) (lf 1990887))) (node (node (lf 112710479093899) (lf 3342711) (lf 8707836070477622345764) (lf 112710479093899)) (node (lf 12819226791) (lf 7527046284777389129752) (lf 12819226791) (lf 12819226791)) (node (lf 1925323) (lf 8855401024664405458996) (lf 1925323) (lf 1925323)) (node (lf 16040943787) (lf 8560117987306438590472) (lf 16040943787) (lf 16040943787))) (node (node (lf 29139004465171) (lf 10469531676) (lf 1153040265150922822) (lf 29139004465171)) (node (lf 9002839869819446395028) (lf 774704906136551452) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 13691224140) (lf 1761367) (lf 1761367)) (node (lf 134706416615604) (lf 90169483231246) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10330573011789929414664) (lf 13423370312) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 2056383) (lf 8264952079822667284510) (lf 2056383) (lf 2056383)) (node (lf 1827037) (lf 12349300792) (lf 1827037) (lf 1827037)) (node (lf 3293449) (lf 107762206408726) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13745036271623) (lf 3293515) (lf 16375513168) (lf 13745036271623)) (node (lf 1515687) (lf 7084369458605781860368) (lf 1515687) (lf 1515687)) (node (lf 14430036103) (lf 7379517380278345973806) (lf 14430036103) (lf 14430036103)) (node (lf 7852564517) (lf 17181925456) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046286980976582788) (lf 684626312694005776) (lf 7305793459875714990136) (lf 7527046286980976582788)) (node (lf 1581229) (lf 7896017195049270280216) (lf 1581229) (lf 1581229)) (node (lf 112713566560397) (lf 109963377180726) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994218402152652) (lf 140746615816200) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 702645114753925252) (lf 864785697394393132) (lf 140753326932048) (lf 702645114753925252)) (node (lf 135801968320663) (lf 98966515908636) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 10402988040) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805122822326) (lf 7969732108252646506510) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 972878684850667668) (lf 123156242071648) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8389107741) (lf 8855337962174994251806) (lf 8389107741) (lf 8389107741)) (node (lf 6510321741) (lf 15838576667) (lf 6510321741) (lf 6510321741)) (node (lf 3408153) (lf 8781388851895389683734) (lf 3408153) (lf 3408153)))))))
set_option maxRecDepth 524288 in
private def p34604 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x471a001c0570332000c04552d186e64b4296fc6a50aca11ca96ec08b0fbf229c3ef43898d7201bc2404387870e0f641c452db807e04f43bf5251848e4942968c24925a14b660e181c1001e047405647e791b61f9a96bc57709014b56007800b03794b4e00581bea5a31a740318270a59f09240a481cd06d209c40cc882906c7233c3fc435f86c60f441af52cd8c4a11dc2c052cb8c421912964d2c719960ff461752c787e60fb41f78c34838b07147c881d9209107160eb81dd1f3107060e2801703814b167548ed306763afa961c4130c36493a3b3c4d90a391d863b08f99209207347f247618ec23e440ea8f868ec3076c0e78fdc8e131d9c32b87608e0b007406f91d08cab1c2432a8704a5831e7c30580cd24961bc415e92bf91ea20ce46b8832906f217c41b52bd853e0b6a95dc69504c90f5605880f484870f541e7862304854ae6091802684ef108c2128276a56f112434a826502ea009c06f8468a56b10841c052b3829e06fa958c6530caa1c6a463c851118d4abe346920ca2ef1f0445f5117a22e45dc8b58793222509661238035056e096288bd11722de1e4488851178f2a1e3c88b52ad829e060a955c0b102554aa631285f88eff02c407c477b8ef6197c3bf51ef841e47bc2fc52a78d7609da952c61124a94a862ef92a0a547188432092a18bc6146a324c4490c2211a2120c6290481191e32485df0c8d211e4718846a53f1db4586529d88921a442345227884a489a115c20d04554a6e3118640a53302c407b529784a20aa4013527b80b649ea94ac36b04e121b63ec87c18f8221b42385191803219ba896c6a908e3110c238446188921182891d12d0f221e3c891512da25a1e548c852938886019c239529188920114234528f863e0fa288ec7870f0a4472946c04f02fd4a2e12786b70cdd4a26138928790461f62942c1550ade1522941c6210a394a063ac875314f5207640e927f91d61f6a93ec823117d222e92e888aa4f7110c238808924f321b447487d8a4ef12a42478d8a9b83394419a8dc0a4eb154c939c8f31127238c44951bd8f3e46f2938c44909820114233526f8cde1e8c3a585f8a4db1a2c39787010f6a1d7432f82ed0e351d263a4875ca4d70e641d08ceea4d30f3442988fb1091499e208842aa4cb0fc4216526391e623863cb87d18fa22382930c3f30f51497e30087a688b3110422c446d888611b292ec8e910d9496e12382588f531e7c3d4525980d602b23d3c79f0f4d494e3d19252a4af110433b849b08b149563108640a4a71d1c2fc5251866a19e401c825a81ff053c0bf40fb81f6003407f51c988464722927d2470c6549361048417031608d28b8c41122e1492e1fe86f10f59492631a9247885e173645888b310b513ee107824089eb13d42e684faa48b17f42d1862ea48715ac0c3c89d102906060c0800f030d1f1602784628f8700243e287c29003238c400523f8d0e1182170c05700b2016c02a8053247e3d9c7f0903305c20a0c83592430d7641cc3c5827f2089490e141906b049e09fc13b904506fe1e2c83952418cf2096291fc13500ae3f8c09a805900aa014c7b4903505c20a0c912827f20f20dfc823878b210148f62ba8480a4770c9c1f45179863e0e0a8b8c3f3085d44668b8911122261e2488c5171a2e245ac3c69178a2e31e543c59170a473053c0e148cb91d2232a91bc69500a2119291ac8eb10391df63a2877c90430cac1db47cf8aea1df216fc7cf104102ee10980ba85bb0b7c16e83e8a467184440cc4d90a151f5e40c86350fae22d2916c01d038d20469168810a463093c13b522f829e06f28dac613236948b647d88a8a45714648335229a43218d2913c629041e04a41215217841a485a912c24f0d7a09da90ac20d2429488e3a2875ca443184428548418fae210290fc8eb10c54876454889991f6226290dc807115520c64788830a43323bc455489d8fa2227290bc615242b1014115486990d2229c40f51b78c2a46da909c83f11c62022908c86311d62302907c75507f21eaa906c6db0e01482e35686d4a413194c3bc5207a40e1e3c3c89048a40f412c3c99084a40b414484487952121480e3ea88f691ab1acc3bc47d38fa623528f0c3fb23c1480647791f987ee47e28ffc0ef045547f6128825307d1472e3cf91caa3f71e143c19084a3f31e7c30787550f5547de20791cea3eb1f4c3f78138a3e72154403c8f1100d47c68ea842aa3df055412051ed90aa20f6478883ca3d7113422785f8a3d3164c2a08556a3cf15042b551e581e2098c16848d391a61caa8f1c6ed0579478630786ed0f59477e18f91daa3bb0fcc1f88b9aa3b70a9c20383e8a3b3081c307821aa3af1e7c1ce875508561ea48eac8ef10a9474e20481790451474611582270812060a8e7c31706ed47361d68202a397183c3d551c9841e069412051c78d22119a8e2c81b104723a4411485d8fae217245bc7c1116e194241dc8d7107520e647d8838a387053c01351c1841e090a8dfc261053946f639387ad11a7234c477c8f111dd46ee42991b991f620428dbc20d01e646d6205822aa3671044406c3f1040e10bc064885b043a1f563ea880ca363081c064821d235f04e4219c80711e21faa114c20d045110c621983b9086146b6103860307e2086a8d5c2090c36104c11a46398156081231bc6390b9218da8d4c4df0a35) (ReplayFast.packedGroup 6 0x23ac0f681ef26a34d449b151e180d643349ad88eb240a49040f681ef23c242f29b9d21126d94d6e9ad90d309364322866c4a5093243322e2c6210b894dc68dc8234a6df1384290536d8cee1b229b5c6b509014da6240865325294be697c829520354d9e81290230f1240aa9b2d025094a408a9b1d0bd26c3431c3c490bea6bf4bcc97e535d89d6495a9adc48f090a43329acc54d20394be614c92f8a6af4adc89652f9a5f201ac9a881ef015a4d5c035828102863d7c920901f20323c6c0308147029e110c124912d015e3e3443780330f854d5e4759355a04a1e2c81553538f1a1e548755351a0461e54812533b829e490297cd2f903de170a98cc5e90be2147297cd2f920414c46811848d203d4be614c8281240e23ac8f084a520494b9606b8026a5bf188c8e052d98c26102411552c18c26089a903d20721a2123c86e52b790ee20b4137526da4aa18849a25253a4a6434424290caa4a7126424690c8a49718843b351e19efe437485790e500be47840475241837e070c211920f8c5247028f0c69d00be20ac43a91e121a2123c2385207894a123486952058d7a12028ffc6af090147de08487c2a3c74954310933aa3c323ac3c590e4a3a31acc97c51b1a3d6494a88ec07125b123ee12692b691e308348e848e987f646c2471c6b326210df6350837c91bb0ff496048db8db649b246cc3fd23c5235e9039204919f112497248bd80ce4b7a45dc067263122ce3c1911c9163091c92048a78f3e492a10dc207043508c61048230846f082411b48a58c2a47fa3d7c79f0f5d095e123825684bb091c12e425b848e096a10ec2070439087e103821e842f081c10b4219840e0862451c38f23ed08e61048238846b082411a4233841208ca135c24904d511ce221847284df0924137426d849209b2450c79f23c1217e3cf920e8f571e7c3d54475888611d23d6c79f0f59203e42f880e8fe3217c3f84887916622c2428c8b3110d200e45988028f9b21443e647e190a21f8226bc8a709ad1f2e45387ca90eb229c43a488591ae221243ec8d710f91fbe46b87ee90f7238c43d483f91c620fa425c8f110951f2647887c8829b23c40a6488191e22202426c8fb1099210e47d8842913f233c46e488d91b622323dfc8e90f7d1d0e46c87428ca322f4328487f917619422eec8a50bb9213e45185dc909b227c2ee484b9142177226bc87f09ad0f3642683cc8fe7213c1e647c990960f320a6c7f3029900263e480088f8f1f1c00447bf8f7e00223e5c7cb00111f363e68008a5cf1a2c973534f8cca1c029a6c61325354bf603392fc8713112c1c44277849e09da95dc24d2575096633d8258a50b113c942512d80ce44b23e2c4490f8948fe224923ea36b08348da415984220562157c251055d08961068224844f0834113422d841a08b2132c24d04c9118e224846288d31124234448188961202194c253065115262278548847f083c11f4245841e091211ec20f0479472e1ff91ca88cb112423248eb8d7223aa912c07b244948de2249236a69701840338f76a6930f841ed8382a68f06740134347868e0fa29a2c5e30a414d0e2c6815b03fd4d0625d844b0aea0e2299fc6db0dfd4cf62ef933b8bc61472983c68d260d4ce631185c4a3bf10848ef53378656060a416c85110594cd639e82d0a667136428753318d661dda93ed27d0d91237e34d91768ff7237c3fd532fa5d21b22996c6250b094cae314932989b2146a382c6150e094c9e455889191e22242992d1f30851494e92985f902aa1522991c1530bf14c46976877684e3092413852f784921a74988437d84920df416a92f690db1a6c43652a7825e02221bfc077049e0dfc95353218d16488a97dc69b08e14b3e32686c8918f00b40ec808a8afb1f8446386c88af715f42bd44b980f212e228bc5170bf123ae22580790afe1202464c063259d148e47588c88a3f147c2f58522919b236c46648498d0e4bea233c4490096119a3fcc8fb10920f323eec7f9119e1f72981c6af26054c7e2038360a63b1d143bb531b8d061b6c396870288df110c237531986d24bf298bc1f5262b010405652f580ce4bd497e530f80ce4c3a989c067011e4bd697a882ca52b1124233486390c623ac03392948fef23a43fb531186d209c2983c44900964c1a1a0c34b06820fa2987c2cb25e6023a986c4d90a41023e124808ea617157c3bd424184824aaa96bc149033112e6357844b09724b5a984c6610cc6009a96fc44306e64b7c97e92f3a5e621d2983c50508c94c1628184ff0bf14c0e34393028af715ec2fc523d88961ab425c923c86fb1a84238437b86f60df41f448df90a2237a45cc8eb1172194294ac86f22591a9e1248059011f1a9c94a408d811a00040475303896a1b5291cc1e924714bee22492faa603162437f52ff900e204a93fd27f10c54bee02792faa5fb09243548270a5f712fc2335289849207441b4928901194be63548249088623543bd86650abe1c6c23982d325ef21d4979826ea5eb214443b912c8597110c352856108e50b0e16582c307d14bce453882aa5e317ac28447c18f822182977c6b311aa4bb6332871aa5d70b3428280f88ae715cc2b7c56f0bf1234641686d70e3e21444688712a5d3497445f52e78e021626332875c8b0f161c2f48588a5cb1d14348866ea5c7171c23b85c0a5c31a4493851c78892)) (q (ReplayFast.packedGroup 6 0x42b425d81468a7b0a54854853d215619dc02e84830f2a1e2c3c890af216e42d425d8745215a4cc4859871388e21c8c997453d8982051a1bec29509060df429e8713217622f497a90c706ca1dea389c4bb217a4d4c3c786b9263a431229ec69d00ba120c97b83691056208c43a88bf225a1e5429e84bb21924db43c5872321b61e4454c90d68a7b1f04865437d80ba0a5424184b7098214f485d90bd117a0df497a90c721860d94359878f0efa431229ec05d25ee20ac43a912d0f2a434201bc2950f8e120c81080371eee3e047bc869d011e3df49a5878b25ea0d948bb8f7b0e461e445114105a4ba44b2047c4bb271500de14a87c70906408401b8ffd1fe63fd402f869d020a3fe489692f50e2649741b292f9117e023c7888ff6811f130404741059ffa0a547fa84bb011f1e547fd4037852a1f1c04b80ab0152028c2418037020a14f40478e291c4e434c85890bf00c244b41be8d4125ea21dc873836506d620b40e181c121d609bc00e81550d661f9a047d021011e42b485490ab00c21a6c238925d117e4db4391878b0f2242cc85b8a812169023e8108d41011e42ec85c912d0cee4bd4437925d06ca487c45f81c326da00740a787251f52430401d82cd1c45023e02f9021104e09c4137808f06ca0b544324e2388b2138c07c48658f222194896925d117e288c9b6877b219d288e81087250ef643d487790ed11b643c2432c77b21b5209e415882310ea22fc89690c926da1e2c39290db0f22435499090d88a7b041401b82950f8e025c05580a90146120c260853d1c52389c86990b1217e4374030930f225a0df46a092f521d621dc87383650d6620b40e181c104de00740aa87e785a64cf431487670bf203e436e83030e3514f614a8097015602a40518483204214f485d90a90d3644b497a925d06ca22fc0e1801d25d6141c860453d8982051c2608097015602a40518483204235043ca90d1225a4bd492e8365117e070c00e92eb21be141e33987250d91041601b82950f8e025c05580a90146120c25d84b7020a4cec85e90b90a9a3ea2082d021020a409480c805f0f2a432c1cc87c0820b40848128105028f1e5485741058492017c34e87952196110433b87c106ca070c0e0801d028e053c0aa86291f5600ec3f3845910c2219441187bf111a141c082826e8a0f38947118a2309b217e4283853d0e4a437a3f3c4e309d203e416690de8f831e2c872869d04e21e4441190e3117e1d149b693310e46438201bc2950f8e025c05584832042209c79e8f351e763ccc01b90ad0f8242aa01bc2490fce00dc22090c89e673ce47998f3700c21a6c896837d25ea497479f878b06ca22fc7a08f11a6da1c748e84037815e017c6a087e7219200dc7884f3b890602ac79e84c10f2a3cea79ad0bb21521f9c79a4f3ba1a242bc3f38f3a9e7b434c8588f3d0fcf017c0578131225a4bd443883650fce0704117810c904f0a543e38097015602a481084bb096e209a788cfff10c2208c3df8271028e0d940e14827904e4cec7c6901b11fb076c8114827a6c6490447e88ff028e053c80e88271f4e3c447d6805f015e00dc9ba4827a03a23f447f803b26b242bc79d90dd00be209a7bdc6c926da19d43ca8f7b1f064b847bf47c785021f1a7ffc03726b92a6686c8a818e8a4cc23e3c2990f8d23360c884728f8f1f1c5408a99052a4e02413c0af26e91f1e14a838926a91c4e7fe8ff31ffe017c16a872304de209c41188cd117e4b3c389410f8f8e043a903c045192b1a1c2324a819502170c64a4fdb8bd619126a0c69d0d52434a69fc65324e13256810931100de47fc9b24a8195024d9c9038a99050207e49c04bfd880a08a254bc41f04792a067af9367240e2a0454c81432042147c8f19339152e2ff40838fdb192a34fc38c85391a814e2e3ca8f7ea713108c11e4bfd9fb62ff29c3c36925e94d9e037838923fe4d9c0fc9355a6aa406a9c2c52109b202d605a80f6a6ff0c840ac536780de47fc1c49366a40f40849039384a6c31ccc36a5207a40e4d84540803f08c61d9c31085bca40f4d84540803f20424ddc9035361950200fc9b050cd8c2a089a800cf8d0aa240a2540cf1b20424dfc8669363153207e49c28a81203a13ac8005375a6ea4d72800d02126c64cf440c80a515292a06037838923fe48141c3900120362a0480c5385a70a407c242901ca70b01bc8ff901d093640923e3c7e70f8d494e2f58640a19b0a6486647c18d36018401b87c126b94336810936324a64dfc8668a99014a2a5a9a8c88d10c9494e9bf838924a52a061b480a5150140067fe8ff50f164002929d25303e64d42929d02326b23e32866d25300de47fc86690cb093643729c1c623047d2a5e54b8fdba03e408c2b18fdaa6ff4da49bf5381a032406c9c083691fb54e0697a901ea6ff011499e929508c64df63469332a6f740943ca901aa6d301149b0c06f26d14d4e9a99360a6f301bc8ff53778d0e4a529adc4dd0175387e70f8e210bf14ce6314823ea5f30da41b59000a3c313ac22c4a99a6b64ce403591e123fe4be401f8a9920414ce603591e123fe4be4022800f2042494c0f781bf0386108c99c91c0a6eb1efc43051e1a3c24d6e03592f9001e49028f0d35b20424be40078045007e478454cc1ef01322a649b1cf5f02623c6a54cca9723c62a642c79022a6b74be4007806b2482) (q (ReplayFast.packedGroup 6 0x13bc2518458a85f186ca0152d783964b5aa16c0a90da6132aa15c413085950a634d927aa84f0634119542581a6087237bc6f70df219baa11c44f0896160a36ec7a50dba17e2a10c60325d1507e0d881b7004d09961ab8264a83b11242268508a837108c31381b909f5506630c8d2a8ec7197c3298762a82f108c0d2823ca82b189c0d3823ea827189c0d384faa823108c0da823ca81f180c9ff540d8c064ffca05d21b0c65502630193ff243618d23f8c63702721fc445a54078d2242a494a940581de08b2a01c2372803204431953ff87f6032410e53fd8c362fe29fdc11908fe147a9fcd0af0a394fde2a085950aad4fd630590e927794fce1f793be84cb1a4c13253d588124f52453c5ff265e229a9f8c39d072e32e29aec39d26b94fbe4779256a7db184c8e953eb81d2089a9f4c7b10c8d4f9e300885ea7cb0a7c46e53e38a8e05629f0c47f0ecd4f7e9df8c9aa7bb10041d8843ea7b70a7c37780d305794f663a98541275f4ebc47953d787fa0fec5cd53d582f208929acc15b26b1434634590d10e054bb632f92eca7a7182c3d653d18c2649529e7c6ef1a794f363a58548a797100421f53c7817a4f1a9e4c61325954f1e0ad8224906b20d43ea821ea78b17f42d2862ea78703a490b53c18b4a155a9dfc29f05794ef6378860b0f5d4eee30588a6a773136428453b788560f0c19e53b58e32047c29053b38c3e1912967d2cf10a94ec62e98556a75f224c2ab53a189c24e8213ac27525694eb63849192a75723e492b48e5910e23929d4c40b01ce08940b8817721ce178c0488027252e050405d53a78c2219029d1c0e327454e9612f8358a747036401353a1822a02ea9cfc31f06b94e763da8646a7371a3494a539990861db44515397a3e21eaa420c841112d4e5618b93938eb64dca877c6070f2e43bc3d5539188564e3e8ea87ac90a32144278538d8c2646d4114804701ba05c4013538b862e4dce1fc9372a70f211c40a53818c2608a29bac40b26e94dee4078896a6f3217447353758c26439a9b9c33d107e23cc3d55367876a024c101536591a61e9a9b1c17906b94d8612f835aa6bb1d643cb53598e9a0d729aac0e70449190e30f85b70c854d4e2db9254a697152411153378c264c42997c8f7110e18ba990c60710bd4c463d892caa5f3188c8e450f1884a43c297bc5990c6d4ba60b1821aa59f23bc42f52b78c0e1d4c3d552a78baa13da92bc7532395483e3788bb2a3ef224c2a951e18c262ff28e8c19106ed470e18b87f8a2ef0fd430280d321eb05b410f50f182364b7a877c7d111e543b6442880a90a3214447b50eb91e61f443cd50e991ea221427b50e781ce08aa872c8070ffd438e3099214a00b184c1154ed988360eac21f4eb98fde205a75bd0051d72019c0328eb69d73401476c80631d71401602b805900b64012870c059092a1aa4045927908e5437e0f392b2897b12f49bc4223808e061410682230bf1437603891c2a1b71aa4137488f909a223c2ad42e980e60ba286cc679005e1f6c3ec9235104622c412d8a9907ea0a7c86b42e181160b8404650d78d3a016454c8271062e10543f9c2db10761fca431c53110c5435646286c8a1a712fc94a50d18cca1d8a135c7f9105e0af20cac7d90fee208c3ed82491f020da40a4864f04d647dc0ca486390c61162711c6811c45433e31391c0a197226c2b350c98096118a863c4b308c5430e34a805108d117762a085dca183215421650bf855e0fa285ec6df055d42ee018808aa173054c2a450b78056015495350b58aee12cc90250b380561a6409a87230afb15f404450b18d2a014494a50af8ae215b42fc50ad85aa2a6247dc8fb01e942ae0e5808a8e271a6438950a9809e471a7fec4b52529145e28a85169fef0cdc7fb4ffb8d0a1b527fcc68108b13fde33f825a9feb1a048f04ff38d4200ac09a927a9f570c7c1c247e38d46016409982d501124a1c13740d58f7e1f8c06a4fa983de49627d3c45924221b227c1c03b066a096a7c0c06306d209c27bfc5df0b093df6075850c9ef706840ac4f798bd219027bbd2b708e53d0635593609e7f4ba42394f3d808a118a79dc62526193ce691a839304b53cde91a825a9e6b18a427d4f3382f23c462048e298c2a08a2713c03d0cf21b24460921f246a116492d84e305624b6a711c03d266e096a54cc69d04dd21163ed87d9246a208c12d925b04de09c41fa832f053e10543e4884506ed227e31587ba8a230164463450d8a1a178c28842e985d21adc9184867804e06bc0954865a6e63ffa0cac149039a0652413c89f10cd1f1e319884b11550ab618f8358828f0ab43374037806e0a14413846b006e1f1c80d8865098a408c3c9878d028d219680d90250f161e448158e23205117be2f785f70a39209e01b87c710ca2a64413828521761e2c3c890db21b2388e35d931c9a831b7c511c0b3055d21964328a23203d2a6654c90d3098a434254cc4bb097a4372413c8270f8d288e3e384bd2049219601b86c1050a4dea413c4bb20451f9e20f920e8f8318545fe477d89d2495a0a3c1470a3d14f640391ac86fb0f4c1154147a0562a04814408f80c64bda01bc2990f8e120c14a8037011e42c485f938721a612ec86e93530f261ae498e90e8811f00dc14a87c70906051c7bb8f7906d24bd40478f7c828f00dc14a87c720420df4854853d0d36) (ReplayFast.packedGroup 6 0x56363d993dc868b0d141f4558b8f6610faab4c62909f655a48e055898e364282ac3c06b0385561600781c2ab0701041af558182b60d828edc42523b5479e2ca91e6aaff062427d45b3810616cc0f240f381e65472abed3190b0555ee2078395085955e642a9170aaef0c840a78358aaeb0fcc3d555738f6e385aab8c833102d55be42984308deb0f6419086f3a5724702326c6f50c9a1bcaab6c7bb20a9533620394cd06b155ae377907aaad3067495c4d4f8a62353aa82d5050b05559e363879aa7e743849f955658b72558e23b84c8aac354a4a40555f84c20d62aaec15b0c12086aaadc3f129015566034807103f9555e23b851eaaa718a438c9552aaab0ae412a835eaaa704a4986555184a65442aa7c1a7240d5536901948aa68f068c9a3554b87e65526a7f842eaa8f1bb414f82baaa1703cca8551f5a3ea205aaa2cc2729a62daa95cc1272571550e20c8236824b183c1ff953b043504860928120aa83098c0bd835ea1df1d4c2d690eea80b05f4a02553f84aa0d62a9ec1070832538aa9dd203239554e6419880aaa6f4aac005877eaa6b1d741ad5533a9a6480ca4655318c1e46caa97c75d06b954b60ba817d004d54ae3ae835e96130e841cb8b08aa5347cc2175527834a481aa92d1bb085d548e20983a1288a527aa90c6930eb9547e8dd8236aa3b185499943e187c20f4c1ad41218242009aa8dc173004d546627d91ef0385545e3a990a4aa2b0784401c80310b5544e3768c5aaa230c84013550fa9a64eae40793aaaa1b1364a3f550b8c2a08b2a84c74d06c1541e0ba8026aa0b17c428d550389b6137415754538bce17dca29850ea9f708a4a7d822a828f47f40a383e8a9eb1044a7a5501886253fe42a94fd91de5232a7dc04701f153e61158229008e1dfaa7bd1f3086153d62078c84a9e70c8c1f454f18892112c26354ef832608c2a76d4cd06c151062269440a9d700740e1474b8e9619baa74c75d2149539e375907aa9cb02dc15754cb8de2532aa71c61d046d53862098236a9bf041c0c58230a9b3535c67348dd87e64eec46e88f9078a217421754d79ae234bc1f994d929ae0fcc2189171085e0e5c1d08caf0826342c599827318320c7ca4754dd8326187411a48d38dd614c446993d2a9b72174a5154d99a5e0fcc1c6843129af2154a6ac8ef256d4f4e37593d2a9a7183c9ff54d19142183c90193fea99f1bb484d54cd87c20b42a65c0cd0579532638a87170cdd531e2048228a98b189429054c388ee161a0cac0630329218e29b8862a983121446f48fb80a223eaa35c48f28d5524639e945ea8971a74a25543780b250daa1cc49528714f062fe93c08e27123c389528980b24a22382c00d0e09501e3489406a6fb13649be546d8c325242a2ac67f28d9509e343945488e3016c23853638c3a509a9b0c40926c54ba61fb92e885c300ac17052eb880e4d82288c4ab0a2142b602c90ac9feb00d47fa474380964baa105c7a10e850536105814c89af111426b54bf87f65092a5ec6212619528631094a0a9170ffca4554ab8c224cca7fcc03d1ff151863599460a1b7019c86d50df80d6437a9dec3fd2779439e20590e6a16b01e485a5475883e4b7a8ebc3f323ad448e89187830f161e2489048a5841a2292903c6292955481634894748987130c903407b80f6481295dc051257552ee20f9412a97317fc2968634a84b1834a1254b78c1a10b48f99424a96b180c1fb85b10c66486ca10535987fe183c40388ef04364d648e554b38c0e05941ff821aa96309cc95a54af87de10a2a03c4610c2a501aa56c60927fd52063069480a95710940948244a6fb4df4285538d88164e32a54c0e727a9529e0c591aaa94b18643018632a9470e84218538983724e22a50c6110c7d490e9218234a93f18740c68234a93b04740a2549b8b3618daa4cc623292f1ec432254958c52524e08e91c0a923163c8f3548f834a108c1c0548d87e64adaa45c60f043952262988138a8ff51fc2905487809e4e6aa42c6150455520e3eb8236a903032c10e547fa55601d428d547d8bfe18d2a3dc36705ad140627e85010bf151e613b84fa9533016454c5477a46a388aa3ac04f08d151ce035814f03ce070aa38d23504b151be2ba877aa6031a2c980543380f223aca19546d8676096aa35c0670e2550ce2bb9432a4fb49f413754699bca37d42438deaa5bb1a0496e535780ce4d5a96ec03d25b9519e01e868124b5464600d9190a5bb1164434925a9f073e0c0eb92dd103d4d5e35493569f071a047c14a1fa8ce287c0b28a2ea8cf05b40b38a18a8cb1a3402594649043072441054658a0a11a2a31c67708b1518636d872f0e3548a691487aca8bf10f43da543b809e50eaa2ec68d08c1516e0d681fea8b32074928545794a2034c53a4471891611c2a2ac4b51e81514e2fb820d0bce084c07d80f500961422a28c1d10119513e351872310cb126c432544d809e0612a25c6730d91512639e8e149b3b04d46ce54478c1e0ffc3d65445a37610b2859c4a90cf242ca870c83310b13fce2488ff28ac7074c2b190e0a8871aa446454418896146a52bca95146a034c52b543f8d061c0c32e86d484cb0134132543d8fb602121abc357030950ee108820d02fd50e602d943783ba022a984c21104264c22a1ad2fd105621d423a543384220f741f1820f037e071c0f88382a863)))) (q (q (ReplayFast.packedGroup 6 0x5dcb3550bd833e42f2b29c3f3071e4c84b1fd1d524cd4f2e1d793caac1b485c05e960aaa17102ca854d59ac1a08c23d4c41f1e690cf6b29833d1ab2109c41d8ce72c7e35bc218885511de35c467383ed27a646dc6ad433d9ab2109c41d8ce72c7e35bc1f6843110aa23bc6378d710dda1ea2150c3ed0679030615080c10579228e0c488a2acdb0404a62566b81de089a903c1b9240d59a61668312accf31e41c78c84accb0fcc3d65663ab1a5662ae5d2b92b96009a937c6b924dd591e38490a4ac53059c9fb55db853e0fd43e447a98eaa1ea2a89c00d003a060a6accd2f05fe35c417996532c8e576c6858caf2c520c5c637879f07fa35bc376829f1c26544c6ac5647aca61014198c41b075210fa15dc8310f920cc415d432d8dda0ff4477832d2bab17443d65547a41a1b6cb235513abaa09aa196c29f07fa1e7c41887c9065a551a6acc6552136355e6ab8d5918da1bbc6b64d579aae1baca894d579aae31aa379c629041a47f430a88a509b247bc379520187ee4802b30c16d1f41484e1fb92132c65597e97f953cacbb007c00c812a87971c3c361872885af1db42c9879684cf0f2c18a826705ad5456a8a843086ef0e441bb51c3882a470ab18c3ff2c61596e1c79610864f0c9c1c153458bbe4d12b2cc01d001e03dab2bc01d01ed59563ad860702ce4dcab29cbb11ae220ecb258ce6aca310a40cdc855032f201cb194005833600140cb564f8da616e4b26c477099955861f89560ac9758cc9019320aaf30e6c99292e8a3b34764abc521382da484ab24c03f01ed591e329871aac8b0c941c2562b8c1e58aab21c40f1a1559060c681e0ac7f0e74697563d8e8a1de2b1dc16d2c731d6419e56378d5e19ba9aec59326b950969df953928491d8e3a287630ef1576eaed8cae865f0cbc15c55fbabf62022900d20110aa52c61ce842ca3b30ffc8ec50bd864a52c2173c2e7217958d6209842eac5758ac8fc51d9900e23bc8ec8339239558ce1fb860902da086a9c9c60f02da4e4ab18d5bb24064f4aa6ec41729b958be403821aa70f064c30e8377270e08d2b16c6850ebd484e909833cac5723dc3ea92e8ac5320ec67356278092011c1ac56259a16588e3b68d64ab0b5634ac280f8ac3f002c0bf561d86ba01341ad558d802a002c07c54d78ef644c2584c4831ff120eea6b840116120e8c41d84212c3933ce2d685a916352c26a6b83af2c3e5634b1187b920aa58945848cf2ac4b34bc1ca8b32ac470bdc41d56218f6e4152b0fc83b08021074b0ed619087d586e32a909aac330bec3d9558da9ae586441d82fb2b19586641d841d29ad585e38c930c9aaf1bc46ab56158c4e11dc0948766ac270a3c1af535b8556037c9ad5611881e10a2b07c4772afb1894abe560d900220523d7c6ed0f5d582e1fe86ed11b24afc3d456098d1e1c02b03c1b5035e009aa79c7a329e5536676b8135210542f605b90bca6a34d4429d483b865653641d7883aa7e74fccaff54058c2a1024a025605900e4ffab01c74524121d72589cb130b4234928e8c76d23a158062a385f8aabf10240be955e8de718a48f586f2abff0fbc21755a18c4a5682133c267070157f640a95fb90020782a83c409041a185479988a50e0a541ca6355f78e9a056c9fb483b907657dc3d955f986de0b5aafbc83b2beb0c343db55f391da4adaaf8c3590d260d72af7c7690b15565e21183828deb18a437a54df881205f41af8049044948be27080f89893220444884f30bb6154a3d7c3fd057a4afc3d7483ba9ae35c462484092b8630646248409245e574c6578b332b2e31bc41d843ea45f312420495c3183257bcacb8c49081231bc657843f1ae220eeae195d10836537c083829f04120724096879f07fa342c0c5883b1ec63f7403892ab245e0892af7cb33025a565c1868c490812570c0bc8ed91e664f549ee953707b20d643498261051a03e40fd8205002a00740e385770eba4bb428f55ed87fa4adaaeac0bd242d574e9b083d927b9557630387a6aaab540c1f454dfa9be342a75cceb9026d5516020817ea8f754e415e4c49976235c43078c49195e46ccae94cad80960f52624d597195a34b4a878c48995b100410395d5195a574c1fd829f28f60c5418f95db2a8a1fe43cf8d70aa8b03241fd8805105e5574aaa547b81920fec1ad835d04aa51ecaae4cadab2e32b49d59544abd710bc8f995c6abd3475421755e7a556002c1ea55e5a3aa472aaf1c4e91ff1578620f91c0abbf1b1c39554cb82ca564a9dec3fd277a4afca6555dd8d721de2aedc4151a15576631491c8abaf1db42a08593032615aaaeac74d2ba62ec46b8953baa76534aae9d59718dd51eea9c82b89077204c40b87c9107651eaae8c4191831573e448855691c3238442b55cd8eda1504921c61d2485439687281e4ab8f1824ae355cb83464ce2ae4c60907e2571e0b2821a84eb06a413a55c582ca4fdaae1c41f087d570635b871aab7f17acadec0dd017556ee1ff9480ab734ae499c55b787fe4762adac4790a3d56ce26c959cab6341041b59054ab5f0c7c1c055ad9002078aad5c6292b5313ec03891c0ab4f101c0be80ed0449569610782410479568e93987a6ab431364292559f80d606f2acec4772b37189428d5599807e02b2a82c6252a09565e17f94d6ab2b1ab43bc559387fe4eac8ec5591801a04aaac7c5490bf1) (ReplayFast.packedGroup 6 0x38ec6c28dc71c6e390424b8da10fb2497498584729b43074424b82e10116368401682c71b6e0994bc246bf851a3adc14786bf0d663a3c6cc8dd51cde125c04781d110561f7c6d5c2e101161e446d5802d1d320b1c1328dc28d7f0a3475b828f07ca0f7c1c086bf1b960da46e886530f461e443ae8dd29b971a5c147828d04e220a441583630fbe21d43bd855f2f2e399c6e58d8b03a2000c24184a32162395abcbc28d08e6120cbca849721625dfabcac483051a364424490b11b1122f67198dc91c8a22f47295793af26362424a8e56af27121c2508d8aab2b1e8caca5781af02394cbc8c7911d315e063c59780af1f1e2c7234e9b8f16390a72ace550f163a6abc6d78d091e126c72b578d9cc6122472c578b8ef23902bc4c78b1cdd447625d857703de4472bc3c7a50f46093422486950cdd5e163c88e3eaf071e543c48e52af031e0c728577f9cce396c2458d909cbf19dc33a8e5ea6a3578c2749350a45314b43759228aefb5df455686f115415df637786ed15455dee2028224a4fb1a7493e57798b9a5842bbbc1652bf6571abbac6112595520e29c810729055dce209861b24915dc61fe86ed2451520e30d860129055dbe1cb9610aec30594adb921b2ec15db6311841f09f549360c5924d072257f212ec0390cfe0972bb5c06901595da60178088a5271aa494957678d4222dabb2d25d08e95d8ea9491acaec3163ca524a9baec22a6c2938aa0aec314d42978d38aebf14cc29c8a94ac3f005cb0f575d88025c3421f575b8b6218dabacc5fd0c324fdc9938630aeaf062c20b96bcaeab184c11654ed880e097ca765753aaea1e1c2165751a4c655d2273c5a50ea6182c3cf85410c324f1445488ab112223bc2a987ab0f4e0efc273884cae9f0fcc376938f2bfd5d3639387d3115d5d2e2d78636a9630fb4a5857498c32166431953afa6421d6c9d75713ae26147aaebc61d2bad574e1d895d2a87300bca1c4705841a1c12626c3f1189953be20b94eea17b0eb485e5747880a570aa2ac03928a950861fb9420908b00e442253f98c4a4fe2433c07110cd48a63009228ae8b4b8cba2572d87e25cb2ba2c4cb0b8d5d0ea658c1eae3715dcb8d562789c2589aba0c411081e322ab9fcee709363c02b48c5b12d215cf61ad90a906b15cee1fe87aaae7300740bf57378a42138407e573587f60872626c3fb18995cce0bd826306b15cc600a800b01f95cbea5f8c38ae5b4c9410e4f7b82e63dea4adc75312b55cae30d861918295ca60839692ae4f186c5265725a4064eeab91c413293d5c8603b92b2a4cb104c9325543820e550ab8fc62b0b8d5c76312858287c348141f0571b80f21202b8cc015001603d2787cf0f0c695c5e0258464ae2b16c42d78b1eae27531424056b3ad66118ab88c65309015c3e1fd821aae1b0f641e7835aae1703349fa57098c6e5c1e2e68430ae0b007400780f889df13bc792570382a605fab80c5ed0bea146ab7fc601156131361ff8c4cadfb128c89e56fb889e19ac33087790b015be6a968228adeb5bd4b7756f787e208727bdc5471ef557d631595f4adeb14d42978d3cade706b4ad756f1a46e11843e2869106bd162634585890e0d1a26342868906b55bbe54f852715495bb6ac78462add70984027835eadd32e5469180cb15255b9e2d38ac49623169c2c78b10adcb05940f056b380a25acaa5bc3fb296d5b8e5d28d5f29962c9ab70d40315255b7e1ff90eeadbb18ac3db558f881205f4025822486430c841f283232b1d5546204955106ba0d6c126952cadb7185428456d983125af2b6bc4192d7951e6126824f05390dfe35d837f28f15b560658b3aac4f589c07e540181ca009a7bdc3211ef508ce30d940104655b4e30086030bfe2e8ab68c6010bfe2a8a006c00d001604aab67c8910aa55b36403821caa37011ca8d56cb900e52fab64d15522d6125c77c56c7a0360adc82656c586420d82b61c04106c15b061f883ef07e62d7ab5fcf63208e04c478f568188225a02753cea72d7e3c940978ec8ad7f04c40998e9c9e1f204411a4ea79ed23c3c09a8ea6ad7b186ca008234ad7703340648b46ad73104ca8f56b782f605cc95c56b58d221d72b59c4070096013ca7656b188225a62434c8692bc55abe83c90470f2241faab7d1b92add5ab6240865f0a915aae0d385b90b055aa603880732b5d5a9e0658b56932f041c4cb56a58c0217fc60556a38c0255d2b50c6010bfe3482470c8e1086154468fe951107d15a7e8ea8430ad3b197c329875caa6b0934129953481e71bec079569b8e9a5a661f995e92ae952160749484aa6b19b432d9534ad2f52341f991f0ad2b1024106866529ca53cab49c419285d232635188c8ad23166457054038c36104ca01568f86ba1d14a97568d910e18dab45c3ef07e6297aaf8c3f321dd54beaf8952ead1318642b35687873229fa611cc2307fa3242a75c01529d54fd637883fd27e95a1608e9414ad070474a0b5681a97e47ccaff567f8846525260cc4131831509606986ef284959f620c949ea4271d6490954938c52107ca49567b867a0c2c55556798732078ab3bc6930ebd33963a9875919c93e0e0188f82a32359748c8866eab2301a4ac880acaceb03b4b39c177044959c600e801702551d2e8f5874b0bf146468c88021025559be28c84c6a70f105c9c350f587ee182487a566b8c2a)) (q (ReplayFast.packedGroup 6 0x3bba722c4a11c89395e72b95b69cb30c7c20393a49cab5c94a5f4e4b874e5bca4d3c419290521463078851288d15364d3854d2b26196433585510eba41fa4d5cdf11be624bc84149a78a9a243249dc44b089250b2486c44920b115362a6890c925f18f431d91ea921b1964335875d08921d4c830454d9cb2277c72a88ab121a1534a65892f0b7224ea497c54d0b1a183c5018e630c6524362a685bb1c96532c497454d88961124263890d0cd619643ae84490ea6269c2a6873f2325269e39f9152921b3994224844b098e1324055829b01520a4c4d3964b1219269e10a86670cb20094009866b004205fc3ae835f1c961bfc07b89ab2c96269a725c6111c9526ae72c8e66921b243441d89aa9ccf11247338e6989da417a733c4491e4139967328e5f9cbe4fbc4554e658c2e186c731942308965bec0dc89769cc718644fd4e5f8c1e396e2d286329cb313ac2748e469caf480ca234e55900e23bcadb85512395393e3a6815b024939363ae95169c971134224941d0a161b8c05e8e47aa9a511a2a6c54b0a9a0492722c44b0892129c24a91329c874cac8c84e3b80aa04cc25480889c67015c71948cd9046497446682709c6b19e43644e33805e074404541ed83da561a6eac3fd0dda18043d64dd39ba6421483b848f20d1374e6e990790926419a6e9c4a5091a41aa67dc5ed0be616046c28d991b16363c1b5856119f537461ff91f1288d1a566cb87830f1e366434a8d8e9b97016493e4dc99cf21e0c3c78e7b0d2a39d26e3c71b1b770b9428e4db780c24bea6d8c77d24221a6c392936c9b571ab42834da980b600b40eb808a9b4b1e9417195c09b4721846d0d25d08e1364693b8d8d092e398a540ce671cb6121473b47cf8f461ae43e748fb80ae074435f48df9c121e446f148bd80621df2001c279000522ee2bc88298f461e0635d87768d2b1e8c34a46978f465772001c28b00051a5635c85750eed1a4e2518e588a0f1e8c3bb87790abe0d94170400380060a3c6fe4473a7e233bc1c98cc485c34d7c94942c98af21dda028c7a50f46112cb1b40039bc6000c146805105c236141648d88809301241638369827e1dfa164c28d08e6362c3ca8d8f0aee0da43d182c888e71a7414684890f163664239879526da1e446c786931b2e15e45408d9488e7122403388de87cf053c0f581c285c301446f180030f461e543c587912a421e8c72f8e831d3238fc2bc933100b21ddc74a86b91cda1c4c73c40518d2a378c3d180510f221d7471f405187ce0b84bc386951bc61e8c23986b30eba1a5402884690a0e1e4473c4507892e041445f87911d2a1c8c7f9944b1b521414749447385c20f9c6f184732f221a543d1875c88e7125c98943e78d2a378c3d1875d051a1e446cb435780a20d5a170c69508920a346f187a50bea0f9c2f685e5049a0b846c5926f06d31e2c6cc42e185c211cc73483690e7a39ca239c2e11bc61a5422487a50bea0f9c2f685e5049a49bc23983690e7a3952239c78b21310b866f182e108e617b434a824d089217943d285f507ce49bc3c597831d090b866f185072f0e1a5c0018e3700b21e2c73786b31cd61e0445f88c510461f7c13890ad06ca36c403888291cca12ac0ee851105c202346dd8da5025a0b1c05888fa905315e43bd47819052512a283d7870e3a0da42838e690e3e39ac35997888a0f5e1c34a84490f4a17d41f385ed0bca093493786b50f163a5c38f909888e712cc858402b805604d404442c98d721dda001c28d0f460f7c1f28381051e000c6c38e331c96372402c869d0592394c28388bb1c8622f446284730fbe391435f86b903a61e042ba8e48917b1e8c9b6871d06d223546d08e4c88e71a7402c88bf118a208c92e87df25fa11cc0c886be91775e1c3598e4f0bda093422485e50f4a17d41f3869524de39141478e4b0f4622f472888bb04be59da45ec67528d6391a45dd2bb07ae0f94132968e8a0f128c24b8e431c8a1ae4bc342c9851a000c6c38e3300b237241478e4b25a220ac3ef82c90a0e120c25190b11c85141e3c18e5104ca36e401690aa85930a3c0018e4b1c6637249688823117e1a741468d87059222ec72684a90a0d22ee14780031c9638cc6e492d1104a487c1468d8705920b1c7268da31176390c41486731c6637249688823117e1da434e88bd0d9236446d0c71f1c9d22ee01586732861000e14780031176368471d8dd100b21a9c0e8882b0fbe36ac72d80310116127473b4dab851e1e8c34a87870eba3a326d0c78b00050da63d283689b231ad4bc38e5891770a3c146878b1b211a4e3d2871d0e3e364c1b4c2c92c11000e14783e507be0e0414687a300060da4aee8d9886d3112c3d285f50f460f9c2f685e5049a0da472086b924de5e1c3c086931c6a15d471f854b1c710da602c83690d723a3c6ea808f03a220ac3ef86bf1cc236ac414c48321611afe25190ba86d3112c3d287a3049a5e1c337869306d25e443c085750f4617b42f987790b090da63d18e8f1cb63a343c085750a963a02001c28f07ca0f7c1c0828d0d7e5e1c001977f06d2125c2518e5686d30a34bca8d8a80073adc3d180030ef23662001c369000636821b4c7a30ef23752001c36903a2000c45d808f1ccd000e3d1882910560d8c3ef80030116157c01887811cc136863d1978a8d7f0a3475b828f07ca0f7c1c086970d7e) (q (ReplayFast.packedGroup 6 0x469e3ac875319a52c4e0a991ef079e08a22b7c20f0c264d342b784fa9407104c1f8860313f754a410e49df82ca0862287c50f290e20624bbc5392491255632a868d0a15113600980db2801112e00980e125c90c9e5888b128043003c969401b8e8a0c9a009c0210026277c4bb89551406006c22585fd089a27ec2c794030202147a226c01b089a5672010c9550041464e1f8976e9eef046ca0b48839126220a6e9c5392e11371e300924c93ab0e84b83975a8027004c4ea4a178a7218da29ec53d115527c61f6839b085927ae313844e92b71ed49654013802625543d9895b142d277e00d844b089a18a428d46678836199a488c3a322f1004e18380129213201c455975a8cd70fecae3466787463eaa330c7532e751966b0288aa8a9b4cbc6ea4013802619649e1854c8cb3004c00d86670cc21964225866b05e61126721851e828316c4319401392aa004c010c44d0036112c28d86252326277a009c30b0026008407c86670cb20c34381814113e2112427741418896006c226851b0c2e05042c68955140627ac48886328283112c4aa8a030036199c3308659089a19ac28d851f0c52050448482fb2321050600d844b0a3e11240a084c8804b371c37f401b942e006c0128a029b77181c2a08167275d24ee21184fa923b046c9c4401b80361cdc00d8dbb13e2420c2978527123a24ec4ef4dbb889a11246dd96db0a99113e08d844e9b771cc400d4a0f89d613a479549e5882657fa4c8c99113ca46843c3912893cb1e0c3c89130932344bc8d3878b233d256e32c866b1c992436208842e89df4164277907a8037283c33086670e36112c226801b0c4236ea00dc95b121a006c2c6870b089a112450185390a9a5b6c3718961ae9a18da4adc90d0cc2199c38d801b0b1a112c2268449123a047c99e851d0a16189431080bd01d203ac50189fb13222584a5283fb0c065b34455490d921a25560128a16921b1984333871b00361ecc501890d1212420a486c90d0b1a0be450189d5142e47c44bb494b87f65092498c5a50c6d153650b854d12c1244645588ef1ba6285a486c44b089a18a4094851c920747d411b401b9206243400d8a03141e27c429686670cc21c6c4ad82d3126124363338659089a11248db87012db5240e4a589df0036112c22484c90152280c3d99083121a15344aa85391205242648489110a5e2792498d0770896419c00d8a031296112426484c7015624c4144855f206a1aa40338f76a4ef1bac8b649098a5a2422937c3f327a549361f9924ea3775c8c8dd942aa42306347f852038c060fc4bb951f38c020fccbb949558a9a25528f8c60123d70fcc9614a9b953614b4baf50e5ab8e059487248118b362044b9145cd8b9a10b28c9c5bd12954556b6588aaa27b17048465137ad1a23da4f5c6010bfe27aa89ac167249920464088630a2670e8c21f50cf82c60782498c5b10b3224c285dc609215b1d648f450ab8eb23e82811d63326f6155a787c7b321353b9e8ea942a9dc71854074822c9ce710047394e978c2a4faa27ad3d30dd623d444284f49d2b4114761849720953a4e2458ecc9d1f1eec19e4e8d862e0e4c3b693869d030fcc9cb4e7987f247c49904e778c4e5aaa73ad1f3043539ce18f83a306b939be1f9957a9cd70c7c1d1841b0701399e90d8636921314e44844e6586c207dc1ad4e63a112412419b90229c8b23bc9904a09915618ba00dc01b1412399c323401b9c8a1884225801b089a008428e8e631cca0b940954e658cce398c33092270e35391650486610cb2112c22486d5015213226f5c0cd1e55374e4f893bb1321371e8db87009413252ca7889de92b7252c4ef4951883e433a4a5c94b12b612346e98e6b12a1256e2248dd30896415a4a8c44b0892254489b84a522652546249848d227d252e4a5844912b60a644a849ab8bbe08a24adc44b20d125464a8913d091245aa4a8c48f090a451a4a5ce45089611244a58ee71de2121477c494b889611244a58491093a44d24a5c44b089244f42459154925f186c20b8f0e922b5de431b490d941214e448a444f884a4702012c54d0cce19642258449135637ac732844f004a184431e86130dfe254426489550dd6417c83d84eb0a623cac481813d267900962a689ab1bd639942278659004a004c3359255125e16ec1f283d700061d743da8e0912b608a40c183af06b5113e486894b0c26199c330844b089a113c31085f91b8e5c02732ce1713561964226866b089e1d74852895b0c2637926f5c54d0cb219ac6f58e650c26256ca744e65a59637ae732854d135637ac497844b0892131c733c7331cc5399648689de9cc71884a204deb889611342f68e170e6e146a6f2c6210bf126ae10686590cd6256c3ae8e06921b112c224890d1cc63794a348deb090a26aa731c44b1bde12242428e6b1bf937966f2890d089a113c6e9863b0c7a17e26e9c44b1cce39ac6e94de5921a112c83a8e65090e26ac846490d921a112c2248de920ca415c6f2848d125e416a2a6c4491cc641642a68e631cd639bc24490789cdf398c22590669cd7420c24186610cb21cfc36a4e67893212148344e638a9a399c732873f1cc5399e22584491cce415c247905c9ccf121424d906a9cc7398c2a64e6588961124832848520e9398e24186610cb21b52722ce45089611247318ee3091a3b92731c499090e) (ReplayFast.packedGroup 6 0x57f411a4dc187420fcc8dd4db987e257aa6dad3252b8d36ce3aa839d2ea136c6304816d204502864498814812b028404a80269117123c29d888b25f536ae0588047002536668e08d97879e08aa6cad4f727fd364601c86c91182059c79b4d8f8db61ad43374d8da1023dcc0998ed4886704dc219821c9b170fccb1a4d898bfa18ca6c3c80511da3612285c45d01de142a6c2d48b288e02f437194aa9b070fcc95b91d51cdd35f630886448027004c86e4d7b80265be26bcc0132aa135de00996b69aeb004ca884d3f8026546a67dc0132a59335e00996069973004cae54a8180264d1a4dac0132b712556009950691bf004ca6448cb802655a237ac0130de9230e00992b88243004c09041478026051a45dc013271922e6009941e8def004c37b486780264e8a431c013275120ae00992969043004c945466f802619ba013c013004d207624e95e28f9f110cbb346e78d3a016401786e704e21f3c1cc808a8f9f19e479c87da8dcf016433c802f104a20ac91a87df04b60e7c04546bd859a0da2356c05921b20a8a349c7b30679141e099927a85931aa40338863298238d2136cda10fb1000670b800105921ab435e826d0d82000c2fa85ed07be0f94283869311d65c6c1c186b50a42447414e46938a0e0f7c1f283810f9e1a4c9c386e7103a126cbc7481da70e3a6a349c50707be0f941c087cf2f01141e1f28d910d822a04970804507be1a4c1c097810f46141a349c1ef0d25141e69f877884db1af435682c90d820004001829d000637cc6ed8dd91bc619e43c58e11268237bca35826d0a0d1af614080011042207470b82c90d5a1af419c886711765e02433c00307ca0f5c1ac81fb1b8a2bf46c081cb1b651af600183e507ae0d6435e87a30ebe4e1c4334821903a385c00082c90d5a1af400187a307ae0f94140882106b642a43ae88678d16000c6f78dd91b0237a46f98e03005e36c2410c00105921c2446f481d9c2e000416486ad0d7a37bc2478df28f3b1504388c607275d1af61f2807b0aea0f7c35e971b070a489417982f70f691b9e730849b1cf50dae1b58dd880af00bc02b808a8db319e46e446ad859200046fc87951bc50b266fe829905910dae6f183371c110b2e165836b18621bac619436b8de21bb466b42cb99b230d43778ce8859337f470b800105960b246c78d870e7e000c3d183d707be0f94141836b1b2e58b47fd83590d5a1abc85483832f2633ea1b5cd8f0f26361a164cd8725a60a0c6cb82c92b2a1e1c6cc42cb9bfa000414182cb05924b4caca8e091c221e1c6f142cb9bfa000414180030596389436c86e706d638ba36cc003094e40821b5c0031c32386c2fa85ed0bca17cc2a58e1d0d0e0dac70f930f1b5638c21b5c0031c32386c1ef83e50f3a01441c18e3106d626d2165cdfd00020a0c01786d90dce0b2c3ce881d10423a1472987111c81208601782cb0f3a20741f283df0706000c1eb835b1042392471c833706d632e2410c78d1bc520767288e831c7e3a64a1b92870d4d1e761ef83e511d60e04aca42cb9bf2378c01782cb1cda38dc388cff7103a50da165c02f00b650e43ed87d9246a49747fb82cb1c7e36ac74c46e7a5a637f236cc6d91bf212546f746d99bfa385c39f93031bf212846f4433980061b6470d8e2f067236d236ccdc1066e0cec6dc46b398160ff45de46979a9a2e74b258cd48d2b3fd493f802a8d2701ac0568371861e0a9618587b485470164bb4426d8d663812135d25d08d909a6972945480c70ebc38440019c2e000c34a80010cf219cca488e2a8003000470b827f0d261a541348ddb00b20d94001826b00c6230445f88c5246a49743ef843d054609b471842a380b2000c34b877b0abe4a4c710826d805e096c410808a80c71a74031426b8d2a385c13f86931bb61a7413588c100c7018c364426b854609b434a827f1bb61a74124826b11710a8e34989dc84db1dac134426b9c2e09fc998869304d2376c1b78371071a1e746a6843d1a360fcc215885310aa23bc1358c5705d60c0c64d8d4b054a1c346bb87f884d70a8c37395d50ff109a600086950d26385c13f9331000609a47168e3d087a1a7402c827110461ed445f871d1c6909a600086950d26385c001869904d6016413882691046408445f843d0e46512c3da873d1c5509ae13f8dda84d31a641388823117e38d4031c71d28bd000600982950d2a1a4c70b827f2662000c3ce8d8d1b0a36546c18d75087a1a7439186791c6a51ac46088bf1b16487c91a8823119637246bd807512aa02f4058813f11860004031825b116235f415888eb1b3209a41368cff05a64aac18981b90e7a12046c986632bc6219c0258d8884d30fd41348371062e1c4436c86d704d5230e0018d830d3a38d4460923512aa04fc05888c3111a22fc4118d8d04e20d9434b8d9925a235f421e85ed0bca1ed43db862b0c8214ec0f8857709c60c0cac249558006360c3d285f50bca35e401a82591162364c158873d12aa1c026e4c2d500be49f234ac2971bf91a4e14b8dfd052a1a549c386930952126c6c446938d26363234acd910d2a12a46e453878f465ad29afd5db10a94cc621e87370f692a06bc68a80a6571a6c71a53138e5e551a985c6a900ce50d2972d76510350b263d183df07ca0e0c1c086ad05914b4e3d186850eb94936020806b03ce02b28f7c6530eed))))) (q (q (q (ReplayFast.packedGroup 6 0x4749204ee7880e0b4275fc6070ea6164cba84e29879e54d2703c6011bd30fcc1ce8ee710bd376630096a31baf4864ba44db58b6a191a353c6a7078659526c2c3172ca9360630d8e389af3579421649ff83263fd24f6c3f11b69259e209840f12cd278630d85b10c0218ca1b5c5a106d5272e2d69776934b169c6c4491f8c025a62224c449123d268e21693790f31261e1fe922892af255c4c58987132f1bac4c1495792ae281437789e692af1bc437689e0929b126c7d349418f625dd249fc9ff0dda2612493c1f11cd9247e493816d123d249612780190046094c0df9597038523f620580f88b9340b482a83350b9123464ab86ed127d1d7e40388ef1b091cd620989728d4f4c848ea89f08b930cdc092444982ca059c4a0436b8c3a06346f44221927e03344a6414787ee55e2063c12d0022006400f80c70ebe17243a68147044235e407a8f1f05321e44794422193621d642e441478b921d343af824f04a609340a383812e1a4a2a0a3c24d049e1d7c14e85c9018e00641b281471e363c7478f8e9d0cfe0cdc017825b1036207c41187df25fa1a9c7918f2f247a23ac7938483286d051e096875f0b921d340088019003e03d407c8d79089224941268011003e03d43a6814711a20dac47e41478eaa0834331865b0cda094c126842105e6272c1ce8de32036051c19d82211f211126126824f053a04b4331865b0032094c36a82f70e6a11241c184232cba1364b8949698f0e4152224c12d0cd2198c32d866d11d61122495c011003e03d471480f891a3093c126829d0da60c4a2e4c5c90cb619b43ae45c9803e00443af8019025a031c79680f51af2382447e905111a21724210965d1ee224ac1ce899712d124ae4b2810713251726468801f002200646bc8e0911fa093481490511c0e093c128825307020fa40c482211f420cd44bd89a3135a259420995ff2d32214c2e4937091a3007c00880191af2382447e824d20524144703824f04a2094c211948f07d208847d0833513460e84493475f825a196c127866d06ca0e941d4892b0ebe40f44688297052a4244769869d00b209c441188bf244e093c81e869d049a40a433c83130e3a1b24254907e91a3196c33683a50ebe24ac4f689a505a6093c81e86690cb60a5c14a82f705ca42447698701213a1a7454c88d1212d27b6096965d134b3dc414a8ed3026641fa495c3a5251524963a989ac91fb083493f40c791fa04b4492822f2cba031c05e96bf11fa2494096822f2cba02f414a8ea6924b25cc31491c9131e032406680bd13da24ac4ae48fd931e032406680c7017a489c179897313da2744209895d1426185411584091cf226c236cd6b90861031e4c7838d017a0044128802304a6093406680c9219a360406389a51bae3d7c15b8dd907d21b64810850d026a3afc495817f0982249447e8f8c9ebf02f400882510046094c70183e90db241ec28681351d9e24ac0bf84c1124a3e740ed90869baf04b40088019015a375c15b8ecf026a41ea6ebc24d250d26966eb82b71c0124ae00880231ecd1b664a6892b081210144d2839b1385031e86686d90cd2196c7b08f6b0e0204b40088019015a19a4331865b049e19b4126871d0da60bdc398873d0e0e425406390191ebe1a747218865096e4072063c483018e19e47b788c1246a096c7fb925106563db27b7c6c90d3242827b6c65b0022008c33681830eca3e827b5c38d0cd2196c380873b28f13d9e30a88f09ec319a432d87010e7a420a36cc0bd025a004400c824d020204c47b38f610dc63a9c05686d920413d9e09886690cb61c047b0c24d20f60adc8104d81825a0f3c20d84211ec204c40978313049a408415b824f0022006412686d9015a360414e46d9849e120c369907b0e3a1cc481a90790db241f27b0c4230842597420d824f002200641268f5f1ec20adc7b68313252e1cc4a3c8f6b1ed23dbc0568679289e51ac7b284b71ecd4a5e20d84212cba0c4c39d8f6c9b0336046bf8ecf23fa1cec20d84210625433686680c912b943361c680bd27aa4334945c7530eb226b2943cebf026a4082866c0bd27aa196c33687650cd2093c129824d20520adc84b87070c2a4334115907f079e04d41c081e71da549fe20d840523f949f6a249452924b247c064892486ef0c5c1bb522584e645e288fc0cd01962d82804d009223e1e1489550098f0e1e348c64f8980e201e499e4a59aefa296452e86eb14bd3aee9128ebb2012075c7c45225a44a3abc0e88fb4a44b07340e58edca39f31cc5b094cb15d103de00a800b01ed447631284770ecd4376afd95b6a047064c1c9876d082e473a7fac5932b993ce6a22823486bb0c7c1d3835c9d371834065972c9d331e7c303884a9d0b414c824878920953a0e3118d7c9cf7104ca9295429cdf06342cd96bc9cdb047499c4e61884a046c11e4e538de2386a728c7b921353926297947c9c8314d4bad4e3f8a5e17fcbb94e3d884a37ba342c685244538e62d28d889c6f171c8464e318b3618ca717c4050c26401471082289c5b18646c44e2b8a8e06c42c24e258b365292710d76d1b5651d270fc61b2a853876064947b281d386e1f9938f085d1bce20f86f281434fdc050949e9c3311dcb8e4e058b5a0e84bbb4dfd82b6201cadb480383ca200c2164df98f6a19126f9d1b9235537be31192df002613ea6f4c4131bb7) (ReplayFast.packedGroup 6 0x1b9a0eec03920a63e8c042909324a2207c3ef802d216a3fbc0ee8e328073021484986ad00720dda12cc1dd1da900e67d1828b2056192c14a8ed500b209bc0258f2f00722114851403984de012c797828b2056192c14a8ed500b209c404290930cf23e8c01c87db0fbe48d446288b104b21b2415890990e3a4b9a137c28b20560214849864b052a3b5402c8fa3007200b47058e0f04de3cbc42390a30d224a54259907321023fcc27f8fa70055211e02c8fa3108b515440f87df04e300ac840426f851640ac04290930c960a5476a80590cf23e8c42290a328aa206c40f923510461f7c460826f05461b24169812d0e3a429c21e966904e24262422c08521263e8c01c802d0d224a54259908120e61f260f384ff1ee5192e28882951da9144604281dd21250cd6329846484e31c94840402d8c96414c21a80852126192c82986ad21160cd476a8fa3005a382c70786790f9240fc02c8511108a1f6c3ec8189246a208c0fe825b04e20cac1b283b7087a429a3e4c64b0e7709fc82946ad8d3a0dda325c085250e424a283c86d1b5110d6145902a86ef09fc81f4335a116021493f909283bb12a48404195892e4caa043c4351e5d02161e68fa306ee021c8408f73026600b402a8297051e0a0c829902b207e077419a80850fb6065491a8fef04b612e4325907309ff12442834087810e0f3614c8ed4810f422c1bb8f731f4601f402a802d03b20a5c1479053040a40ac19a90811b1a129c04383cd0fb641cc91a84b504b6288433d92b902890f3602a80870fb2497489684fe86ef0f34039903f06ee140a1e6c3cd0a070a3c81543cd879a13fe141903e886b519484c43cd856642021bbc2991daa00bc343800b00e201d47f790730ac6434c84542b383ce424c14c8ed5052e414c15984830922129c839908b23fe146442485770abe427c7d188c91fdd0ace0f3909305323b5414b905303ba00bc02c808b0fb61f6491a8ff721460ddc7d190a9096a0aca1bbc1e721260a5c82982991daa00bc02c81dd01161f643ed9235066a096c33d90990e764c0c159c10520e507760ee81d7211621247d141e78d5a3cbc058813f0e86426439282b31daa079c252908b052a4b84969905283cf01a409f804b0d3a19e436488c1117e48d4411810520e612dc056829520a649447c081e685671ab4797813f01621d0c84c872500961a7433c81011c1638347088e0f00b200bc25486e72896372c82988c1117e2314169923510461f7c458825b04e2022c15882b505660c5c20a877f079a1f2486b84ff0a06211c42a946b06ee10a4839818903a6064403a8241211610d425990af1a251ab60808e0b1c1e1e5476a8059095204d485986ac8f2b0a54829879521164b9697092d38f22428a0f3cfa303ce3fba968c5191ee54ae69839098a52f1274840528b8d321c8c24d936d1182487c33b894d1ff200c4815828d1da94a1e3ca908aa4ff0a543ca9052a4c71a547c18f2f247b36ac7d152258c021d54931885ea4070eac3bd4d97847e08f42ef8d96a3eb003c00581c2a3b705241b681cd033147461fe969f0f59473e1f8924ea357535445550d9873a1732866c3f32a4942ee1f8885310aa46e440391ab039e086a285c6150a1527fe20b89fe93bf18244ef501982da42ea715c20f23b536de3138e2a9223106c488433b891e36da12ec33b04b90aee1fa82ba9feb56a4a8c4fa780b24362133c3c304cd3dbea7595849edb10449f94f6ba8ba5aca6bdc4091af50c861f183209ecf0e648e846f584a61bd22e6c5cd0c653d860658e469e5b53fc8b84e4d8cb619b47264f298b76191a714c38f062e0a824fbc3f10826186c901842f0262547a4dcc61b1c3e14e43eb49b187e25d8a4d6c3ed12ed25f6afa883a9287250c064897c933f0fdca40498b8b6a530a4c1c5b524a908864c1822092cf10444cf4965820e47d23b2c3ff0c025d8c19d9698804726c40118011030a2574945865b0cda1d94b30444992ca259c224865b0022008c336824d02fe54aa224ca1312ca11244ae4967942625944ae844914260e344b2895d0cb60044011866d02fe1d7471489f7239d259632d866d0eba26e4794895d12ca0e9c4b3838d0b6e187c1f88609085a2154403821b02b638a44d693a7131526b64ae89b91e5225941c683a72d2e259e206941312cd25961c6928b07e225944d696331af3484c40383c3218125961f88d792c961034209941312c93ca679489b91e5a25727afc39d072e2682796cf5f07e23cb44d6839d2ca13cb67968f5f881a104ca0989729e5b183c94596989e53284c12789b92a6a0f3cb79941312ce25741268d958c1e0fc42178d952d31260e06480cb13053c76b2f94d29dcf1d7c42a4e4fad3e2282224c75308920492714c253049a4c7a6fec3a5244936563a688551bfa0d7a4f3c35b1c9e0d624c5c98b296e279a4dcc95d137219b43318777142636546e8c24f04a60e341ce83831c5226c26cac60f04a209344fb898f1b2a201c477948b288e217c05e86e31dce26c26cac3f1049e094c42a942b085a25cc20692f9070624dcb1583a5136127de30783f11b2a24649f78855285610b44b9841121e2267a4dcc66d0cc61ddc4ae83f104a6093450989f713723c74307840f0eda464cb968dd11af221543a68755100e26c4adb815b06c2101c4c782b720553c761cb89b89e37)) (q (ReplayFast.packedGroup 6 0x179448c8011238213ec047836929f208846d386ed132d023e12780110032093400f933301ea24acace851b2db612dc25a829d075248e2044c077041e25ca03bc2f3045e016448c86690cc6196c336919100ee041c6d68daf23f902162dd925480ef01dc4cd85390c365dc417f897880ef19a4331865b0e3652f437f89990dd6380c70091fc80b319b432d8669083e198c20e9191086e246417f870112e60164a67897880b3041c7c286ed131d01561ce8e808093180470d40398f0a00aa018c7a10ee100b602e80af021d00ae01690630072424c015849b210100ae01690630072424c0428ed50062420401587db243e518c45e8fff09c6426479790a7059a1cf432a402b8092414c01c802d010a01dc265908120c63b5401890930cee38ec47d8f731fde00ac02c903f049e015413c909f20561a64945872309d61b2479788c11b5648d49288fa2805700e403b802d010a132c2678ed50092414c831909311f63fbc2bb8031210238ec7b9808b005607240eb8f2f124a48f2024c039005a021484090631daa00c4849826504de023c46088c5243e1f7ca3188bd1ffe022427190991e5e14c40248d8c811f021476a8039005a09bc132908120c600c4849936d0e461c9484f9099011e1f6c0f38434811f00e403b802d010a132c8318ed50062022428c8d8c810f26ac27d405580aa4b42042c02d20c600e48498677010a4264840872509d2021c4a6803d011d021e01c90930d3a0772042c28d2056096484f8281207e021401c909300ee09c4851878f211612ec04342718e621b6c01690630d16483437f82b109c64b7212cc02d20c60a348158039212619dc34c8259210221947978e271ee637240ee4259807209c48494049805a418c01c90930cee09bc02486bd0d7e40ac0238d911f4501de85380771daa00b48318039212600c412c921f28c642042758f2f0efa426413b84e30cee0a2c84f86990d9223143ef8e3b1ee6079c024902a83cf48d401690630072424c33b825b0eb2079c851428b805a418c03b8ed50062096490f8039212642043be909904ee1cbc46d90a30ea6352213bc039212600b483180771daa00c412c921f28c6138c91a86770e3a420427587230efa3cbc84f9099214e0b3436d88db0e06428c347875904b640aa137c05906ed099601c86ad2125096646087db005a418c01c90930cee0964364869b0d3241cc132909e84b31f6c01c90930d860964839826504dd09c6391908084cb00b483180771daa00c401c90930a323dcc71d908084b321bc016906300ee11c476a41e7a43e48d47fc946709c60ac42c4407780ee0776140903e80ef01dc047c28d205501de01c90930d3a01dc83981dd118200b4831936d104a0a5493f90532116023c2888fee83bb00b4831803d0072424c90f923528c622c427182b103ce077432a909883bb00e4849802d20c600f490f81dc83cf00e4849802d20c600f490f81e70e3a00e4849869d005a418c33b8731213e4204a278dc91e5e389c7b941e7a13207763be9080810b00b4831803d0072424c34e867710de21d490f9235118a518c458825b26da138c15886ef06561d6438e909921a2428a03bc02d20c600f401c90930cee0a54829807710de21dc91a882d04b60e4c97e40778072424c03392fa80730f3401c829720a500e62818283207e0164016906300723e0c7d180770fb6487c91a9467056202148404087a25a41ca042c02d20c63fe42718283207e01640188695103a3cbc84c804726361af484f87e31ee501de141903f00b200b483180391f063e8c1c6803100fa50dc719808b0112422c7f781c9029e12e483990811b1a498c008892528ee157c4379292807300b494b9062805b00e4849802d079900e601687951da900b6016902b00720a3c849402d805a00e48498687009e01dc7fe907280ef01dc81f80390506424a03bd081005e00b401c90931092422c2b186a91fde13fc7b98071056500e601c903f03ba41cc042848300fa42040f3902b010e09ec039807720a63dcc6c68fef067649e4a2841e7807240fc0ee90730d3600bc27f8f7300e6021a01cc259086a420401c82650fb2208c54c82d30fbe23143ed923504b21a74042848300fa00bc4588e3503ce0ac438e8725214e426421e8505028a0c4a01cc085005a4814851878f211612cc8619073210200e48154265810a120c03e826520560a8c84081e71b1909961458259810a120c01690530dce40ac13882591e5e0b1c13292d284e300b43ec8823011e1e447f790a3029e481413291b706ad096602c848304e1021e0ee90730d36093c0428483005a3834043909f0d6e0b8c13c902b005e420427f8f7304b204b409a8f2f1b56090413b92aa84b300bca14408783ba41cc02d90810e263fcc339808683bb1cec04284b3250d021601690a921461e44325905306ee414c14a81dd005a013c9cd80852131077614a8258810b3b5402c869d005e00b485490a30cea42040f387251b1a15f201cc69d005e1f22016c03920a6021484992d30a0e0774839803920a600b404290931f464b8476a90b1092e36a4a2c902a8a0f0774839803920a600b404290931f46120c2608ed500b6141a0eec02d09660774325d0b120550776016803920a6021484981dd25ca3b52288d71b0d6a09be8408723213d077601c9053010a424c0ee903f0a22) (q (ReplayFast.packedGroup 6 0x1adc44d85688fc709c44ba47df93a609c43ef89710a2225623efc27113a613d422084450fbe241449e861326ea48549e18963017a25ac30593bb0de223d444284f88fbf274c27a8511083e5254480474b8c1e1104223874a8f934decae3478f8c1e110422387530aa513d64e98a15025a1f243c786230fbe191c9d387b109e91f7e2c687da8e971d4c3a594b28fb7183c220844724ae1d4c93a478f8c1e09c4220844724ae1d4c47988930aa61634952864712d61ec43c7896c8f9309c43d0c9750a22257a3c7c441088a14c439d47858c46184c3224271942a09c43c294cb12bd1bde30986408acf182c3758e1a84e31bdc13885670c8e1ec44e94567942a1bdc95285668ecb1e7c2208447088a181c3a9888e8acf18843b2878f0dee082432086130ace0ffc4af478f8dee185c32085e30bc2187449c89f908ee4b34ace91e30b06047c0d692ee8ecb1bdc92a861312be13d64f783ff0882283448d853109e909c637b82710c8d13d606584f48acf1e7c22384450c0e2134af942718ace28543b286f724aa178c2f08621084e1ed44fc84772b3a4b348f185830e661c5c38a966f099a09c402286490cae1de41bc88d68ecb1bdc92a85fb08260fcc3cf8209088e111430e884d10a623b4aba87930859159e3b2856713ea1bdc221878e8f2b029c0a247658ace1d923c7c47720d11e1637b93d08ecb1d944fc477d8dd6511a3b2c441088e1d4c3038553112623cc8e589830c26257a3a5d1f710111cee37588508e6b110422387138ea6181c93a948c8e070fcc20997528acf187438186f7041211042238443088a37dc834905b1096213c25a889b112642142b387830aa51c0e2fd92550def16ec37b89388dff181c37f46f78b6a1bdc4fc861d0412111c2228e9914291c063a986070aa51bde2da86f70c3a27e237bc89b0b1a1bdc4fc46ff8882111c222879f0ea647dc42746f7888e110c0c685688de7100494745598ab2172c2ae46e790762aa236dcabf0d932e8c5bb8b8d0d4f0e7435346bf92ca550a35ed21b133d1ade222844710951ab6235924a8d3b169c990871111ee174c34cc88713491a561cb839907262bea347d04320961224822437d80ea47fa0fac44b06fa02ea047c1f5011d05fe023965702fd09b6311843509f5015e354826d00ad19de19587550e12414233ac62909b21854171866f07be0f5c27d8013045119be1068b130bf119b620286f28cd32424a594663881608aa32dc6212651192e7c885ed8bda059c0b68abc8bdb2dd40b28afc802300446d54095802202522e4c0111b1d16260088e3c8afb00446f7456380223882288c0111c5d112e008844a889b004422640138022004a028c01100a1141e0088d7a8a0700443a54471802235da224c0111a7d10e60088cfa886b004466b441d802232e21e6c01115010dde00889b486cf00444aa43578022237a19dc01111950b8e00888c28243004409042d5802222e2166c0110ded0ace0088866851700444314277802222ea138c011119d0996008866e804f00440134227844a089c1e782598bbe13ea127c4bb267909363099352821f1db401540c788125212047ca0f1e41004608782652eea004412c808f025a19a432d824f049a0c0417a8701208240b4841909b018e09dc3928533212a0a6476b8271054604fc3ed94711e6109c632d86690e02426c841824f2082198c7ba82712b1109de50289c71e5a2672138c72105aa2672137c0e90c2a18a408e8d9884cb043c04780110cd2196c37f909b0602255a12cc30b0021094e2d2942e84a303a4a8e410f80220c2c08741f589de283c734410f811e1ed2063c93f13f9023e187801080ef1bb48de4059a372361a011c61b1cf5007e29c97708023016418680108033180499793208023274402c83031232031c047824d00ee284c816824f2082016438e8011003e00644ae80f51e62250c2078765004609641c68d948033016417b8919018e023c1268077142640b412790411c2e384c70a83f30c021e7c38e810f03ea09641c6801913262684208829f22e20d9c93440198022094400c8253049a007c2048d7506b61034b4d42598862415442d8295052e221c76b9095005e1a7433c825b246a230471a82218a6a5d2a0fac97903cf10440eec7532d31043e02c82f71232031c047824d00ee284c8168601021e4b3c218410f871e0cdcb58899480ef023c509879f00ee016448c89c5021e261441d80c7135226dc207838f062e52bc42a82f71336384caed410f86060162047c7b700ef284c03b893713a2023c91389670111023e03b89d107e6023c49184132a91023e4e88973082602261d0969680ef2464331865b002200643368253049a007c03b93ed089225143a980890b7616dc3ae9295137e1204732840701ea25fc0648f4b1eae12147a7408980ee4fb42248753128a0ffc8e588f70faa4a942248945123252044e140778ea62744224861326a601dc30386630cda1ddc39a8e811ba23d7a03bc9d10892188c32d866d00b219a433180190c264a6c2dd85b70902191439f8737011208a403b824305ee390a044c1f703ea51e203bc6130022007c11488fd258101665058a131c9a1ed402c8403080a100421d84390cb619a4380824d21361bb446885c912f5016633486630cb6016403b82f3011247f438d800105fe1c044b985f50bda) (ReplayFast.packedGroup 6 0x18a433a91c0912b02c40fe9559007e009a441c1791ef64f5422581ab012207f233ac1230ce91cd620593548dff05f417145918b22257c37f8a148e03004427d46ff93f213e437f89750c4e1804441891b0e6a274c20f95a90e02232c44889b311560d9c31b852f13dd220ea49873513a51bfe104861b0dfd21e622384450412186c3e3486dac7e4eea431c547036205d49bf4851833e06a4225484f903a365a39dc22b079e207411e8d9903461cec1e6481d822e044401347ed883e0cea3edc447088623ea35bc425024208f21e3c6190882111c2fe8e390d6e0f1c45587872d9d1e8608b9410878f111c2228633078e22a41e083bf10991e3e2118f348ecb18046eb885e878f111c22285cd078e0f243e3473b8bd607d22c8ca1504e2164450046b7888e110cb44921d1c59164630c8d891156224438044f984e22802256c16711f909c645e8271095a1f6c39d895f0c26438c5fe80bd02b61adc2208447088a2142138c86304e218742c9859109f2063449c44f98e7609c42c9861d0b22064c4dd841b0312182410384ad07563b641e88a1509f20e122c8c609040e20743cf8a1484e309c44ee859112ea12b43ed873b083e1bdcbba949327ba27bc48d89b30196213c87690f48e97170c32346f792721d2c50a44ad8fb61d9439d84ad04e227e44ee8a1512be242c2c892570dee1e3a3b2c73b042a184c5fe815b142a218c3d082090c3a1d923edc73b095a09c43ed89f913ba242c50a85910a6e14a43808753123627bc44993c311e6472c4af47db84e227743ed92ca89f31e7c3b484f88fb718444f7861110c622fc30987ed0c8e1634295873b142a246ca4987db12e9218e25689f88fdb081c4a7852b11fd1f6e30e86fe8def23bc43c46b7aeea27ba27cc44708861ada257c15b1ce512b625686f70b1a1f6c50a44ad92be1cec25784ad278627ba257c4af123512b625684af0e76187c13884f9120221b4309889a89f31cec37b858d0c3e257c30990e317fa4dd432280bd02b61ec42208447088a18142aa88951126221447984f90fda1bac43147ed940e4eec4c444ad895e1cec37b858d04e212b43f689491202241444a887d0f1e0c444a948518c0a13cc44185548fdb1cec13884e3080a233c22090588f1f11042218850895b1cec37b858d0c3e09c422084430f1e225443e87ed0c2623244eb84ad0d8e525c4f148c98e76184c25786f70b1a187c138844108864f0c48384ad0d8e226ea4b890e8fdb1e3c44a887d0e761bdc2c6861f04e21104221894f129212b46be86c70f62254a3c7c6f70b1a241439d861317fa056c25786f70b1a110422385550c0e27a49e18912895f1bdc2db858d0fda226c464878f125a12bc43c88910e0227a2427c441088a032c30684f28f1f1cec37b858d0882111c30288d1112a15540ad91e1120a1e3c42749058e022562468c8c911361cec37b85b70b1a1104222887d110a12bc27980bd0196438c49048c991361fb439d86f70b6e16341388441088a275c494860513b61d2c3808949112a2464871489b8fda04b4138889b1192275c43689d8919314ac29b89e291371fb444d88c90a5627a2464c27113b5226e13886f70e7616dc2c6889b12521d2c99b894891371bdc3f6873b0b6e1634295892d0e964cdc4a747ed8dee16343f687db0fda213c44b880f112a21f437b85b70b1a09c44ed8933095e14dc3358a0706062632427c6090dee16dc2c68441088e15540b289328e03110422387008fdb257c308873b0c3e09c442787ed0c8a1ec44ed8537140d1fb6427873b21c602f437b85b70b1a09c44ed87ed1265213e39d861117fa056c8db86f70b6e163422084470c0e155444a889310fa23cc427889b095e24e244dc2712bda2602427c73b0c3e09c432287b12bda262429b89808e7722fc4e946f78dee22fc30f89cd0c8222fc13889c10c2624144a346f78c3e1bdc39d88c9088209c446884e3109e1ec436385a91135213e8469065247e118c84a804509563b5a39dc84f11a209c44a489db0e76248a427c8d104e2213c4644923a7d22762468c6470f62234495287b104e2275c363889b04e216a44eb489b8882110c44d4919910a02f4279490b8f622832464c2710c8e1ec4503895311921f6a482c5a90fb523fe10382091202251ca49893c903b111c221881c91fb1d642ac48fb832653740c3856891bf0b549c145738ae64a92468d2a513c5233e3e290c92ea9162620591b501ba08a407685889197110422393210eb649d2464c5a913b1230e3ac9088917f22ec45ec2710b52277235bc6b7219512be2208443010612ba45dc735142922e63bd802a9163118c230800b2e211fb60418441088604ec257887b0fd9226e82d9085260641a2447c04500de02b2436c5290a62241a433c1710839218e13889db0a52110422284f109e61bbc05e91b51319214636384ac909f14a44ee473b8882111439d484b8b5241da423c5b5273921161ca89ec905b47e41ce969e9047184c20591b5002208a23f1c7591b6109c61388a1489eb1dec087427184e2163439a84f484e309c43f1934d12bd09c627a827112ea5234a6588f91272217497c91931375207e1cb969688bf11dcb8e95052afa15142a387332cde0d5c22f82e28fbf178470c44f593a61f8c27a881f12261f7c3ed85930b5a242ca5d88fe903f1f8ca4989d2903b)))) (q (q (ReplayFast.packedGroup 6 0x16ec9d3496d954e25b417f894291a7250c17981ed1286234c4bf8bad005a47840b890e327da1844310933709b20214a3f800125da4d2a469cbad03da00b44a18aa727da184c99b80851aaa338c6b48d4307f21b1c469497f8a222eb24a1c1ed005a2a9c69583f3128626044bf860f25f225140ee4981930224fc4c44981a5f22514ab08d54928734ac01681ed12862eb4913893f27da26024bfc93f12fd250e0f68aa71a5626144969561128621543af8d549313183c0ee49859a5607b40168bad27da24b44c0c9790c0e5a624bfcee7085d25d629887e883db35940f683f3005a2a9c30089752e5624fc924891f085e14bc42991b9182a35544bc82371e6604c45018bac92f70e742184975a44e25d24bcc75b19c525d66b281ed1286215447787532d4524de208893692e7102cb3a49719142236695f88d88dfb1bf43ae496d98d235549f28ca892d70ed4ba3496781de485a4b2c0dd0bc210741e6815883db07b41798d2a92c714dcaef47cb8f9621fa223c6010c6a48649dd41ed83da0c34223494f8c36244a223caa71a4a323c2238bf11177186c70f91b9115238e2223c94f005a2a9c2238c47058a543c5c74447a36e2e3c1ff8d2528321112162c6292cd6185433a9339088e36620f6c94f1a5607b455382c51076328c6b08cdd0eaa22ec17f8c629177534414f960d174d0b165538963058a22ec5e68bbf053e53446ea8b4911ea485c41980bd11b1258e3008ca504a63042162caa7236e0b1429c895fa4ae257647b88871261254e1ff861b0889100e97f940e858b254c5d441ed883e00b455387b327ba385c3368bad03da31a4a68953b0eaa337a0f6c41f0676003c31484fb2bb2100c078843f1e6207b4a6c42c185820b141f4494f929e0c346954253820e106412949598bbe53e24a7c94f1ad11f5e30d87d71c3d253e553894f12af1ecc841495582f207fa4a9cb69134e2d224a7c5391a9d253637586ed18b125263778f6c805b35ac0168b2e928f116c9dc4945881e342244dc7a3247500b644d802d011224fe2098c14805b489c016493987425a7a2c4c6130b1100b644d89391951001e003802c8013001c00447cd800e1f323dfc0070f7d21fe003887e8ca3001c32848b7800e22da3e5c0070f951f0e00387c2927310440444919881609b244dcb2f11362462277d4ab273648ca047c08f09dd2486a558921246524ce8d7948a91370954695933704aa226c17990e3017a46dc6b48ca918d20a7c3a9960a91372a9c6b48d550a621bac3a9889a924b11442ac4921801a4e6a44dd07b260241fa3fdd0c90f8a4b023f4c10702721fa43f591b911024a9caa145d18e1241fa190c40904d9095612a8920857723bc3cf966524c2174415d4255965e35ac49287fb154e226c49989d50a5e0954aa98d5484ab2a9c49f86291272250c42a885b1062224447788871952185430096650dc64ee42289333017a5a8c3a684d907e60a7c15c82550c2a18042d39321134a0c846714943a2e232a249cc939154d24fe49c893d81e631a249cc52f1aa924de2078c8292672a9c49985391ad10c862e98409064256042aa493393aa226a496c4111951226e44d8d2a925704849ad492989c256f2492cb2f1ad6226c3fd8bad244e0ffc4928ca908220594bb14925a83252cc300880711562c443194923ac4600aa44dc89b1243358c5948aa70b8216b43a9883b12371c24844489b9136489c3fd489b9ad61fec5538b2f11361ecc2d8913c913724641838ca9080a107c63493e51136355248cd4cb1759244e1fe8444921f0fe4914490bab560d9a483c60317551fee6b28b2f1ad630543fd972b120b18041f984131203169c92747fb8ff634aa011c3f3004523f64fb8a028ff7359455387fb182a0bec47e8d6a8ff730543fd8d6a91ff5a3c33348fd8c3635a400f82ed18d122ee30d89a7003e309243cc5b12ead1fee5978ca90c022a9c08384190b6250ba3edc5ad0ea643ac92b40558eaa015237bc6672e422442136c613200a08a4023842304da02c496f4259ab4e474c9ea81790bc203741e6825907b2056420e464f880e097c18f89e68b230e8445e44f98c225262223c0df0799111695b92191c71110e40388ab1c71110602e810901ab201c47780d487935dd4b0d40d5800e0ffc30795b7043a4f4c0a4803301a90f1e8aa94b886db06243334271889659ca003c00713a61f6c45d400784e2001c4ba94bb142a27e447e859109f2180c1038447088a1e7c2cc87c684e31f6c37b8590800f164427c860306da001c1e0827086db164427c8603079209c63ed887880631e3401540078fb60f1c27c861b0b22180c1388441088621e431996bd1156201c10d8df71bce37b42ba84b311fe171c2af8e0f000e37841da89d2800f001c327836d23b61fec01848ff8b2213e4301924e919f1a4423047db8b4a13e21e3c7db09f216944e983c713f11f6e27c861b0b22180c2d2887907925af40c4863311522264223844313f21f6cb4487691376233c33389b291fb13e430c89f891f71b8c99948d18e9a0d72467c591088e1f8a2c8c59109f11c0630a820d09b2189488e850b0bf2045408c8547004d10d620f86270e02254211ec4350479232e31382d5048923268f68e28917f11fc077c0df01de009a45ec6ed23a116462d285908e773a5c07486152cd605c439d489b914a) (ReplayFast.packedGroup 6 0x14cc53c8a69151e231e20894b08207201c477810313f228e4b198a7a8a27144c85747e1947629f4b258ab08a9f2a6c84141a1946a29ccb258a9c807300ec01c858d0b72227c2fe8709214a27640d0854f2105068638490a50b7225a42c6838d1ba606843ac8cd08b5f16bc3f084891d251f8683584a31d8d16be82b905d092e3b122a7c5350a7235246688db31a2d0d8e2dc8362807300ec31280dd0abe227c01c85af0b06151c84690750fc2153a2d7c4770a9f227c06e81e98d2e068629a90828073037444f803b0abe06b40d0908d0e12429401c90750fc216bc239905503d2153c7d240398afe00e243bc2112c0121ce022804f03f91f8624181c901563b5c02d846f10ee1f8404588c7005206147d24363953608ce44f90828077037431581810076287c3dd8fa48077281423b848301ba0604315855f069e16343dd8a031f4a41d41b2941b13de21bc439921f06c600ec76b805b25ae281c88e8101210617f4119853915a6306ca658b4a8077120c26084c520ca4254841803b0a5e518a503c62b140a0d3c3dd80dd0562120c0c08fa508ee41d44f7886f04ba591a4f7c55f08da11bc352806513dd097691a855104ba4194861902c869f18ac3dd834e940b18ac2e380dd030218ac3dc908d1f4a168c2f64a03876e1a54ab64a0194522904b258a4a93fb3a54022868e8dff22ac4fe88ef0dfd27f6b7f88ab116a23bc42e8103082627e4a588a7a93f34a04aba49f787425a1a4edc40b04511a5634a89da93bb31f41c98c748d2b1a544ee41bb837606cc01349f587322f9a4f7c02b0af23fc24f4d48d17a5279e2dc86d313c702acb2649dd87420e7457c49db8d2a2c1c1cf8cb693b31d643a98cca93af1bac39349d38a7214bc68f49d190aa174c44889848d3b0e3c2e6410395224c8453840dd8b4a040c06e91b7138e5054b9396d10d3927362f08f7e938f5b444e193890b4a26aeb93869d8c6622ac076c8ef1526523455840dd8c561edc08180dd0d3a03b206ec47701ba198a34ec62b0f6e040c8db869c81bb040408191b72da2163406e89ab12ff5c9c31988ab11de5b8437fca43291a292a34ec97f20ca2a942298a9e81bb5c7c06e86638c561edc1a7c5a52119037631587b702060374076c7090d390376080858d020646dcb68866301da03742dc84830c561edc205855f069e08a44e385e10bbe57ba076c103031203b44e6434f802210e483a8ff100d201cc76b90410d524a4c944887720aa1f841a782a320590e2e5138a7d02ce0e2a331c6630e1218ac3db81030d3b4a04852438b944e2ac434e8a7c870b0e2c13f83848cc7102c1128103236e5b442dc858d0202198c2f085df0dfe271c3b4858b031227361198a4c8dff05d437f49c79526289c558875307425d424e1ca93144e2ac46c18a88877f0efc74c49c1964e348c0448d5e93771d4c2ab497f8816501c7b5434580060d12076c0dd01d9245666693e71a691fde17185470a2e5c723fac1670d3903b607682d48e07178c05d437587da596a125c8b510ba52c20ccc1ab137505be06e897e8207083431589150c3655cc4e0810302de17f42d294030c66041c45a885d29462bdc8ef8b0d072e374c1788b3682df17f44e14103922a2704209861b236e0854315855f039225cc2fe89c70656474c0bc8f7b27aa1edc2f085df01ba3e94013805303563fc40a489cd0b1a16e4a0186332dda040c45488ab116a419442188ef10ba00ec0b787f50fee1efc0cc8249049628441cb870306e927360d5858300de07f24e3c9151382270e209861b0b4a18cc45588b511de2174a58948d19d927068db8d230a5e263631589298f6e420a48ad1b7138224545fc8ad7131a303248ac9291382270ca0d91b70c560edc48a83a12c4124565938b0d160a14bc2d2838f07da24524e1c9c1236e348c297941b13862c6467c839906560edc82349c58736169c2e649c3925233324e0d1b713562fe4606852f126222ac477948d183d26de2d289b6937f149c92249bb8342009a4dbc52d0bfe1d4c375925f11e623d447b8893110a221c31785d50ba613dc9e393c0936b174c38849b387223612494c8632b4e0ddc17181b705aa20ac49449ab92e626a6a0983d9282a069c091841d10ce4f8a00bc0170016060a4d3c01d02a242fa4d0c5a50b5a2ca24ceccad27710b2601e86810591266e1ce8d79295926661d094f72b91265e00b8480932b169489e499387e227ea4c7c43107422b824c6c52f13a90cbe41883ed08220a7c19795da92ff03b40134889a44e3052413c8871c7100260cc836300111dc67fc88270ee120de3dd9082878b0fbc29c85ff019a1bbc4bf94b90baa13dc444885d106e0f124bfc3ef115622d4418885d078b25fc1e295fe93132424a0749858eb2059c9e0497f819a1bbc15e496d8c0617fc5cf42a18eb2059c1504943862e0e4c9094121884a0a9c2058973010e1adc09083cd2b7e4702043c19d02e2021a10ec3f7043924ce70f91b91152186c72448d38b4a493a461c5a5118500b66b5894305e600b20f6c657269d00b60f6894312da1844988896d11a607b4016897f1ad2184455389850202003404284ef017a350c29b8932930b18440428ca9182a350c08385371ed125fe0f6896d0c2200b44a1820f0c46107cbb695a9033a25fc00084d90bf21524b5692ed0cb5260618b939292ff)) (q (ReplayFast.packedGroup 6 0x22d238fc7cb0e3e32dc4c6822d0bfe14bc1d08bcd19be33dc30d8cad18c60fbc1848c7299ef337c1d09697183d337e208841317a91f2e4c6852d0a4e352c116898d0a5a1c7c66b8cb70bfe16c43e58c1c99af10442098bd08e3f32dc4c6852f045a1c7c5e6c02319722f34558471f8c561edc38f811d27125d041d08db92d2e2eda65cc41114d932de4c6852f0a5a2cdc1878a26995b104c30d845a98c718046314c8f87de240263ac3f307e22e8a631c3f3120125fe2088ca088af180c1f885cc845b348c4c6822d0a4e346a116c97f2d4226346318d230a5e4ff42d28633115622444778bf919262a4c69a891508324eec3a98409285e313c92f810101ce13a44f784570459318e4bf862b0f6e1c7c0118a8e93f3532c5a1497f92fe34d23e5d6bd285e062408089f88c9b1bacb32445782b6157222ac45708aa1f2a2f7c4770bde193257cc41115f1316642e8ad298731bac0244c2599ee4eec61c4be7994223746164bcd95f229825c7c39510d92d2622393bb0de217548744a8f951e2a4a594c0d314a92c96a5f8c4e96270e64b724b11ae5e2e0257ec3ef2af52be6378804884bb4ba412e4ad3882257fa38fc2d50e3d2afe363845309612af61f7926690db0fcc43642d58c4e218c55e80e101ae207416a823e957b189c431817d109e0b5440e870282fb10240be8224953b008c1894a9998e21bac6394703a3820f6c3818d98951f34d46498a81989e4f946914a7991ba30da2e4d2b10b9129cebab8a8894871abc2c04a359cbe2ac2510d123230d285e20d9132942b06047d04a13a5e6436a507ceff2022072c7e64775ad3a26422c3c7750b0d28360cc826294171aa423a4a078836226a502c5df25e127e623b85ef0c9a27e21f0d0c307c1280e32b9208940318ac3d9402385fe008a3bac5450ef1193631289ef0a3e4c642c587750c9927e6312851f26324bbc2c549ef88ee4cf2134c06704d106c631284fb03620b8a4e1c4c7138613324e3c47d0d56566a4e1c045253907160e28ea91d86076c76549ab8c0217fc5924943a736206233cc5772679193636e871a8a9f59c400681828a4717d4ace80008653009c0b780ba84c716e470c40dd928633e201dc4ab093e3b9201cc1b10651008e0118a932dba008c06e85fd0072420c29a93fd0b4a423431988ab100e346c2dc89c280730374b6e854f04c61bec271871d004600e4158855f2836263429a8d1b08ee426c33c9075007621bc291864d12ff2e54a658b188a9f5b74011897f2105098e4d582632dba008c06e922727fa16942fe908d0c6622ac40389f90a72153c2dc89c684c7098c4d5c0231525098eb6e802301ba16948468263135614e42a78b911a6216e4a658b14935718dc45491b91356387c5b2895f1921098e0118a010b4a037401c826313de14e46994a01adba008c4e9908293f32e544af8d3493df18dc45588071385271e5c88d3129662c524e1cb951a6a52cc58c49ab97ee257c5a1497f8a5e348a44fc9a50cc7486ca5945f399e2114c677454f8a7214d468b43638e1659b2011c3630cc6163401185fd007217cc37d854f135619e67bd8407282650541ed91e505c5153e33185f30b1a008c2fe862b0b8e270c2a7911c8be7198cb6e85f3004616e4b7790828be7198c2c680230bfa270c4e3854fa83604044bf43638cc6163401185fd06c6506c4d5436386c6198c2c680230bfa00e44e189ab04c750541d9826286c7198c1b180390cc618ac44f854f09064b8c83a89ef10de48d419582b104be40b412b94670cf2419425f909486474b5407f42218b622c9a011c32305e218ac2f995730646008c47e83f100721eec70a91df106e10bc42d8887044120de2078bea8e2b174c71c4323860617cc01188fd07e20c8c4868bd48647216c443885511de23f4191948d18351436228850c8dfb0b549f145f38606489c01183f128365d04923941b2e82008c1f882210b4a10b450b83971a19088611083238a7224c2110c85511de52346b9402381ba27e42f98023116a2174110871505cb56cc172911c84c7048c09384071ef611c4013826301e255041ac94cd06461bf22f9c0dd13f2008c45491b9106e0bc42f948378c560374281883692d318ac4b449f981ba008c45a885d283610c41cb8b8a92d3171c83b4715973a2d3c5db853523e517ce5a78e1f16e1140e29c852f174108865b89171176d008e2fe822101ba140c2f989310a721c54ad9871900451c566c08b4a8be7140c11080dd223a04a45b881e7176d140e06e89310a5e2e92110c0dd04422e7222dc5a50b990976ae38b0483d33334b198b948073097401c81e9223a040431585fd0e121edc85289d90b4a4234a0185b9034100e601c825d0df61364312862b041e07a423b95b30e2a1c5c3db871f034e16e473b85870bc217cc281845b0a1107a606e87e101ba18ac3db81e88e3f506c1db869520a9097638496dd214a4a04b6e870901ba429415881e9090611dc83a85a5211a16e44f7818110de09747d246ff8a5e1f5a011cb71176e008c5a7434f87e60fc45db41a197ca307c3fa8ad68207419c83c8489092e41640228ec880c345ec38f917e807711bc896846d00c241043508f7505d2428201cc03b007216e41a7403981ba00e42fe85a502061bfc500861b0c65040e01c85a501ba17f401d954f0342040c42a88ab0c6e) (q (ReplayFast.packedGroup 6 0x8942ed84d309aa1bac9e987a702b64ceca36855507761d44029876f029a11521dfc8ef1a6a4f4c2a083be953705f45a4830b283234ac2ff8d3317f239bc1dc92291a6929a62cd96408fcb1f0c3f243c7878e29a42cd9493172a389445688012cfe33e40c88b1294d30f1c0be8a9a878f2d242ff817d2e5630a42cd8633078e22ac5568aa0878f17fcb95859b0c6622ac40383c7060a353a1e3c5ff14d231741e382f916e10f1e1e382f91b09317617c8cb298535cac6b48d2b175a0f1c1828c688b7f16fc8464bc38ef6043e0878cf8969305f431583110b622d225aad3bb1a692d263db913c964b1db45f54ae5832206345f54aad900e0bbc46a4aa197f2324c5348d2a9537524c6954a69883239ba0bec14102fa2c9a2e4c6012e9d05f60be85c88a7b0fbc1f68c3083ab0fc4301861b0826075431985cd0a7a5af252ec5331a2117264ea81411a46303420985c8944b2a849ff8c5c92c3278490c8dd48cb3196431b495d8dde34c242fc39907ea0c5c0b3963882fb489c0be414182fa489c0a047af96c2310c207884486c70fcc914414186c6050456b43638c3605042ff87af06c6217c011897f0c6a22d442e8b1912532794574485f86c61ebc30d814102fa2c6459b94b9116a21744f282ef15d10d8e3d7861b028217fc42f802312fe18d445588af166e289c57488810fde1f4c1b147af828225844ae80231632289c574872787de38fa27bc8dd1671076e5e186f11835050649481db02821eba0edc92903b6008c2ff88ab115e22043f787d309ee1c9c2978bc706c63072393c4f703b6293227bca251252076c30d8a5c86c7033437784f702721c9c268836294bb14bc011862b0f6619548bf8a99088e1bbc6b94a2583b6008c2ff8a2513ab0bcc0be492983b624a44b08a4d0a5e27545fc492983b6008c2ff8961125214bc512442188424a3a512c61b152629842098c8e925318ac4b08928931b28a40698a3c92d328c40668b5492c30bec0be47af926214b460e41db92c2076c3d7852d12611ebe0be8c1d1262149c3d74961915623bc0ed817d05de3652466cc631789076e0be88cd0c36104c17785ff03b523364ae861b10be05f46998d350a5a5dc41778c4e83b7240463183ef18e507561f881db119a50ac40281d51be5076e8d683f1119a076ca1541418c3617fc0a0495d85fa05f246acb251729217e17c817c8fe3186ca5a8cec8f5f300c08f87192aad1b36875885e8c63307c5f289b317d517be90d86308b031bbc907438b8de235ca174c18b0732376a110c2e7235253920bec17d194217f40be8221164d08b629c91371ba9088611682e902fa357c31280230f3e2a946308221053e0ff4b948c0d2bc20404a0d8445256e340c2ec88ed082a0e643fc88392bf243ba174c17d194217f4116949302fa0ba4606436f853e1eba174c17d164e16c40be8d8f2eae5a4cb6b810103120ba468185ef13190ba60be8d030312363c2f7896882fb08b42ff87f10a5a14bc4ae82b115ca05f454d8aad144a2964534865514ba189423b879f1caa0ff414f88ed11ee28dc8dc8887080a2584524841f2bc253e427d941b1bfe169c9508d0d05d2421c20a90390af21fe41b7802a82fb2b943f8852f14da2b944ae82b10fe214bc2ff822d0c5618945588dab2dea395447688f708ee28ec8dc8887080a2584526841f2bc20e2ca7c941b03625a542f092a102fa563c46a8357007e1604366974495cb25741588d8f0caa1fc42968d730de218ac78749618c36106411b82350c6604040c48d8692bb1fc4297895d004629824aecd8f0fe208b4296830518e1255e56b94cb169d1fc66d48ae51852255c066895d15ea32c43778cb10bfe16c4bad87f11156258408088810e1613dc26894c492bb17fc5a4495798522b944ab895d14d530a65728da912ae008c56c8c2918561bac6d74ae58bfe08b44ab8da91b621f5c0118ae527ca03346d68db30c4e578408081390fd61fbc44088ef115e18d42ea84f70dde169c59a4db38b622b526d6c0cd0bfe1f5c3f8810112a24f9460f4ae59b62008c6398ae5080a26dc6384ae59b5a36ccb1885b115c936ce2d88ab49b5b18dc455880711de56ec5ae86eb1b5936c60118a591b622ac44aec95d277536c60118a1b14be36bebad88ab11de36b63a9925e94bb2ab49dd8a5c8ce721d433990d49b572ac49dd8a609b5357d48414d97819a5b526cacc1f27762f1a6c8ccb5277630b24abcd8f0c56255a6c7c311045936362d88af69b0f1634b074d85860a30b259acae527762cd26c0c6eb0dde2f126bdc6eb0dde31026bcc5a7166d35de1cf90ce9aeb157c6b0c3051a25353e5e394bf169d34fe08095e098bf2d3c5e3894b1839270688f8a3b01a629824bfc52d0a5e28922e4cd5f181a186c631422d8b9208b44bf89c097f70fbc1f98c5e905730242998bfa8a7b073429e432990560ca2150c3a10541349629c89d484e3003c138486782ee219a466c60321751c7e03288cc8b93138c38f4353a5da17221a2c353068925561d889549a3f163c71644ad8b5a12b2379c41b0de5345e2ca8dba906f104c41b40858c260212689c023005912de25b9368911f12dc4474cfb884237f267bc4131e7115be30f856e919b1aa44664cb78b365d62656c3fb1c39204630e88108c63180c3184bcd87e224024c6cd3d0a6635723e5c63329b6) (ReplayFast.packedGroup 6 0x36ee05291cc9b670fec9ed423d884608f2589c70b162536c62878ee29b5f062c1cc89ca9b5316844d049238c4a21da420d019108236a2380c77b1246342a2e7d68316650cbe08086251e761d9c1a9847f0e01085e4039735042e173c197400982c200226c7c3b303f51c06226933286d70e841b5450f81d21364380850e91971384465458987de16220c3d5d7030e53ba088c111014a05cc0fd42bb87e60e3c15d90c0909f363c6ad432981ce207442781a3065136b608c80268567525473683db033a068c1e682b32741264e30689929b1f363c6974da987ee58ea6c7cd8f05de35c41f98d6f27a623e442e9171195d364630593909b1f355c32a8e509b0b05b46c24d8b90ba361e1ce94ae8f871f0ca1e417382e605ec0134d858eb238a2154c2a92741353e2dc960e9a2315042c987e2991f40649bd917698bb11dc9508982937715044dd4c299cda04747c4934526d64cf25e6c41100a9131e2da84c696934bb42a44b1382024af22c4c589277d237607e81448b13438455e44f78b1213dc18388dc94330df429048dd89ee2ccc2c48b270f620c4499b8a1889ef162427b82f1164e2c6457b8b390c16079a27bc58911ba2c9c58c8ae905fa13dc513433386661fe2587c409298e05d4225822a91bb2ce446e8b0f1e5a2bb246ecb3915ee2ba458c860b11b92bf6208838f062e4d7c55e4a1981f628647984afb8c1a5bda55ac5b52ac5286e89f916b09423bea4bacabb02da2bea2c4cb33164e162459b8b3912ea195450d86eb144e14c483d4a1b9436438c05e86eb15d20ff49dd88f510664efc17c8af694372ba472a8ac49433286406680cb1569286650c80d3143525d65938b3712ea2bf42888ad695fb2ce41828afc92eb0bb459c86eb0c160c1457e90e3017a2bdc4ba8a2695fb289cb188ac491bb1044729458995fa2ccc58c8b27166e2ce41f993d311f221748b88af70ace104c56b90f10b12289c46e8ae895fb2ccc58c8b27158a2cdc59c877d2c6223e4513885d22e22bdc8788d8b15ad2ab63b6922495435c14ac681be939f05940b38b768f9716c43e5414d82fa014c6aa859b139e0532541c5391489273e2fe89ce93e3105c3b69242939f014c0be89cf1aaa357c49f94fd1155273e0298d231abe05f40298d550c3211141fe830718c125164a28804932b2a0c0648c3a848b06240c882450846343a4a2c89923cd24fe30c8e30925b0e94ad748cd874a4e7a444c6191199204620889f08edf0e8c15645eb82fa0f163158994828f0aac210405380a60e84029817d028e04b4016852f2e0e526a175ccdf13e1051e02985ff02fa051c17583c50c32166c31988a9116a46e442e97230bd6489c5e38afd17d517ae30c859b0c6622d442e97410ea20e542f5475198862b4c64545eb8c32166c2e6850787de0fcc63943c59a1231a41ca83ef078a32a457c8d6a878b2514684842d10a646e4a5388888777166c2e642eb8bfe0bac180802d151218642cd83950c66173445483bb10863d9a175c40f2e820bbc54441f58d4e35aa0a3c14700a617fc0be82eb0ea21dbc54d8aa718d20f14408811b089e1e8473085df0bd606bc0fa850690230fbc2ff893f12011dbe17585ff0ede18642cd8633115622d4477885d1b222b4c8b88c728edf17fc5538c69125a0f14647475182fa014c0a382eb0bfe1d4430c859b0c6622a445588b5237220f442e97230ede29f44f883c305411dbe17a967f178e2b4c5ea475185d62a9c63487512cfe24fa3a8c3c507de17fc48042eb8bfe102c3a886190b3618cc455889105d6097e18f83a504be0d64afb92ea85d70bac3a885ff0c32166c31988a923725c8c45a885d0ede29f465c89f08edf1dbc4f884110d4e32d23b7d67f17c91d461808aa6878b59fcb95414780a617fc0be8751025a14bc016949b0b3622ac45a880710ba556c1e281471716273c1ca8b711ba60bc45da43c596c22b4c1e28b7105ee2ed20a3c12d005a14bca4d88ab100e556c2ff8811169e166c30c922716e22a840a3475182fa014c3a885ff0ede2a6e30c859b0f951dbe5538bad18d25a04a5f8ca9100e22acbad852d05fa35a23a8c5ff0ea21dbc30c859b139e2a6c31988ab100e57224e7c6190b3618cc45488430822273c1dd83f11ece2e2a4e7c41112011dbe5d68945108a34223a8c76f0ea217fc30c859b1542273c54dca3b05de2dc24e7c5ff0c32166c31988a923725c8c55088ab063e101c213862b1536273cab98e2a939f0c7c4e78cb495430c7c2088aa118c62eda550c6331156201c20383f1235a17340ad838d27492a6e18f8b4f183e273e1d293588ea32a9c5d68751114f10446dc476f828e17fc3b786190b3618cc4558807114e0bbc53e94211475229e63d942116e11dbe553875185de32a20a3c5ff0822051c30c859b0c6622d442e89f1179a2dfa0a3cce3028e2eb226ac74d2d45134e956964503050f1e39e808e80a7014c1e3862b0f6e05f4016859b0c5644f222ac7bb22790f1e029817d005a166c1e3852f0c56170483b43c7878e05f4016859b0c3217fc31988ab11de36aa1e3c30702fa00b42cd814c877f00b427a8a88829b18ac3d9913c80a705f45a483c7061650646958d330b3614b454d8053189e229c69a4053a83234ac7368189292a0f3cb3f8cf9023a17fc296862f115623bc44888a91132273c07383bf1a6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xef673f83bd0cda2edc1fe91ab0c6d10760a6862b005a18642cd85c11d120ef433683c192262eda1dec66d16c10b6e31587b3083e4f2a15cc5f52aa90916403889f029719ac639412f8eda343a05fc0bf009204bca498b18825f012405f949301db532c69a40bf809202fc0a6817d144e2c9c58c8b2f0a5e1864a048ae9060e05345138b2702fa2cbc30c86030a5e18d445787ef019618a459b8d3f291102fe076825d0c52138c2d2802d294a22ac40380bf156252cc51340bf8c065294455880711de052c20e80bf16720ae457440bf8a72529445688011156224440388a91072186430182070a1a28442a0816513be571c65b8555017e0ef41dc83c10f8e135c16d8101025e091226bc67d0e1e1c3426b874f10fd143633194a4883b31c46b982b987fe522cadb87ab0f5a02f40ad874d0dc653b20a5c14b281e375455742718a72399ca07425d8046085412e827118e2298457485390cd109c610a802304ba532c59b94d1144d09765588d7316722cc429c890881db03b412e802d0c32397c3018b3918e6166471286fb1156201c448854102ca277c2aa80bd0a19097601686190296163ca069761144d052e30c8ab11672166ca0640ed804603b457494cb18e503b601180ed2996543c51340ed8b4a0a7c1fd8603042a2ac459c8b3116b60324a0681651016202440385d31066224c45593c10aaa0ae431b8e410eae00f4434825a809301240a58c7a815f0e5c0764049829601240578c6b0c0627ea057c14b009202bc12e8270815f052c0578271829a2c120d1c11d0c52525473683cf033a068c22582710e061072194c73521ce25cc0b885e3065131ae736819d034602642258b7e93f70fc42088099017a27ea04cd49507b639b4a4e93a1013109761378b7e815f02bc1f8860302962c14671893f24360972057c62707e2052c024812d045e0474986870b015e0c0461b414b8092052c6358a9b02225a146544c6b85b231aa654c77b0056322c3b68ca898d7031c621cb7115ee532c65a49278b4e163c577414b8092109c315814b022e044418787bb18862e2c1cb9685175a1dec2cc876d232a249c8984c43884e18ac18787bb02960444b428c6b1a120e5c1d99054920318642cc83ba8f4331a43b68c428bd735543b68d028223505c1d381a50f42044212cc5fd1201052e1878301084e18ac3db85eb018e5b040a5825916c12f9e0a68b389627101ca4a82b307b25cca4c9c3f10c06264c70d84ed24910b66b42811d0c5239b40ce81a305b1045e8e993d501c2035c08b42d98ece1134986879526d509662088bb70b922ed20a5c629023a1044096822f09b214843858259015f180c208829f15a626c442988551072052c40392bd2dee02bc019805e84b326c40b28ae880bf0b6416d824900bd052e103814b02ba1fe43cf8b388093012463d8259009229b254dc14d15ed096602482591a26186465a87af87e6111212cc7af16e22a6c7998be704b12a6e3d78b71084e110465a8af7005a180454d47af985a543c65a40ed8eda3afa024c0ed009229ec2089281123d012607684110092344c30c85990bfa493c1f98cec809303b43d78b13058a1044676804919b61bc461b4b1381da109c9648b05029a17f4486885b110e3904429883908225d240168c3719aa447458995b28f5f03b45bf8603236630da37ac59900590f563dd83c4836f00fc1ea40ed836e2ac41f98427082210bc0768854836f06dc3d7841104b2247c3a683b30de909668e985df23923ccc9ea84270c560964ac687b707661bd4b01969d005648c4ad88d0e8f5f1ebc6898cad0822180430c8baf87e62eba656c619082216641dd8bb68f5f10443d78cab8c0207723d7c4112d8210bc42a8807166106de0db87ae888305f4a02886302fa0b8c1898f3b0e6211020dbc4270c561edc0db83c48f5f10443d7862b1956095430c8bb718c62b12655d41b176e2b145c583952d2d1ebe3d78d1318d718641f8860308222ebe2cc924e8f5f0fc4301862b082210bc8d9885b110e1ebc12a969129491ebea0d87af15d11bd69b094df0de92d6e14f8cac92ef180c1f8897696632edc639940f15612b8eb6085fd249d22fe997864c8777180c8e74245848a077a1bbc619081e0fcc3008395077506de0be8863280a05f41b381b706ed110630a862709b20b8c99988bf0a390cb619683110f6659ea196c32d1a5d08de209917110a621548dc8237088208d2196c32d19cd213e209873b8c1e5d3a196c32d1ae1173e9d083339b5a0512196c3011be60c3c5d782f50736213c199873b15e22cc41968ae286670ccc61391d916b50cce199839b0b9e0cb62089171065a21522e7c5cf2ccd0cce6358cab06662b4a5d7cdd108610cce42a88ef100e214c3cf83ed18d632ac5d78411053e081c8e583332b6d37ce60c8def87da37442174db18c2a36c26f6c6150a1d37467228854909f0c2c187884e87a300ec6e8415987a205626f3c00f0016071a01dcde70076286a6f3c499094a129c7744ddb9f323e1c0e98ea89baf3becb6484931ddd3746b9f8ef89b97013c2324da98602207618786548fcb33948974561829e4a32086c1c91b51017e02f87e5021911262b0856503c107fe0ff81fb014e16f211fc19f1b75045e1e685e10bbe13ec11f83d9022e20742248158813302641e64dc9814a07ea6d7c3fb1b5d) (ReplayFast.packedGroup 6 0x17f46c4924f116a0fbc42e898e88ab11546088bf1082216445df94a915a20e84b4b8c128b232b4c42a88ef1baa304a22ac4572952115222bc4571ef6143e0bc84e7a7aa038406b844b033202446c74457881205f477186150a1e0944aa3852288ab031c0be441d953a00b21dec4130c06186c2d28e392806115cb5e88ab00ba0e5c403800886db02fc63d423582b608d2197c53909cd07560bc93d510a2372205fc32f0616012405f8cb5065e2f541de8d130c025d2445491b929ba22ac01183b127de0754183841c83ab1804ba488ab1122166430d8401088a07544dd83b9063e056cb5e968f06d910762008f33058234344db8c808583474c2f28179041a0ec4200841b063e0b0415643bd809232d422a8bd4865f012465a8bd50c361ebc2d28049017e32d45ea861b0c0218cc45588ef065e05e41de94a92a16344c532841d191907560ea8b68846b0ec411a81891b9100261fd97350186086c019800883ab27fc5b140bf98f6012405f81d515ed139e0c9892e83ab16c40a681d5278610045b8860317aa186cbab8633115625ac64541d595362f5430d81d50b22139c1838d8d0f5916460ea8bd509ce0c1c2d8861b10fd139e0ea8bd501e632d422ac61b122630b20eaca9b0cda0bfc20081d50c3616442d886730c022784bab88ab08aa0c7c1d1935909ce28b2339c90914d519b633680231a26542c49386190bfa056c31988a9115622b444c8891100219cc38789bb15e91c3e2fe818d14d247a43c3946c8ce726ec5e9466d83aa186c5368c2d1966007c65a4591943a2bcc56c801f15e911566448c2112c2321a0eacbd3159228fc5e8870f177103ae080840108360c7c37986671cd60ae43b9857b2b424ac436f8820817f012405f8a9b01d611542c881d50b222f4ca658b3c8b231024771815b1b1a16442e4c61b0bfa1f2a2c8cbd313d218041f982598ea623cc2228893276103ae0758bcb15d621a42d88c9113c222ac44888ef04b20cbe92b8b6484b332442048ee302b60ef43a986fb124a3df2075c0eb02fa21a40a68aef15e62bd4576861906c503ae12c80eb08aa2f5419781d58c3607543d78b6e88ab2b2457a861b0f5d0cbe2038ee302ea056c30a8d8d17aa186c209836b18c6329c2fe832f280503ae5758bcb1922278445588ef04b203aca65875316ca497c30a88fa84b30ef422a861b0826164461683ef04b116465798af50b922b6222acbd315922f445dc86010b210ef65e5861b07790f161f782558bfa4b0a05fc049017e0954011862b0f6e0f1212ac2551b1a1c7431584d90f6e0f14846855f0b8e4b8c24186d32b3a41d484a87310d3611b4339909a877b3244611844484ab21a40a68ac9143a2b643938aec817f0c4c3158d13017e008c22a40bf8abe249a024c0bf0092095464994bb2bb232a212ac049017e0954a498c9284ab02fc63d866d04aa02fc1de44e792162dba1deca9b15ee1cd449383bd236e29b4493897d1a2622ac2008b7109ce25ae18f83a326b232d2273c8a9113218642738c8a877b0ef439a8a4f154e17d45168e251156201c33543bd8e6a0ef44b5897d8c6e14e45b68e25194925ae455880716e2503c616473594da008c4b58cb30e6a30b24b5c401086a2dc2485cb6d045a2d42484ccb118561cd45b7486995d6014c646425584aa524c3364255817e19b463d8a9b15ee18ac4348255077a0c1c2cd861910ff2dc4536940d18590ef61b383bd195121a6200843518851eb650e8ab7281a2b62336c0bf0092324a05fc0bf29261eb205fc869004619b405f8d132bb21dec43f48e98f663b6243fc02b0eda330a434c869017e29f22b5c6030ad521a633680bf0f5a52ec43488e9005a2dfc43f853919d523a6336862b0f6625aa43fc619281230da434c30d0f591f1e06580c918611eb605f804919991d5e5be8b53003e2dea39ac53913111c3e2d8822c8cdb02fc3368b0519da532c5bf470d96fa503461a466d817e2c1402480bf199a17d40a64663a55a005cad245f58c52101445286752bc115ae29c88e889cf15040c8876d0ad50f065158dd5146d02fe02480bf0782524c08881170c562e5467c86032d0a39b416c94190ef634ac69185990eda0c3c3dd8d33232a14b40f8862f162622ac62788311b650f0605f80490c56139c1e045558eda2a221e0c3c10626008c2038d1317860c7ca0b83a708e24e921e0ca9306060f04627940f100e22ac3019749005a24c429a89e71a3514362d2940c878318ac1e084e7883e4f74220c30d0f650f065ca8f33152634d4691852f27ca139c6898c4e85b7309467840bf809202fc16d9493163205340638b9485b702fc02482db16320b6c5ca814d0b4a0f040118440878334d41e08d33283203cc4898c4e8783180454985392eb608b44558c4f1122542c689815b13750b6e16d84010c562b145138b390b4a0f0412a84d7886a27521e0c60107822c9c20ec52f09cd0f063a991b70c2a2ba4a63973b02b64f621dec41f07465aa4a0842e7946e28e46ea8a2a85b70b6c1738307029a100431583bd0c32095421a897d14750ef620f890b07822d82173c2db060e0534200841f041e10742d2843514762edc5b085fd07820ff41de87530ba64adc29a88ed11e62e7441c8893223a56cc2a9810105ce1c2c38b8451257a53cc166841527722e2c2f286f2886b18545fe84350455)) (q (ReplayFast.packedGroup 6 0x1e7c075c3fd0de203ca070c3110046035c45588ef1b29035e2ff89310a5e5c9c72d405f86da017c06180091aea0c2c27186550bfe1bfc3158a591e1d017e061800906da012402f80d7060a317a06bc02318bd017e061800909c605041d8836d009211549ea805f017a307c06b8a3d057e292206bd3e5178d00260618009062203ac1b681ab01ae008c30d8c611226357a06bcf330bfa035c2d2861b2e5228d206bc0230c36033caa18813100e097459840cf845628e2004c0c306160022048c8ab100e22a48dc83fb046a086a02fcf7b02f24f5406b80e10896066404881fa801303ac0d580c306da01240a580092da6008c552861b2a861f5c4dc88130a06201c5124009818606ac075804906da052c0e485fd0012094c5574009937228ec2d289b90046106430d942f0c665af40808109021622ac4578887122e298488e88070fa60fec54f97350436002429986c7019e058402f83cb0e561f3437286e90ca108ae4898a2a8297008c31591d31e66178c9ea9537298a4bb495887b30eba574a075c1ab01d605f40618245278616942fe861b0c6622ac477822b02962ce492b8ac48297186c2fe86331156201c0a5889f04bb244c5b0414b82962eda122c36d0b4a09140be8625278604b412e81011e7644743b392b108fa0d4c38d86df07822cdc562893500b90f06300862b2eae00042e387b30daa463c8b98e8723161bcc3928d0c848b16940be93c30c3617f431988ab176e2ce4182824484bb10642fe942e81d7030c1b680eb02fa008c1b684190c36189426c927d11765bfc2d296bd285e18cc0c48101115644743b3880700022ac451384e72966199c51d86150af503ae2fe817d04ba008c20c861b0a461694a1786332d7a04044558189223a23bc0008ab10782083430a80ea8a47148cb9440eb81d6139a291c9b91af1139e5398a268357030c02481ab0616139c606450f98161acc22244e79e66307c0118b4f07fe2f1ca878314883b2d2c1168a2881a303445a542719836292c5e28271169906ae0618049061a06aa18ad727088906ae0d58ad72e8605f49e18b4e857f0a7c46c8dd48357008c5e385a5183e30741168a4c81e723b447a87f910660c54a9f82be818703cc01680c306da01240d5841d00a6305430d841109ce2eb44c98d6a89cf52a463484110bfe0fbc469405380a62cba20ec0f31a5506ae079802d018601246028d1d0c3606ac5cf83f112da079a0d5c14929522fec2228d528293053459040f381e605241b680c3006606ac20e822b0b4a186c2ff8633116a217456984e707e22d82273c5ff258510760be845502fa3dec28785ff0dfe5a2c0f341ab81e605241b680c303565b4c63a81e78b4a4b0a0d5c17d08aa05f40bc84190c363dec5fd85fd1cf6079c44193d50b1a112c2e6809103560e340fd41e7888a2a8a0a4c0c306da03cc01981492d42348c11585a50c3618cc455880711a90526b50817d0292079c37f841d08ab52a4689441d82f2186c7bd84e7077b244c52a41e7ad42186c2d284452e520ff454594a918890526b50817d08323dec2d29729285e2a4408091d327aa052422540f380920db4061859101e6307a0a4c47f267903ceb5281e68187030c079803306da107422a802d08320ef40a485a523d50ef64f98bab1b720ef41808c6688ab186c3158f33134217f431988b510ba2b4c49e441d818634aa18ec61504a203a44a140c381e600cc1b68049063a030c11585a50832186c571431d86da03cc30d831d1e6638e445588ef1a6a495c5ca431d8bfa106431587b70b4a50bc080911d1c6d0b36058802681e700cc1b6804901e508ae1848d1281e717f4079841103bb077460f40c39e66169411580c304a21e8c29186f906ad08ae26c86250c2a1024106862b2ae608ac2fc947f0f6e151438b908d06ae0b344a385c681e72fdc0798b4307fe4ff422240f39e662fdc56689f927fa11141fe80f31775082e0a68b2a82d7053456841498c02241a06ac63529722a0a068cb3b1baa2d32061c4091b61029eb4e8ffa80bf1d3c2a1876b063a082a019c36d083a012422a803300be1694695861b08320eec5d6405d8c06106430d96bd285e18cc02e8109115623bc061405f86da00cc024841d08aa017c2d284190c360eec8f88bb680bf186c02f8d311cbe2e4202fc5a50c561ef41b684190c3604b45ca86032d7a50bc319818900ba040408488ab01aa05f46a7805d0c36180c31988ab01a205f40e4880700be0524adb8d3480bf017c3018633115e21f445588ef100e495c4e48d21014e1f0c55f40d5825a44740688533210503464778d19137a030e45080d4814f03440b5821880bf14b452e403380923054024836d083a11540538c1d0b4a104431587bd006605f402f83f1085e216c44386370a5a20ac2dc908c80bf2d1c61c8b4c80671044336860307e226c4217885310aa216c41c880711de221cb7b86370a6604b41808033082252340b08bc518020a7c06195b30e16017a336ccab1699029e5a18bf70cda16945fa860307fe111495b875312be174c479853311262fb42a985b9014e1144ab1466d9686532c566459180922fe222ac30108a9115e31293e088ab115431584570f7a19b42c893d51e6602f432a909b0ce6359c6328af91aa119ce4a68c671292354a2c8c5a50832186c2c8466d8c36311c4898d288b23) (q (ReplayFast.packedGroup 6 0x344004859901e60cac06880bf0832082c30180090abe038431594a52d7a22ac45a8189100e23bc42e970f15a6056c0ff826481e7085419580d10012186407941ff876207fa105c21506560344004861900920bf42d2820b07f650342228a4a84170cac068804904150bf6301832b01a2002430c855f017e038420c82fd063e0e9c1aa83d50dea5294b5e88ab116a0624403885d2e1e2b4c0ad82ab080223fa1eac4032a790d5630185a51a3e5ca445593ef14bd0bf620c86030abe0bf437a94a52d7a22ac0c988ef24ae2a1a17ec6030b325ca2173c4190b4a5ca4b5e819314a509d620483b304ea077600182ac81a3489c17380e101a205e420483b305fa2fac91382e706aa103c2fe81dc878b22d442e95fe84eb0ecc204831f217a051c13a955f004d0d56173922705e60d545fb43bd840a07ec2c696d884cb099469a42e785ee0b9a1ddcc65129a319a1bbca9918c10c56a468c4085fb0c7cb478cfa85cf169417341d5874e0752173c2e705e60f1430d85fd0c6622ac4778d331baa34d2173c61b05e6313c0a5cc730a0e111208fc4130c3616941dd40d1a44e03445e380d116c2254c63980d1a44e0b9c5a782e70b4a489c06882fd023e052c72a94fd11563624606861709b24ed20a5c11f05f20bf4173922706a9047e17e83fb0296489c18a40d1a44e052c2d282e705fa293472a80d12e563074606811f180614cc4af40d18bfa18cc90c80d086ab4ff41aa42fd85ce489c60f42e785ce0bf430d814b06ee033a173c5a50bfa186c31988b510ba22ac477814b129e0ddc17382f913ca2e4a1bbc94f0b4a17f40a58ab105f234d41fd92c2829704b42d283bd06ee186ca0685fd0c6622ac5db875302950dde1bb83bda44e2d3c913820b2a1e307a105c5fd077a23dc3ea820a877b2cec92b8bc4864f0d6c001832686ef186c079435592262eea068d25701a10d1e6cb96bb17790c9e18f827502e6051e109814685570ef4548425986aa0d1a0b5c0cb13290386070832b00a60bbc0b5422b80563f8c2b2906682d70384011832b00a618ac0b595730456477c31585c10b4a37d2115c0e11a26030c115416b81c20cac176805281870384195805305e20384203832b00a60a9c061862b0f660bb412c816b1a26008cab983771c2a108212cc62b0656014c06180e10f660bb420382a702d6344c30c95731c2a10845fc8c1f106e318a0b5c32b00a60bbc070c16b02fa030cb95814d135616940708b190c6622d442e892915ad05ae0b580c315ae186c59c891315d105ae2d8816b0c360964482816b04b2278445588ef0c020384132c661189d09660b585c901c234d20b5c0c301c205ac788815b04ca0aac1f9860104b208620b5c16b04c90aae0618bf884cb030c60f4219abda2f1a105cb4f149a4ffc5e3416b8186255a070c0e106560bec0294149882e2c32070c0c3064e05f40a689ab02d61864ba488ab116a23bc42e820b043203840a489e515ce193456f4219864e0534061816b0656014c30c8265164e0be44bf420b959e2b549dd8ac682d705340be816b1642082c5708b2d0c36261a089c22b165d036e301940b043102ee155811309ba036c05d43c181fe4e7a08fc11f22390dde0e0921104550c9e31583270b821694500908c864f0cac029862b05ca171cb8a87b3211909f6b1788aa84cb0534574814d164e111c5f3425f8922457212ed1a122c6159480a42538c521d9a122c0432d8508d613095828457157c3bd929f0055086e13e835a8357404488d81cd1f99058636586d104c9052e4778bb72e762d820a0c5870b05030e195922700a5017e29688be80a7030c029800906da01240a0816106222b5c0a5805e82c30e8c20d84010c56562a0a5d1b92a7a289a0a4cb351645050606180090abe01240e08ad70abe18ac2e085a51fca064c586410ba9ba064c8dc88a925ee5d242e5862d13e104262008a16818700241b68049018605342cd85fd127e22ac4488c1f0c32255c22289bb07fa056ca858bc680a70db400480530212042c2d285fd0c3218cc45a885d15a60c0c574410b96320426004836d0092030c084814d0bfa24fc45588b5100e224442e810b236e101cae48b4d06ee097c5a0410b82122b4c20888888213030c0a68bf70212186444f91b7168504265dd83fd0c321112075c3a1209103863158b1515ba2c5c3008dd511ee221c193863281871064a4f8091a372017e4548d1e80a700242af862b07a90026029800901860c440164053818635841b680490186002460a84190412100402f84e300a60ec432a809118ca359c14f879f1caa2ea40bc93d5017a03aa048cc690a5a55aa029c4e300a5017e024836d0186002460a80e11aaa31a408484190c36017c5d486030122180c1298aa680bf106430d805f0c0626e455380918122396a070c04906da030c00480e1182904269e1802c81c30524634805f0c0603841d18b2f10f23422070c3fb0832180c30d8b2f0b6218ccb5e975711560624684880708360c7c1c0866704361aec98e84ae80bf00b49e18bac8013030c004805f06220382079cc731cbe2d82070c04906da038407980230bfe1bfc53080230bfe1bfc30d80cf088652fa079c02306da012407085ff0dfe29841b685ff0092038437f84e302824f5405e802302f2106410483b108020a7c07940eb81d64eea079cab11b56) (ReplayFast.packedGroup 6 0x100c30d850f00322eda287c0cf12261c32281c45501ba033c51d83fb149a186c279844514f513ce2fe816d04f913c6668801f19a50f4e1e98bd889cf25a45c242718bfa05b4b25827d04e113763ab8a2e895f379c0fd427d8c3609f4319445b84ca2eda22ac30b0009112e5d58e8d17110f56aeb8cc287a72d14b258c00878b053c0e3409587f21112002c005189e169404a414b88a6312204ac005012a0374067862b2d420f5438489d92112052c2dc83d30c3618cc4558881112223bc9dd8d190a4e0f121e9cbf707a62fb20a5c00507aa0254b5080dd029618cc45588ef16a90f56002809501ba033c5f78cc70c360fd42228d2087a74eec47a888511ee221c37883d2878b332c22987590e12154c2ed84f309e20adc3db9153257643ca16dc70913b246920a5c6190c362fc208fc6f112b9001608f8005012a033c0a582db0bfe104c30d85a5019e4b1c86c42db819e4b1c30d84451869052e29e8c310bfa0ef208fc00501af03745e3400581ae047c2ff8005019e0b6c3938a7c81af033c06e811f000a2f944bd885b110e035a046c1ad2399001608f80050bfe0f12002c12d023e052c2af80dd0392033c5f28c1f27762be447b88f9110e21741ba844b0e1202943a983d51fda3b4c04687dd0009112e0d682f517910f56293974a87a7149c2ff8453137e175427843bd8826186c1ea411f823e0ef216dc5a505b50ef604a80dd18190b96464965a83cf18640f342db87de104c1de41e78b3243620d2c6ed1abd052e06e83ef012a033c0a585fd03cd052eb9596a50b4a18cc45588ef183e4eecb51875b17b5025606780dd012a4ff471c88ab11de245204ac09501ba2f1c30d814a812b025408fc61b05b6279204ac09501ba033c52681a5023e14d460f8753123e300c1728cde834b0fbc0168d1f115622d4477885d08620e7495b8be2823f24c445a81a517c9025604a811e863b1d6c99092730ab90256a4283d31d2e05c4b3580e92742173c04a831c888f033c6ea87ab0eb62f82221cd352c963332219c4191925093e297824e87ab0e7422d419f833e009a0f4cd391caa352208fc5a5023e17f406780dd03d10d568bb95391b65047e08f83548497033c61b411f823e092a1dec61b21b1092e30d8e39077a104c12543c58c36396c20983c486ab03741ea8354880703745a741e9a7fa18cc455880703d10f5606e8265169d0ef60678b7e86ab033c5f24315830a08449914263962233c2127c6bd0c69089e4e08aa4833b2d845da801f176d0566a498b9482731d648c140f3801e05dc44a8226810f59ac043819d12560f32043c4250d6e13ec0b880870bd2056206ec315077a037407994bb2a9e2a3a079c3bd062a00b430c858f244e0124aec8139049e4c8400c88f30a5e1f440798d02849f18646af8d0f0a5e03cc47293c48273163c558824f151103761de831501ba033c9638355005a50540d394132a9e506c08083cf081a0124a7c85e107aa10bc42a885911de1fbc1318139264231cc0668d5e84c7098cb7a43d587aa2ac21aad2270b1e18642fe95d906a90f56536965315110d56ba08354877b0b1406e438f912242b21aac0cf258e493a18ac1a301b90996b1988071156169438a87e2834b21744bd40f38eb2099206ec0f3034a0c542fe80cf05fa202c40387ef1156347c1aa83f701ba00b4a5d93891526313c08080c90ad604e42198d330a6a01f4b278d1a81bb033c17e88071156347c1aa802d297603721aacccd2976338a18ac1a501e6489c0249633100e21540b683f1062a24344cd8c2c862b32e44d842fdac6629f4a568c36834b57640d282fd29762e5217ec629034a2eb45ca8d1f083e22a427d889903120ae4a3641a58c5247249138049034a175c2ec8b6117162bf45b841a5a44e01240d283ed05cf10bc16dc82710b506962088b7081e7489c02480f32c66201c42a88ab05b20b6c68f80490bfa0bf417391c9034a185c319858d1b750bf6a0d804906ea1d42173c37519062b4c61e40f3a926489cb42967f01e62eb216dd49305b65a1469542db819e348c6278c8f19990ae63b68b8a81e703cc736818916c22e2c5ca8b71071e2af49cc8852855714e42a6426587260b5a127c3931559039618b80e4843334d469581ff8b1e1e72072c39310810276072809d028907566f39731245a03f203bc3fd00ed03ce913804881a329844dc8c70819f0cac068804901c2002430c80f3019e075479985fd0b4a18cc45588ef1b2a143a0eacb3b12262d32067c32b01a200242fe8599019e07fc19580d1017e106407980090c32038431996bd115622d40c988ef10ba08640bc8e9703aa0b6c569831484330864569826484332d7ca468b56819f0cac06880090abe17f437a832b01c2034405f800903fe08641d3831f01e618643199729116a033c155885d26c22b4c3a68dd914bd07fe19580d100121664127832b01c217f406880bf083203cc00486190abe18ac31996bd115606240c9889103fe056c0bc82b90c56100476c83110f650ae64dd8b88849f0cac2fe80d10012093c2af86f4849f0cac07083b101a202fc20c80f3001218642af862b285e5ca4b5e8101019e06240bc91d312aa0ef412785bc843317f420c86192d7a18ccb9482e7032622d462c8a7e81e70cac0688009009203cc2d294a5115623bc10c8c1e841717dc15c40f38656)))) (q (q (ReplayFast.packedGroup 6 0x2614256885f073e0f2c2d9833f0a861dc43cb40bf80be001405f80e11a3e22ac4778c1f1e66495c5a740bf80be017400286190a722f9468f858f0a8222ac19d8891169e13c44c28ad68123267c5a7405f80465cac02e8539000a5a9406a88af0fa6017c0708c0d183e58c44eb8b4f0e16474c9ea85df0bc651fa02fcbe5181a243c60f405d949a001600280bf001201740488e1e80bb2abc00280bf0012140c05f800901c2245c2c7805f156201742788a3a80bf00242fe80bf0832163cb5e81931512245c07080cf0c362a94558805f00ba2a4c1608a3a800b0014291850d196614e41b6861b0bfa149c1998d1300322bdc2d3913519160ea41cf904686670db429c861b0bfa18d445588072c662dc48db836d00320ccc57b450f842604aa002c5230a1e17f4b948d79000a163c689450f8a1e148e53e8ab10eca344c00c87f5144d143630d850d0a4632d41b68ca1121e32ca293c36d0c3609c44d68c928a4724cc6ae850f8bfa26e2286c023154e2ac43b28a7c8a07387c29c91b911524bda279cded1d2d05de0bb801889e346dc00c417d82a6060a011c17d00460062273c7651a2513768fd802a89af4f0c11b433b8bde58ca0bbc33b02e2219c0bb801502dd0cee4b9833b07b2102c1128965045105de314817702e2219c171870288af5a9c62244558c322cba079d4151352069c07942b985722eb2223d7192b3101ae03581be82d705ac27344458a8216643f1443582ca25d2219c76d19f106761959493061e157c019819c883b030c67643338c3226942fe8759264e58a211bc033046e186c199817d029a038457f809516590cce01980e1029a2c14019814d05671d9459c41e787da079a11bc033029a2b5c019817d029a59fc089419d8c5659fc3dd83b70d2a4a7ca6b40d986da592c65a40d79926105467c403380320bbc00c8305066603640ce812d00660acc1b680d70012333430d8ceb135e08dc67640d781b208bc3019749116a217420e843280670ccc00c82b301ae1114019843519be2fe2222c0d717c910d6159801901ae03644808bf88567099406c40e38566038c04c443392a634d220ec0d907e2337c217433386120062145cbe505161864004428b97f2307c66f8dc681b3006418480d881cf52c48ea93e681b3006418280d881bf151c50640d981be0064073840b044a05c44b9828b01b20cca06fcb95176a10cc06f8e07176d037e00c8b4f05b20474b3f968505661074071852d0f2a037a219cb7f086610d40048bb70b1e47c221ac2ef003110ce00c80d7169d037e00c80d7065210742ff8bad0c322e742cb862f116a217406f441d80320ca45d2431d8c0e0c720b5c12d02d5017e305805e8807181c4dd438f8c0e4e5213ac17904e90afe30495c48557101426b403b8b1a00ea154d71519e509c620984328497101421a422d8232115a0ffc36d18f1067615880188187072406140538656014a004c32b001102fe19580be81b30364154414d8392053202bc48b00ad066610787f6829708444d340df972a0fb4b2d8b8a81af0bbc024401f8c36007a068d0092131006600c80d70c36092c04a8c72800b037c06b80190bfa001417980d081bf037c06787090296006400293c30c561d6432a87b306ee46920a5c0190495037e00c824b04ca00645b040dd87ee13ca068c0d11859035e06b8019800a0c3400c407780ee07fc0b68a3a80ef099451c40198032186c48980cf0e120064002814b00ee03742dc88c30bfa33a44dc82f306d9037600c8077000a17f422a802d0b1e5ca406e82f3196103760678005033a006403b8455005a163c2fe972919da1c2406e865505e6327c3ac86ef212d037629c858f080a1854114815b071d01de0678709033a052c22a80050b4a4a0403b85b901ba195452c918c81bb101430a966b242e08a406f8171004e06649b3407788aa033c53d8019000a0674202862b005a3a344748a86803300140ce8405029617f422a80dd019e1c2411683fd0ea6111c47b888700ee09c415585a5003200b42dc9088803318640ff801902b614bc5fe861518110aae06e800508aa067411680cf0ea617f40a582710e1214e415585b90b4a45ba155c02d0b4a18641554271880a29244db8a45242e0bcc05e82bf147d01de2fe8be1148214e44db8077278a2f6c38586192b662f72116c0dd183d067622a82710c3608b4201826504e2186c0ce822c8807033c28684dc84e3052c22a80dd019e100c22283f5083a1694138441d969a169420e444597c62f84a688b3e880717f45258a29148216940b681ff063a02ac55384512ac908b622a822d07a7099451d422d819e29f20a5c5fd000a03740678445029608b42d28c030c365ca471c88ab11de57b417d8c98845b1c2431585a5045a186c2788759080508b6600822d17fd052e22285fd019e168c29a87090296186c31788ab11de57b4676875920fd052e06784450a6a00141e980dd17ca1d64281815b17fa5dec30a80bd0296175460f93f51819052e2d185fd0c5e0064455814b1815140e2d18c1f136a00621c7c5fd0c320e3c504444588aa169400283d301ba033c5268a7d0c36140cb7a84448a07101410680010c2a08a40ad8ab10e2207fc26c853f25522a9a222c0191561100e3d990a487a7169406e80cf0a06100c9eb83d30c3650342228b9a8807140c2fe85350cb2) (ReplayFast.packedGroup 6 0x1c004800514fa2dfc5828c37029a503c40388ab0e3238947208ce32b66335200fc053003d017606d8018803f0024003800514fa2dfc66688fd244e2f9200cc0070012001453e8b7f19d614e467694d10cd230dc5828d130c32014c66688fd12ee2f9420795271985001e2d280070032001400f860300ba508440388ab0c66185c22780d4803f001c00c8009169e05640048bb7003e2e2c20780e680bb00640038033000a2b5c0ce89eb165d001e00f80190c3600cc096800505a6017430183f704fa18cc0b1816902be22ac49a8149100e50bcb5e80070439017600282ef0c3600cc0048ac517162d841c8818b07ea33dc17c8b94804717047cc401f80be0fdc3018019000a111400f816304fa035417c891d03ea042a00fc033165e037448e8ad68033024400c8009000a1f8402f801f088a00b401196330c36201c40788ab11f218dc03b85350c62585434b401f80be012402e801f0885024602f8091088a0122048c05f000a111401680232c66186c40788f900ee481c06a4077a6422ce202fc009176e1fd43b280491589008e3018633032e22aa00fc3ed0bfa186403b840f0d39006600496d3029a001401180190092186431988b510ba017c06c837500ee0bc400f4077801211145c5401f80120534011804900ee5b4c30c86331156201c06c8091003e549c0024091882623f44d68bb480bf00240a6802300bb0064029c2ed0009007e0488c0c8013014c2d3805d00be007c0048053018605341378be5258e095202fc01f09ae002402980c31999007e04a80530012030c5f2801f0c36001402982f10012030c61b891319d9007e02f800900a6030c05d814d17ca33ac00f91b7186d02ee0048053018629f204ec4d92551017e004841d00a500260028053029a0024aa9809d01aa014a004c0bb013a014c002800913d60352004c0530b4a02ec04e800907da0e6c21385fd0fea35ac60f861900be17342078d0e8177002402980bb0fea2ac205dc1c9017634946bc40bb8736374c3fa8d72813b0024029861b07360fb40d0942a80bb0174029405f80a6166c2af814d0392001431580bb023608f43dc809d0b7d002602987f5001234d417d8004801300241798004801300246998539046500260048ab080a7014c02f8ad7012b489c002405f80a6186c0708b05012a2ce2029c0bf000a00640908053236e3032029c0bf0092186400280190242014c2ff852f0c6a22ac477805f17f2307c93782f1183902fe27880be8217086466640bf80a617f405f80db800a0bc400c40bf817e104c024861901b6042c0c9858f2d79042e6878d0306c6343206dc0bf0826001400c840b041a036c085817923be0e9c0ee410b99d6336c2b38cec81b7104c0f38048817f006400282f10092186400c840b000a017c4e98d231a6634d431a86eb121e22a44558ccd237223bc0bc94dd24be234467c405f85da0062029c0530066038458284d70066001459c82b316322cbc70389eb15ad014e51380050032014c176800500320484153840b0092083453e8ab11526017c0bc8dd907ca000ca844053800a006417680530009017e0028a7d149a10840858a8880a7289c54980190bfa0fb409083bd1499012600c80331a250016002805300bd001606d8053000a02fc02440db80a600140bb8af680a7001402480db0fea014a06dc0db046e04b4029814d03920014024832b08b6107c30a8405242e2ff4452866281b7014c00280491a6a036c4e88810846f00141278237292600141e98048849f014c0028049046e2edca10880710aa204469a423780a60534002826f1561036e69a84110bfa0b02029c23701b6014c56280052c96012211bc0050092036c00c803309cd036e02980db158a0014132804881b7001402480190066036c1f684111a26186417340db80320bfc69a4023ada608dc0118ac5164e289c22a824e81b3186411b8b952dd205b42c780da80a70014024805301b213c43b29321165e23e4155885d16322b4c8db8ae881b3014c0028049046e008c3b2802c80a7014c00282c51671014e11b8023005a18642fe80050092014c1f6841111a5014e3148d35083e578427d812316720f344b98018800b014c002803301b1014e029836d000a00cc57b80bf8fea32d2029c0bf000a00cc02982510516186c44f428b8066592c5824251817e1064002803300a60a2c12887f516fd094611b84d704a21b8c3fa86011c363332145c601083208dc0198ac509ae094458c86e31c3502fe14580050066014c3f880be85170a2c5db42c187da2712145c0050066014c00480bf19da186c17581a18d32216a05fc0331671002626b8d34800b00240028053017e2b5c3fa8be4800b02fc00480191a2600142cc8765060e0a2a06cc053034103563fa8c1e817f002460f405da36e0532004c05d0012017e06c8b708013017c02e85fd1c3e5ca440988070b1e00242c78d1300320bf4b73405f80ba28ec4a98ab080bb017445d836d196a1d943fa8d1300322bda02ec05d156213c40298a270fea29f202ec023005a5bfc02e8a6d156200643b28d1f0b1e10642058a7d11565af40bc88ef03262a24160835d09aa2a4a02ec14d164e2bdc4998a26800b001460e80bf1a260064004805f09c601740028bd517ca2f1c56b85390b4e18dc45687d1100222bc3e988ab112220f40b383f50eb2)) (q (ReplayFast.packedGroup 6 0x33841cb860f12f23a02073c05f0336338a02fc23d00be06a407341dd8b764e720d4d0f125f25d040d49201043906a60f38bb681cf017c97c80e680bf064c0d481dd073a017c80c8841112e0f0c6c5405f873a2d3c2098d8710a6215c42187d120462e2c2c987590f36017c3608b9d014a0eb42dd8205099e08fca2641dd83262dfc5f284130c3a57fc42988552372201ca7081010c125cd405e80a5028906a60ee8233035107760d481ff047206a61878cea832700140c98d65032635ac0d48193033643c497c89371bdd066e1ce81dd1756304c0cd926483bb0e745d691f911f221749328c14832700140fa8d7103ea06a40c992f904322eda0c9c1a91a2207d40ee81a916be2d34384844b0326239c42e88c705de2dba0c9c7590b260e7402f935d0f362e6c3b486c10b760eb40c941f583ea08f2127c005176108f6002832c83eb06a40ff81f5035208e60298b4e83bb06a40ee8d6b000a35945d6839d23f223e442e926511e620fc60a92f91b0a342211bc6c1134507760ee81a9046734445db421da5f208660728d0e83bb06a40ee81ffa3f223cc449901883eb4be40f3c0af171507765b08309176906a667681a90e3a1ed43849516835306a41808c3283530c2461b41a1994e2604641419d8eb21d4c5f141978c3e4e9a0c3c187032500c60188e848327288489191250f1a46720c3c74d1166448c8c48793224d05e69e78c5682d342240b4909082ef1bbc5f741698f1200aa0afc0051a8d00ee1e8803b02be286c24e914682bf12a4b7e4159800a1c243f2414d800a29dc554838f150904e605d81218c26043e00393530059037663b8c7f071e326205dc0050e1233943db90a4810f0fb41724007800e489c04393ed000e09d405d40d58b2602fe05f95ec810f001c17980dd000e0354043810f17ca33b408dc4132a95035606e80d5021e29f46768a7919b5043e06e8ccc81ab001c17880d502171ed49e440e7821633b206ec0dd05e6001a070c55f1171037606e82f7000d03763ac87b52c8d035606a80dd0abe001438040dd800e037420296191db1037602e803301b70e74a804055800a31ba003c00700aa4fb463d805527da001c06d80e114fa14449f680e723c2056c87180bd080a4fb476c87b119d6164c3a9860708060dbc4498c3711e646dc3d386eb19b5036e02a93ed000e036c97c80e101ba042e0578cc281c3001c02a93ed19d9037602a800701b9036e070805527da001c06d80e797ca54f440a889d07a9038602a800701b60374070805527da001c5f292c70011038602a8007236a02f413b81a9236e4fb45f284110c3a041ca9e89030db2205c1c687ef026e01f410185bb19b614ac66a40dda7da333206dc05527da001c53e40d98b2602fca4640c38b2602fe939840280ab0014003805503fe033c533405580aa00140614055800e015405f840508823b6205fc00701b2001400380bf1076006206cc0050dce03560028ce6819f001441d40bf800a332400283f314ee00245ef405580aa02ee002883b148e27fc5424055800a32fc4ff8bde800f001c06780bf0eb60cac30380bb0a224be499088f30fa20354ba0805481ab31f44ee82d6817702fc05d8607179902ee00380bb019f001400380c38abe576438040bf800e0b140038ab100664be42af877b1a1e357c3b6832b010a35342958709027102ee97c855f0ef614440874077800a3a3a019c0051ae1001e003803319be37ba02fc59d2acd014e3038de88067017c02993370065017e5fc8c930abe2f0c0198053000e017c549832b13b209c42a0861d0c26041c1d68a812792181c104879f0e7a4c8447688f323722134449823909a20624284845100ed017e003805f00a700cc02e80050656001c1838ce501762f3c5238bc1053e4ef4603861500a62ff205dc005000e0c1c2af80190e020fe420d83ab017623b499040bb800a1874104879f237220e400f95d1020e08e40c482670ff20a7c6374095800a589203bc55b2686154a02ec0051a5d00ce019807700ba001a048c6ed0dd6311203bc033000e0c4c02fc6130816014c114405da3c2014e0ad805280670014019869314cd00ce00280070d2600ca029c5410b261c42024c593080500ce00283f9151a1504990859311ea1c44419815b2ef62ff405e861505fe355c9df8a5a800f001c65a401f800a32ba003c00715620fb41ce8c1f08225114a9e4019800a2aaa004c61d1cf5001e002820d000e185469a8405242e2ff40b880ef156235c460f8cb5020e00243d88ed9030e343a004c005183e32d40838d710abe061c68781a926ce16ec00084d90c4217e45a4947e800f00140038d35266e35c2003c0091562307c6398cb51abe35cc30e80cd000d002655882ff000a102c1958d2d1a62348480280850a62346486489d90e12114c8a140078a621afa002c005244e001c00280cf05e2002400380cf01c20014176862b0066012430c87b91c2a385c8ef8019149a30745fc883712ed006600380cf01c20014176862b006600643dc8e151c2e477c00486010092007c41b88fd15124334a6e401f800e03840248033019e00141768a931a660cbc67c40098032180400380e10092186400280cf05da00245a78b9508262eba00cc019000e038401980cf000a0bb45588c1f11fa34d200cc009176d001e00382f50009001e00f805d0032) (q (ReplayFast.packedGroup 6 0x29410241eb83d607c40f783591e1a48dc8a784a30916466425c916483ff5a14a49871d03fd038e2198d2a816f095405b826526ea2e740718999163d099612a826504ce2e744cc82d9163d099e13280b70132315c14f967f19fe095420880c71a9a335437682ba84cb315ca49871d02f209945ce87b5279202da132cd3d2cfe33fc12a80b70132034c1cb858884ab524c68d40b7816e489c13241a98dda0ff420783cc816f09dcb3f832f082a06a415980b705fa0ca412a829f0dda0aec1338117018e0b5c5c7826e865309dc0d482b3016e0bf41f9967f065e105487391b7065217ec13782d70dd60f361ca93908353524c13b860f2cfe0cbc20a82fd06025d3c12a4099a92602648788af70352042c1e642198432191a1e6ce6d031243c41bb8b7082171c7408543c987e25dda1bbc3f11c0906a68788c928133038c16c949321e21c746508c2d0132077464d40998132038c16c848308a643240d4435388265494a714327863e0c9c9cf43398202096200fc01f06720bec1e643398672007a19ec33d00310af61fd883505790ce617c801885df0bcc00f80cd819a0bcc65a425989b2188492583530a4107b6308899d2955033617982ff185a033417786ed05fe0c341e44157a9f2259c03a865a819b0c2c1798a6d05de1bb417f830d05e6055c32a81ed21c603320f6c15705e60bfc18582ef086e10ec186865503da001409080fa83db1bb470081c903da03ecb8291e10c2653ec02380b303061d4c7018259212d07b6a6886ed21c637ac5b340cda9a22d9c29880cd1ea905863328a23140d055e177830b05fe0bcc1bb815728a64c4c32d94bd00ea0e2a0abc30b0c2213649528621087610f421b82ff061a0bcc0ab83e50f461e94001816103da196c259850924664b9ca3f835b0ac60ce463d41ed8006551c9588da5277249c414e41578c22260c26c86210bf207b4aa392ed266615246a0815707d107b626c92a50c22196ca5e80750966142491981ed250a09021c5c20f0a1d0dde37695ed11ea1f4c4b18c9a86db18449dc42ef861a0bcc65942a3938203245d241a586ee0a8c37781a485470e2c6ae427196b21bb45d1424b9b022ef43768c0a83b7076c60441b596ba16045d0414d9b7a072c6e6410d8a2209c400c80b78622107ca4a810d05fe092c32a8511072209c4a5d80050c4e107cad48951283610141b682a329f217941cc8753136602dc177977b075e4b6c1fc40b7841a056c0a681b5087244ac05b8258858b43ac3d3427185fe04341258511058a09c402a93e500650b1608689510a2204a400f41b5841a10e405b834082df1d4c162410da92600b4003810d0f5253ac17f816f080a17d43148f6f07ea08920b7c10d292600b4003841f080a47d44528a9712b213ea086c41f1e6a524c0168007035e06d49209493005a001c0d781b512ce001428883f72ef605bc96d810c87f3413476781d71f3904362e081c5074604321fbc1b5292600b400381af12ce00142888123087204321fac41f2bc2004c27d410d8b8204341de891a87ab0f5417340cf819e00621eac3a100b90f4e79f8e3487a3280c94a4005800a13da1e6c0050d250f2e002888a878700149a8433d800a0cf21dec00519c90eae0028c18872300146ab438f800a590a1bac00529e90db60028a8486d300146134363800a2bc21aec0051ad90cee0028c84866700145c3432f800a33f2196c0051a150c4e0028bf28613001460b42fd800a3452177c00514ed0bae0028b0085cf001459942e5800a2b0216bc00516350b4e0028c3e858b001463642c1800a2f0215ac00518b50ace0028b98855700145bc42a7800a14ea151c00515510a2e0028c9c84fb00145b54277800a351213ac0051add09c60028d5a84df001469b4267800a333a132c005192d09560028c5284a7280c905414182821c5ca82416989ba05a2128d07120ae15447ca424382ca1b2211fcf971f36123c7ca42399dae072c7d242338f6a47843d9421d816204f4b2441398c26474c09c42198c3e39b408e86790c8907fe3118c291bf107d638e87b483cf1f1402784ee832f16d40cb41a98e3a14a437786552281068631186131b324b048028123079e15f20cdd34d058a170c16284d90c26142c33a93830486094c03c933b045105ae33793f9079e229417141058d064cfa045d05908c643240228ea080b704b40b5405780de1202017c515215d0046761901b005e40bc35480112086015c7b184ff208d015e80d8ec3208e001408086a9005e37846ee8491225a49ec9ab92f510de21c40968135082a48d44468f1f009602c43a1904d0cf6496c12d82b1053e0ad418b877f0fe6138c390853a80231aa424580111b463fe2008c0571ec61aa46d0848b0d02016c01787d910360a8c045946704b6033415881671e3e00447c8405789161a0402d802f00ae116427181050fb2206c151808b216e519c12d812d03923c7c15881672e0a3e440238e22820b122c08240578d52368a008c04709160da400884e31fba3fe402b871f10c1064e30994c681cf017c02e4095a54a336202fc0050326017c0738cdd174e358c1ce91f911da23e4421885d24ca2af46078ca31eee398468280951145039e02f819301ce2eb487892f903360e74103893707de068414f8abd10a606a48e1879f1ad506a673c8d06833743c497c8937197a) (ReplayFast.packedGroup 6 0xac03b834d06960d2413f81a880ef03ecb7880771a3649acba0842d1e3e215c09a95ac80ef03ec0a080771e46121479041418e7e1a3a09bc00503020edc34a864b026e0504823420188761ed20f9d11f14ad06e61d78358807300e431391a90a3e4a840dc812929ca044618180dd85fe1ed2030c2d900c21c84391919880735c04032865b0c4e525496f84fb0246044406e82ff2542019432d949525be189c27d81230222037410783e9007210f40dcd2cb00c900e6032865b292a4b7c31384fb024604440d8843f0f620bbc0328c5d012a196c0028039037207cc55280f303ff020c08181fd85323b220f9c65501f6023a0dcc65501f606e40478d3b152a2e5ca688c5083732abc6ae8d4927ca3152088c613104653ea06ec06525be189c27d81b102023174ad494952836083c1f480950cb600142af811125424a8c96585790f6a1c7401c80dd24d6411c015904f208a410c34f846d10de21c491a888d054e13ac2748f1f209a03ec16782b128ce406a01cc4612de2195c01c40dd8f6a037402181a681bb1ed40d39599266a06e403e800513ee01dc06e41b98f6a1cfc4fe41a78e7e16ba0ccc0112089044610783e900ca4b7c0d8802918ba189cad484fb2836489c32d8095041e157c0cc81a725420edc92a826106560d041a18579005606a49188287050a194c23085af022106a60d481b920de40ec84e90270d4a09a20dcc69f037240cc838901f04921d0433f9455103622dc36b878320da1ce483541b9837240a43c18297204906e634f81b9207a019c23a886f246a096c338846105f906e6123869f0e8219fca2a881b24ba1f3c23a86d70f06019c81c8739206d06a67cf8f951f423e3c7c6869f00ce11d433f8f3710dd069e3da819980ca056695092ca828314ac04182431f663aac24280451f6104de3848181143e4a047dc411186120444800901c8223094412d86a504d6206a079c52b0a6e357206ec1370fd6201c1d0839904c501de1d0839900b629fa01cc1b9007101960798111021a01dc04a83d501ba1edc1de870902b20edc1b281b9202e01942e382a90281019638e855f090611dc3699169233e0194170869b07a643f413d90f282831edc1de93ac8223506c0198111012a592c17289b30665044606e82ab012a0baca65803281e7037411e801881bb033c16a949300ba04749c48095071e093c173884506590256a5d80950b6e037405d40df80ee006206ec0950b6e5a140674095834e080497c80dd012a580c13340dd840252ec9ce409581ba07f410080df2a9e069c97c941528260f6c1e780f303525a14a5d862704ce0504501847d0ef2199404a40dda8260f64a0a81a70331025692a85fb254a4be40ad8471012a080c1c681f301ba47740888b831736594c5ba41f3852e00ea04ac21d03e6025414988d6812b191c38e93350e0e07fc13e8095234e441c86283c322550256145875901290a2e88384992241025604a8a7b14c629d44368a50812b14ac8288753012909f6239839d072e29bc2958cba83ff0a6488b41fd8402069ca5d884708be36d206fc1a7282a504c1ec80df033307f49f181fe81bf069c10092f9282a03cc95281a92d0a52ec0ad847101be2ad4101838d03320b8c02382b504fa2dcc5388cc5198e032c229828a856b33c467785f3170229fc065828b8b523d1a13ec31724aa17ec4ec93731a69066610092f92976505423881a701be080c1c681a9156a056ca0983df01e64a94b42800f1b6e59640cc87630bf6276413e828b052e4e2c01d8d1881bf0804a0a812308e2504c1ef80f3254a4be40d49685034e52ec10e81f30082066417189cd01be1d8c4ec827d20a20e4c145ca71198a331c295884a84fb33c42f98b8114fe032c7a54201a97602ec10081a7282a11c40fe4201a82a3dec0ffc09f05c506a60d38873282a048c17180df28360f446db41598f6e056208bc7c508c6011410041119cea243202ac0552926017202ac0330222104408b873b0602015208bc24f0066181c11e811703fe00cc38e830102221044b3f827d03520cb213ec3f316c20b4c08b80c703fe0e4415a83951b2107fe0ff82e4822300cc11e8301244e0da4088827d022e031c1b1828b0c1606a4b3f833a8223489c180836900661cec019922706020da411e949306ea04441ea8e4e883b0e9472c4415a1364c048524403a02a3c240e58fd887f30fdc2478f0087ef0fd412f84a5091a3bca12fc4a9094e097a1facdd72d9212ac24a915687cb17847bc43cd93064a52197cfe9065e3b3a1aec47f08f6170a197c1cb1f390ca67f381cb1f350c2617e90290cfa407217ec6810cfe41820ecd0af2d59073e6ed81cf039607647f241cf9d96073c75a42d9a346466c392918085af023c69142bb8bc63f6a159c05f13b109de2f1925284cf27349a941eb97222ea4057c12d015e099c0f5426f82ca0daa133cd73015e0fc495b83f1082657a2057c0af183909963da8e8283d707ac029cd73176a09d412a805319d509569f681ff818e00120f5c1eb03fe0c246e0835c83ff07ac5578bb526ea3074283952283e3059c67541eb955e02beb3f8d0d015e35ca0d1c5470305039e05b871d03fe039a0bdc04b1929039ea49967f292a0c0473682d903465a141ec83cf0f720e4432a80e703d6463c0bd83b303e105ee0bd947308c63c34250914e83e3))))) (q (q (q (ReplayFast.packedGroup 6 0x2da15ac491016d0aae24780b68553123405b42a7891602da151c489016d0a4e24380b68517121405b4287895602da13fc4a9016d09f625280b684f71b1c05b4039938200e2018c58d006109ae03b897484d3123c1644267897e48fa0dcc4010371098e1d3832684c3109c02f4219821a34d20dbc13d036d019610c8064820b1cb4082425f825a04e206bd74101ad026604c805484830e2c12042538c264b0402088f084a31a1c6e5424f893202da0d1c5ab016d052609b816b0b6a1182074c30f0da9020e04180b6817f00148db8ae916724cdc59b86ed21c60ff405f810d05e600140748a2706ca2b5c0a480bd15ee041c9df882f237220e4a7792bd005a1c2c30f950c817f00148db90e301d247840ad8613161a2ba40d192a51306163401680bf167108f632a823d1e56076e12581da848719241e640398072318211fc23f0485092610281c5000909160b28b94807700ec26780b6842f14a405b420781c602bc6b4420188f256d4355816a837f002c0078f1b037d07ce346927080ef072403b41e98826200a0d0c555154d05e63d0876d2a76343a09bc4cd026e02da0b5c4cb0b5e02da0afc453016d042e4a295c6816f068468d80b7163e042c5ce815f296635320afc15f021605ac5ce415f901e23e405b810b173a495c58e40b782be05e418680b70c8616dc30881e9076207cc3a68d3d1a9a352c375841483e75d7414788d683d305e438491a7214905e6100815f0f6234f40bc8d4d02162e7462b8d4b060a58c454f4179856207a40bc810b173a39540f9894b05f232620f4c10b03d22e72100c15f0c224d4c05b410b8216185410093c302be043c103820102be042c0d1c001254a170c30f841b080a22948f08615041a1364079887727f2068c4b383a32d51081e100810d1806042c100815f040e187c9d385b70b1a33fc8f0815b082e353458f87530c0e0e640c582e903c2174cae787fe821708040af93371a96057c6a6810b0c0e091487180bd042e2a7c9ba8c5704920ff447a883305f24f7a122c10b21c602f4086821705e60912124c7530f4d091669e85311a9a300c64d860b0fd1051e0a39512842f35343758d3c8403346c0d0c1a119363cb46a641a19a9a046c05b8c03084a504c58f8d4d2836360c67f416ba99635320b1c3a50c9d0336000934d0c42184c10680cd09b205ac0cd40cd89b215bc0cd40b783422c7c0668b9d016e266468d40b7819a2e746a181a1163e168405b8cd502c60e7c1008c03031a43746a6420183422c7c05b8cd5073e03345ce81631a8616840af976d0402353205bc0b7153e03345ce815f040e04246a687b11a96534417f8c56816f03345ce8d4303422c7c2d0820705f2326c05b8c03031a59f44098815100235dc66a8401063e0e8c9ac8d4c816f06840af80b71a961ec43a541a18342057c0668b9d1a86081c97c8c031a9a085c6a58245153e0c1417c8c57193622843768e55083223b47238d3d237202f430893330672538a122c15f1a9a4be460182171a9658c4a688d3d18ae0bb464d80592a79085e183831105f6315c54f8f1d193506866a68d1b02be03345ce820725f2300c209860f2402091466a838d0c9e315c10b880d1a960c3c54f40cd840e068468d8d4d02be043460190e3017a350c1858a9f05fe0c3462b80cd1a960ff4a9e86ed2ae24efa0d0cd431a9a057c3098249163e474c1d681a119a909260af8dc118060c843538cd4848b104cb4b4243945e447c5bb423f8f8e515a11ec347131a291211dc23b05ca05b4175423b82ce05941554227a1625cf20f9c0fb0caa07cc7954217909e315a103c8b91a861db467f4201831243720ffc4010edd06c63d88f2883531d6467541a7a9fe10aa0d0c39d0ced056610383ed0192085a0a0cae5253d04de1fa83f704be0fe477841238cae47ba081c0330f6235ca079c61109b2379201cc2b10546089a008c51f002200a400580390846107c212840d079e0f6404a80650cb60014313823b18ba048c950851b045217c42c5837f14061184079926b02063e447c38f951f263e3c1db871f0656098440d8f8d0d02096a081c5ed04c2580c1b040f38cb64a84114811d000a04dc32d8005254208a40799603140611840ff852b020616bc11f82450485040e950873f259503ce12980f3020504de3b489f7026e36e45188d83147104de54896df1465048e03280390022011c02780410476002c20f84250c4e157c28d85f10b160dfc0a0401180720f640918011026d048e03286270a4a138446f40118072108c20f8425079e0254032865b0c4e0474091812704760b8c62e8547015a162c1bf815910c6068430994fb076e1a5482282c700210566313803904760b8c2a3858b00ca049c212837f18ba196c3e28095023a02b420f855f2532050675b81590f6a069c39f871d028240cc833906f20d6415c79186a310c9050638e846f10e221d444688c5028241f482c90790d424db20a0c71d078e0a9a01cc039036200e431388cb0a4904de09186fd05c504d688f845701922e3203bc43502ce2dca01cc039012a019432d86270abe489ca0d949509f6317495092cb254615e410087b100ee10243fd8709076e1a548239051208a410c24291a680ef16340c4802907d6001409b8407026a01dc07d8f25223e5b8a09ac9f72eee28ea03bc407065616340c483eb000a) (ReplayFast.packedGroup 6 0x3f61698ec881cf02f4047409983ba1c7400f949507be08c4002967f0132039c208830b273a163407e81f50e160c4408e83a1295e216442b87d30fa209ec3948799042e17aa08ec01f1cda07740fa81bf0e3a489c07e92b125da188c185939d292a0f7c118811d041e02a4138928508d2184c36e82010e350c460fa92270e3a59fc07e92ef06021e8401541f58e3a019207ec01f06161c7408e87b506c1039e38e80e700cb0a9403240e783ea09c4073871d003e52541ef8231079e0f64b3f811d1cda0c2c07e8145052a0a34a39835901c61dec34a905284e31c7400f949507be08c4b3f811d1cda02a4188814503ba03f618081bf29d603f20fac01f0f0a0c2c0fa41b5836a2d843778270823f0c2c18080919a6a024462586ed023e357220ac3931d9110360b28167167d0ff60b28b7c87ef273c0e4945d081a020c50f830107ee0ff4187956b03e10fde0e4808307ed10364e781c907f20bf41fbc21707ee287a1fec16516c10fe679e8ec887ef0c3c0f843d5a2da4564b8d900e85830b0478343a7a31609fc8b9437985fa273a171c2e3229245cc1748f0485c70b8c8a282e11dd90b8e12783091dfd073e1718611022e0de40e7863d074e0f5479e834287ab0e942ba857700de4c540568fab00860f3c15643a787d20e9a0e7c2e30c22045c00283d5247e073a182cecd060a3b2a1eac2e3014e109c1fb410982be417a053c2e30c22045c00280a7021218f41ea83a52de10f560d1905a8213029c08443d183464232084c3d505c5029e171845107a2029c08443f58746100418f8689061a482c1edc2831221029e1d18401063e18f43d8833b014e0a3c1ad43d185c6184408b800507a20f0c0af94cb1a410de61ed82e30616184408b80050c8e0fd41fc81cf88c21f1479e96f10d22073c1bc816887f30f6c171830b07ef191c19d83f58e7e1ed21edc2e30c7a0f6c84183e905ca0a6484a43e9a1060ba476b43db85c618f41eac611074f4194841923f1e7a425413f8ed686874194841828b20e90d06832909505ca420a08bc2e30b6e0e9c0d68117014a080a08bc2e30b6e06b42f085df0b0a18441e8811686770d0c1a04117835a0e9c2db945b02b6080c1ea811705320a041468e4b2e1a1d34911868b07b60c0c3da833a87b703ec1ed808f17490f6e07d808f024a357a1eac3a71cd60a0410143d39cd623ac488425984b20f4c82e828b20d50f4e17282ab20ad0f46309801f0c26033a17cd2cd06f23862173d67f00310b8e00f80ce83c7020c0f14259a0ce41641519078846318841079227023a0be499c40db8c4218443b3825909664ee202cc2fb05c6289c1188ad705ce2ce41e88ae900b22c14190950f1589016602c8b3901b62c621e8c05916720bec58c8005236e2b14416816316090c4e1188ad705ce033400242fb961a016458c840f072e016458c969716710be698680f3254a4bb494242e380b208c456b82e7000a3a0c18787b484632ce402c811b163103c6002977505cd016602c82ed00b20bec59b80f115d10166173800500b2250459b405995ee0c2c513800505ce02fc56286110e3a0b8c574805916720f4456b8419020e0be405e94ab26fa48cc12c800d0ebe204c1188189252a1364ace85b513165184a5042f985ce02fc5628b392756522a171c30b144e0b9c05f8ac501922ce414f897081e303c417c8a2681e30b9c05f8ac529a22ce202ccb2f01e22b5c30e82e7017e2b141768b39144e2b5c173800515ee0164aa140f185ce51d409482e72eda0c4c0d7800509f22cdc57b80bf158a2ce4307947505c64a942e182e7000a184422e88190ea602f4078836f15d10c4e1e882e7000a107c26c86232b525db405f8ac50c22070c7fa814f07ae000c96583130ef6370c21e816d2aee2c121e8c00505ce1364bb6820f0c22065c0008572879b060cbbd43c782aa567a188c5b506210f0e0af8b8c860b0c1476243bd80de492a1dbcec705263b121d8cf451ea60c147a843abad3a061a1cac02b1d0a1e343c59084824304b40904007800e00b21c9d079060e4162058c0b12441098e2038262816b188405a936b270902d63108767016a4a0a1c5d34107150e463b68d0c871f1db43a98d0e871701ec1c34341a0ba0d0484241dd803e1c7418581dd01cd0dfe8278ed103a23faa1bac16500b90da635a851909020d8eb98814486c34d149654313a53e2cba0e9cec32092074c7ee41ed8c2207b49dc84b324950b0677d84ed1d4505beaf389208297136c0a540c388ee131a019c7b51af9007e019801f061e09d202ec0c3256d007e00f830b00b9007e00f860706021044ba784110c0e05bcb4c401f8c0e0c0400f836100aa0b0437683130756386a1b0c11b003e01720eac1fb040a05ac0ea92852866145c0a2434d87de46ea1a5c61d031a46e444c93630ad2040435643498b6e098211ec0fb04790ce619c906b210a0a4c82e434386860b9418290768687416c13e90588683093c83c433ba11a4194182909486730ce4164830520ad0ce683482a320b50cceb4b8d5e865b191c39b926c864f5a5c55843178fbe4952188c9ef24a902de25880b68613128405b4307894602da182c49f016d0bf629580b685d714dc05b42e9893a02da172c49b016d020604080b685c3129c05b42d98b3e02da16ac59d016d0b4e24b80b6859f125405b42c98926)) (q (ReplayFast.packedGroup 6 0xa40408087003e16d40328301011e02f418782f5011a047c084408dad82335c2148855100e23bc57d8b6127762eca040c087011900a6043808d003e16d4230945d013642c43e2832b0ff6194c33884630052432479e923f010e005418080e9014e40841fc80810396096c40d92351182042c0ca8f53018a45d2085c58d07aa031478b85771e99031612382b716c203140ae87be814f007c2da8015014e09fc155810b0aee3a74276832e82173a7c2768ef4814f007c2da8015014e0b02074c01f0b6a0362072ceb105563ab206ccf971f3609fc754409b803e16d43fd84610d221f148588f3d247e021c00a830f19d60fdc04d8f9b04fe4b1204dc3f70f8a3e5a046c30f1ab9021e00f85b50e3a00bc0468297051e0a0c14c827b03324c0c0438ec305d2410a046c09b003e16d4046827b0002187c00a81c90122029c946943b0152151c98287c48153079c00f40a7a0f20ca415a857720d5026e00f85b5011a09ec000809109e61fea046c01f0b6a09ec017904b052a007c2da827b1d99021e823829720f1018600f861f0602184426c822d010e16d40008877089a48cc99984ef25ce5baa017c01507420e7c0728015074200bc0304087a54a007a030c033061634aa017c02f002a0e641d0830b19f100be00f8015061e0e340e4830b063e01841e7802f028602a4146829901360a0496c939d06b25cf407f83870aea0962017c30f010e007c2da8061079e0c7c1c68227002a0e8405383df07ba0bd401792b10a2605ac35580e8805f007c2da8061079e0c7c1c68227002a0e8405383df07ba0c2c180808d027e00bc919816b287e0b5a046c01f27f602341808145298a52f4b134061871a0c2c030892d22f215e43da8647003d018617a828105060182048d05d05d20e4a030c01507420c2c3da8091002a0e841858301003e5dd432a80611a650246180801f2a8e4ac4bba811f02923c348cc917f08ee09fa046c613161d00ce1878033002a01941858301011a2e545fc8c4f0c3a06341fd866b1396042c404878711260afa046c033002a019418083a12d8246ec5a78999002900ce0468091002a00cc06c830b1a2e34d2072c30b199902461858091002a00cc0468ccd01b30e841a6408d8066024400a830b0602023461780af874255bcb91408d802a00cc1cf808d06160c04627408d87da46ea019c091011a02bc032830117ca2f1c60f86ed0066475a048c01f0122064c0ad811501b2039208ac06506160c045dd80d51a690246048801f0326056c00a830b06d634d43a980490c0e568a048c0c700ca0c2c180809102ee092c0574091803e064c0ad80c7002a0c2c180836b012103960328c1e80670bd466f4015822a00cc00a80e5014a02ba072c033003e016400a861126a603946b4411580660c2c0728d32811b01941858bf880670c2c00a801f0e3a023408a863b0065045600f97750029039600a80a589b2007c31097750e7a1cdca55813f0a41023600f92a50029014e029828b056a3bb2029cef705d244ea00ac015003e0014185830f014a0eb40298255010e16ecb78808d0f6a0c52046c01f0b76029402f83ad00f602348df807b003e0c0407284810c4205cc35c8115033e0e1a072c07506c50236180801f23fe188408c405f8b6e0232029c01f000a005402f805306220d2202fc053014a007c185808d27a2017a029c087061e0c2c180801f0b76014ca1f811f0f6a0b6a029c30b05ea0c04187801f0b76014c6998ccd1a46313c649821706aa057c89f87fb1729014e13d8d32802b014c0028015010e007c2db85bb061605c45ca830b061e0a5c1d981eb04f603920b8c3b304c1014e0028015010e07e400f85bb00ca095438482971b5205c4029819d22fa465c13f8f0a80a705c40438005003e16ec00a8255061e07e43fd829703ba36a410a908f04f6014a0b8c087000a007c2dd85b7002a07dc12a830f03f21fec0ee861304520fac10a838d00ca0c0415981db0596014c207842b10a6210c81183bb129a1bbc6a9408784ca007a03cc75916f9005600f800500ca0c04052827100f216ec31c8203029e379c0e3801500e24f4446e407984e20014052801f06c201e40b88255061e029400f807900ca05c40ea815b034e0774180820705660b2c3ac8086840f07741808655040e08c488a41dd8e120c0432a830b023e27640ee420786024b1c1cb839d197a017466041d584664f2203cc0650406092403c83c482e30294187801f06160c0432a81710c4204641b491ff09021ae40158061040d05c6032801f014a069c000807b060218ec31e811923fe120414e865f03aa01340b881728233002c08c817286c301940028271014a069c1b883159dae4194153907486230c3c309830b12b50ace6868d7b1a021bb461d4271800a007c2db826586e2191a0bbcbbb02ee2fd2118cee105d244120fac2490f8a00ea0f5c26106160c0432a82b30e12047c8cb41dda29a3c2c174917c82e705141b4973682e301d408a851502e6009c0b88314834f118c3e284ae81af1cfc09b4099803e0c2c9ce4065861e069c0f5800500ca02640ee941b0616489c06b8db91a6507aeb4281ddacfe0c3c04c81bf1171039610a826119d633d40728d26834f0c3c0d3801e837f0e446b441a786160992032c09906160c3c0d3806503d5069e00f82a50f0904761f783a1034d) (q (ReplayFast.packedGroup 6 0x2ea10fc2770175064e0c980ba84333ca405d421784be02ea109c95b0175084662e80ba840f2ad405d41fb8ff602ea042c085017507de27780ba83d7211c05d41e78cb602ea0eed24b017507569d380ba837f260c05d41bd8ac602ea0d6d7750175069e8f080ba833f52f405d419ba94202ea0ccd0050175065687180ba830749b405d417da58202ea0bbd1e3017505d632480ba82e748cc05d41718c3e02ea0b0c63b017505762db80ba82b316d405d41578c4202ea0a8c5bb017505363d880ba8297191c05d41498c8a02ea0a2c6410175050e31f80ba828318f405d413f8c2602ea09ec611017504e612790fe826704cc833829320b104ce154824f20ad04ae833827d20d504a615482c920f104861709184823f4a9405d411d8176184440c813d24950466a5580ba822f05f42fc4115a4aa02ea087d3810175042e5f786eb17e9036e96580ba817f0bc417687b5279202ea05cd3d10175029605d840b2701024e0538093154901d603086d480e702947659069054e416a031d1ff00163252024c025025a018c87180bd009200b406d80bf00c6042c09691e121c6011c1868025021a0bfc03a80731d9101d61758c1c80930bfc03180bf021647848718047025a0124039d6632ed60ef40564049821a018c17982ff0c3e02fc085861323c2438c0968405041a4ecc05c8437087a0124955967100e601d40ab822101660d1414e40b985e60bfc05f80630c260c3401293b3086e0004764861f0c26478420280a70172259c23f924a817f0bfc05f40db81b60bba05fc20d021a101403190e323c2184c085810f017e106c17983310752058492a863b022a1bdc18f81230eee1d7432e835b14460d1206dc1071d7254f205fc0630c264954087810b021a04b40168063017e2b94086810f0ef6042c0e0812d005a009406d8ebd05020a3426284c10976401c801825d20164044134900c81b70434031810f05e6042c0e0812d23c2438c023830d004a18ec21b8eb5012e12ec12080db245e1472087c0630c26260a085c12100c500960128063825a042a024c10d001a59c41e695370a9e1f02012c12d0c26009408780be804b184c041898300920724096810d005a0704012877b005605040318fed025a0e3c0164025a3c207248718047004a060c0a98116804b47840ba8049021a0c34096802d022e152432b8665004a1dec0e481c100fa00ac0df814105e63f8c7f492ed0e420dfa08bc049039204340e0877b025a00b43098405041a00ac0a082ff1fc604cc7ae8dc501e653e2024c0830392438c8f08613025a1014086820d08364f442da83a9087e18ec08a831f02ea1bdc09193cd24460d6c0018345058e17e402482f32a050456023818309a64ab40a98151070220a41bd85f905ba0b0c3708a228173052c43b40b1817202c2066c611019a260c0cd40958d1a4a42049c217014e2aba02fc2130422009a00ec0bb0b6e00740d6841b00be027c1d6945b049a495408b818502a20a041c0401d8176017c04f85b7075a516c0498015012a04e492a939d022e061400e90bd02560cb205dc0150176042e085830d0679042e22080bb802a02ea06fc84903f5034e030920a819f001418682ff155e2a943be88f70faa0ffc3068a6101a6059410f40c5ac3e4c5a02ac18b034659e2011c0550046108c96f812919690156186802325f203140028b1715ce2c0c02a839d157a2b0c0ac8854818b0c340628bb7114e34d2062c0230c46108c309826d09f60fac0c4925504321634208842f10ae2004676839b02ce078202ac0232836066a011c023021609d402a80de80475764085827500aa033c08681810476506c062802282170b9c096830d017504261f687ff100220f442b93b681d316ec02c40b78aa202da05dc0cf0175036615794e526dd031e03a816a818b164c4d040b380c23d0200dce7307461004156831f083654bc13c801a81530e8c200828d0559026603d83d280930834200841b063e1bcc16180b329f5006600c8aa527da00142d6860500324cdc55791e102b6184c55887530dd61e9c479889300921564553898302bd007e00f8098814f0bac17e8d5c80c3029c0309082814f1a0c030907b0d9e1a0c34380a70f6a0db417f81a4814f1b3c3d9409181224162052c3b706120b3c82b406780ce282a04cc0992281026e2b885c4813345641538efc81233b24153906680cb1d5436640618d9e1b4403280611aba0bf400a8aae811b3b1415a9056810f0ba476740618d0e1b3c032806104e9019600a86d1042e0bac55286d105d6006434380618d060db2019d1670516454200fc01f05160ad4775401fa2720ba477a40158066007c1858d2b002a007c01980651829005618080150066007c2098c69023a35aa00fc30f003d00be30388bc8053068c793401f813200bc030801f0052024406385b5061602340008611010e187c00a81c900ca0c0417a83a5052e0a540528cd72d8210ac4298839045a136443b844d037a48cc0a280a90202026c857865b0e1627b45b092bd16d902965fa8c4b172236bc67a409b9afe053413f8dbf0396373a030c08d00520184048c01f0b6a000401484f3011a021c00f85b5002a07240c081f11f220a5c14a80d8811b0294014c02f060220740144081882a020476282e51d9900a61878029003e187c30982a50c89020613f80908053) (ReplayFast.packedGroup 6 0x53746498cf91caa472c8fc8c4f0e9a098c666403381ae002c0d88073042e2e54004c0d700e6002c0d88217069e03dc004811b0065002606b8073001606c410b800905ee2dc2019c41301ae01cc004956106a6040401940f7801606c406b8073042e007418182f7169e307c5ea9531178d00ce0ab8d5f2c2e32d200ec00b04320074aec877b0e7e00ca06bc01d016b00540164073802a002c3698151015600ec22881b10395002e039800b029603dc06b829b016903de0058073003a04a414a80f68253052c1be80b3030503de00e800b0076047c4584073803a03dc039807b010e48dc031829d008a0cd402b40878016047a039c00b00e6021c09e933303ce1cbc0cd4087810e03de00e800b002a001c03980f7002a05cc094830300720ec4134827d049e3d22094c4bd0e7e0b8a043c00b003a04a42618086825304dc02284650d22048c0c340f7801604ca039c00b00e502d605a8129058501ce0b480730672047c86440b5825641a2039c073007e4ddc05a813d04ba28140a240b580e600fc00e8015000e03dc10e80b480e700740b48073026e05e40a5407380e605ec09b4169803a0054003811f002a03dc24091ff0ca65c5c01d821d007e02d200ec17102ba075412889e7119e48fc0ae801d08c2280c0b4425182ba099404f803a845308140fcc477026e1324027822c83972a4c55885930a821c4a019c00b072a05a41d98708801700cc0ae8015000e05440e4800b011a024491f80fd83b20c22048c1a103ba079c0ec907901fa48aa005c00102ae0244154800b035a37c46bf827f1bf6509c17a4091810247fc1be8091035a05e605982f4812302040ab80f71d4e2a9404780dd0e5a08a4290408d811a0242019c15d002a001c0a8800104a2050401981cb00ae01bc25b8179103200fc98441cb8066094439b81e6836f068412c417980de4dac25b82f11032067c37d81b68067057400a81f902a200cc0bc81cb0513015c25e969d2d5d072e0ae802d03de08aa0bcc25702a205e2019c25702a200cc0bcd341051d00ce12b815102ba00540fc802d03de001c14580330e9a00ac12c830305120e1c0bc403382ba05440fc81ef0516095c0e58033005a0acc2b29070839705740a881f903de0a2c12b802b0f0e072a145c257005a015c1c584bd2d3a0a941c7802a84a307e40a8815d04a24d0402b84bd0ee909460a881ad04ae0d0a0d0c1ad0166079a0bcc1a102f20ae211dc23b000d076612882b504fe41aa005c13d056214049cd828b001e002c0ec4309a0ce03f483c43059dda09fc8a54301a1064254172827f20ca12dc76b42f589b2055c50c81e6802f005c98b42dd82ca2cfa08ec11d2b3205ca16dc15b021d0b5e95881e685a7012c027817c859f5dac0ee42c782ce0ff20d4c1a9058e442413f910c858f0b4c15a911281cb03941638fc3056a3f22163c0e5059e09fc7e0428b89fa5172128cecd05563b1a124c251058e092415a8f0884a345ec8ad82d31dfd092615582c683533b7476d82ab1dbd0236046828b0351072e821828b208906a61748ec682431c240d48eb280a305d408a401f8242014416d801e824301440908ef51dfa0aac7834121824209fc15a9160824345d41699158810f0944124405180a204840438efc82430144174907a80a3380416b82dd00a2072c08c825500960bc49bb812085e3095426c813d215e0ac2028ce8b1cba1a1c02841cba0be072c45842e7a38a51520e5c2dd05ae11f4173971b0f8a0aa491f8fd50396404a173d23f024304848ba42dd85ae3bac78382db8d0e1184343846702310b5e16b8eeb05b63c0c13e8efc85b70b6c2bb82dd0f8a0cbc15442dd85b615b46c98e0101e50b6e6c98e01056222c216bc27f20f50b262b680f285630464079804b252a195c32989970a910aa6002815d1161095e2608f3c806b11ac14c8281051a0a547d68fc91f5e3edc15482d70d523f3c97080451f523f5cbb58f8b0cfe0cdc7c08825246a3fdc12b803505623c4c0ee966285470b2415182ab1f7a3f1c97082951f961e447da42d785ae0aac1728fba85af3f0c1458fbe81cb039475742cf85a60aac75742c7a2c609fc77b42c3a10a0aac83b42c185820b0c77b82a91dfd0b0e17082cf22b50b068b98f05056a457a15dc6af00e901e63a98078856f1aac03a4271860a09c4183828720b50a9e83a82a705460b4c77642a79e120a9c8a542b39fc63f841458fde855f01f4507827f0805037639e80dc854b418483f82e521210a4e663816706390a3e14c825881bb037432a427785fe195213ac02124b109c6182908506124172134cf4705ca3d6212ec739029504ce099825c84831aac120409f84d202ac04f815d023e118a136c3952c7a235a134c15d01560a6419d426582ba1cfc0a54261899201ca116c6870459097e12f80750be2271a12fc17100ea034c5214139881e207a05dc0bb04be0aa409c425fa2020a4c884425da0b641a4145907684b70e241d584808177442c888828b220502c605880ba819b033405d425586da02ea061c0c3017503a607480ba84a70c5c05d41b1836202ea126c34b017502d605a80ba82df05bc05d41ed83da02ea125c9190175065e0cb80ba848f094c05d4243a44202ea120d2a3017508ee12680ba84674a0c05d40f381e602ea118c321017508b612180ba84530aec05d422187ca)))) (q (q (ReplayFast.packedGroup 6 0x55fc318413986660bf47648137852a411a09ac15701c2038c1cb840f001204d40ea96e31d36207c5db4135826a03840718125072e0564041834f2c22215c400808506e6063c09b8ec9208e0a1481a413782ae056404181370282000400482fd2dc6136443b81390e661ce40d0930d023209541ae809682730564000871d02721e0c1e582e50296050c6ef90af2089052e0ac80011afe42bc07e4143850a40f497090308273412c7668285206d04de0ab8009029204f484182fd2dc504d607080e3024a0e5c2078365026e00ac2ba81590b1a280c1a78237026904de0ab800903aa5b8c74d95f1176d04d607e927104b104961b2800905f5038e00a8ab10272038600a8a9306ca002417d80e106ca038c69a8753024a020c2d6839913663334a658b950326056c0f287ff112223bc2ac95ed02be313c8db8d22824b06fc09f8245024a2e52070c0150b5a0e641b280e1005a00acb018d350ea64144844907f02b251bc04190711da60aac14d909081c30d940704133802a0c9a005c015026a002c552412b865604ac1638709000e0604855412d87520bfc32a912a82571d6c0b3832b0e12001c50a411d82b2057a07ac14d256103a600a83be817702ec16e40d185a608b2067c00900b102e600a8a92816f00541e48a3a815b033c51d409f827e23c204bc04b0599009e0518097004d026e0ac80b880db0e84218885910ae21f440087d100cf16b404182eb04f6079405b879a80c73b3c2748ec480a3284c033403780ae016201ac3f1013d00ce02b80f1002a00cc01a8ff102960d0c1a0806f05364c5c82a81cd1f4900d600a805100660a540198045015a01b44478ff100c600dc2af8299238e026c068803521f6510c89440d180663fc415582a32236510c87c409ba21e45a43c89162806f018c0198045015a01b4bb5888f01363fc401b814b25c200b407481ab032203447e282ab006903460e6910f225e034487b40e9aed603a2031c7c500660114031409b806648dc022805100c7223c167405384723fc2019c06300661b041248ed700ae1b04000830704fe451473e805300ae0472029c2c90b8500ce07a8f09006648fc1f48eec806703d478480631b363bfc000809b00a61a1c019409b80c604f402b809a81eb420c07a812b05d24192095c2b500c60004343923f025639c4019c05703ce03cc15b803306ad04ae02b923f027a026e04d814881eb0ba402b830501ea047600287c5055d03d603180570b863a4412480010591018e16082e300c603d408e917b05c23c2208ec28704fa3bfa07ac2c105c6018c1d38f0480c7018c0b88143027a48fa031c19b00c5031e003805880d3011cb9c80f4807f01a4063400f801e00fc12340c9853e032415e411b8f920afa07bc093067103a60ee800481b3002406c846b01d2170c14c833881d3036479e80d9002a11ac00481570ece01a4bb580df808a047206cc46b01b2068423580df0126098206fd23f01b311ac049813681a30b9c97e40bb82ce05b455940ab82b6064a04fc3ff1a61024e02b85c2810f04dc0ac81a8810b068c0f140658012001419587590b5a1c248448009000a0cac384875920fe01943538d5e80cb163409f814d001200141cf832b1a420a4c68b8607016a01940df82e480f7332c1d08b0300af001c00487b500a300540d68009029605440499082800f0024043800702a2015c028806105320c0412c4051800e054402b81c9035a014202bc3b5000e05440438009010a015c03d809f03de024204fc009010e001c0a883b5010a015c03d82f3013e0b5c938409f8012021c0038151076a015c03d80df01f901ee858930300f612dc14e4057810a001c0b0801505e60544043800900c207bc3d4809f00ae13640b986b528fd027e0038151036e02160438015005a001c1da815100120724049805100c207bc144822b01a60962030c08d05760202028c26704ae0aa407e404d964a3052003c0070012047c00a804d0156024a026c087000e0ed4028818302ee12f4026911880a3047c0438007076a02ac0348f3d0532096c19c404d85e6021c00488e2800f021c00a8007009a047c0288115043217942f3803b026e10f423d82050406053c02787ed030a071c1f086f280a30144043811f009a22c401d4051826e01361108051002a0134aec808500c20bcc08a8177099200340ba4051823e01340438015000e014400483b505fe08140ad809e810b0024120807480a3021c00480d30246480c2648205009e0142026c08700121abc05d814b010a01343bd87770836199417f8157022a179c21d82f31136238c06c404d8012047c13b808701ae047c102815b002a002402682ff013f00b4015812f034a395c15c404d8176052c21d80d7040604542f28157023e08140a78015043e12d400495d907b61c241118185009a0a0c9a482d105e60bbc006809f01a1035e21e814a81771abc0048074810f021c00480bb02ba097a05dc3b501560574114409f94b2076c16581071cc63dc42a58f64810f027c1da815d023e05740fa815d13c501ce00a807304a616540164073823e074c79e81d3002a072405d806f262a1d82019c5450b850076004800501d20752005cb291465002600e800b036200245fc80870012002c0d880d700e600cc07b800b036234d207bc217025a5ba4691948b100a203c8dc88f92a7a) (ReplayFast.packedGroup 6 0x54004823c82e30bac00340838106001a0b6c015047d05a67b0800682c700240f84161801206d20aec00903b5054600481a4829b0d1c003414b80124ac20a4d561000d051e00a924c828b00540bf4143802a223a069c00901a504eeadd800682732034003413780124aba09ac0090595003600a800c82673a9c00340c18182001a098d631000d04b6a408006825300249804125a9a2001a08dcd9d000d044e0ab91b0820f041c00340cb8196001a087c131000d03ee298800681f3002469940eb802a03ea074c13b000d039e004871a81c3002432a407f80fe001a06ec01501f103560048c1a81a3002460e40cf80122fd2062c00919d502e60048b90816f00245d940ad80122ed2050c009169502760048d5c811b0024698408580121ed2011c07302f9003e00380150046003c92c407b81ba41ea00cc01505fe598a003c015010a2ac4003807b011a0064056408d802a00240428ab100f62a9455786eb0ea6001c0028a7d0e120e7c4d9812d1511021600a80851525022e22880c302bd02260af9058810b002400a807b154a2abc02b800501a224e4937407b80f6109c040c157001204f43da814880f700540408a9300120054042819708362abc03d8401063e0e8c1138ab10ea6181c17982ff05de082c530836f017a090a03dc015000e016453e839f00f5021600a8ab1002a2a9c003805900de28ec0d391b702b60354530408181720054003805915120e64074819700f72ac40048015000e01640d18aaf04f61d4c30387db058a28ec37691b714c101ce00a8aa080c30024030406f87fe0dd2032c0090425017600386f680b700240f5404780ae5512022c1591c3100c60ac92cc805b001c69140298e8e42e2011c007042d007600a823a802f005403795988013005c186808519f2005c1868d35002a033c0048017061a0074016802317f2345c1188ccc8047181c3a98d17199a064c0ad805d0772028200ec157019e002409f8149016e005c18681bf003a03740fd8d2301ce022a00ec009027e01ca004c009016e005c186802315762c5c0428b07003a058c3a9953b15b9008e00b830d172a0c3400b8d35002e0c341229592803b0604135870913b23e8200bc1570052002400b8005003a04f40ea80730125005e0ab8015016e002401180310e1201140238145037e020c02d80170ea63b4a02dc0b70046011c0df808300520114018870900b6276c0be8753002a06fc004809d1da5016e0118047037e00c4384805b005202dc03c907f1f420bf403989ce808f00a402d80310e12008c21380b70012178409f813d00f20e8436d907f20a2429417e814105f10116018870900b60024022813f00f206041638fa0808b055c05b8031008a1c2401480232836016c0048149028a06fc041807b176e011c1f5840b00ca05f4062808d1d92020404482fd19b1031600a8023037e00a4004809d80e6598a040d2c525760a440404065802a1634384815b002e07a4031c19d1da5011e00a8009021e066400b8047011a3b24044873d218e018c0328cd880f702740114045884e0e6c03d40318052008c1d28031008a02761d081bf005202dc82382fd1abe01ce0ab81bf013a0512022c1cf02b216b4075403180520e9401183a120aa011409e8141039e4124369803100e6235c2bf89c2808b055c00a81130052016c1d283a120aa008c05b8009028a06fc0418ec3018a10740708b61008a3c7c06e828d2d8d044e0ab8029074a0e846f183f3063e008ca0d80b7027e10240c9955f028a06fc0ad81130b1a020c66f880282270c7c1d2800904e6051c0dd92b480470054016802301c724e4a4640238742016c5db8023183e46ec06cc36b07d60b6a011c02900b62edc05b824b0462008a02dc01502ae00a41f8805b003a03640ac802d023609bc1bb8753031224ec60f40d982ae0054014805b003a0e8410a800901b200b42d09049074a06040b28f9881b3055c014805b003a0e842d6822105f2412202dc157005202dc10a800900b603640a281d5039e00140c081a31f320de483b40d987e202dc00480d9000a0e842c6808321c90366014805b013b506c0448157002a002404881dd26521c64ac84089827a00042b685750aee02741f183dd0709016e00a802d05aa024c0ab80d903aa41a409488b1067500a604280891716055c014801d010a532c6874029860600540048029005a044c16c809302ae1dec01580b703aa41dc17e85ea8053022405b8085001200a455c8b0b2a662b6a014c157002a022405b808501c6075407d805b0051038e05b8089010a038407182fd008a3404a658b8481c702dc0418ec9074204da022c157027a052405b808302e613640fb8119008a1ce40a540e1802a02dc0418001001203ec223813d1afe02742b68090811302140048089000a2c2c1f9948d11f22174b1a80cd159502260428d0f011220dc9139740816f00540428a8900120c3405b801500b22a4c52683a1082604ca05bc01501a20024a0d802d00b202dc1188d1714f902de0ab8015283600b400480590b420c3454983a1084613ec0c480b681a300545584085861a0212046c0fd01a20232045c08302be0bf40454085802a0d9404284f50059021607080e3024a04d409f81bf02ae020c09f81450b1a0e5c2078365027246dc28396111006215c0ad8801021e064c02a8085079e)) (q (ReplayFast.packedGroup 6 0x580c07a80110aee4462007c007021a107cad587a90392028c07f800f08020ebc14682992aee0ab41af81c32d3a0564136400f800e1f9c086821d00170bfc003810d01c204d40b68f2a800f001400580070102007400c80d1000a0e842d6843110aa23bca468b4d0156001460580fb074210c442b8801004607840f2807d208e0e9414b8be90322003c05a4019800a007404080070b5a2fdc5f780cf02161d4c30380fb2aba23cc4498021071a006418f802923d2155c2ac80b50bb6055c5dd92eb0252021408e918e805300140038021019e2fdc0408bef0ea6042caae88f50fde03ec00e800b168610240ad81d7044a02f40744021800a001c5fb80810ea6042c00e800b1686181c2d682c50d8202ac0028bf70ea6042caae88f311262fbc30391e90ab2022c05a401d800a020400385ad033a00745fb8bd717de033c1cf8167063a345c07d845102be008405a401d800a16b41d0801d0c0a038c06a8be30862059c01188e110aa04240f08769112206248568557016a14fc0ac932c803b001400e80d50d4e031200ec005074216b4218802310aa215c418883d112223bc40087d1291a1e6c4b78be30d861b140b384ad05420fb419f81e506320c6c584803d00fe218443587bf116e0b7c92d86e50181006600283a113e9001e003801901c20544042909a803303340058bb70016001c5b08019003a0e84017402382e2020c0fe80088033002c05c80b707425a7caf640078102002c01180290742540405b801900b6001a014c0190016008c05c8b8d172616b437587532aba23cc400887b0fa200a40208077083a2e041cc805b006901065c9875301722e34375955d11e6224c2ac83c302b23f4c0948fd0805302e45c687530dd65574479889301f6181c0ad855908a20f0c06186c126c9006605a80190f1e00a43848129083a06242d080230392056c0a2856100820e84a8a40418016023c5c640298f1e008c0e48029080e0e9401fc31f2c3a0f02014c0230392060400580790db63e840b180fb0ba1006600c8023827e0192010c1590186081c14d9110803b002c5ca401980160ae445c401382fe05f4008400f82b25932005c99901d900160078005027e002c00c803f0042036c00987c10109004e00e8705027e1364285818d0b42157c106822f02b6004c6e280f3022e14fc0a98029279a0d9c1268fed005611ec3fe878708923f82009d2b3002611ec0ee4021807e157c00e822f004201040528022808302bc0c681a703261c244ec8fec804300fc0c685a10abe04fc117815b00a2008402a807d0082077c3fe91b926c6040408a8fe30976043c1198f1509c2037202ac22f007e157c0288021031a02bc7f18eb501f600946914021803a0084039814f013d014601f80af031a157c00e822f00a2008495990df08f601c4119851f09be02fc073814b08d20802028cfe301f60124691403f827e06fc05a4019800a007402c400b800a0074189800f02e2001400e822f0106002c2af818d1d92060c7f1400b801e002403a86b102fe05f40f3808302e2001401f80510032002a028c083261601440c5841700aa041c6ac403f82fe419a00cc01d032a00647604005801e001401b803f016a02bc2d08b95176e150402b824d11da0bfcaf68b6080af1d4c5d280fb0dd641fc094907a807f00dc0078005007e056402b964d0186065c5d28095176e03eca734057839205640cb82112dc62edc08280fb0b5a49da01fc037001e0014041803f001205fc0be81e700ae0a6476b405782e201ec17f8160807f002401f923f02e2001c0448b8c807f0324004400f800a003c02c801d0159003e00280ad009204fc00581bf016a03e406c95228017020c005800f010a00ca005c0851dad002613d817120f1001600282150012002c01f8093023e002a01fc11f0002136409e892300ae00fc030809108fe42bc0368d7f1be2025c08d403f827a05dc99981f302e500b6000813d005a067c02f8067026e00fa016c2f302dd002e10a80eb0072029c7924009800a0854004800b010203aa005c00900b602d4004802d0012046430e8c4d042a082404680690016348c07d8f24811b027430680cb025a3c946cf8f2b101e13942ee4069882605246308609027100b604080e080130024016811902e604dc0f384b3023d00b60638009042a00b4371817b023d00b605e8e4718e618240b2806905dd002600480cb042a03ac07081511eb63d540b480fb0205002604e8d5f024a3182002c0df05fe03bc0888005005a049c046813b101e23e400492b70119049e0778111000a00b417f81311a690446a6582ff01de34d2078c083014e3b22077c427010a104c6dc805701e1037e08881ac80db077408f80610266141403682f0819305fc0d0403f89b204f40ac805702e600fc0bb816b215e01b66bf808300b100fe0b984d9027a248c10680ef007e4fe2033c17f02fa147a02fc05709b2095499981dd27f2012c1ae805e802f019c0a1801680cf077409380df02f1005e00b8172800f01b4003403580ce001a004c009006901a60648006802b00540344183802a09d20bfc00905750486004812082fb002415b4025804a001a024c049000d01d60048074821700240854157ae16001a08bc157022d029e00480a7000d05be00a816e82f700540f64039802a00e20bcc0152ed505de00a844682eb) (q (ReplayFast.packedGroup 5 0x5640164015800e0bfc0098007001607240e081590012069c001802d000a03840ae801e8027001c001800901ae0712005c00b0e1200240018013002a0e7c67687531da6075c7d040158e12001c00481a720a201e40b28f9080270ea4003400b800e006c004c0090106000c005800100c23b246bf8849009e4e6c3e282f103b1002e00480830346000c76540098006005400380090016003c02e8123063e0e8c00984010392587c91192b306b609e473540138092001a005c00700160094002800900061c240314009800e07240868181000e1ea40de810d039215840b982ff000e002407087a90392053c3f38071002e070c1d18401002606f4086820f0006158401f969d263a0f6c265803b0072054428a81411b4e044a00bc013000600560ac81f88027001c3d4814f0fce01c40868003039200542b08017002605ac2bb8270802f001c0e481c301320fd407b4015800e0434005c1c9030100260e480090302000c00580068013000c00380090017009476b40098012002c00383a30392587c91c87a9001d002e00384012b8600240e482ff2c3e005495981ad000a000c0a6815d01c23c6475281d11e850026003840100160d44ae1800921520f4400181c900660c8c2bb83f5054d002e00483d1000e10040e4800b2b86005c06980750d6224441918032802f26442bc803280170ebc0034009800607240048561040d00260018009009e081a004c1c9002d000e00480030136002c00480030146072407f8017ae060112005c00900060564003800b002e0ebc146835e8007001400180070016006400e819d1f42001400380030016006400e80490819007620088cd001d006600380030092002c0e490df052a0604200800f063e086c7354017800a001c0d380030b5a002c0e4819d01763f4a005c00b0012005c34287452d6a030a00bc00700161dec3a28709002e1e047354017800e002c384877b0006437c054400b8006001c0e4800b001e106c00b806b064a0ea41408382802f001c001800b001e199c384400b801600240ac94c3000600240e483c70061002e00387090cce06cc00383a308020124146804705590026003829900920024005400f91720014026400b800a000c05094cb01a9000e0018007021a04ac00340038016072400b800b001e04f4003841f2b561ea4086820f0392047c06d8197097613041f3958702aa03cc0b981e704aa0f5c00180bd0dc6236cb628ced1c12391c03c400f800e1ea43f381af001e047c01384c10161003e0e480168017001c3f3810d043a003c053800b000e1f9c0e4817900861ea40a3841f05e64f2c1d781b903fe0a6411a874923ea) (ReplayFast.packedGroup 3 0x37000e004c0008159016a002c00481a70ef600ac15c806f025d000600980930106001c00087a9002600240018577000a0034090800f01c90036002800700021ea400985770af2000c0b1800f005600343c583af010d003e003800900ea0ebcb4e9612801b020c0018ecc800b001c00087a9002615dc041800304f605c40088efb01663bfa000c0050026000c0068159010600040308d7f009608b4a3280f105e203f2006c00b001d001600280150026002c0048003000e0bb400b843d001e04cc75d8159001a07dc0534017802a00240018052800b0014009800b000e00240d38175001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34604 : (runProg 6 (evenMask 217) (s34604,get4 s34604 0) p34604).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h42 h60 h63 h64 h80 h84 h88 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34604 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,Z7318,(R u1 Z3 1)⟩,⟨Z615,(R (R Z4707 u63 63) u127 127),Z615,Z615⟩,⟨(R u93 Z1527 93),(R Z5275 u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2332 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z150,Z3672,(R (R (R Z7466 u16 16) u80 80) u104 104),Z150⟩,⟨(R u88 (R u84 Z1021 84) 88),Z4839,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1815,Z5523,Z1815,Z1815⟩,⟨(R u49 Z2532 49),Z6632,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z300,Z3979,(R Z7689 u104 104),Z300⟩,⟨(R u88 (R u84 Z1239 84) 88),Z4986,(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨Z1967,(R Z5678 u126 126),Z1967,Z1967⟩,⟨(R Z2782 u126 126),Z6863,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z508 u106 106),Z4331,(R (R Z7814 u64 64) u104 104),(R Z508 u106 106)⟩,⟨Z1407,Z5127,Z1407,Z1407⟩,⟨Z2236,(R (R Z5972 u16 16) u80 80),Z2236,Z2236⟩,⟨(R Z3051 u127 127),Z7089,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3496,(R (R (R Z7403 u16 16) u80 80) u104 104),(R u65 Z30 65)⟩,⟨Z714,Z4741,Z714,Z714⟩,⟨(R u93 Z1590 93),Z5419,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6368,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z182,Z3735,(R (R (R Z7485 u16 16) u64 64) u80 80),Z182⟩,⟨(R u29 Z1050 29),Z4872,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1833,(R (R Z5558 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u49 Z2587 49),(R Z6723 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z340,Z4051,Z7715,Z340⟩,⟨(R u93 Z1286 93),Z5023,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5723 u126 126),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2843,(R (R Z6936 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z542,Z4422,(R Z7842 u64 64),Z542⟩,⟨(R u60 Z1432 60),Z5161,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2252 60),Z6052,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7199 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3570,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z63 65)⟩,⟨(R Z773 u80 80),Z4771,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5452 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6444,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z250,Z3794,Z7517,Z250⟩,⟨(R u88 Z1122 88),Z4916,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1859,(R Z5596 u126 126),Z1859,Z1859⟩,⟨Z2628,(R (R Z6780 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u88 Z385 88),Z4138,(R Z7743 u104 104),(R u88 Z385 88)⟩,⟨Z1336,Z5061,Z1336,Z1336⟩,⟨(R u45 (R u42 Z2084 42) 45),Z5775,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u49 Z2895 49),Z6957,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z561,Z4515,Z561,Z561⟩,⟨(R u29 Z1472 29),Z5217,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6224,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3318,(R Z7257 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3632,(R (R Z7450 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u84 Z923 84),(R (R Z4812 u63 63) u127 127),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1759 u106 106),(R (R Z5480 u63 63) u127 127),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2513 113),Z6564,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z284,Z3860,Z7548,Z284⟩,⟨(R u88 Z1180 88),Z4960,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5641 u126 126),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2726 113),Z6834,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u42 Z466 42),(R (R Z4188 u63 63) u127 127),Z7782,(R u42 Z466 42)⟩,⟨Z1358,(R (R Z5101 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2197,Z5853,Z2197,Z2197⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7069 u16 16) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z588 u16 16),Z4606,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1493 93),Z5243,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),(R (R Z6307 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3359,(R (R Z7298 u16 16) u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3454,(R Z7345 u104 104),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4716 u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1532 93),Z5281,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 (R u42 Z2336 42) 45),(R (R Z6340 u16 16) u80 80),(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3679,(R (R Z7471 u16 16) u80 80),(R Z164 u20 20)⟩,⟨(R u84 Z1025 84),(R (R Z4848 u63 63) u127 127),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1821,(R Z5530 u126 126),Z1821,Z1821⟩,⟨(R u113 Z2552 113),(R Z6652 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z314,Z4016,(R Z7697 u104 104),Z314⟩,⟨(R u88 Z1243 88),Z4997,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R Z1971 u104 104),(R (R Z5697 u63 63) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2786 u126 126),(R Z6873 u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z512,Z4355,Z7821,Z512⟩,⟨Z1411,(R Z5136 u126 126),Z1411,Z1411⟩,⟨Z2240,Z5992,Z2240,Z2240⟩,⟨(R u60 Z3060 60),(R Z7180 u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨Z35,Z3503,(R (R Z7408 u16 16) u80 80),Z35⟩,⟨(R Z720 u80 80),Z4751,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5427,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6380,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3758,Z7490,(R u84 Z186 84)⟩,⟨(R u93 Z1076 93),(R Z4896 u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,(R (R Z5576 u63 63) u127 127),Z1837,Z1837⟩,⟨(R u49 Z2591 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z346 103),Z4083,(R Z7722 u64 64),(R u103 Z346 103)⟩,⟨Z1304,Z5042,Z1304,Z1304⟩,⟨Z2042,(R Z5741 u126 126),Z2042,Z2042⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6940 u16 16) u80 80),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z546,Z4450,Z546,Z546⟩,⟨(R u84 Z1444 84),Z5179,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u60 (R u42 Z2256 42) 60),Z6092,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,⟨(R Z3180 u64 64),Z7204,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,(R (R Z7437 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4780,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5459,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6508,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z261,Z3811,Z7522,Z261⟩,⟨(R u88 Z1134 88),Z4923,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1866 u104 104),Z5603,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2651 u20 20),(R (R (R Z6785 u16 16) u80 80) u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u1 Z408 1),Z4151,(R Z7753 u64 64),(R u1 Z408 1)⟩,⟨Z1344,Z5067,Z1344,Z1344⟩,⟨(R Z2133 u106 106),(R Z5784 u126 126),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2928 113),Z6995,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z565,(R Z4545 u126 126),Z565,Z565⟩,⟨(R u29 Z1476 29),Z5223,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2297 45),Z6252,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3323,(R Z7266 u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,(R (R Z7454 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z953,Z4822,Z953,Z953⟩,⟨(R Z1763 u106 106),(R (R Z5498 u63 63) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2517 113),Z6584,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z288,Z3866,Z7554,Z288⟩,⟨Z1193,(R (R Z4965 u63 63) u127 127),Z1193,Z1193⟩,⟨Z1936,(R Z5648 u126 126),Z1936,Z1936⟩,⟨Z2747,Z6842,Z2747,Z2747⟩⟩,⟨⟨Z476,Z4210,(R Z7795 u64 64),Z476⟩,⟨Z1368,Z5109,Z1368,Z1368⟩,⟨Z2211,(R (R Z5859 u63 63) u127 127),Z2211,Z2211⟩,⟨Z2999,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2999,Z2999⟩⟩,⟨⟨Z594,(R Z4615 u126 126),Z594,Z594⟩,⟨(R u93 Z1499 93),(R Z5256 u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2318 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3392,(R (R Z7302 u16 16) u80 80),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,(R (R Z7376 u64 64) u104 104),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4729 u63 63) u126 126) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1555 29),Z5299,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z172,Z3708,(R (R Z7476 u16 16) u80 80),Z172⟩,⟨(R u84 Z1030 84),(R Z4857 u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1825,(R Z5540 u126 126),Z1825,Z1825⟩,⟨(R u113 Z2556 113),(R Z6670 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z328,Z4036,(R Z7705 u104 104),Z328⟩,⟨(R u88 Z1247 88),Z5006,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R Z1976 u104 104),Z5708,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2809 u63 63),Z6903,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z522,(R (R Z4368 u63 63) u127 127),Z7830,Z522⟩,⟨Z1416,Z5144,Z1416,Z1416⟩,⟨(R u42 Z2244 42),Z6008,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u60 Z3067 60),(R (R Z7191 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3528,(R (R Z7413 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z745 u16 16),Z4756,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5434,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R Z2457 u16 16),Z6396,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z221 65),Z3762,Z7495,(R u65 Z221 65)⟩,⟨Z1095,(R (R (R Z4903 u63 63) u126 126) u127 127),Z1095,Z1095⟩,⟨Z1844,(R Z5582 u126 126),Z1844,Z1844⟩,⟨(R u113 Z2605 113),Z6758,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z357,Z4100,(R Z7732 u64 64),Z357⟩,⟨Z1316,Z5047,Z1316,Z1316⟩,⟨Z2046,(R Z5748 u126 126),Z2046,Z2046⟩,⟨(R u88 Z2870 88),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z551,(R (R Z4466 u63 63) u127 127),Z551,Z551⟩,⟨Z1451,(R (R Z5186 u63 63) u127 127),Z1451,Z1451⟩,⟨(R u60 Z2261 60),Z6136,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3310,Z7238,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R (R Z7441 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4800,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,Z5464,Z1712,Z1712⟩,⟨(R u49 Z2505 49),Z6524,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z265,Z3825,Z7532,Z265⟩,⟨Z1146,Z4931,Z1146,Z1146⟩,⟨Z1871,Z5613,Z1871,Z1871⟩,⟨(R u84 Z2670 84),(R (R Z6789 u16 16) u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z440 65),Z4156,Z7766,(R u65 Z440 65)⟩,⟨Z1349,Z5088,Z1349,Z1349⟩,⟨(R u42 Z2156 42),Z5803,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u42 Z2952 42),(R Z7009 u104 104),(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨Z573,(R (R Z4550 u63 63) u127 127),Z573,Z573⟩,⟨(R u93 Z1485 93),Z5231,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2301 45),Z6272,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3333,Z7273,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3645,(R (R Z7458 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R Z960 u20 20),Z4827,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1788 u39 39),(R (R Z5505 u63 63) u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2522,(R Z6598 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z292,Z3875,Z7564,Z292⟩,⟨(R u88 Z1231 88),Z4974,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1945,Z5654,Z1945,Z1945⟩,⟨Z2754,Z6849,Z2754,Z2754⟩⟩,⟨⟨Z486,(R Z4247 u126 126),(R Z7801 u104 104),Z486⟩,⟨Z1378,(R (R Z5114 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2220,(R (R (R Z5868 u63 63) u126 126) u127 127),Z2220,Z2220⟩,⟨(R Z3025 u63 63),(R (R Z7079 u16 16) u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z601,(R (R Z4620 u63 63) u127 127),Z601,Z601⟩,⟨(R u29 Z1503 29),Z5262,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2322 109),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3399,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,(R (R Z7398 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z693 u16 16),Z4733,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z5306 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),Z6352,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z178,Z3716,(R (R Z7481 u16 16) u80 80),Z178⟩,⟨(R u88 (R u84 Z1034 84) 88),Z4863,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1829,(R Z5549 u126 126),Z1829,Z1829⟩,⟨(R u49 Z2576 49),Z6704,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4046 u63 63) u127 127),(R Z7710 u104 104),(R u103 Z333 103)⟩,⟨(R u29 Z1260 29),(R (R Z5011 u63 63) u127 127),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2022 103),(R Z5715 u126 126),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2823 103),Z6927,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z536,Z4386,(R Z7836 u64 64),Z536⟩,⟨(R u60 Z1423 60),Z5152,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2248 60),Z6024,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7195 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3536,(R (R Z7418 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z750,(R Z4766 u126 126),Z750,Z750⟩,⟨(R u88 Z1643 88),Z5443,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6424,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3767,Z7512,(R u65 Z233 65)⟩,⟨(R Z1116 u24 24),Z4909,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1852,Z5588,Z1852,Z1852⟩,⟨(R u113 Z2615 113),Z6770,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4119 u63 63) u127 127),Z7736,(R (R Z377 u16 16) u24 24)⟩,⟨Z1323,(R (R (R Z5056 u63 63) u126 126) u127 127),Z1323,Z1323⟩,⟨Z2050,Z5757,Z2050,Z2050⟩,⟨Z2877,Z6950,Z2877,Z2877⟩⟩,⟨⟨Z557,(R (R Z4510 u63 63) u127 127),Z557,Z557⟩,⟨(R u29 Z1468 29),Z5208,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2277,Z6192,Z2277,Z2277⟩,⟨(R (R Z3314 u126 126) u127 127),Z7245,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u1 Z91 1)⟩,⟨(R Z906 u20 20),Z4804,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1735,Z5475,Z1735,Z1735⟩,⟨(R u113 Z2509 113),(R Z6540 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z276,Z3840,Z7536,Z276⟩,⟨(R Z1170 u24 24),Z4952,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5623 u126 126),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2694 49),Z6809,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z455,(R Z4183 u126 126),(R Z7771 u104 104),Z455⟩,⟨Z1354,Z5093,Z1354,Z1354⟩,⟨(R u42 Z2160 42),(R Z5809 u126 126),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u60 (R u42 Z2962 42) 60),Z7016,(R u60 (R u42 Z2962 42) 60),(R u60 (R u42 Z2962 42) 60)⟩⟩,⟨⟨Z580,Z4575,Z580,Z580⟩,⟨(R u93 Z1489 93),Z5237,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2305 45),(R (R Z6296 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3351,(R Z7282 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3653,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),Z4834,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R u103 Z1797 103),Z5516,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2526 49),(R Z6620 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z296,Z3879,(R (R Z7611 u64 64) u104 104),Z296⟩,⟨(R u88 Z1235 88),Z4979,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1949,(R (R Z5662 u63 63) u127 127),Z1949,Z1949⟩,⟨Z2772,(R Z6856 u104 104),Z2772,Z2772⟩⟩,⟨⟨Z497,Z4314,(R Z7806 u104 104),Z497⟩,⟨Z1396,Z5122,Z1396,Z1396⟩,⟨Z2225,Z5956,Z2225,Z2225⟩,⟨(R (R Z3047 u124 124) u127 127),Z7084,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z611,(R (R Z4691 u63 63) u127 127),Z611,Z611⟩,⟨(R u29 Z1507 29),(R (R Z5267 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2328 109),(R (R Z6324 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3427,Z7311,Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3437,(R Z7319 u64 64),(R u1 Z5 1)⟩,⟨(R Z616 u80 80),(R (R Z4708 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z5276 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2333 45),(R (R Z6332 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z159,Z3674,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z159⟩,⟨(R u88 (R u84 Z1022 84) 88),Z4840,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1818,Z5526,Z1818,Z1818⟩,⟨(R u113 Z2549 113),Z6644,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z302,Z3980,Z7690,Z302⟩,⟨(R u88 (R u84 Z1240 84) 88),(R Z4989 u126 126),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z1968,(R (R Z5679 u63 63) u127 127),Z1968,Z1968⟩,⟨Z2783,Z6864,Z2783,Z2783⟩⟩,⟨⟨(R Z509 u106 106),Z4334,(R Z7815 u104 104),(R Z509 u106 106)⟩,⟨Z1408,Z5128,Z1408,Z1408⟩,⟨Z2237,Z5976,Z2237,Z2237⟩,⟨(R u60 Z3054 60),Z7092,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,(R (R Z7404 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z715,Z4742,Z715,Z715⟩,⟨(R u93 Z1591 93),Z5420,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2412 109),Z6374,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3737,(R (R Z7486 u16 16) u80 80),(R u84 Z183 84)⟩,⟨(R u29 Z1051 29),(R Z4874 u126 126),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1834,Z5572,Z1834,Z1834⟩,⟨(R u49 Z2588 49),Z6725,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4054,Z7716,(R u103 Z341 103)⟩,⟨(R u93 Z1287 93),Z5025,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z5724 u63 63) u127 127),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2846,(R (R Z6937 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z543,Z4426,(R Z7845 u64 64),Z543⟩,⟨Z1440,(R Z5163 u126 126),Z1440,Z1440⟩,⟨(R u42 Z2253 42),Z6060,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7200 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,(R (R Z7434 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z774 u80 80),Z4773,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5453 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2484 u80 80),Z6496,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z255,Z3795,Z7518,Z255⟩,⟨(R u88 Z1124 88),(R Z4919 u126 126),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1860,(R (R Z5597 u63 63) u127 127),Z1860,Z1860⟩,⟨(R u60 Z2633 60),(R (R Z6782 u16 16) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u88 Z391 88),Z4142,(R Z7745 u104 104),(R u88 Z391 88)⟩,⟨Z1337,Z5062,Z1337,Z1337⟩,⟨(R u45 (R u42 Z2089 42) 45),(R (R Z5778 u63 63) u127 127),(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩,⟨Z2916,Z6987,Z2916,Z2916⟩⟩,⟨⟨Z562,Z4518,Z562,Z562⟩,⟨(R u29 Z1473 29),Z5218,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6228,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3319,Z7259,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3633,(R (R Z7451 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z926,Z4813,Z926,Z926⟩,⟨(R Z1760 u106 106),Z5494,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2514 113),(R Z6572 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z285,Z3861,Z7549,Z285⟩,⟨(R u88 Z1181 88),Z4961,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1924,(R (R Z5642 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2734,Z6839,Z2734,Z2734⟩⟩,⟨⟨Z471,Z4195,(R Z7786 u64 64),Z471⟩,⟨Z1359,Z5103,Z1359,Z1359⟩,⟨Z2198,(R Z5855 u126 126),Z2198,Z2198⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7071 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4607,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5245 u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2315 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3372,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3455,(R Z7361 u64 64),(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z4718 u63 63) u127 127),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1534 93),(R Z5283 u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2337 45),(R (R Z6341 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3689,(R (R Z7472 u16 16) u80 80),(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1026 84) 88),Z4850,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1822,(R (R Z5531 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u113 Z2553 113),Z6656,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z317,Z4027,Z7698,Z317⟩,⟨(R u88 (R u84 Z1244 84) 88),(R Z5000 u126 126),(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨(R Z1972 u104 104),(R (R Z5701 u63 63) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2787,Z6875,Z2787,Z2787⟩⟩,⟨⟨Z518,(R Z4362 u126 126),(R Z7822 u64 64),Z518⟩,⟨Z1412,(R (R Z5137 u63 63) u127 127),Z1412,Z1412⟩,⟨Z2241,Z5996,Z2241,Z2241⟩,⟨(R u60 Z3061 60),Z7182,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,(R (R Z7409 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z721 u80 80),Z4753,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5429 u126 126),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2435,Z6384,Z2435,Z2435⟩⟩,⟨⟨(R u84 Z187 84),Z3759,Z7491,(R u84 Z187 84)⟩,⟨(R u93 Z1082 93),(R (R Z4897 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1838,Z5577,Z1838,Z1838⟩,⟨(R u113 Z2602 113),Z6753,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z347,Z4086,Z7724,Z347⟩,⟨Z1307,Z5043,Z1307,Z1307⟩,⟨Z2043,(R (R Z5742 u63 63) u127 127),Z2043,Z2043⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6941 u16 16) u80 80),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z547,Z4452,Z547,Z547⟩,⟨Z1445,(R Z5181 u126 126),Z1445,Z1445⟩,⟨(R u42 Z2257 42),Z6096,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R Z3181 u64 64),Z7208,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,(R (R Z7438 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4782 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5460,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2490 49),Z6512,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z262,Z3818,Z7524,Z262⟩,⟨(R u88 Z1135 88),Z4925,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z1867 u104 104),(R Z5606 u126 126),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u84 Z2664 84),(R (R Z6786 u16 16) u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u1 Z414 1),Z4152,(R Z7758 u64 64),(R u1 Z414 1)⟩,⟨Z1345,Z5069,Z1345,Z1345⟩,⟨(R u42 Z2150 42),(R (R Z5785 u63 63) u127 127),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u113 Z2933 113),Z6998,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z567,(R Z4546 u126 126),Z567,Z567⟩,⟨(R u29 Z1477 29),Z5224,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2298 45),Z6260,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3325,(R Z7269 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,(R (R Z7455 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R Z957 u20 20),(R Z4824 u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1765,Z5499,Z1765,Z1765⟩,⟨(R u113 Z2518 113),Z6588,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z289,Z3868,Z7555,Z289⟩,⟨(R u88 (R u84 Z1228 84) 88),Z4968,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1937,(R (R Z5649 u63 63) u127 127),Z1937,Z1937⟩,⟨Z2748,Z6843,Z2748,Z2748⟩⟩,⟨⟨(R u42 Z477 42),Z4219,(R Z7797 u104 104),(R u42 Z477 42)⟩,⟨Z1369,Z5110,Z1369,Z1369⟩,⟨Z2212,(R (R (R Z5862 u63 63) u126 126) u127 127),Z2212,Z2212⟩,⟨(R u60 Z3003 60),(R (R Z7076 u16 16) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z595,(R Z4616 u126 126),Z595,Z595⟩,⟨Z1500,(R (R Z5257 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u109 Z2319 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3393,(R (R Z7303 u16 16) u80 80),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,Z7383,(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4730 u63 63) u126 126) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1556 29),(R Z5301 u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2359 109),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3710,(R (R Z7477 u16 16) u80 80),(R u84 Z175 84)⟩,⟨(R u84 Z1031 84),(R (R Z4858 u63 63) u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1826,(R (R Z5541 u63 63) u127 127),Z1826,Z1826⟩,⟨(R u113 Z2557 113),Z6680,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z329,(R Z4043 u126 126),(R Z7706 u104 104),Z329⟩,⟨(R u88 Z1251 88),Z5007,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R u103 Z2015 103),Z5711,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2810 u39 39),Z6911,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z531,Z4370,(R Z7831 u64 64),Z531⟩,⟨(R u60 Z1417 60),(R Z5146 u126 126),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 (R u42 Z2245 42) 60),Z6012,(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,⟨(R u60 Z3068 60),(R (R Z7192 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3531,(R (R Z7414 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z746 u16 16),Z4757,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5439,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6408,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,Z7497,(R u65 Z226 65)⟩,⟨Z1102,Z4904,Z1102,Z1102⟩,⟨Z1846,(R (R Z5583 u63 63) u127 127),Z1846,Z1846⟩,⟨(R u113 Z2612 113),Z6761,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z360,(R Z4115 u126 126),(R Z7733 u104 104),Z360⟩,⟨Z1317,(R (R Z5050 u63 63) u127 127),Z1317,Z1317⟩,⟨Z2047,(R (R Z5749 u63 63) u127 127),Z2047,Z2047⟩,⟨Z2871,Z6946,Z2871,Z2871⟩⟩,⟨⟨Z554,(R (R Z4467 u63 63) u127 127),Z554,Z554⟩,⟨(R u84 Z1453 84),(R Z5188 u126 126),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u60 Z2262 60),(R (R Z6176 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),Z7239,(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨Z88,Z3614,(R (R Z7442 u16 16) u80 80),Z88⟩,⟨(R u113 (R u65 Z876 65) 113),Z4801,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u42 Z1723 42),Z5468,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2506 113),Z6528,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z267,Z3827,Z7533,Z267⟩,⟨Z1148,Z4933,Z1148,Z1148⟩,⟨(R u45 Z1879 45),(R Z5615 u126 126),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u84 Z2673 84),(R (R Z6790 u16 16) u80 80),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z441 65),Z4175,(R Z7767 u64 64),(R u65 Z441 65)⟩,⟨Z1350,Z5089,Z1350,Z1350⟩,⟨(R u42 Z2157 42),(R Z5805 u126 126),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u60 (R u42 Z2958 42) 60),(R Z7010 u104 104),(R u60 (R u42 Z2958 42) 60),(R u60 (R u42 Z2958 42) 60)⟩⟩,⟨⟨Z574,(R (R Z4551 u63 63) u127 127),Z574,Z574⟩,⟨(R u93 Z1486 93),(R Z5233 u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2302 45),Z6284,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3335,Z7275,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3647,(R (R Z7459 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u84 Z967 84),Z4828,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1789,(R (R (R Z5508 u63 63) u126 126) u127 127),Z1789,Z1789⟩,⟨(R u49 Z2523 49),(R Z6600 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z293,Z3876,(R Z7565 u64 64),Z293⟩,⟨(R u88 (R u84 Z1232 84) 88),Z4975,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1946,Z5658,Z1946,Z1946⟩,⟨Z2758,Z6850,Z2758,Z2758⟩⟩,⟨⟨Z488,(R (R Z4250 u63 63) u127 127),(R (R Z7802 u64 64) u104 104),Z488⟩,⟨Z1380,Z5116,Z1380,Z1380⟩,⟨Z2222,(R (R (R Z5871 u63 63) u126 126) u127 127),Z2222,Z2222⟩,⟨Z3041,(R (R Z7080 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z605,(R Z4685 u126 126),Z605,Z605⟩,⟨(R u29 Z1504 29),Z5263,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2323 109),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3403,Z7307,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R (R Z7400 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z694 u16 16),Z4736,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1580 93),(R Z5308 u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2386 45),Z6360,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u84 Z179 84),Z3718,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u84 Z179 84)⟩,⟨(R u84 Z1035 84),Z4864,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1830,(R (R Z5550 u63 63) u127 127),Z1830,Z1830⟩,⟨(R u49 Z2578 49),(R Z6712 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z334,(R (R Z4047 u63 63) u127 127),(R (R Z7711 u64 64) u104 104),Z334⟩,⟨(R u29 Z1261 29),Z5016,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5716 u63 63) u127 127),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R Z2835 u127 127),(R (R Z6932 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z537,Z4402,(R Z7839 u64 64),Z537⟩,⟨Z1425,(R Z5155 u126 126),Z1425,Z1425⟩,⟨Z2249,(R Z6026 u64 64),Z2249,Z2249⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7196 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3540,(R (R Z7419 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z767,(R (R Z4767 u63 63) u127 127),Z767,Z767⟩,⟨(R u88 Z1647 88),Z5445,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2467,Z6428,Z2467,Z2467⟩⟩,⟨⟨Z244,Z3773,Z7513,Z244⟩,⟨(R Z1117 u24 24),Z4910,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1853,Z5589,Z1853,Z1853⟩,⟨(R u113 Z2616 113),(R Z6771 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4120 u63 63) u127 127),(R Z7740 u64 64),(R (R Z379 u16 16) u24 24)⟩,⟨Z1327,Z5058,Z1327,Z1327⟩,⟨(R Z2051 u39 39),(R Z5759 u126 126),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u88 Z2879 88),Z6952,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z558,(R (R Z4511 u63 63) u127 127),Z558,Z558⟩,⟨(R u29 Z1469 29),Z5211,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2286,Z6200,Z2286,Z2286⟩,⟨(R (R Z3315 u124 124) u127 127),Z7248,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3618,(R (R Z7446 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R Z907 u20 20),Z4808,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1750,Z5476,Z1750,Z1750⟩,⟨(R u113 Z2510 113),Z6548,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z277,Z3854,Z7537,Z277⟩,⟨(R Z1172 u24 24),Z4954,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1905 109),(R (R Z5624 u63 63) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),Z6830,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z459,(R Z4184 u126 126),(R (R Z7775 u64 64) u104 104),Z459⟩,⟨Z1355,Z5097,Z1355,Z1355⟩,⟨(R u42 Z2161 42),(R (R Z5810 u63 63) u127 127),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u42 Z2965 42),(R Z7030 u64 64),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨Z581,(R Z4583 u126 126),Z581,Z581⟩,⟨(R u93 Z1490 93),Z5238,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3352,(R (R Z7293 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3654,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u65 Z130 65)⟩,⟨(R u84 Z1017 84),(R Z4836 u126 126),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u103 Z1798 103),(R (R Z5520 u63 63) u127 127),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2529 49),(R Z6624 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z297,Z3881,(R Z7622 u64 64),Z297⟩,⟨(R u88 Z1236 88),Z4980,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1950,Z5666,Z1950,Z1950⟩,⟨Z2776,(R Z6857 u104 104),Z2776,Z2776⟩⟩,⟨⟨Z499,Z4318,(R (R Z7807 u64 64) u104 104),Z499⟩,⟨Z1401,Z5123,Z1401,Z1401⟩,⟨Z2229,Z5960,Z2229,Z2229⟩,⟨(R (R Z3048 u124 124) u127 127),Z7085,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4692 u63 63) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1508 29),Z5268,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,(R (R Z6326 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3430,Z7313,Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3451,Z7323,(R u1 Z9 1)⟩,⟨(R Z617 u80 80),(R Z4714 u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1529 93),Z5279,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 (R u42 Z2334 42) 45),(R (R Z6336 u16 16) u80 80),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩⟩,⟨⟨(R Z162 u20 20),Z3675,(R (R Z7468 u16 16) u80 80),(R Z162 u20 20)⟩,⟨(R u84 Z1023 84),Z4844,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1819,Z5527,Z1819,Z1819⟩,⟨(R u113 Z2550 113),Z6648,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z303,Z3983,Z7692,Z303⟩,⟨(R u88 Z1241 88),(R (R Z4990 u63 63) u127 127),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1969,Z5693,Z1969,Z1969⟩,⟨(R Z2784 u126 126),(R Z6868 u64 64),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z510 u106 106),Z4350,Z7818,(R Z510 u106 106)⟩,⟨Z1409,Z5129,Z1409,Z1409⟩,⟨Z2238,Z5980,Z2238,Z2238⟩,⟨(R u60 Z3055 60),(R Z7166 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,(R (R Z7405 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z718 u80 80),Z4747,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1593 93),Z5425,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6376,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3741,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u84 Z184 84)⟩,⟨(R u29 Z1057 29),(R (R Z4875 u63 63) u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1835,Z5573,Z1835,Z1835⟩,⟨(R u49 Z2589 49),Z6726,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z343,Z4062,Z7720,Z343⟩,⟨(R u93 Z1292 93),(R Z5027 u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2029 103),Z5738,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2852,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2852,Z2852⟩⟩,⟨⟨Z544,Z4434,(R Z7847 u64 64),Z544⟩,⟨(R u84 Z1441 84),(R (R Z5164 u63 63) u127 127),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u60 (R u42 Z2254 42) 60),Z6068,(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,(R (R Z7435 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z776,Z4775,Z776,Z776⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5455,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6500,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z256,Z3799,Z7519,Z256⟩,⟨(R u88 Z1132 88),(R (R Z4920 u63 63) u127 127),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1864,Z5598,Z1864,Z1864⟩,⟨(R u60 Z2639 60),(R (R Z6783 u16 16) u80 80),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4146,(R (R Z7747 u64 64) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1341,Z5063,Z1341,Z1341⟩,⟨(R u109 Z2121 109),(R Z5781 u126 126),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2921 113),(R Z6993 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z563,Z4534,Z563,Z563⟩,⟨(R u29 Z1474 29),(R Z5220 u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2293 u124 124),(R (R Z6236 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3320,(R Z7264 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3635,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z103 1)⟩,⟨Z934,Z4815,Z934,Z934⟩,⟨Z1761,Z5495,Z1761,Z1761⟩,⟨(R u113 Z2515 113),Z6576,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z286,Z3863,Z7550,Z286⟩,⟨(R u88 Z1184 88),Z4962,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1927,(R Z5645 u126 126),Z1927,Z1927⟩,⟨Z2738,(R Z6840 u104 104),Z2738,Z2738⟩⟩,⟨⟨(R u42 Z472 42),Z4202,(R Z7790 u64 64),(R u42 Z472 42)⟩,⟨Z1360,Z5104,Z1360,Z1360⟩,⟨Z2209,(R (R Z5856 u63 63) u127 127),Z2209,Z2209⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z7072 u16 16) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R Z591 u16 16),Z4608,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z5246 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2316 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3384,(R (R Z7300 u16 16) u80 80),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,(R Z7369 u64 64),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4719 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1553,(R (R Z5284 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u45 Z2338 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z166 u20 20),Z3691,(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z166 u20 20)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z4854,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1823,Z5533,Z1823,Z1823⟩,⟨(R u113 Z2554 113),Z6664,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z322 u39 39),Z4032,Z7699,(R Z322 u39 39)⟩,⟨(R u88 (R u84 Z1245 84) 88),(R (R Z5001 u63 63) u127 127),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨(R Z1973 u104 104),(R (R Z5704 u63 63) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2791,(R Z6877 u64 64),Z2791,Z2791⟩⟩,⟨⟨Z519,(R Z4363 u126 126),Z7824,Z519⟩,⟨Z1413,Z5139,Z1413,Z1413⟩,⟨Z2242,(R Z6000 u104 104),Z2242,Z2242⟩,⟨(R u60 Z3062 60),(R (R Z7188 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨Z722,Z4754,Z722,Z722⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5430 u63 63) u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2446,Z6388,Z2446,Z2446⟩⟩,⟨⟨Z189,Z3760,Z7492,Z189⟩,⟨(R u93 Z1083 93),(R Z4899 u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1839,(R Z5579 u126 126),Z1839,Z1839⟩,⟨(R u113 Z2603 113),Z6755,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z353,Z4087,Z7730,Z353⟩,⟨Z1309,(R Z5045 u126 126),Z1309,Z1309⟩,⟨Z2044,(R Z5745 u126 126),Z2044,Z2044⟩,⟨Z2867,(R (R Z6943 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z548,(R Z4462 u126 126),Z548,Z548⟩,⟨(R u84 Z1447 84),(R (R Z5182 u63 63) u127 127),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u60 (R u42 Z2258 42) 60),(R (R Z6110 u16 16) u80 80),(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,⟨(R Z3182 u64 64),Z7209,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3593,(R (R Z7439 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4783 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5462 u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2491 49),Z6516,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z263,Z3821,Z7525,Z263⟩,⟨(R u88 Z1137 88),Z4926,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1869 u104 104),(R (R Z5607 u63 63) u127 127),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2666,(R (R Z6787 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨Z429,Z4154,Z7760,Z429⟩,⟨Z1346,(R Z5071 u126 126),Z1346,Z1346⟩,⟨(R u42 Z2151 42),(R (R (R Z5788 u63 63) u126 126) u127 127),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2946,(R Z7001 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z568,(R Z4547 u126 126),Z568,Z568⟩,⟨(R u29 Z1483 29),Z5229,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2299 45),(R Z6262 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3327,(R (R Z7271 u64 64) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,(R (R Z7456 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R Z958 u20 20),(R (R Z4825 u63 63) u127 127),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1786 u39 39),(R Z5501 u126 126),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2519 113),Z6592,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z290,Z3873,Z7559,Z290⟩,⟨(R u88 Z1229 88),Z4970,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1940,(R (R (R Z5652 u63 63) u126 126) u127 127),Z1940,Z1940⟩,⟨Z2749,(R Z6847 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R u42 Z478 42),Z4239,(R Z7798 u104 104),(R u42 Z478 42)⟩,⟨Z1370,Z5111,Z1370,Z1370⟩,⟨Z2217,(R Z5864 u126 126),Z2217,Z2217⟩,⟨(R u60 Z3009 60),(R (R Z7077 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z599,(R (R Z4618 u63 63) u127 127),Z599,Z599⟩,⟨(R u29 Z1501 29),Z5258,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2320 109),(R (R Z6315 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3394,(R (R Z7304 u16 16) u80 80),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,(R Z7387 u64 64),(R u65 Z24 65)⟩,⟨Z671,(R (R (R Z4731 u63 63) u126 126) u127 127),Z671,Z671⟩,⟨(R u29 Z1564 29),(R (R Z5302 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2364 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z176,Z3712,(R (R (R Z7478 u16 16) u64 64) u80 80),Z176⟩,⟨(R u88 (R u84 Z1032 84) 88),Z4859,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1827,Z5545,Z1827,Z1827⟩,⟨(R u113 Z2558 113),Z6692,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4044 u126 126),(R Z7707 u104 104),(R u103 Z330 103)⟩,⟨Z1254,Z5008,Z1254,Z1254⟩,⟨(R u103 Z2016 103),Z5712,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2816 103),(R (R Z6917 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z533,Z4374,(R Z7832 u64 64),Z533⟩,⟨Z1419,(R (R Z5147 u63 63) u127 127),Z1419,Z1419⟩,⟨(R u42 Z2246 42),Z6016,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u60 Z3072 60),(R (R Z7193 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3533,(R (R (R Z7415 u16 16) u80 80) u104 104),(R u1 Z41 1)⟩,⟨(R Z747 u16 16),Z4758,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u88 Z1637 88),(R Z5441 u126 126),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6412,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3764,Z7498,(R u65 Z227 65)⟩,⟨Z1113,Z4906,Z1113,Z1113⟩,⟨Z1847,(R (R (R Z5586 u63 63) u126 126) u127 127),Z1847,Z1847⟩,⟨(R u113 Z2613 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z366,(R (R Z4117 u63 63) u127 127),Z7734,Z366⟩,⟨Z1321,(R Z5052 u126 126),Z1321,Z1321⟩,⟨Z2048,(R (R (R Z5752 u63 63) u126 126) u127 127),Z2048,Z2048⟩,⟨(R u88 Z2873 88),Z6948,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z555,Z4474,Z555,Z555⟩,⟨(R u84 Z1456 84),(R (R Z5189 u63 63) u127 127),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2273,Z6180,Z2273,Z2273⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R Z7240 u104 104),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z89 1)⟩,⟨Z883,Z4802,Z883,Z883⟩,⟨(R u42 Z1729 42),Z5469,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u113 Z2507 113),(R Z6532 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z270,Z3829,Z7534,Z270⟩,⟨Z1167,(R Z4935 u126 126),Z1167,Z1167⟩,⟨(R u45 Z1880 45),(R (R Z5616 u63 63) u127 127),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2675 u124 124),(R (R Z6791 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4176,(R Z7769 u104 104),(R u65 Z447 65)⟩,⟨Z1352,Z5090,Z1352,Z1352⟩,⟨(R u42 Z2158 42),(R (R Z5806 u63 63) u127 127),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u60 Z2959 60),(R Z7011 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z575,(R (R Z4552 u63 63) u127 127),Z575,Z575⟩,⟨(R u93 Z1487 93),(R (R Z5234 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2303 45),Z6288,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3337,Z7278,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3649,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z127 65)⟩,⟨Z979,Z4829,Z979,Z979⟩,⟨(R Z1791 u39 39),Z5510,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2524 49),(R Z6604 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z294,Z3877,(R Z7566 u64 64),Z294⟩,⟨(R u88 (R u84 Z1233 84) 88),(R Z4977 u126 126),(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨Z1947,Z5659,Z1947,Z1947⟩,⟨Z2760,Z6851,Z2760,Z2760⟩⟩,⟨⟨Z491,(R (R Z4251 u63 63) u127 127),(R Z7803 u104 104),Z491⟩,⟨Z1382,Z5117,Z1382,Z1382⟩,⟨Z2223,Z5874,Z2223,Z2223⟩,⟨Z3045,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z606,(R Z4687 u126 126),Z606,Z606⟩,⟨(R u29 Z1505 29),Z5264,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3412,Z7309,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3489,(R (R Z7401 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z695 u16 16),Z4737,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z5309 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2395 45),Z6364,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z180,Z3719,(R (R Z7483 u16 16) u80 80),Z180⟩,⟨(R u84 Z1039 84),(R Z4866 u126 126),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1831,Z5554,Z1831,Z1831⟩,⟨(R u49 Z2579 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4048 u63 63) u127 127),Z7712,(R u103 Z335 103)⟩,⟨(R u29 Z1267 29),(R Z5019 u126 126),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5719,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2840,(R (R Z6933 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z539,Z4406,Z7840,Z539⟩,⟨(R u60 Z1426 60),(R (R Z5156 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2250 60),(R (R Z6042 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3105,(R (R Z7197 u16 16) u80 80),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,(R (R Z7420 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z771 u80 80),Z4769,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u88 Z1650 88),Z5448,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2473,Z6436,Z2473,Z2473⟩⟩,⟨⟨Z247,Z3774,Z7515,Z247⟩,⟨(R Z1119 u24 24),Z4911,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1854,Z5592,Z1854,Z1854⟩,⟨(R u113 Z2617 113),(R Z6778 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z380,Z4123,(R Z7741 u104 104),Z380⟩,⟨Z1330,Z5059,Z1330,Z1330⟩,⟨(R Z2053 u39 39),(R (R Z5760 u63 63) u127 127),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u88 Z2881 88),Z6953,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z559,Z4513,Z559,Z559⟩,⟨(R u29 Z1470 29),Z5213,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6202 u104 104),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7249 u104 104),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3619,(R (R Z7447 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z908,Z4809,Z908,Z908⟩,⟨Z1751,Z5477,Z1751,Z1751⟩,⟨(R u113 Z2511 113),Z6552,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z281,Z3855,Z7546,Z281⟩,⟨(R u88 Z1175 88),Z4955,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 Z1906 109),Z5638,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),(R Z6831 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z460,(R (R Z4186 u63 63) u127 127),Z7776,Z460⟩,⟨Z1356,Z5098,Z1356,Z1356⟩,⟨(R u42 Z2162 42),(R (R Z5813 u63 63) u127 127),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7053 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z585,(R (R Z4587 u63 63) u127 127),Z585,Z585⟩,⟨(R u93 Z1491 93),Z5241,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2312 45),(R (R Z6305 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3355,(R (R Z7296 u16 16) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z141,Z3656,(R (R (R Z7464 u16 16) u80 80) u104 104),Z141⟩,⟨(R u84 Z1018 84),(R (R Z4837 u63 63) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u103 Z1808 103),Z5521,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2530 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z298,Z3973,(R Z7631 u64 64),Z298⟩,⟨(R u88 Z1237 88),Z4981,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z1956,Z5667,Z1956,Z1956⟩,⟨Z2779,(R Z6858 u104 104),Z2779,Z2779⟩⟩,⟨⟨Z502,Z4322,(R Z7809 u104 104),Z502⟩,⟨Z1404,(R Z5125 u126 126),Z1404,Z1404⟩,⟨Z2232,Z5968,Z2232,Z2232⟩,⟨(R Z3049 u124 124),Z7086,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4694,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1509 29),Z5271,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u42 Z2330 42) 45),(R (R Z6328 u16 16) u80 80),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨Z3432,Z7314,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3452,(R Z7331 u64 64),(R u1 Z11 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4715 u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1531 93),Z5280,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u42 Z2335 42) 45),(R (R Z6338 u16 16) u80 80),(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩⟩,⟨⟨Z163,Z3677,(R (R Z7469 u16 16) u80 80),Z163⟩,⟨(R u84 Z1024 84),(R Z4847 u126 126),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1820,Z5528,Z1820,Z1820⟩,⟨(R u113 Z2551 113),(R Z6650 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z308,Z4011,Z7694,Z308⟩,⟨(R u88 Z1242 88),Z4991,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1970,(R Z5696 u126 126),Z1970,Z1970⟩,⟨(R Z2785 u126 126),Z6869,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z511 u106 106),Z4354,Z7820,(R Z511 u106 106)⟩,⟨Z1410,Z5133,Z1410,Z1410⟩,⟨Z2239,Z5988,Z2239,Z2239⟩,⟨(R u60 Z3056 60),(R (R Z7173 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,(R (R Z7407 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z719 u80 80),(R (R Z4750 u63 63) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1606,Z5426,Z1606,Z1606⟩,⟨(R u109 Z2421 109),Z6378,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z185,Z3756,(R (R (R Z7488 u16 16) u64 64) u80 80),Z185⟩,⟨(R u93 Z1070 93),(R (R Z4893 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1836,(R Z5575 u126 126),Z1836,Z1836⟩,⟨(R u49 Z2590 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4070,Z7721,(R u103 Z344 103)⟩,⟨(R u93 Z1293 93),(R (R Z5028 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2041,Z5739,Z2041,Z2041⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6939 u16 16) u80 80),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z545,Z4436,(R Z7852 u64 64),Z545⟩,⟨Z1442,Z5178,Z1442,Z1442⟩,⟨(R u42 Z2255 42),Z6084,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R Z3179 u64 64),Z7202,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R (R (R Z7436 u16 16) u80 80) u104 104),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4779,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5458,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6504 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z259,Z3800,Z7520,Z259⟩,⟨(R u88 Z1133 88),Z4922,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1865 u104 104),Z5599,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u60 Z2645 60),(R (R Z6784 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z406,Z4147,Z7748,Z406⟩,⟨Z1343,Z5064,Z1343,Z1343⟩,⟨(R u109 Z2122 109),(R (R Z5782 u63 63) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2927 113),Z6994,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z564,Z4538,Z564,Z564⟩,⟨(R u29 Z1475 29),(R (R Z5221 u63 63) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6244,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3321,(R Z7265 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,(R (R (R Z7453 u16 16) u80 80) u104 104),(R u1 Z104 1)⟩,⟨Z936,Z4821,Z936,Z936⟩,⟨(R Z1762 u106 106),(R Z5497 u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2516 113),Z6580,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z287,Z3864,Z7553,Z287⟩,⟨Z1190,(R Z4964 u126 126),Z1190,Z1190⟩,⟨Z1930,(R (R Z5646 u63 63) u127 127),Z1930,Z1930⟩,⟨Z2743,Z6841,Z2743,Z2743⟩⟩,⟨⟨(R u42 Z475 42),Z4206,Z7794,(R u42 Z475 42)⟩,⟨Z1362,Z5106,Z1362,Z1362⟩,⟨Z2210,(R Z5858 u126 126),Z2210,Z2210⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z7073 u16 16) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z593,(R Z4614 u126 126),Z593,Z593⟩,⟨(R u93 Z1498 93),Z5247,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2317 109),(R (R Z6311 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3385,(R (R Z7301 u16 16) u80 80),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R Z7372 u104 104),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4720 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1554 29),Z5298,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2339 45),(R (R Z6343 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z167 u20 20),Z3707,(R (R Z7474 u16 16) u80 80),(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z4855,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1824,Z5536,Z1824,Z1824⟩,⟨(R u113 Z2555 113),Z6668,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4035,(R Z7704 u64 64),(R Z323 u39 39)⟩,⟨(R u88 (R u84 Z1246 84) 88),Z5003,(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨(R Z1974 u104 104),(R (R (R Z5707 u63 63) u126 126) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2794,(R (R Z6886 u16 16) u80 80),Z2794,Z2794⟩⟩,⟨⟨Z520,(R (R Z4366 u63 63) u127 127),(R Z7826 u64 64),Z520⟩,⟨Z1414,Z5142,Z1414,Z1414⟩,⟨(R u42 Z2243 42),Z6004,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u60 Z3066 60),(R (R Z7189 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3527,(R (R Z7412 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z724,Z4755,Z724,Z724⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5432,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R Z2456 u64 64),Z6392,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3761,Z7494,(R u1 Z195 1)⟩,⟨Z1091,(R (R Z4900 u63 63) u127 127),Z1091,Z1091⟩,⟨Z1840,(R (R Z5580 u63 63) u127 127),Z1840,Z1840⟩,⟨(R u113 Z2604 113),(R Z6756 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z354,Z4088,(R Z7731 u64 64),Z354⟩,⟨Z1315,(R (R Z5046 u63 63) u127 127),Z1315,Z1315⟩,⟨Z2045,(R (R Z5746 u63 63) u127 127),Z2045,Z2045⟩,⟨Z2868,(R (R Z6944 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z550,(R (R Z4465 u63 63) u127 127),Z550,Z550⟩,⟨(R u84 Z1450 84),Z5183,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u60 Z2259 60),(R (R Z6112 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3183,Z7221,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3594,(R (R Z7440 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4799,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5463 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2497 49),Z6520,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z264,Z3823,Z7529,Z264⟩,⟨Z1140,Z4928,Z1140,Z1140⟩,⟨(R Z1870 u104 104),Z5612,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u84 Z2667 84),(R (R Z6788 u16 16) u80 80),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u65 Z434 65),Z4155,(R Z7762 u64 64),(R u65 Z434 65)⟩,⟨Z1347,(R (R Z5072 u63 63) u127 127),Z1347,Z1347⟩,⟨(R u42 Z2152 42),Z5802,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u60 (R u42 Z2949 42) 60),Z7006,(R u60 (R u42 Z2949 42) 60),(R u60 (R u42 Z2949 42) 60)⟩⟩,⟨⟨Z569,(R (R Z4549 u63 63) u127 127),Z569,Z569⟩,⟨(R u93 Z1484 93),Z5230,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2300 45),Z6270,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3328,Z7272,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,(R (R Z7457 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R Z959 u20 20),Z4826,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1787 u39 39),(R (R Z5502 u63 63) u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2521 113),Z6596,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z291,Z3874,Z7562,Z291⟩,⟨(R u88 Z1230 88),Z4973,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1943,Z5653,Z1943,Z1943⟩,⟨Z2750,(R Z6848 u104 104),Z2750,Z2750⟩⟩,⟨⟨Z480,(R Z4245 u126 126),(R Z7800 u104 104),Z480⟩,⟨Z1375,(R Z5113 u126 126),Z1375,Z1375⟩,⟨Z2219,(R (R Z5865 u63 63) u127 127),Z2219,Z2219⟩,⟨Z3019,(R (R Z7078 u16 16) u80 80),Z3019,Z3019⟩⟩,⟨⟨Z600,(R (R Z4619 u63 63) u127 127),Z600,Z600⟩,⟨(R u29 Z1502 29),Z5259,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2321 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3395,(R (R Z7305 u16 16) u80 80),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,(R Z7396 u64 64),(R u65 Z25 65)⟩,⟨(R Z692 u16 16),(R (R (R Z4732 u63 63) u126 126) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1565 29),Z5303,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2382,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2382,Z2382⟩⟩,⟨⟨(R u84 Z177 84),Z3715,(R (R Z7480 u16 16) u80 80),(R u84 Z177 84)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z4862,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1828,Z5546,Z1828,Z1828⟩,⟨Z2575,Z6696,Z2575,Z2575⟩⟩,⟨⟨Z331,(R (R Z4045 u63 63) u127 127),(R Z7709 u104 104),Z331⟩,⟨(R u29 Z1255 29),(R Z5010 u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2021 103),Z5713,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2819 103),(R Z6924 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z535,Z4378,Z7834,Z535⟩,⟨(R u60 Z1420 60),Z5148,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2247,Z6020,Z2247,Z2247⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R (R Z7194 u16 16) u80 80) u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3534,(R (R Z7417 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z748 u16 16),Z4764,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u88 Z1641 88),(R (R Z5442 u63 63) u127 127),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6416,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,Z7499,(R u65 Z232 65)⟩,⟨Z1114,Z4907,Z1114,Z1114⟩,⟨Z1848,Z5587,Z1848,Z1848⟩,⟨(R u113 Z2614 113),Z6766,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4118 u63 63) u127 127),Z7735,(R (R Z374 u16 16) u24 24)⟩,⟨Z1322,(R (R Z5053 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2049,Z5756,Z2049,Z2049⟩,⟨(R u88 Z2875 88),Z6949,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z556,Z4494,Z556,Z556⟩,⟨(R Z1462 u124 124),(R (R (R Z5192 u63 63) u126 126) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2275,Z6184,Z2275,Z2275⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),Z7242,(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,(R (R Z7444 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R Z905 u20 20),Z4803,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u42 Z1730 42),(R (R Z5472 u63 63) u127 127),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u113 Z2508 113),Z6536,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z275,Z3830,Z7535,Z275⟩,⟨(R Z1169 u24 24),(R (R Z4936 u63 63) u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1894 u39 39),Z5621,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2682 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4182 u126 126),(R Z7770 u104 104),(R u65 Z452 65)⟩,⟨Z1353,Z5091,Z1353,Z1353⟩,⟨(R u42 Z2159 42),Z5807,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u60 (R u42 Z2960 42) 60),(R Z7013 u104 104),(R u60 (R u42 Z2960 42) 60),(R u60 (R u42 Z2960 42) 60)⟩⟩,⟨⟨Z579,Z4555,Z579,Z579⟩,⟨(R u93 Z1488 93),Z5236,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2304 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3339,Z7280,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u65 Z128 65)⟩,⟨Z988,Z4833,Z988,Z988⟩,⟨(R u103 Z1796 103),Z5511,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2525 49),(R Z6608 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z295,Z3878,(R Z7587 u64 64),Z295⟩,⟨(R u88 (R u84 Z1234 84) 88),(R (R Z4978 u63 63) u127 127),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1948,(R Z5661 u126 126),Z1948,Z1948⟩,⟨Z2763,(R Z6855 u64 64),Z2763,Z2763⟩⟩,⟨⟨Z496,(R (R Z4252 u63 63) u127 127),(R Z7805 u104 104),Z496⟩,⟨Z1383,Z5118,Z1383,Z1383⟩,⟨Z2224,Z5938,Z2224,Z2224⟩,⟨(R (R Z3046 u124 124) u127 127),Z7082,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z607,(R (R Z4690 u63 63) u127 127),Z607,Z607⟩,⟨(R u29 Z1506 29),(R Z5266 u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),(R (R Z6323 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3422,Z7310,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3495,(R (R Z7402 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z696,Z4738,Z696,Z696⟩,⟨(R u93 Z1582 93),(R (R (R Z5312 u63 63) u126 126) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2409 109),Z6366,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3733,(R (R Z7484 u16 16) u80 80),(R u84 Z181 84)⟩,⟨(R u29 Z1044 29),(R (R Z4867 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,(R Z5557 u126 126),Z1832,Z1832⟩,⟨(R u49 Z2586 49),Z6722,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z336 103),Z4050,Z7713,(R u103 Z336 103)⟩,⟨(R u93 Z1281 93),(R (R Z5020 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5721,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2841,(R (R Z6935 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z541,(R (R Z4418 u63 63) u127 127),(R Z7841 u64 64),Z541⟩,⟨(R u60 Z1429 60),Z5159,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2251,(R (R Z6043 u16 16) u80 80),Z2251,Z2251⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7198 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,(R (R Z7421 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z772 u80 80),Z4770,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1655 u80 80),Z5449,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2482 u104 104),Z6440,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z249,Z3793,Z7516,Z249⟩,⟨Z1120,Z4912,Z1120,Z1120⟩,⟨Z1858,Z5593,Z1858,Z1858⟩,⟨Z2626,(R (R Z6779 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u88 Z382 88),Z4130,(R Z7742 u104 104),(R u88 Z382 88)⟩,⟨Z1333,Z5060,Z1333,Z1333⟩,⟨Z2083,Z5774,Z2083,Z2083⟩,⟨(R u88 Z2884 88),Z6955,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z560,Z4514,Z560,Z560⟩,⟨(R u29 Z1471 29),Z5216,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2290 u106 106),Z6210,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3317,Z7251,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,(R (R Z7448 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u84 Z920 84),(R Z4811 u126 126),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1754,(R Z5479 u126 126),Z1754,Z1754⟩,⟨(R u113 Z2512 113),Z6560,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z282,Z3857,Z7547,Z282⟩,⟨(R u88 Z1179 88),Z4957,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5639,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2720 113),Z6833,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z465,(R (R Z4187 u63 63) u127 127),(R Z7781 u64 64),Z465⟩,⟨Z1357,(R Z5100 u126 126),Z1357,Z1357⟩,⟨Z2189,(R (R (R Z5816 u63 63) u126 126) u127 127),Z2189,Z2189⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7068 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4588 u63 63) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1492 93),Z5242,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2313 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3357,(R (R Z7297 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z146,Z3668,(R (R (R Z7465 u16 16) u80 80) u104 104),Z146⟩,⟨(R u88 (R u84 Z1020 84) 88),Z4838,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R u103 Z1809 103),Z5522,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2531 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z299,Z3975,Z7688,Z299⟩,⟨(R u88 (R u84 Z1238 84) 88),Z4985,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1957,(R (R Z5671 u63 63) u127 127),Z1957,Z1957⟩,⟨(R Z2781 u126 126),(R (R Z6862 u64 64) u104 104),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z507 u106 106),Z4326,(R (R Z7811 u64 64) u104 104),(R Z507 u106 106)⟩,⟨Z1406,(R (R Z5126 u63 63) u127 127),Z1406,Z1406⟩,⟨Z2235,(R (R Z5970 u16 16) u80 80),Z2235,Z2235⟩,⟨(R (R Z3050 u124 124) u127 127),Z7088,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4702 u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1510 29),Z5273,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2331 45),(R (R Z6329 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3433,Z7316,Z3433,Z3433⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34604 ok34604)
