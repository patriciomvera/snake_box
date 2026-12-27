import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s23865 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 86865915133968) (lf 155653) (lf 155653)) (node (lf 90673421238057828838834188) (lf 95667712540696) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928551661581) (lf 139651399532616) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192090799) (lf 8707655914397899292686) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 24740957888523) (lf 13087522846) (lf 24740957888523) (lf 24740957888523)) (node (lf 105564995961004) (lf 8855301932278463594524) (lf 105564995961004) (lf 105564995961004)) (node (lf 1098999269653250196) (lf 1071941932995690510) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826975031351) (lf 114360350015526) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99516339658901) (lf 16107462768) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548443) (lf 8264925065921484406828) (lf 1548443) (lf 1548443)) (node (lf 15101304989) (lf 90170356072484) (lf 15101304989) (lf 15101304989)) (node (lf 3375377) (lf 9076843010646034153510) (lf 3375377) (lf 3375377))) (node (node (lf 10551816850382935736334) (lf 12080021520) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1728707) (lf 8855301945472603127860) (lf 1728707) (lf 1728707)) (node (lf 9003074085041038983332) (lf 127553751547992) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342663))) (node (node (node (lf 1597587) (lf 139651063988240) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 8264961083723387158552) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 131955757547606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856913489) (lf 9932832788) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 918828891447050372) (lf 1080971124496269356) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11363716799950764785684) (lf 7895981169550786134046) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1108007568553951430) (lf 1130533258775068692) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577896681) (lf 127556503011396) (lf 16577896681) (lf 16577896681))) (node (node (lf 47832447000599) (lf 1144046255204073539) (lf 47832447000599) (lf 47832447000599)) (node (lf 532541) (lf 7822320301741961707564) (lf 532541) (lf 532541)) (node (lf 14967038111) (lf 1044926383417786406) (lf 14967038111) (lf 14967038111)) (node (lf 3440927) (lf 9003056039848619868208) (lf 3440927) (lf 3440927))) (node (node (lf 1368227) (lf 918844280247222288) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 7822284278442500816950) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 78074720927756) (lf 16040911015) (lf 16040911015)) (lf 3490135))) (node (node (node (lf 13221798021) (lf 954846689523949592) (lf 13221798021) (lf 13221798021)) (node (lf 131403384971431) (lf 116558433779736) (lf 131403384971431) (lf 131403384971431)) (node (lf 132506252353737) (lf 747682759690207244) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107185) (lf 135249997512726) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 26939175854093) (lf 12886237248) (lf 26939175854093) (lf 26939175854093)) (node (lf 11437512784544503578662) (lf 8264961087021922041886) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12691792317210438467608) (lf 1098963531296833558) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1148555359906676926) (lf 16375513176) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 7895918115861830975622) (lf 900805692213133328) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362592303) (lf 9372026947921477763116) (lf 4362592303) (lf 4362592303)) (node (lf 843811) (lf 1044931880975925296) (lf 843811) (lf 843811)) (node (lf 3391797) (lf 1062963868517204048) (lf 3391797) (lf 3391797))) (node (node (lf 819750800901554310) (lf 1144030862041055248) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4899528773) (lf 8265105215404137693238) (lf 4899528773) (lf 4899528773)) (node (lf 1080992019110461640) (lf 792710506137124876) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3178857))) (node (node (node (lf 598021) (lf 954852741669879836) (lf 598021) (lf 598021)) (node (lf 35737416622097) (lf 8264852999531353325596) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327403610133) (lf 1130537656284774412) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662515) (lf 1098960780235833366) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161436819) (lf 13423370312) (lf 14161436819) (lf 14161436819)) (node (lf 1581239) (lf 9371864810638310735902) (lf 1581239) (lf 1581239)) (node (lf 1728715) (lf 15570526312) (lf 1728715) (lf 1728715)) (node (lf 3318163) (lf 8560181053094384680996) (lf 3318163) (lf 3318163))) (node (node (lf 1286299) (lf 900814488306286608) (lf 1286299) (lf 1286299)) (node (lf 12819226783) (lf 9371846805035894243374) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 1130533261996294212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408193)) (node (node (lf 3154485291) (lf 7379409281792660979736) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035271) (lf 8265096213702441074752) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307900154029) (lf 107761669537806) (lf 130307900154029) (lf 130307900154029)) (lf 3277175)))) (node (node (node (node (lf 1138821) (lf 105557613084688) (lf 1138821) (lf 1138821)) (node (lf 103915728511141) (lf 9371729699350954491928) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082885) (lf 8265105225299742343240) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773485231) (lf 8560172033800502018062) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 42334217805837) (lf 1144001175226966046) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691421747) (lf 112160655638556) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254295) (lf 1107970730014720014) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114783987) (lf 134151559610406) (lf 17114783987) (lf 17114783987))) (node (node (lf 117110136348821) (lf 17046683715) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564827) (lf 8264952087519248678956) (lf 1564827) (lf 1564827)) (node (lf 1008927826794610844) (lf 1098968479434702884) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3277077) (lf 891809489148756016) (lf 3277077) (lf 3277077))) (node (node (lf 86441664369572064459407374) (lf 864791188308672528) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681079912863791333380) (lf 112162266251316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 134150821412952) (lf 7047274567) (lf 7047274567)) (lf 3457357))) (node (node (node (lf 172037) (lf 774708756306296856) (lf 172037) (lf 172037)) (node (lf 61026049777679) (lf 7896071238244798824472) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388905489) (lf 139654083887216) (lf 44535388905489) (lf 44535388905489)) (node (lf 7584194665) (lf 135249863294996) (lf 7584194665) (lf 7584194665))) (node (node (lf 25840603766799) (lf 864790088998453300) (lf 25840603766799) (lf 25840603766799)) (node (lf 99517816152213) (lf 7084333437505344225310) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553853078) (lf 10403102742) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16510779624) (lf 13288276038) (lf 16510779624) (lf 16510779624))) (node (node (lf 84023517546404981246148614) (lf 783709901133381648) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094009373) (lf 7896125292435443646508) (lf 4094009373) (lf 4094009373)) (node (lf 6510321745) (lf 1071947981182058534) (lf 6510321745) (lf 6510321745)) (node (lf 3211559) (lf 936856480538820676) (lf 3211559) (lf 3211559))) (node (node (lf 3557138469) (lf 1080973869248479248) (lf 3557138469) (lf 3557138469)) (node (lf 127008023060679) (lf 109963377180726) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266164902) (lf 82472767504396) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359067))) (node (node (node (lf 319495) (lf 1144021517937393688) (lf 319495) (lf 319495)) (node (lf 8781505959783715651750) (lf 139648178307096) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131956429430984) (lf 882790748511567884) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507057856721) (lf 8560027923010472411158) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 44533509398543) (lf 963875879145463872) (lf 44533509398543) (lf 44533509398543)) (node (lf 93696104730988573316399126) (lf 105563719991326) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778315) (lf 16845668388) (lf 778315) (lf 778315)) (node (lf 1040449) (lf 135255500439656) (lf 1040449) (lf 1040449))) (node (node (lf 7896026205551422750854) (lf 1144000075715018768) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309023) (lf 100067235512366) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 1071953478740197424) (lf 1990885) (lf 1990885)) (node (lf 3359031) (lf 9076843033735778336848) (lf 3359031) (lf 3359031))) (node (node (lf 8486322024707295297670) (lf 5829873772398985314328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973286983) (lf 9371954895824997842998) (lf 5973286983) (lf 5973286983)) (node (lf 15906726059) (lf 8560172032700990390284) (lf 15906726059) (lf 15906726059)) (lf 3244397))) (node (node (node (lf 598041) (lf 1008895937198424092) (lf 598041) (lf 598041)) (node (lf 7583703085) (lf 7084333436405832597532) (lf 7583703085) (lf 7583703085)) (node (lf 102762089264516544363790356) (lf 10403037198) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9224480056519836713138) (lf 91270471270436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004497941) (lf 13691805772) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482905) (lf 131951999451166) (lf 1482905) (lf 1482905)) (node (lf 1663131) (lf 15973179502) (lf 1663131) (lf 1663131)) (node (lf 3547567) (lf 1107975676206186532) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 1008900880973791248) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 117659421818926) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 1130537660042870852) (lf 7315693637) (lf 7315693637)) (lf 3547567)) (node (node (lf 11745452171) (lf 8264852997332330070040) (lf 11745452171) (lf 11745452171)) (node (lf 1044949476249747652) (lf 9371909865326282195008) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 130307497500845) (lf 127552879132686) (lf 130307497500845) (lf 130307497500845)) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 548880) (lf 1138823) (lf 1138823)) (node (lf 130304007577741) (lf 98966247473176) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 123158993305676) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080995317913796782) (lf 8560226076996030562318) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112710479093899) (lf 819749701120606252) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308936883) (lf 131951865233436) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215151126) (lf 747682760227078164) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783959) (lf 114361021104176) (lf 17114783959) (lf 17114783959))) (node (node (lf 7822230220957885309074) (lf 1144030862041055299) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1400987) (lf 8855256905078282829868) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 882796796832153638) (lf 6510338079) (lf 6510338079)) (node (lf 3375389) (lf 8560226095687728234544) (lf 3375389) (lf 3375389))) (node (node (lf 999903581552459926) (lf 1008906378532012048) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111478853765) (lf 131953475846196) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986798663) (lf 1130534363923857512) (lf 7986798663) (lf 7986798663)) (lf 3244369))) (node (node (node (lf 4630618117) (lf 864774695835664408) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122169870) (lf 109961363914776) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750363153) (lf 9372026976508780085344) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584194609) (lf 90170020102166) (lf 7584194609) (lf 7584194609))) (node (node (lf 96217938911367) (lf 954862087988478004) (lf 96217938911367) (lf 96217938911367)) (node (lf 16443154597) (lf 9371729702649489375262) (lf 16443154597) (lf 16443154597)) (node (lf 48934106603545) (lf 882790749182656534) (lf 48934106603545) (lf 48934106603545)) (node (lf 958573) (lf 13959364688) (lf 958573) (lf 958573))) (node (node (lf 100615985504407) (lf 10200743952) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953559213) (lf 123156845821996) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095056) (lf 1107976778201088038) (lf 123709958095056) (lf 123709958095056)) (node (lf 3457325) (lf 936857580050448454) (lf 3457325) (lf 3457325))) (node (node (lf 1026919682631049378) (lf 1080976068271767568) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 963880284776317062) (lf 8265060179407863906358) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13282160193960349040712) (lf 114358605185036) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3490139))) (node (node (node (lf 4765048839) (lf 774704902311346204) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 9371909843336049639448) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 936833944040112140) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367919587536) (lf 8560036930209727168534) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5436219409) (lf 1144019869408149568) (lf 5436219409) (lf 5436219409)) (node (lf 16577388711) (lf 9371810767442782191646) (lf 16577388711) (lf 16577388711)) (node (lf 1810643) (lf 16845766704) (lf 1810643) (lf 1810643)) (node (lf 925793) (lf 135255903092846) (lf 925793) (lf 925793))) (node (node (lf 5972893719) (lf 819741997224149008) (lf 5972893719) (lf 5972893719)) (node (lf 8523341855) (lf 105564793733166) (lf 8523341855) (lf 8523341855)) (node (lf 1990887) (lf 1107982275759226928) (lf 1990887) (lf 1990887)) (node (lf 3506487) (lf 1071986461069115480) (lf 3506487) (lf 3506487))) (node (node (lf 401447) (lf 7526974227183351070744) (lf 401447) (lf 401447)) (node (lf 57730333745221) (lf 112163071557696) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941613) (lf 1044912086343942156) (lf 1941613) (lf 1941613)) (lf 3285391))) (node (node (node (lf 2885787659) (lf 810734798842003486) (lf 2885787659) (lf 2885787659)) (node (lf 7583834161) (lf 8264952078723155656732) (lf 7583834161) (lf 7583834161)) (node (lf 117112149942421) (lf 747682759824424974) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662549) (lf 11006574628) (lf 16443662549) (lf 16443662549))) (node (node (lf 83418980840616371656237074) (lf 1080976073842098252) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 499755) (lf 9371900839435329765406) (lf 499755) (lf 499755)) (node (lf 6510321693) (lf 16846340214) (lf 6510321693) (lf 6510321693)) (node (lf 3227913) (lf 792724799788285990) (lf 3227913) (lf 3227913))) (node (node (lf 121506572181645) (lf 819750793317302288) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115624304816) (lf 8265096203806836424750) (lf 106115624304816) (lf 106115624304816)) (node (lf 15638241477) (lf 1044943975603830854) (lf 15638241477) (lf 15638241477)) (lf 3260741)) (node (node (lf 26941055082509) (lf 7084324427007554584600) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772262603) (lf 112163608428616) (lf 15772262603) (lf 15772262603)) (node (lf 1080994218401956012) (lf 6125057700878335901710) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3473789)))) (node (node (node (node (lf 1204363) (lf 117658683621392) (lf 1204363) (lf 1204363)) (node (lf 8707655931444491223180) (lf 7084369463003828371480) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132676) (lf 9372026965513663807564) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974385) (lf 6493929535256949604372) (lf 1974385) (lf 1974385))) (node (node (lf 112711552835717) (lf 13087637548) (lf 112711552835717) (lf 112711552835717)) (node (lf 1482805) (lf 7084324430306089467934) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 882790749048438804) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310421719) (lf 134152230699056) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1237015) (lf 1144031966183538774) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 8855301941074556616748) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 936839992360697894) (lf 15101321431) (lf 15101321431)) (node (lf 3490077) (lf 1062946276331159600) (lf 3490077) (lf 3490077))) (node (node (lf 319523) (lf 954868679756480528) (lf 319523) (lf 319523)) (node (lf 7822338331541218279556) (lf 8855446060660679245876) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257863) (lf 1130537662727225452) (lf 15638257863) (lf 15638257863)) (lf 3490133))) (node (node (node (lf 11074117765) (lf 918817891968114712) (lf 11074117765) (lf 11074117765)) (node (lf 97318524477583) (lf 112160387203096) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396716473473078722576) (lf 698140415009931276) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7583965233) (lf 10067050518) (lf 7583965233) (lf 7583965233))) (node (node (lf 95668115988618) (lf 12214362166) (lf 95668115988618) (lf 95668115988618)) (node (lf 9002857884217955877012) (lf 7084369466302363254814) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332377) (lf 137998776336406) (lf 53332287332377) (lf 53332287332377)) (node (lf 14093884494345342271550) (lf 135253889826896) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 118208171532435) (lf 774704900767711248) (lf 118208171532435) (lf 118208171532435)) (node (lf 12684992669) (lf 9371900847131911159852) (lf 12684992669) (lf 12684992669)) (node (lf 15101296848) (lf 891809493645049904) (lf 15101296848) (lf 15101296848)) (node (lf 3506479) (lf 1098987168514900038) (lf 3506479) (lf 3506479))) (node (node (lf 3691372583) (lf 15033171984) (lf 3691372583) (lf 3691372583)) (node (lf 1646665) (lf 131953610063926) (lf 1646665) (lf 1646665)) (node (lf 16175145189) (lf 134149814779916) (lf 16175145189) (lf 16175145189)) (lf 3408225))) (node (node (node (lf 11208417415) (lf 819744752848519196) (lf 11208417415) (lf 11208417415)) (node (lf 26941189365777) (lf 6346391615862070296604) (lf 26941189365777) (lf 26941189365777)) (node (lf 1744981) (lf 1062934733606715404) (lf 1744981) (lf 1744981)) (node (lf 1085498367650955440) (lf 9076590800270807924758) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12013707411) (lf 918844280247222339) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 8855337962174994251806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 16846028880) (lf 1827027) (lf 1827027)) (node (lf 3195139) (lf 8560036937906308562980) (lf 3195139) (lf 3195139))) (node (node (lf 10268885140) (lf 1144001175226662928) (lf 10268885140) (lf 10268885140)) (node (lf 17114341567) (lf 109962840309806) (lf 17114341567) (lf 17114341567)) (node (lf 1925315) (lf 1130517868833275972) (lf 1925315) (lf 1925315)) (lf 3440955)) (node (node (lf 7046832165) (lf 6346391613663047041048) (lf 7046832165) (lf 7046832165)) (node (lf 7047094345) (lf 123158187999296) (lf 7047094345) (lf 7047094345)) (node (lf 7315497005) (lf 6493929531958414721038) (lf 7315497005) (lf 7315497005)) (lf 3277173))) (node (node (node (lf 11476787339) (lf 900806791725080606) (lf 11476787339) (lf 11476787339)) (node (lf 106114751783085) (lf 8264961085922410414108) (lf 106114751783085) (lf 106114751783085)) (node (lf 990909030104334484) (lf 85221681332238) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443416757) (lf 134151425392676) (lf 16443416757) (lf 16443416757))) (node (node (lf 117108257235091) (lf 14362894422) (lf 117108257235091) (lf 117108257235091)) (node (lf 11584834534455200006170) (lf 8855446048566051340318) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6241755165) (lf 1130500274499485732) (lf 6241755165) (lf 6241755165)) (node (lf 3195149) (lf 8560226090190170095654) (lf 3195149) (lf 3195149))) (node (node (lf 990895282651873420) (lf 963865983540641808) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 680003) (lf 8264961099116549947444) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 1130537660177088582) (lf 15906676901) (lf 15906676901)) (lf 3211591)) (node (node (lf 90671650296583557193433100) (lf 8264916047727113371672) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928551710789) (lf 9371864833728054919240) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826572574767) (lf 8707610878401625505806) (lf 69826572574767) (lf 69826572574767)) (lf 3506559))))) (node (node (node (node (node (lf 90119) (lf 107213926793232) (lf 90119) (lf 90119)) (node (lf 90673421238059478307602444) (lf 7822203197156533583896) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947140) (lf 7896161336625625464904) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203907735783) (lf 7305793436785970806798) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 24740957921293) (lf 954849988058832926) (lf 24740957921293) (lf 24740957921293)) (node (lf 131953275027628) (lf 9371810766343270563868) (lf 131953275027628) (lf 131953275027628)) (node (lf 1761367) (lf 1130534357884059662) (lf 1761367) (lf 1761367)) (node (lf 13798732086116386390102) (lf 11140792358) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 117108525703317) (lf 16107044931) (lf 117108525703317) (lf 117108525703317)) (node (lf 2056381) (lf 8855220876281263800364) (lf 2056381) (lf 2056381)) (node (lf 14832804045) (lf 1044925283906158628) (lf 14832804045) (lf 14832804045)) (node (lf 3408145) (lf 7305793455477668479024) (lf 3408145) (lf 3408145))) (node (node (lf 10551960965571011592206) (lf 954862082686615568) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1613893) (lf 7527172400960118521908) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 138004279394392) (lf 1892455) (lf 1892455)) (lf 3375437))) (node (node (node (lf 7158066364012550996100) (lf 734172511369134104) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 9371765728147973521432) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898083468) (lf 139652339056726) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856913457) (lf 129752305074196) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 918828892453707914) (lf 1144008871808360492) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11363716799950764670996) (lf 8264916051025648255006) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 999917328870719638) (lf 1071941933398343700) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023669) (lf 129755526299716) (lf 2023669) (lf 2023669))) (node (node (lf 30238650327059) (lf 702645106632753168) (lf 30238650327059) (lf 30238650327059)) (node (lf 4094074925) (lf 8265042159511796252716) (lf 4094074925) (lf 4094074925)) (node (lf 17114587295) (lf 1130531060959739942) (lf 17114587295) (lf 17114587295)) (node (lf 3473695) (lf 9076843016143592292400) (lf 3473695) (lf 3473695))) (node (node (lf 1400995) (lf 13422362640) (lf 1400995) (lf 1400995)) (node (lf 12027664485213765386246) (lf 7896071254737473241142) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577781959) (lf 7231763265011608305676) (lf 16577781959) (lf 16577781959)) (lf 3539287))) (node (node (node (lf 1105927) (lf 963853888912908312) (lf 1105927) (lf 1105927)) (node (lf 131403384971407) (lf 117657945423896) (lf 131403384971407) (lf 131403384971407)) (node (lf 123159329734856) (lf 1130494775330652172) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507192074449) (lf 6493992586751244533782) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 44531361898509) (lf 12885450816) (lf 44531361898509) (lf 44531361898509)) (node (lf 11437512784544503578646) (lf 8855256897381701435422) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691792317210304249880) (lf 1107970730551590934) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 9408965512754617893054) (lf 16509747288) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7896026205551489900690) (lf 10469212176) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362592287) (lf 98967723868206) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 1130531061630828592) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424565) (lf 1071971067906162768) (lf 3424565) (lf 3424565))) (node (node (lf 1035927981531652258) (lf 1080987063388209168) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729796874311) (lf 8855401025763917086774) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925227) (lf 8560081960708442816524) (lf 1925227) (lf 1925227)) (lf 3211625))) (node (node (node (lf 204817) (lf 954848888547205148) (lf 204817) (lf 204817)) (node (lf 62125695688721) (lf 8855148809891132719132) (lf 62125695688721) (lf 62125695688721)) (node (lf 51132995510293) (lf 1107970729880502284) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880275) (lf 8707908120375079010326) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 1008916280780783688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499289) (lf 116558836432926) (lf 1499289) (lf 1499289)) (node (lf 2056403) (lf 16846225512) (lf 2056403) (lf 2056403)) (node (lf 3326211) (lf 9076689887159191650340) (lf 3326211) (lf 3326211))) (node (node (lf 1302683) (lf 918828887084204048) (lf 1302683) (lf 1302683)) (node (lf 17114325167) (lf 112161863598126) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 1071964473856475204) (lf 7315726437) (lf 7315726437)) (lf 3440961)) (node (node (lf 11745468587) (lf 86871619387416) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035269) (lf 8855392024062220468288) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507057823949) (lf 108861181181966) (lf 132507057823949) (lf 132507057823949)) (lf 3309943)))) (node (node (node (node (lf 1204357) (lf 107215269134352) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 6715425574329711493144) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 9371954905720602493000) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773452463) (lf 7674737325460087685134) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 81000834017446539126980612) (lf 783720904101576748) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 92487031301390908245950482) (lf 9371864809538799108124) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426780905495) (lf 698140415546802196) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880279) (lf 135251071254566) (lf 16577880279) (lf 16577880279))) (node (node (lf 117110136283269) (lf 17047249022) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056383) (lf 8855247897879028072492) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 1107975678689460260) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 8560181059691454447664) (lf 3162391) (lf 3162391))) (node (node (lf 105014031999119) (lf 900819985864507408) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681115941660810297348) (lf 8265060178308352278580) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 135250333057112) (lf 7047274535) (lf 7047274535)) (lf 3539277))) (node (node (node (lf 303109) (lf 810737553325326360) (lf 303109) (lf 303109)) (node (lf 91276186993368266130636814) (lf 8265006119719660945432) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62128917192781) (lf 8265105231896812109908) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695761) (lf 792714904183635988) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9961376916589078724614) (lf 900818886352986164) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12685058213) (lf 95668115193886) (lf 12685058213) (lf 12685058213)) (node (lf 9076798001593970114710) (lf 738675561106538518) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 127556637229126) (lf 2089211) (lf 2089211))) (node (node (lf 87421443301523) (lf 810731499300257808) (lf 87421443301523) (lf 87421443301523)) (node (lf 499757) (lf 8265060173910305767468) (lf 499757) (lf 499757)) (node (lf 6510288977) (lf 1130534359494672422) (lf 6510288977) (lf 6510288977)) (node (lf 3375405) (lf 8560226106682844512324) (lf 3375405) (lf 3375405))) (node (node (lf 99517413499013) (lf 1144024264971190288) (lf 99517413499013) (lf 99517413499013)) (node (lf 118210990497927) (lf 7896107283534492270646) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908841) (lf 6493929530858903093260) (lf 1908841) (lf 1908841)) (lf 3391835))) (node (node (node (lf 581639) (lf 734173611149213724) (lf 581639) (lf 581639)) (node (lf 8781442908838841073806) (lf 7896161310237346398232) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839167571) (lf 1130511268005314572) (lf 5839167571) (lf 5839167571)) (node (lf 132507057856689) (lf 9076536757075279380502) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3288473613) (lf 1008913531800387648) (lf 3288473613) (lf 3288473613)) (node (lf 12282388647) (lf 7822284265248361283614) (lf 12282388647) (lf 12282388647)) (node (lf 679963) (lf 11141341222) (lf 679963) (lf 679963)) (node (lf 8523751521) (lf 130857722298476) (lf 8523751521) (lf 8523751521))) (node (node (lf 1253401) (lf 774706000279355408) (lf 1253401) (lf 1253401)) (node (lf 8523341879) (lf 8264961095818015064110) (lf 8523341879) (lf 8523341879)) (node (lf 1876163) (lf 1130534360165761072) (lf 1876163) (lf 1876163)) (node (lf 3408183) (lf 8781713142954398154832) (lf 3408183) (lf 3408183))) (node (node (lf 3288653861) (lf 6346382606463792283672) (lf 3288653861) (lf 3288653861)) (node (lf 7047028807) (lf 109964048269376) (lf 7047028807) (lf 7047028807)) (node (lf 16040943819) (lf 891789697939456012) (lf 16040943819) (lf 16040943819)) (lf 3260781))) (node (node (node (lf 9740205143287027253252) (lf 1080949679992627228) (lf 9740205143287027253252) (lf 9740205143287027253252)) (node (lf 35737416605713) (lf 95667980976156) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726248130400632852) (lf 16845488142) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 96768029491236) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 954875282128011340) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581209) (lf 139648580960286) (lf 1581209) (lf 1581209)) (node (lf 9224371956932425629850) (lf 16846274670) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3383707) (lf 8707908128071660404772) (lf 3383707) (lf 3383707))) (node (node (lf 33537050976269) (lf 1080958476085461008) (lf 33537050976269) (lf 33537050976269)) (node (lf 1441187619047702576) (lf 123156980039726) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852564549) (lf 1107993270875504708) (lf 7852564549) (lf 7852564549)) (lf 3178821)) (node (node (lf 15772016811) (lf 9371657641756916432920) (lf 15772016811) (lf 15772016811)) (node (lf 127556839325892) (lf 8855446067257749012544) (lf 127556839325892) (lf 127556839325892)) (node (lf 1080994218402152652) (lf 129751902421006) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3391869)))) (node (node (node (node (lf 1204359) (lf 1597456) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 8264952076524132401176) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 131955086458956) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144046262788374702) (lf 1044913185855569934) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 112711552835723) (lf 918828892922937388) (lf 112711552835723) (lf 112711552835723)) (node (lf 12282388627) (lf 139648446742556) (lf 12282388627) (lf 12282388627)) (node (lf 103367511405016791359471638) (lf 1130494775867523092) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783927) (lf 11811881008) (lf 17114783927) (lf 17114783927))) (node (node (lf 7822230218758660702340) (lf 1144030866671910996) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2056363) (lf 9371765739143089799212) (lf 2056363) (lf 2056363)) (node (lf 8523604055) (lf 1130511269750145062) (lf 8523604055) (lf 8523604055)) (node (lf 3391773) (lf 8707800048277673082928) (lf 3391773) (lf 3391773))) (node (node (lf 999903581552459918) (lf 1144014369366392848) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 125908377247941) (lf 139650057355316) (lf 125908377247941) (lf 125908377247941)) (node (lf 6912794663) (lf 1130537662458789992) (lf 6912794663) (lf 6912794663)) (lf 3375445))) (node (node (node (lf 4630683653) (lf 900809545872900120) (lf 4630683653) (lf 4630683653)) (node (lf 91277957943850287122137102) (lf 7822320290746845429784) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843385361) (lf 698136016963354636) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722499121) (lf 96767089967126) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 783713206178758790) (lf 1080962874132160564) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16443154581) (lf 98966650126366) (lf 16443154581) (lf 16443154581)) (node (lf 53332287348809) (lf 1130511268676403222) (lf 53332287348809) (lf 53332287348809)) (node (lf 1711431637323710524) (lf 127557308317776) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 118208171548823) (lf 954846689523597328) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953559197) (lf 131952938975276) (lf 12953559197) (lf 12953559197)) (node (lf 15101313244) (lf 1130538757541249062) (lf 15101313244) (lf 15101313244)) (node (lf 3506477) (lf 8560226107782356140102) (lf 3506477) (lf 3506477))) (node (node (lf 1026915284114751620) (lf 1144026463994478608) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035937878814244998) (lf 8855355989767643299894) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175145191) (lf 9395961868) (lf 16175145191) (lf 16175145191)) (lf 3539291))) (node (node (node (lf 10134610055) (lf 878296495806578716) (lf 10134610055) (lf 10134610055)) (node (lf 1450033) (lf 8855446045267516456984) (lf 1450033) (lf 1450033)) (node (lf 16309215443) (lf 85221547114508) (lf 16309215443) (lf 16309215443)) (node (lf 1085498367919587504) (lf 7305703369191469744150) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10035389090457605750796) (lf 1144019866924638272) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16577388695) (lf 109961766567966) (lf 16577388695) (lf 16577388695)) (node (lf 1810635) (lf 13154607172) (lf 1810635) (lf 1810635)) (node (lf 925761) (lf 135256305746036) (lf 925761) (lf 925761))) (node (node (lf 5972893717) (lf 864777994168942608) (lf 5972893717) (lf 5972893717)) (node (lf 12953575607) (lf 7822284274044454305838) (lf 12953575607) (lf 12953575607)) (node (lf 1892547) (lf 1130538758212337712) (lf 1892547) (lf 1892547)) (node (lf 3522871) (lf 1108019656671527000) (lf 3522871) (lf 3522871))) (node (node (lf 7046832167) (lf 85772107743256) (lf 7046832167) (lf 7046832167)) (node (lf 5973286981) (lf 9371864829330008408128) (lf 5973286981) (lf 5973286981)) (node (lf 7584194637) (lf 8707908114877520871436) (lf 7584194637) (lf 7584194637)) (lf 3309935))) (node (node (node (lf 5033271307) (lf 819744752982736926) (lf 5033271307) (lf 5033271307)) (node (lf 7583703057) (lf 8855247889082935050268) (lf 7583703057) (lf 7583703057)) (node (lf 134705007206597) (lf 792718756098211854) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662517) (lf 127554355527716) (lf 16443662517) (lf 16443662517))) (node (node (lf 83418980840614172431630340) (lf 1144026468625399884) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 516147) (lf 8265105202209998159902) (lf 516147) (lf 516147)) (node (lf 761941) (lf 747687708499165220) (lf 761941) (lf 761941)) (node (lf 3260681) (lf 8707655927592038826022) (lf 3260681) (lf 3260681))) (node (node (lf 846763051944411276) (lf 864786790262095888) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 565315) (lf 9371900848231422787630) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 1130531063107223622) (lf 15638241445) (lf 15638241445)) (lf 3293509)) (node (node (lf 59926672416805) (lf 94568200896536) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980235) (lf 7822338331533634011208) (lf 13758980235) (lf 13758980235)) (node (lf 1067481769849749676) (lf 6493992582353198022670) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3506557)))) (node (node (node (node (lf 1335435) (lf 117660831105040) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488486540) (lf 7527091320773662916632) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117504253868195217548) (lf 123159530176596) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856946281) (lf 9002686729286012026900) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112711552966797) (lf 954857689941966892) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987412517) (lf 7379472335485979164702) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164759) (lf 891797948303196180) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310323415) (lf 135251742343216) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 17044108140563) (lf 1080987066810892384) (lf 17044108140563) (lf 17044108140563)) (node (lf 4362575925) (lf 9371810775139363586092) (lf 4362575925) (lf 4362575925)) (node (lf 17114603743) (lf 1130517866820010022) (lf 17114603743) (lf 17114603743)) (node (lf 3522845) (lf 1071953475720118320) (lf 3522845) (lf 3522845))) (node (node (lf 352291) (lf 1008911876090232848) (lf 352291) (lf 352291)) (node (lf 8412634141899923931268) (lf 9371954894725486215220) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 1099009161364930670) (lf 15638257831) (lf 15638257831)) (lf 3539285))) (node (node (node (lf 13221601413) (lf 10201096216) (lf 13221601413) (lf 13221601413)) (node (lf 131403519221927) (lf 7822338305145354944536) (lf 131403519221927) (lf 131403519221927)) (node (lf 123709085556937) (lf 10403020812) (lf 123709085556937) (lf 123709085556937)) (node (lf 111225344864161882050265136) (lf 127553416003606) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 95668115988614) (lf 963870381587324982) (lf 95668115988614) (lf 95668115988614)) (node (lf 1499191) (lf 7379517371482252951582) (lf 1499191) (lf 1499191)) (node (lf 48933972287513) (lf 1044920335768289302) (lf 48933972287513) (lf 48933972287513)) (node (lf 1148555360443678942) (lf 15570108504) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 118208171532423) (lf 783712100156669968) (lf 118208171532423) (lf 118208171532423)) (node (lf 864795044384964764) (lf 8855401020266358947884) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 843877) (lf 1130512369932877872) (lf 843877) (lf 843877)) (node (lf 3244337) (lf 9076843028238220197958) (lf 3244337) (lf 3244337))) (node (node (lf 88859811120685952352403462) (lf 16107044880) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 139650191573046) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789388489) (lf 135249326424076) (lf 132506789388489) (lf 132506789388489)) (lf 3514795))) (node (node (node (lf 13355901063) (lf 900805692213452828) (lf 13355901063) (lf 13355901063)) (node (lf 4362477615) (lf 7084261378811794538524) (lf 4362477615) (lf 4362477615)) (node (lf 46734814781461) (lf 1130533258238197772) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085497268139327664) (lf 8560181045397803286550) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14161191059) (lf 918844288233209928) (lf 14161191059) (lf 14161191059)) (node (lf 12953510069) (lf 9371846796239801221150) (lf 12953510069) (lf 12953510069)) (node (lf 1827019) (lf 720923) (lf 1827019) (lf 1827019)) (node (lf 3219847) (lf 8707610890496253411364) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 783720896249823248) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 7822320302841473335342) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 107762542116932) (lf 1925283) (lf 1925283)) (lf 3506491)) (node (node (lf 860197) (lf 6420178589958019465240) (lf 860197) (lf 860197)) (node (lf 7047159881) (lf 131954281152576) (lf 7047159881) (lf 7047159881)) (node (lf 110016382146554406048989228) (lf 90169483231246) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3309941))) (node (node (node (lf 13624270987) (lf 918821190502998046) (lf 13624270987) (lf 13624270987)) (node (lf 132503030849709) (lf 105563585773596) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098999269653364884) (lf 1044920335231418382) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 134705544077493) (lf 135250937036836) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 99516339626131) (lf 15033720928) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564861) (lf 9371954882630858309662) (lf 1564861) (lf 1564861)) (node (lf 761885) (lf 882795697320525860) (lf 761885) (lf 761885)) (node (lf 3244301) (lf 1044926379995103270) (lf 3244301) (lf 3244301))) (node (node (lf 8117414155484147122316) (lf 1008901980485435408) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1614019) (lf 8855256909476329340980) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1107994370387132486) (lf 16443547845) (lf 16443547845)) (lf 3227975)) (node (node (lf 90673421238059478307651620) (lf 9371720692151699734552) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928820162629) (lf 117661166649416) (lf 59928820162629) (lf 59928820162629)) (node (lf 110621361578709332567834670) (lf 9002758783581515202574) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 89620398407696))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 98966985670672) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 7895990173451506008088) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344237589254090412032012) (lf 8855392028460266979400) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507192058031) (lf 7674728318260832927758) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 42333143965709) (lf 963857187447529502) (lf 42333143965709) (lf 42333143965709)) (node (lf 131954281685166) (lf 7527172387765978988572) (lf 131954281685166) (lf 131954281685166)) (node (lf 65426915254343) (lf 1098963530759962638) (lf 65426915254343) (lf 65426915254343)) (node (lf 13798700558169410289718) (lf 127554489745446) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 99516339626117) (lf 16107724912) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564851) (lf 9371729710346070769708) (lf 1564851) (lf 1564851)) (node (lf 14832803997) (lf 1062939682415673380) (lf 14832803997) (lf 14832803997)) (node (lf 3457297) (lf 882802289893998640) (lf 3457297) (lf 3457297))) (node (node (lf 10551960982613777399830) (lf 1080962874132037648) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 46734412161093) (lf 109963242962996) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 138004547862616) (lf 7449944167) (lf 7449944167)) (lf 3391821))) (node (node (node (lf 1089541) (lf 702645109250031640) (lf 1089541) (lf 1089541)) (node (lf 61026184060967) (lf 105563317338136) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712209) (lf 131956428636256) (lf 1712209) (lf 1712209)) (node (lf 7584210993) (lf 130851816718356) (lf 7584210993) (lf 7584210993))) (node (node (lf 918828892453707908) (lf 1144021519279570988) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12148170917) (lf 8855211861385427648542) (lf 12148170917) (lf 12148170917)) (node (lf 1108007568553951382) (lf 1098963531162615828) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023657) (lf 134153572876356) (lf 2023657) (lf 2023657))) (node (node (lf 47832447049751) (lf 711652306021711888) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 112161729380396) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 1062940781927301158) (lf 1843297) (lf 1843297)) (node (lf 3490079) (lf 891820484265033796) (lf 3490079) (lf 3490079))) (node (node (lf 1466531) (lf 963880277192015888) (lf 1466531) (lf 1466531)) (node (lf 12027736542807803314182) (lf 8265006136212335362102) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781927) (lf 639588118806249484) (lf 16577781927) (lf 16577781927)) (lf 3211609))) (node (node (node (lf 122887) (lf 1080971123154092056) (lf 122887) (lf 122887)) (node (lf 131403384938639) (lf 123155503644696) (lf 131403384938639) (lf 131403384938639)) (node (lf 131955422757064) (lf 792718755963994124) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507192074417) (lf 7305649325995941199894) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3288473615) (lf 13087801408) (lf 3288473615) (lf 3288473615)) (node (lf 11437512780695877238806) (lf 7379562407478526738462) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 778333) (lf 11006148635) (lf 778333) (lf 778333)) (node (lf 1040497) (lf 129757942218856) (lf 1040497) (lf 1040497))) (node (node (lf 7896026202252887867526) (lf 954848888546885648) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8523358271) (lf 8264952088618760306734) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 1062946279485440048) (lf 1892581) (lf 1892581)) (node (lf 3506485) (lf 8707908152260916215888) (lf 3506485) (lf 3506485))) (node (node (lf 1035923583015338118) (lf 1144037459110920208) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416071) (lf 9371909859828724056118) (lf 5436416071) (lf 5436416071)) (node (lf 7449976939) (lf 7305793435686459179020) (lf 7449976939) (lf 7449976939)) (lf 3228009))) (node (node (node (lf 4899151889) (lf 963856087935901724) (lf 4899151889) (lf 4899151889)) (node (lf 4362477613) (lf 94568469331996) (lf 4362477613) (lf 4362477613)) (node (lf 64327135043605) (lf 698139315632504846) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 9076843001849941131286) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 1144024264971190339) (lf 1220629) (lf 1220629)) (node (lf 12953493657) (lf 117658348077086) (lf 12953493657) (lf 12953493657)) (node (lf 1728667) (lf 15838961772) (lf 1728667) (lf 1728667)) (node (lf 3482023) (lf 1044925280483475492) (lf 3482023) (lf 3482023))) (node (node (lf 1269907) (lf 11543085072) (lf 1269907) (lf 1269907)) (node (lf 17114325151) (lf 8265060175009817395246) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 1130534361507938372) (lf 7852597349) (lf 7852597349)) (lf 3473729)) (node (node (lf 11611234443) (lf 7822131139562495524888) (lf 11611234443) (lf 11611234443)) (node (lf 1044949476249747652) (lf 9371900858127027437632) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507057823917) (lf 114358739402766) (lf 132507057823917) (lf 132507057823917)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 109964249595920) (lf 1335429) (lf 1335429)) (node (lf 130304007577765) (lf 7084360455804573614104) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 9372026963314640552008) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144046262788374758) (lf 891790797451083790) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 81000834017453136398098436) (lf 878297596391964716) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12282405043) (lf 117658213859356) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 16845537300) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880247) (lf 107763951239216) (lf 16577880247) (lf 16577880247))) (node (node (lf 6641530511650192507012) (lf 963886874261880899) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466539) (lf 7084369473998944649260) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 792724804284579878) (lf 6510338135) (lf 6510338135)) (node (lf 3375385) (lf 9076689893756261417008) (lf 3375385) (lf 3375385))) (node (node (lf 855771350710796430) (lf 918834384642424848) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 117111747322053) (lf 9371864822732938641460) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986864231) (lf 1130533264412213352) (lf 7986864231) (lf 7986864231)) (lf 3178833))) (node (node (node (lf 565253) (lf 810731500307120152) (lf 565253) (lf 565253)) (node (lf 91277957943850287122169894) (lf 8855301930079440338968) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750395921) (lf 9371954912317672259668) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722695729) (lf 1062930883168370708) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9961448974183116652550) (lf 918833290969448500) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12685058197) (lf 7895990176750040891422) (lf 12685058197) (lf 12685058197)) (node (lf 53332287348821) (lf 747682760361295894) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056435) (lf 129755660517446) (lf 2056435) (lf 2056435))) (node (node (lf 118207768879251) (lf 819738698689216528) (lf 118207768879251) (lf 118207768879251)) (node (lf 499741) (lf 9371864818334892130348) (lf 499741) (lf 499741)) (node (lf 12986944728738600517712) (lf 1098969578946330662) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391789) (lf 1044942872669519940) (lf 3391789) (lf 3391789))) (node (node (lf 125906229502117) (lf 13690830864) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044231) (lf 9371846809433940754486) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258185) (lf 91268860657676) (lf 7047258185) (lf 7047258185)) (lf 3440987))) (node (node (node (lf 4764852231) (lf 711654507528044572) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959783715651726) (lf 8265096191712208519192) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430150867) (lf 891797947766325260) (lf 14430150867) (lf 14430150867)) (node (lf 132507057660081) (lf 7305658333195195957270) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5435957261) (lf 1080969474624847936) (lf 5435957261) (lf 5435957261)) (node (lf 12819292327) (lf 8265006123018195828766) (lf 12819292327) (lf 12819292327)) (node (lf 12765570287955020955674) (lf 16845684774) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 8523751489) (lf 135255768875116) (lf 8523751489) (lf 8523751489))) (node (node (lf 1677910037) (lf 783713199668314128) (lf 1677910037) (lf 1677910037)) (node (lf 4228243487) (lf 7379562416274619760686) (lf 4228243487) (lf 4228243487)) (node (lf 1876131) (lf 1098975076504469552) (lf 1876131) (lf 1876131)) (node (lf 3424567) (lf 1062977062656868440) (lf 3424567) (lf 3424567))) (node (node (lf 319525) (lf 6420169582758764707864) (lf 319525) (lf 319525)) (node (lf 57729796874309) (lf 8265042170506912530496) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943787) (lf 936825694213242892) (lf 16040943787) (lf 16040943787)) (lf 3162479))) (node (node (node (lf 1138699) (lf 774708756708950046) (lf 1138699) (lf 1138699)) (node (lf 62125695672337) (lf 9371729701549977747484) (lf 62125695672337) (lf 62125695672337)) (node (lf 102762974726246480931749908) (lf 738675560569667598) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852433461) (lf 108862657576996) (lf 7852433461) (lf 7852433461))) (node (node (lf 46732801155093) (lf 954875276826345539) (lf 46732801155093) (lf 46732801155093)) (node (lf 105565331554456) (lf 7896161313535881281566) (lf 105565331554456) (lf 105565331554456)) (node (lf 6510321741) (lf 16375832692) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 9076843009546522525732) (lf 3178761) (lf 3178761))) (node (node (lf 10478164998020038606868) (lf 1144008871808172048) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575601) (lf 131953073193006) (lf 12953575601) (lf 12953575601)) (node (lf 7852564517) (lf 1130538759554515012) (lf 7852564517) (lf 7852564517)) (lf 3195205)) (node (node (lf 8633859947400709554314) (lf 6420241640352802766872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127557309112518) (lf 9371954901322555981888) (lf 127557309112518) (lf 127557309112518)) (node (lf 1080994218402152620) (lf 134149948997646) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 116553870237712) (lf 1335431) (lf 1335431)) (node (lf 6936768500368374268044) (lf 8855247886883911794712) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793800333) (lf 139651667968076) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144046262788341934) (lf 8707908115977032499214) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 95118293049477) (lf 918841537910636588) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308953267) (lf 8265096193911231774748) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038389123694614) (lf 792718756500865044) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781975) (lf 127555160834096) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230220957683957892) (lf 1080981571400237142) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056347) (lf 105564659515436) (lf 2056347) (lf 2056347)) (node (lf 6376054815) (lf 891803996086911014) (lf 6376054815) (lf 6376054815)) (node (lf 3440925) (lf 8781587024572645507120) (lf 3440925) (lf 3440925))) (node (node (lf 8191210140077751713934) (lf 900825483422728208) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111747289221) (lf 8265096207105371308084) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 1108013062084804712) (lf 16040927463) (lf 16040927463)) (lf 3391829))) (node (node (node (lf 4630814725) (lf 900803493190197272) (lf 4630814725) (lf 4630814725)) (node (lf 97318524510375) (lf 8265042148516679974936) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192721) (lf 1130481581190922252) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584161873) (lf 108861718052886) (lf 7584161873) (lf 7584161873))) (node (node (lf 86871016292486) (lf 1144013269854871604) (lf 86871016292486) (lf 86871016292486)) (node (lf 103915996881045) (lf 8264952079822667284510) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348761) (lf 891797948437413910) (lf 53332287348761) (lf 53332287348761)) (node (lf 2089087) (lf 129756331606096) (lf 2089087) (lf 2089087))) (node (node (lf 118207768879239) (lf 963853888912556048) (lf 118207768879239) (lf 118207768879239)) (node (lf 12685058221) (lf 139649520484396) (lf 12685058221) (lf 12685058221)) (node (lf 123709958095056) (lf 882802294390292528) (lf 123709958095056) (lf 123709958095056)) (node (lf 3359023) (lf 1044943972181147718) (lf 3359023) (lf 3359023))) (node (node (lf 1026919682161262724) (lf 14227767312) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466154191170060422) (lf 9371864823832450269238) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 129751768203276) (lf 132506789404873) (lf 132506789404873)) (lf 3318163))) (node (node (node (lf 11208351879) (lf 783715955829489692) (lf 11208351879) (lf 11208351879)) (node (lf 3288719405) (lf 9371954879332323426328) (lf 3288719405) (lf 3288719405)) (node (lf 14430134419) (lf 1044920335097200652) (lf 14430134419) (lf 14430134419)) (node (lf 8892402629997261095088) (lf 792716003695263766) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1543675923) (lf 1144021520621748288) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418967) (lf 7822320294045380313118) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056413) (lf 13288824902) (lf 2056413) (lf 2056413)) (node (lf 794689) (lf 7305658340891777351716) (lf 794689) (lf 794689))) (node (node (lf 1261056275853262868) (lf 10603446288) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12953575599) (lf 8265006131814288850990) (lf 12953575599) (lf 12953575599)) (node (lf 1892515) (lf 891820488761327684) (lf 1892515) (lf 1892515)) (node (lf 3359035) (lf 8781713156148537688168) (lf 3359035) (lf 3359035))) (node (node (lf 860199) (lf 8264843990133075312664) (lf 860199) (lf 860199)) (node (lf 7047028805) (lf 116561118134336) (lf 7047028805) (lf 7047028805)) (node (lf 7584194605) (lf 81373390077966) (lf 7584194605) (lf 7584194605)) (lf 3457393))) (node (node (node (lf 9597722763) (lf 819741998096760862) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446929) (lf 7084369465202851627036) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510330671253) (lf 882790748645785614) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443547861) (lf 129753378816036) (lf 16443547861) (lf 16443547861))) (node (node (lf 83418980840616371656237060) (lf 14227767363) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 516139) (lf 8855401012569777553438) (lf 516139) (lf 516139)) (node (lf 6241820701) (lf 1130494776941264932) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 9002803832771928522790) (lf 3326217) (lf 3326217))) (node (node (lf 990878240020267148) (lf 918829986595848208) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 581699) (lf 9371954891426951331886) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 1130533262130511942) (lf 16443613413) (lf 16443613413)) (lf 3342661)) (node (node (lf 59926672416781) (lf 7822194189957278826520) (lf 59926672416781) (lf 59926672416781)) (node (lf 1053954476615417994) (lf 7896125307828606435400) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1080994217999302828) (lf 6494001589552452780046) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3539325)))) (node (node (node (node (lf 1597579) (lf 131954482479120) (lf 1597579) (lf 1597579)) (node (lf 8707709974640019669132) (lf 100065759117336) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 139652204838996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856946257) (lf 96766955749396) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 774704907278172292) (lf 963864884028997667) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11363464594523139899412) (lf 7527046288075924013086) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 135804653068487) (lf 85222083985428) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310192311) (lf 108864805060676) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 30238650343447) (lf 1080987068958376032) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362575917) (lf 7527172396562072010796) (lf 4362575917) (lf 4362575917)) (node (lf 15101321375) (lf 91269867700262) (lf 15101321375) (lf 15101321375)) (node (lf 3359007) (lf 1107982273275953200) (lf 3359007) (lf 3359007))) (node (node (lf 417827) (lf 1080969471201902608) (lf 417827) (lf 417827)) (node (lf 8412670170696942895236) (lf 7527136373262611120182) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577847527) (lf 1130537662861443182) (lf 16577847527) (lf 16577847527)) (lf 3359063))) (node (node (node (lf 11074183301) (lf 13087473688) (lf 11074183301) (lf 11074183301)) (node (lf 105015240155279) (lf 8855355973274968883224) (lf 105015240155279) (lf 105015240155279)) (node (lf 132505178579145) (lf 16845471756) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107241) (lf 129752439291926) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 783713206178758790) (lf 1144014369366499382) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424633159703) (lf 7527091324072197799966) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287234073) (lf 1130531059885998102) (lf 53332287234073) (lf 53332287234073)) (node (lf 1148555360443678910) (lf 15838576728) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 118209782210711) (lf 810733698323546128) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564735) (lf 8855446056262632734764) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 96767425839152) (lf 942181) (lf 942181)) (node (lf 3162419) (lf 9076897071433748742214) (lf 3162419) (lf 3162419))) (node (node (lf 100617059360903) (lf 17046683664) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964805) (lf 8265096208204882935862) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241481) (lf 8560036924712169029644) (lf 15638241481) (lf 15638241481)) (lf 3539297))) (node (node (node (lf 13356032135) (lf 918820090991370268) (lf 13356032135) (lf 13356032135)) (node (lf 3288719377) (lf 7379409283991684235292) (lf 3288719377) (lf 3288719377)) (node (lf 64327403610181) (lf 1071941932861472780) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913395) (lf 9002902903167637831702) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013723795) (lf 13423108168) (lf 12013723795) (lf 12013723795)) (node (lf 1499317) (lf 112160789856286) (lf 1499317) (lf 1499317)) (node (lf 2056415) (lf 1269848) (lf 2056415) (lf 2056415)) (node (lf 3260675) (lf 792723700276658212) (lf 3260675) (lf 3260675))) (node (node (lf 237595) (lf 810742494416699408) (lf 237595) (lf 237595)) (node (lf 12819292319) (lf 8265042160611307880494) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 1044942876092203076) (lf 1990851) (lf 1990851)) (lf 3350935)) (node (node (lf 860209) (lf 6715326495137909162008) (lf 860209) (lf 860209)) (node (lf 114912455614661) (lf 139650862661696) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507057873101) (lf 91268994875406) (lf 132507057873101) (lf 132507057873101)) (lf 3211639))) (node (node (node (lf 7453250302387237781643) (lf 10940039198) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132504104607919) (lf 7896071240443822080028) (lf 132504104607919) (lf 132504104607919)) (node (lf 1098995421161226388) (lf 1130531059349127182) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1103514964915290292) (lf 96768163708966) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117108525670547) (lf 15033172035) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548467) (lf 9372026940224896368670) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 891802896575283236) (lf 15101305045) (lf 15101305045)) (node (lf 3211535) (lf 1062940778773020710) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 1080959575597105168) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 105565196386356) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 1044949473161969744) (lf 16443547813) (lf 16443547813)) (lf 3260743)) (node (node (lf 90673421184014633310388236) (lf 6715398552731947221016) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388872717) (lf 123158724870216) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503521126143666995246) (lf 792711605648752654) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 89620666875920))))) (node (node (node (node (node (lf 1106053) (lf 100066497314832) (lf 1106053) (lf 1106053)) (node (lf 97318390292621) (lf 8264925054926368129048) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947084) (lf 9371900862525073948744) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203907735727) (lf 882783598196326414) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 42334217707533) (lf 963857187447791646) (lf 42334217707533) (lf 42334217707533)) (node (lf 131954281685164) (lf 109961632350236) (lf 131954281685164) (lf 131954281685164)) (node (lf 48934106488855) (lf 1130537656418992142) (lf 48934106488855) (lf 48934106488855)) (node (lf 113039213249465437307715638) (lf 129753513033766) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 117108525670533) (lf 17046986878) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564843) (lf 98967589650476) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 1071946881670430756) (lf 14832738461) (lf 14832738461)) (node (lf 3490065) (lf 8560172052492199690288) (lf 3490065) (lf 3490065))) (node (node (lf 10551960982613777399822) (lf 1144013269854748688) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926090784102505085681668) (lf 8265042163909842763828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986815079) (lf 130852286480472) (lf 7986815079) (lf 7986815079)) (lf 3440973))) (node (node (node (lf 106501) (lf 711652308504789016) (lf 106501) (lf 106501)) (node (lf 61026184060943) (lf 7822284261949826400280) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750395977) (lf 139653010145376) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856716849) (lf 134150351650836) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1171471) (lf 11678277678) (lf 1171471) (lf 1171471)) (node (lf 12148170901) (lf 9371720695450234617886) (lf 12148170901) (lf 12148170901)) (node (lf 1108003719927611542) (lf 1107970730417373204) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007273) (lf 135253084520516) (lf 2007273) (lf 2007273))) (node (node (lf 84022336846697872777953286) (lf 774702701744422928) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 499765) (lf 7822338316140471222316) (lf 499765) (lf 499765)) (node (lf 6510338137) (lf 1130533259983028262) (lf 6510338137) (lf 6510338137)) (node (lf 3522847) (lf 8781541999571487998020) (lf 3522847) (lf 3522847))) (node (node (lf 1351717) (lf 1008916274136809488) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 9371810780636921724982) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 81373255860236) (lf 15503777959) (lf 15503777959)) (lf 3277145))) (node (node (node (lf 188423) (lf 1143997876692082712) (lf 188423) (lf 188423)) (node (lf 7010555477762724118670) (lf 131951596797976) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131956429430988) (lf 1130500272888872972) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507191877809) (lf 738672808166719510) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5435957263) (lf 954868679756505152) (lf 5435957263) (lf 5435957263)) (node (lf 11437512784544503480342) (lf 7527136360068471586846) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 761939) (lf 11007123492) (lf 761939) (lf 761939)) (node (lf 1040481) (lf 134155988795496) (lf 1040481) (lf 1040481))) (node (node (lf 7896026205551489900678) (lf 1080949679992307728) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228309039) (lf 7084369475098456277038) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 1130533260654116912) (lf 1925349) (lf 1925349)) (node (lf 3522869) (lf 8781695128555888640080) (lf 3522869) (lf 3522869))) (node (node (lf 1035927981061849222) (lf 1144046255204073488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745223) (lf 8855446061760190873654) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960235) (lf 882782498684698636) (lf 16040960235) (lf 16040960235)) (lf 3309929))) (node (node (node (lf 598033) (lf 963856087936163868) (lf 598033) (lf 598033)) (node (lf 3288702993) (lf 9371720694350722990108) (lf 3288702993) (lf 3288702993)) (node (lf 102762974726248130400632900) (lf 698140415144149006) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16309182643) (lf 9076897045045469675542) (lf 16309182643) (lf 16309182643))) (node (node (lf 46731190509587) (lf 13690830915) (lf 46731190509587) (lf 46731190509587)) (node (lf 1581237) (lf 123155906297886) (lf 1581237) (lf 1581237)) (node (lf 2056395) (lf 16846258284) (lf 2056395) (lf 2056395)) (node (lf 3514795) (lf 1062939679261392932) (lf 3514795) (lf 3514795))) (node (node (lf 1269899) (lf 954857684640038928) (lf 1269899) (lf 1269899)) (node (lf 9371810785588483047582) (lf 116559910174766) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047258181) (lf 1098986071620747332) (lf 7047258181) (lf 7047258181)) (lf 3522881)) (node (node (lf 15772000427) (lf 7895918115857467949080) (lf 15772000427) (lf 15772000427)) (node (lf 114362699792580) (lf 8265105220901695832128) (lf 114362699792580) (lf 114362699792580)) (node (lf 132507057627309) (lf 9530179598) (lf 132507057627309) (lf 132507057627309)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 1335312) (lf 1597573) (lf 1597573)) (node (lf 103915728511117) (lf 7527082313574408159256) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323589) (lf 117661435084876) (lf 130306155323589) (lf 130306155323589)) (node (lf 9372026984762366017710) (lf 936826793724870670) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 95118293049483) (lf 810742501865848876) (lf 95118293049483) (lf 95118293049483)) (node (lf 12148170899) (lf 123155772080156) (lf 12148170899) (lf 12148170899)) (node (lf 103366625961301253300994070) (lf 738675560972320788) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17114783975) (lf 108863462883376) (lf 17114783975) (lf 17114783975))) (node (node (lf 7822122132367603810436) (lf 963886881576763476) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466523) (lf 100067101294636) (lf 1466523) (lf 1466523)) (node (lf 8523620447) (lf 1130500274633703462) (lf 8523620447) (lf 8523620447)) (node (lf 3424537) (lf 936845485422542896) (lf 3424537) (lf 3424537))) (node (node (lf 999886538786652302) (lf 12214255632) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125908377215173) (lf 123157382692916) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927751) (lf 1071984265065775208) (lf 7449927751) (lf 7449927751)) (lf 3211601))) (node (node (node (lf 1409392645) (lf 819738699561877528) (lf 1409392645) (lf 1409392645)) (node (lf 91277957880799342247591950) (lf 9371810764144247308312) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 62127843418129) (lf 8855446079352376918102) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584194641) (lf 8707908119275567382548) (lf 7584194641) (lf 7584194641))) (node (node (lf 96217938911371) (lf 12080144436) (lf 96217938911371) (lf 96217938911371)) (node (lf 12148056213) (lf 8264925058224903012382) (lf 12148056213) (lf 12148056213)) (node (lf 48934106603593) (lf 792718756635082774) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056427) (lf 135253218738246) (lf 2056427) (lf 2056427))) (node (node (lf 87421443301511) (lf 900803493189845008) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953559221) (lf 116559775957036) (lf 12953559221) (lf 12953559221)) (node (lf 123709958095056) (lf 1130537658029604902) (lf 123709958095056) (lf 123709958095056)) (node (lf 3440941) (lf 1071964470836396100) (lf 3440941) (lf 3440941))) (node (node (lf 810742502000967812) (lf 954875276826345488) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1035945575462789314) (lf 112162400469046) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7584161865) (lf 96766418878476) (lf 7584161865) (lf 7584161865)) (lf 3473755))) (node (node (node (lf 4764917767) (lf 774708756574732316) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959783715618958) (lf 9371900836136794882072) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16309199059) (lf 1130512367516958732) (lf 16309199059) (lf 16309199059)) (node (lf 132506789224625) (lf 747680007421476886) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 44533509398541) (lf 1080969471201927232) (lf 44533509398541) (lf 44533509398541)) (node (lf 12282290327) (lf 8855301933377975222302) (lf 12282290327) (lf 12282290327)) (node (lf 1827037) (lf 11812429872) (lf 1827037) (lf 1827037)) (node (lf 8523620417) (lf 134156391448686) (lf 8523620417) (lf 8523620417))) (node (node (lf 48929945346069) (lf 810734797835190288) (lf 48929945346069) (lf 48929945346069)) (node (lf 8523341871) (lf 7527136368864564609070) (lf 8523341871) (lf 8523341871)) (node (lf 1925351) (lf 1130537658700693552) (lf 1925351) (lf 1925351)) (node (lf 3473719) (lf 1071984262045827160) (lf 3473719) (lf 3473719))) (node (node (lf 7046750245) (lf 6715317487938654404632) (lf 7046750245) (lf 7046750245)) (node (lf 5436416069) (lf 9371846814931498893376) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023324234301610) (lf 8560226075896518934540) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244399))) (node (node (node (lf 1006739467) (lf 783715955963707422) (lf 1006739467) (lf 1006739467)) (node (lf 4362477585) (lf 98966515908636) (lf 4362477585) (lf 4362477585)) (node (lf 134704470319301) (lf 747675606019432462) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724904574675183108148) (lf 114360215797796) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46732801187861) (lf 1008918473160097859) (lf 46732801187861) (lf 46732801187861)) (node (lf 499763) (lf 8265096195010743402526) (lf 499763) (lf 499763)) (node (lf 794717) (lf 16510050422) (lf 794717) (lf 794717)) (node (lf 3211529) (lf 7674638259462424887334) (lf 3211529) (lf 3211529))) (node (node (lf 10478164998020038606860) (lf 810743593928343568) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559217) (lf 139649654702126) (lf 12953559217) (lf 12953559217)) (node (lf 15906709733) (lf 108862053744710) (lf 15906709733) (lf 15906709733)) (lf 3227973)) (node (node (lf 1417261) (lf 6715389545532692463640) (lf 1417261) (lf 1417261)) (node (lf 127557309112516) (lf 9372026958916594040896) (lf 127557309112516) (lf 127557309112516)) (node (lf 8855504637150434525356) (lf 135249460641806) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3441021)))) (node (node (node (node (lf 1597575) (lf 116561319460880) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488486564) (lf 9371756720948718764056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 8265096220299510841420) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983726) (lf 82473304375316) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112710479093893) (lf 11544059948) (lf 112710479093893) (lf 112710479093893)) (node (lf 8929043885775664726162) (lf 8855446047466539712540) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164807) (lf 1130500273425743892) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 129754184122416) (lf 16577650871) (lf 16577650871))) (node (node (lf 7822230220957885309060) (lf 1144031961552699459) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9224227824150015983770) (lf 8265006130714777223212) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523603999) (lf 1130512369261789222) (lf 8523603999) (lf 8523603999)) (node (lf 3473693) (lf 1044931877553242160) (lf 3473693) (lf 3473693))) (node (node (lf 303139) (lf 12885426192) (lf 303139) (lf 303139)) (node (lf 8412670172896167502018) (lf 8265105214304626065460) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577798375) (lf 1130538761970434152) (lf 16577798375) (lf 16577798375)) (lf 3424597))) (node (node (node (lf 10000375941) (lf 900827138058944536) (lf 10000375941) (lf 10000375941)) (node (lf 105015240155303) (lf 9371846792941266337816) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396716465226405969936) (lf 698139315498287116) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129454063665) (lf 114359276273686) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 95667109314694) (lf 900819985864613942) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702322458773) (lf 8855247890182446678046) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106505241) (lf 85222218203158) (lf 48934106505241) (lf 48934106505241)) (node (lf 8523800687) (lf 134154378182736) (lf 8523800687) (lf 8523800687))) (node (node (lf 118209782161559) (lf 1143997876691730448) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058205) (lf 8855392013067104190508) (lf 12685058205) (lf 12685058205)) (node (lf 15101313232) (lf 1130511270421233712) (lf 15101313232) (lf 15101313232)) (node (lf 3457327) (lf 1071965570348023878) (lf 3457327) (lf 3457327))) (node (node (lf 8412526040113556504708) (lf 14362001424) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 123157516910646) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257865) (lf 130851279847436) (lf 15638257865) (lf 15638257865)) (lf 3375457))) (node (node (node (lf 13355835527) (lf 810737553593761820) (lf 13355835527) (lf 13355835527)) (node (lf 35737416622125) (lf 9372026936926361485336) (lf 35737416622125) (lf 35737416622125)) (node (lf 8929188018558074372242) (lf 1130531059214909452) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1085498367919390896) (lf 8560081966206000955414) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10134659219) (lf 918844280247222307) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 7896107270340352737310) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810587) (lf 16845946950) (lf 1810587) (lf 1810587)) (node (lf 7584096321) (lf 747687704002871332) (lf 7584096321) (lf 7584096321))) (node (node (lf 10268893333) (lf 1008893184392282128) (lf 10268893333) (lf 10268893333)) (node (lf 12953575583) (lf 8855301942174068244526) (lf 12953575583) (lf 12953575583)) (node (lf 1990891) (lf 936856485035114564) (lf 1990891) (lf 1990891)) (lf 3391803)) (node (node (lf 401445) (lf 9371648634557661675544) (lf 401445) (lf 401445)) (node (lf 5973352521) (lf 117660629778496) (lf 5973352521) (lf 5973352521)) (node (lf 62129722466349) (lf 82472901722126) (lf 62129722466349) (lf 62129722466349)) (lf 3482023))) (node (node (node (lf 13624254603) (lf 864777994370547742) (lf 13624254603) (lf 13624254603)) (node (lf 91882494649641645491191824) (lf 100066027552796) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1098999269653364932) (lf 1130511268139532302) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443547829) (lf 130852890460196) (lf 16443547829) (lf 16443547829))) (node (node (lf 86321931657363) (lf 14362001475) (lf 86321931657363) (lf 86321931657363)) (node (lf 417835) (lf 9371909846634584522782) (lf 417835) (lf 417835)) (node (lf 761933) (lf 792723704772952100) (lf 761933) (lf 761933)) (node (lf 3178765) (lf 8560181054193896308774) (lf 3178765) (lf 3178765))) (node (node (lf 990895282651873428) (lf 11677319184) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 614467) (lf 9372026949020989390894) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 1071965573368102982) (lf 15906676933) (lf 15906676933)) (lf 3162439)) (node (node (lf 59926403915789) (lf 7895981166252251250712) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 8855355999663247949896) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 8560036925811680657422) (lf 1957999) (lf 1957999)) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 139648916504592) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488437388) (lf 7822239225953552613400) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 123159664394326) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856946225) (lf 107762072190996) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 918820095354028164) (lf 963877534184423468) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11363716799950764785700) (lf 94568603549726) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 135804116066455) (lf 1044920335634071572) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372058511608756486326) (lf 13154058308) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 47830836387863) (lf 1144037459110920259) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362575901) (lf 109962706092076) (lf 4362575901) (lf 4362575901)) (node (lf 17114587351) (lf 137999850078246) (lf 17114587351) (lf 17114587351)) (node (lf 3408159) (lf 8707908134668730171440) (lf 3408159) (lf 3408159))) (node (node (lf 1351843) (lf 1144019866924613648) (lf 1351843) (lf 1351843)) (node (lf 8412670172895966150788) (lf 105565330604086) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 1108016360619688046) (lf 16040911047) (lf 16040911047)) (lf 3408215))) (node (node (node (lf 13221666949) (lf 954852741401444376) (lf 13221666949) (lf 13221666949)) (node (lf 131403519221903) (lf 9371864807339775852568) (lf 131403519221903) (lf 131403519221903)) (node (lf 132506252353741) (lf 738675560435449868) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107217) (lf 130851950936086) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1140973581) (lf 900825483422752832) (lf 1140973581) (lf 1140973581)) (node (lf 11437260579116744491030) (lf 100066161770526) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12691760790363645214744) (lf 1071941933532561430) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1148555360443547838) (lf 15972810840) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 6715326495144419672198) (lf 819740897712504848) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362592311) (lf 9371954890327439704108) (lf 4362592311) (lf 4362592311)) (node (lf 827427) (lf 138000521166896) (lf 827427) (lf 827427)) (node (lf 3375413) (lf 1044949469739286608) (lf 3375413) (lf 3375413))) (node (node (lf 127005338427527) (lf 1008922871206674448) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259987013) (lf 9371900852629469298742) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145161) (lf 7305703363693911605260) (lf 16175145161) (lf 16175145161)) (lf 3195235))) (node (node (node (lf 891803995751956615) (lf 10469531676) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 7583703087) (lf 7526983236581629083676) (lf 7583703087) (lf 7583703087)) (node (lf 48933972254741) (lf 1098963530625744908) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 8560226081394077073430) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 13422362691) (lf 14161207443) (lf 14161207443)) (node (lf 12953510041) (lf 8855355976573503766558) (lf 12953510041) (lf 12953510041)) (node (lf 1826971) (lf 2056280) (lf 1826971) (lf 1826971)) (node (lf 3285391) (lf 891802892078989348) (lf 3285391) (lf 3285391))) (node (node (lf 253979) (lf 864785690750451728) (lf 253979) (lf 253979)) (node (lf 17114325175) (lf 8855337970971087274030) (lf 17114325175) (lf 17114325175)) (node (lf 1990819) (lf 1130531062973005892) (lf 1990819) (lf 1990819)) (lf 3375425)) (node (node (lf 1400875) (lf 7084261376612771282968) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 7896161332227578953792) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057873069) (lf 96766553096206) (lf 132507057873069) (lf 132507057873069)) (lf 3252619))) (node (node (node (lf 1155085) (lf 10603749406) (lf 1155085) (lf 1155085)) (node (lf 132504104607917) (lf 8265006121918684200988) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002017000365523092) (lf 1130533258372415502) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 108862791794726) (lf 2023543) (lf 2023543))) (node (node (lf 86321931657349) (lf 15033983072) (lf 86321931657349) (lf 86321931657349)) (node (lf 1548459) (lf 7084333445201925619756) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 1130512369127571492) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 8707908129171172032550) (lf 3244303) (lf 3244303))) (node (node (lf 34636696838159) (lf 900818886352863248) (lf 34636696838159) (lf 34636696838159)) (node (lf 1663171) (lf 8265006135112823734324) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 1071971070926241872) (lf 15369543845) (lf 15369543845)) (lf 3293511)) (node (node (lf 90673421238059478307651596) (lf 7084333434206809341976) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162573) (lf 131954818023496) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203907735787) (lf 8560081961807954444302) (lf 140203907735787) (lf 140203907735787)) (lf 89620801110032))))))
set_option maxRecDepth 524288 in
private def p23865 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x410a146c35b051941b63dd875a85970b2c18b4fd7828a006405b4fb38a3e3f5a16bc1a105ae3eca0e3c1a105a216940e141c58342071c0e282cb046940ee0d0903a8f2b1fb43ca502786e6159c813506b8e260daa833c37520cd11d602e8f9c88e311d4238438b86e60e2a834c58907491efe0d087bea0cf121c1d347bf859e1efa832c07709d5418e02b8f9ea077169481d4497893a125a24fc37d00b6127c1da50618a0611ea82fc56b08ca19ba3e7c7df0f9d417628d85348eab1fdc3aa82f8a0b70d641b840f381aa053c22f803301e541660a98461097d415e8279040a0ab415403545ef8ade171c31e85eea0ab1bd43ae878107470dd41d150538aae1842240c1a10f7d11f623e84d109014146370866e873b0dec1ce504f815a1bfc3bd504d8a0a05d2825c5470c211c2e3f3870aa0870dec01d9042855b0ab41538316a09317142ed504784723f2a822c5530aaa008a821c4170735105620a840d09d5125e24b84eaa083163c1d247e38d1215823b9c04b205d1a1e1ef85c08b2316441ba902509161dfc34387b50fc51b863708772a07f1db4035503d844a17f281dc2d1038d40e62e386109f93055c7e450378c7a16543084ffd8e0e1c7a3b6cffd0ed940d601684a8a067166c7e650318342071a817c3750b2212141d3502d84763f2a107c3650a460642103c20f040e0c5a815c77f0b621ed43e344a986e615ac22e838a894f129c26c84a89f6b01747da5029889a1292813c45f071540962c8848b074d408e35f86168dff1f7c37f50218016001c09f501f800e05021d7c37d075d0ece02b83b2a03b1a4434981429f2713f43eec5190a611efe02e8f928d0704cc29084a48a87040c282847a828f150c34187bf0fd21f720a1c1470026050a239c69308e5406e0cf8039035d406606b810c8beb110429b45f18bea151c2f847f18fe21cc63eb8730a02f078411841b78afe06da238c47109d5405621a842f18213d0e7a18f3f0c363d02809c0d70225404603a80b69e2b01d40504f139e263c5430d8f109ef3058c7bc84eaa01f02dc0f28075043914e61bd84fd09fe0e7a29bc539099e14da3a6c7e50e9905e60b08178a01b01d404f500b889e19a2804c0750169401e0d181e50045401600a8560a007164c1d2c375074940061ba8051074d1f663e887d89fff06842d085609ffb1fa4377473b8fbe1cea7fdcff10f191dde3bb87e70dd93fe60098ff7803202d27fac1e3048d1fbe3f787978fca1e5a7f9c5610d5a198c275438986e60e227f8c7e70eed3fbe7f68fef1d0a072c7394fef83b2074c7344fed9cd63a540e78e7c9fd7135c274841a9fd324d449681251249197e356865e879b0dcc2b383cd0711197e32f84ea814b148c1b286c08147028c00480a49fcf10b4069461386ba184a34ec6ab0a3e1a7435f4fe582be0d2408e81849fc716fc21e865a9fc30d6435586890d7d06460b181909fbf146c7eec6ab06b21b02618cc3117da1b145f54c318da61b24618411784fa194a088c1110016045a36dc03f07311b6600286db0db13f6e2e583f4881701dc20580a0876f016c1db4fd98d561a2435f84d90cd11c3e3f2870e876f0df424f85a3076d3f5e1b186c29fab15c41cb4fd38ae617027e8cfbd0de53f3e0d081c49f9b068416781c688e70d7c35e446f88de11cc2754fcb8342166c0e247a78a06107a36fc6df0f4e12fa7e4c0d702891b0e35586c2838306840e04fc786f6067c02080229f8b11342754c8387be08da3edc40f0c9a11123e6c7e70f991b8637087da9903320c64084ea9f8715fc020839a9f83193c1424fbf87c208de2cc8fb880fb059c03e4235846e08d418b4fbd8fa21e9a7ddc07b01690ec61be83b09f730df41d94fb78b3e169c1244fa983423ea27dac37d1f693ea60e3859b0b4e0faa38ecfa90e39072635581c90b4216943614fb58b4e0eca7d9c5a5038d3ec60d081c89f5f035c09f4fad887614c27afc5011ebd3eae19c81769f531fdc3db4fa7820e03f40114fa583c609320bbc50502ed3e8e28184789f43168c7cfc37d076d3e761be85a7076d3e460b08f909f3706842d381c89f330ccc1b8476f889a11fa37dc76f0fbe1bea7c7c1611f1d3e5e3b887098fa21c223e4c7df0f911d1e27f841a8dd31ba43a34f958fd21db27c9c5a7038d1e763fb879c8f431c1c3dc472d8fda1cb23a8c7a10f761d427c8c5071f1f0ccc0bc47a58eda1fa43d24f618a0e3d827c6c7430fca1c5235ec6ab0d793e2e3b687e90f853e260b1816701693e1e3a187e50fdd3e160f182488fe715442ab860c8fab15142a3860c8e331c643f946e58dca1f527c1c09702f13e060d181a5062d3dfe0f1821a9efb0cfc30a4f7b8dca1c1406947138ec21c1e3f687128dcf1b9c3834f7981be06423a0c7ed0e813dde1bf838109d53dd61528f709ee70df42cf805b07650a361468f7183c60cd418b4f6f82ba13ec0b64f6d866e04047ad46eb8dd61e742484f6b82f205d419b81128c2b0a24161461382c604c40c840bb8c26153c30a40b98172004405d47678dd21d9a39bc7d70e6d1cd63fb87349ed3035c011419382c6064a7b3c44d08f51fae3f687ea9ecb1d7c7b1c7f70e391c963dd87249ec3058404d8f5f867205e238cc6e70e313d7606987130fda1c0a0bbc161020605da7adc16102ed3d660ae84f1063e05b27abc3f10831) (q (ReplayFast.packedGroup 6 0x11e28a1c51b22830d8c360513f8a023db289ec5a5038544ee33682a0a27303dc22a80e2a26f445c29b84ff088944d602a81c0a26702240ff51318e860a7a897c5790365036633280d883f71d5439581faa25b01640e0512b86460a240d4829d0e5e080a894c5790361449e34986be8e731c9439c5125837208aa7c3cf87053d1f8621f87e08ebb13f4879474586aa09f41b844cb85421cfc3a287550eba132c23551238bb213dc359472f8e861cba890c60708e5447e17982a0a23b17942ef8560a23709fc82d51198aee0e7288bc51b0a6544563a68720a22716840e151118c0e0d8c124910f80aa0932228c45101c5443638d879aa1eb0cc413c90f4a217113425142c183720b02812d025083d44262228536a20f1cdc3a75105855e00f40da510380b63eba3f9c59d0fe5440628e8612a1ff168c1d750fd81d205b2264cf870541101e2648406a1f7146c87750f982123d6a87bc79708cd43d61aa83708537140483d420185360802879c5190a6543c63ad84028f131e2420250ef89fa14ca86cc7d521b11e263c48716a1db00f40d750eb8ae606c2874c5011f1d439e5998c1301122a42872c50102f1438e02d83b09fcf021c0548259030e3f9c38287229c9b011c024804b1c993da60298f6881b7036c01140d981b20a5a3e8c0550fa1438628d86bea1bf015c838456b88ca15aa3d5c0550f55414e2a89052a1bb190c2e0438b80520f4c1c550db8afa06c286cc5950b811a1e2b88686a19715fc86550c3807a430a86bc52103250a362bf804105190ade01e857d056e06d286ac79f0919434e01d8398a1a315fc020839e86ff01dc1bf50cf8b9a07b2866c2b10369432e020839ca02308e480850c987ba1eba863c57107c61eba862c041212d1ebe01d87ae8eb71e243ad50af8ae242ba861c57321830abc0da50bf80ba320a85ec05b046d42d62cc90b4a177193c1f185c0a1730fc42e750b78b32170285ac3e1076542ce02c9096a16342c40e28545036a06cc1528205046a0c5c16681c0a163082415581aea15f0f7c1cd50ad840a0c5a11ec23d06da3f02855c027017e429a854c58f0096009c06690a50749429e022900b214b1ddc03550a38f2e1ea2850c57d0369427e26784a4a13b0cd47bf509b8ae606ca298c4d90a610e2e22f838aa13319e423e50978b3615cc146d0311f9e06d414681b2a12b15fc0da5093860e086a848c57f03651da62b38768a0cf082c0d9477d829e013c24386df8dbe1df2002c03306e6035400280f29c970404723c3370a0e3d6a211c23f016d107620e84d308451f4612285a11f611eae12287d08d0b391c2438e4a879b159c7c583cc809f013c83344a98cba12a434287ab0ee1423e01883fd0fef10dc3c7878d1f2a3fc43fb504f809a402c113904ea11b07ac2b04ee3a0560e92722cee31c891da63b48f8b9f1616c2845c35706e1422633c84768df715a4037803103ea022c37d8388a10f074c77250858a0e41ea841c22105051306817848509811fce3f9869e8c57158c31585b0a103167c7cf507f86ca2eae2918192879b00c41e6456b8ad60e2a55dcabb15ae04745d54abb8242047c55d507d8ae20e6a83dc3331eb53ba61ab818c9c97122c7744e479c8e121472544c18efa3ef42605075851e038a813cb69024a2d2229dc53b0711409626d85309dc7121c2448ee29ff71c9c2664f838a4606527b5c3f300f933fe67e8cff09d51fde1c4853b0749103603b840d06fd1fb62c48637074a3fec21c43cd87fa0f323f4c57707351f9e28e81928fcb14040ba47e18a3613fc29a47df89b211ea3ebc23b0fa316847e740058e1200123ddc5a707691ed62cc83b48f6705847b54591809e16420e4c1a103911ebe1bd90748f5b0dd4812416d82ba05b20c0c15f0301061e0af81868f33141c7c1416f82ba05ba1c3c373070d06260af8188830b057c0c2418382be060a0ddc19903750e9e1ba83a68ed30f4481347538ed21d4a393c7690e4d1c6e3b4871a8ebb1eec3cc46e38eba1b8a37ac75d0de91dfe3da877e8f131f5c3c447058fae1c123a1c7e50e851d5e3f687568dbb1fb436e47858fda1e123acc7f70eb11d263fb87488f571f443f047918fbe1e4237cc7e90df10a2e3f3828a899b1ecc26647a98f5a13323adc7af09991d663d484cc8eaf1eac26642f98eb60be239ec75905f11b763ab82f885171cf414540058dba0012371c6e3000941360b0904ca083167c1d7500b809a41023b9c3c90ee50ece1be83b2836f067c0db50038d5a402a7edc05120050dfe1bf8fda8db70dec36d4fd586f63f527e6c0591f9941e62cd8fd29ebf05847af40e382ca038a334c6ad0cd107b60d181ec8d771aac35d46bf8d561afa360c6ab0d81070e0d081c287eb0dfc1fa417382c205ca0bac16102e905ee0b0817a836b067c0da41b1833e06c20d9c19f03650e661bd8398873f0dec1cf45cf8d5e173a1dac37d07690a5e0d2829688af0e0422b41af833e06ba0c7c163031d06560b18194831b058c0c6439b86f60e6a1cbc37b072d0b5e02c82d6893f168c24f503380b240ca823c055208d1a761af869c814b1aac0524f9b80ba3e6a7e1c37b1f8541de22c84c2a0eb10441cd421f8256008a10cc21905fe087a839c4a90f4a130a836c61b0b611ec626682f920da1ec2813c033204d41c62cf8fb8a0df171c2f550438aee) (ReplayFast.packedGroup 6 0x23662a8d7d1ae23144039804b078a009c274816502c2135c0b381d71a06067c7e3841b07d235745428b1d11b6008c01e81ab193e2e0c07480ef00d61db41c3407382ca059c1fe8d5d1f8e2292038c04701aa053403586ef0dda1bc47ca86f90e161cec1c4838701160234094812704ee14f429f846308b603bc039807102d614541a1828b0f611ed669687b519c126be0d08ce88f6b26bc1d384df09ca320c3df903b094a455c3da4ce98ade0c3c27285c70ac21a9c3528668935f33541d38ccf09d2059426b84e502ce31440e888a1188234647e390c30836344423c8c911a3a0ff422f89ae99bb31742e3863d0bd533566968ccf03a234821d3cd2d074e3382619c89319750e9e6198ccf074e355c66a859b0b32337266acc33199e0e9c1888d57061209340f986490ade33547e78cdd83a231046948d151a4a31c266ac3e10b8130ce0b3816506020c4461982151f8e07cc324856f077242dc82743a786020c44619821503e619246ab8309074e0ee483c82491a89334e013802d18910e9e0b3816506020c4461982151f8e07cc3248d5719a600b47d483a70ef23e5435390c322ce33b21d3cce9216a33542c7816502c60e9c24181411952121c66e4fa982ce05947e383110612058c05e824920f20b8c7d44c339aae3e246678c3306220c2412681f30c9245a47e58222a2d3256c134897ca2cf15ac81a8c9ca1830c441848f89049a3f3a827d04f07920f046ad504f9aaa0f4c6b750458056009c61f4d579a5a338435281f30c7e171c26f83091a7b1afc69ac5950c1934b60ee8cce98a303440658c50986703140658c329a4b01bc060904e9a0b00fc80c43a780960e9a647c5c71ffd31661bd837d07d50b3e16781490f7e1282593c04b0092011c69c8d0d0f7e32ba592c1db218233da36fc45d0dbd27de69e837d1a720dec69a84df09ae139435386a51a9a11dc6a884a108ba1214487489582ca059c82248038452343237dc6490b8107ce0f98cce8c63021458e41f383e63392232c06f0182022a0f9cc3b100607cc18083110436119444a86310df607747c48c7a8df7077437d8d5d008222960eb8d028df7032c1e086fa8c6318c40ee8d70913310041ea83888c63032c27484d70b3e3ee41dc83dd084218c47c481f518ea10044b1463181961bec318489588ca22541ff81dd1af911960eb8464912b032c0fa83010622086c27484d7083e258a232c895114207d40f983010622086c274816509ae13940b38fc7007a15cc210916508fe07446888c911a5a10042328b26912b200c2ca81f506020c4410d9031112a0b7487546fb88021bea44ac59520620c04188821b09be1394819903b1956342c68084a50912054417189f690070c4418488031f120932449c2cf2041214e0b281630296053465582cf027d200e40181d710a5223601f8c8e90a722840ee8fcf0b36340a401c4d709d2059c0b28fc708420c04188821b100607446208fcf0b36077462a480383ea200c2008b24900707446888fcf0b3618c60ee8d5c83e70c04188821b112a18c418083110436059426f830902ce34940f98d051126223412481a10046200c4298c5d22d6315436088a50d6e1ac463186a118bd214e1bd840119a5200e682816110a631640428802911b3414446816702c602f40b281670446068444c4d059a0a45a462c41f39a4a18c41808311043613a40b2830909ae059c210837b004606841248d450446223468281f318b134160f881f51a09088e6ab8227044634a26abc4e909be135c2728c71044a32026a2c16702c602f2692c63106020c4410d84e902ca0c2426b816702c635146228d4919ee459c0fb842106f6008c0d082491a1a223411480bd18e518c61808311043613a40b284d702ce18c46a28c451aae33dc0fb91671a4a10828b3ccf703ee05940b38893080234d41bd8023034207346864d5786020c4410d889483e731046198c3f044607cc446489582ca059c6ab46318c620c04188821b02ca059c44a81f303ea30fc6abc1b3033e152c011489586020c4410d8d56912705940b38893112a008a6abc16502ce225c44cc899004534961bd8897004522860eb81d119e518c61808311043605940b38c590c62008c0cf8d0503e2225a318c3010622086c3188d2522ce072c682463182ca059c0d080230a9618c40eb81b31a0918c626b84e906f610848b681f3112a228431881d918a918c626b84e906f610840f98895114231241fd863118a122860f9837b08020ffc6ab81d91aba18c63218631114145b62a5837b22da07d444a8401036633ea8b5c3010622086c622816502ce45ac0d0802303b2152c8b6c1b3187d45ae62281d3188122360b28167111a222c011516983e630fa8b3c54b0365060e08f81828dbf121436f902e851b169c02e828ca2cb0ac40d85163811205ba8b0c5dd0bc615822bac5770aea11da3b1c74d0ec5457e35785cb09d54576282807b00ea13ac1818178a2b713c487e50998216426209dc1390276008a8acc35d0a4204f40c8515787de0f9c2cc8f9ea2ab13c48a651538a4204cc0c751518a4204cc0c8514f812e05ea101c4e109b612920fec20305e207f28a6c329010605ba8a5c4f30cda1acc3f78eeb889612c42354edb9dd6075476d514986c6093e348851f0d7d092e127830704954136081904ca28f181c8a051458206))) (q (ReplayFast.packedGroup 6 0x19fc361815b1902361c6838cbf1aee05443b9802b0f021bd403580bf02ce31720adc59b057640c402c84810d6e137c27284a302fe056c6b78489184505fe26f84e5094632dc65a84851845056e2458c2281e701043f6403d841a43aa002c53d19ca08e42bc820d03620a648b287ed008200f401280070072069c12984df09ca0b3c29f903b094a056c0028c7b18f231946428c7508b603cc81a415b997632c46458cb7198633042b3838b08be197482841238fb219ba002c045000a36046ad8c53193a362422d80bf029a40fc8b34005800a12246ca8d6b194e159c1c580f39f2e03ca002c15b02c2058c002819b033a22744328885065205fc0fd40058246329c0028c628247011423e81630dc2327c6528c99186e116c2c3903508ba12a41b9806f0eea2bb409186e28dc3001462a8c5f1892116c81a83c38cba1b82002c151008a02fc03780051aba359c22d90591fa201aa11cc8d7111a08e4003805513420f0c05f816718a90f0e46b82cf11b622346c0823900ba35c41e480551342340c0158151214e0f0c32089408473235c16788db111a340c0158d8102a2011c26f84e520763654252823914961bb403583b907921eec6b84a4b9fe21dcc7ce8d708473235c44681610472268405f80c718aa35f4108841301450b3e0b284df09ca058c02c82d7059d22360ed8cc682cf05840b3888c935f34a40e68d068dc31b8482f49a198f6076c63649418b4208ec81c48db9976076c65548d791ae34840e68d0291af07540ed8cf2913f192c2cd81aa8473059c0b1823901652236108809c842715e410981b291170b8c81848558452409c555485389162da23fbc59d0c211fb6106912e829f139426b847909be04642518d1d1a2a3444648848708be053c52547b58afa43323d8c8550106222a180c311060205840b3809f014600e410b47ad87820e923c7c25105051e360b2816703420174011476d847e02e229fc2390a7d1cee819859b09be139402e903b0e1712947cf45efa19a06d4157847a8a7f059c0b18055017914f667081d5199514ee6a481d11a51118e6a083cb1a71116e1ea83db1ab50f0e68381db1b1d0e9e184824d02d6333c1118976870f0f0c3f6428b96c22f3c12d8d0d04ef06e45d641f3802a005c2ca8ce883e316844d741ab8ade17020b5cccf019630ea001c3fd0005049e076914a8103171c81b407393422504044896080e3333c1888309074e01c462880811afe01cc1248d19044a25da039cccf074e34b43da80730b364304040c3a700e207cc6678d2d0f6a01cc0b281670c7a07440eb8d191cde3f1c0d5407180e205940b390451f8e334a038c7b5010231341e28ccf074e314403883f703e634b4039856f024e163c66e412780960e940e881d70f02310461f86f5218640cc0358c37029a30e2040c07107ee333c69683a70f6a01cc0f983fd010235541e281270bde07440eb8d1103e233ea093cccf1a5a0e9c3da807300e20ff404081271aaa0f140f98311060208540b5863d03a234440f8d0c3206609da0b5c3a70f6a0f9c5ff41278c72333a040cccf074e01c41fb8d2d0f6a01cc0f9831102ca0c040b081671f8e08542f7808121ce189c0eb8d068103059c0b28fc709d2137c26b84e501020fdc2f7830909be1b040b381651f8e05841e2812703e202246838a930d6e228481d8d0a824f16fc58f4003877600c421b908f0f1e000c37c808a80e3333c3da84e902ca137c26b84e502ce01c41e283cf1aaa3f1c040c1d719fd01c666783a718a234b43da807302ca059c0388c4d009607440eb8c41187e3f1c0d58cd3189218643fb4071999e075c0408027199e0e9c6288d2d0f6a01cc274831102ca0c0426f84d709ca059c038821519fe012c4508127034240cc81d8781195612ac68586f5091601ac44f8b2910a6008c4468fea80e3020466783a718a234b43da807302d6059c0b28fc71aaa009c0ad81d11a2a166c7e790312066430c0d58221057632d464d861900e105ae1d38ccf18a205ac3bd87910c7210da0b5c3a7199e314469687b500e607cc025816702ca3f1c013816b05163f6c1d2853b1a210a2e861804b02ce05947e390330356186431e908f04ef358c64c8cb1029a42a20b5d0c30096059c0b28fc70eea1bd403581d104ee40cc81d816b19621eb46b542779922054c68e416b809605aa0d5c3e720f105ae31c87f68103009c66783a718a207cc69687b500e615bc274816509ae059c0f781f101021bbc37686f11f2a3fc43c881271f8e106c2f7816702ca3f1c0948627086d04a66b180e70ad645946cd412789d2137c26b84e519fe012c0939033207632ac3d68d0a824f3f6c6794081999e0e9c69687b500e602040258049008e34548198cb48103333c0f88027074e314469687b500e601ac0e880811a2a33f481990c3196a053464d4081999e09a40e881f1074e314469687b500e607cc0b28167086e1e347f883a50b06163c040837b1f8e33cc4d78d068103333c0f881ef1a5a0e9c3da807303e613a426b841b0bde0204073cd072186328a040c15307ce0202046d033197d02065fb863d1b0d01ce274816502c2135c0b3816318aa35f46b8802718a20f141ba804b00e602340f88d03033e3f1c20d83e91aba2a1446b88db0102008c01e8c9f01ce1bbc03581d1029605346198d2081cf3e5436c80e7070d) (q (ReplayFast.packedGroup 6 0x27dc18389ae94973a245258eb693ef0cd433c8677056208741f7803b073d26be16e9113066a1aac7c090230a3e26bc4fb8e8914973b1c6f681cf018639e41058db893ef19dc339811b0ac23e7c1bd83e4935f3acc0ea8e809343148c1b282c50322064c34880531fad250600c814492331eec16e865322263a641588fee91b712c471c4885910a2f62452c1e3066a00147ba821491430e3420c489f84ea09ac59e489d858a1fdc0524893854a0c5a361c52306ca1b0a446c60b0ac122163698c2488c71414231478d8bb21e32432c1e72171214e28a818690070d0c0c347e78e0e084a3f1c3390136086a3ecc60921711eee303827b0ca51eb601c90668b870cdc2e14799824a14540c2478f89f645323c6c08703fd1e0619b8f5a8e770cd413d81ad03c6085a300c6010c0a158237fc34d1fcd0eee1dd908e82ff0f6c0bf438781920e1a37ec16122b9059e2c281668de3012c3d64127864e049a371c44d2289060e28a81828dc30c9487e46df878a42a2343c571217514ee194853a85170cb4145466f80aa404231cc5990d0d17f61e990348ad700cc2b545fb8656448a2e1c50521f116461ab87e6844f187c2c782270b8a17f22c6c1610f3115b619981768a830104848453f80ba1eea0dbc041036d14f61ab91508a7713e48b144e989f241ac8b144a98a3a14ca232cfc320860852231cf5b02f201d47d3445b8a360d7c35f43e789fe0f0e21f852e874f0c74135836a842713e4109430f8cf211ea16cc4d502f50b3e30380a4858f145408f8184858b148c1b286be851713ec0b74239885e034a111c3591795084e042816e84230d8c30386bc83e71a3c3f141f186ca148c05286bf0c061f8a0d5c3651f05067619f836a83370b1c17982c4832f17142fd417f8ace3e2c81a41678ac641b20adc15b03ba07546fa415b9bfe07446fb414f9be607346fa4147987602fc6344137800e3ee2094c5e7013d046e00b900481cf137c18486c0815b02b449580eb127902b607780ed124502362b3838880e30f74012c40f1f8500166728005004a335408d804300e20174012811b008601c466a805500b20c4426f830909ca02340ee8d71197631ec05680e7049a363c2558d95044e214a046c02519aa046c021807100b2023208dc11b1a82076c67b411b83ba2292056c5c7004a0c3c2728cd50b423f3404681dd03ae35c463d8cbb1a060dd402580c50af2010c0388c55002e001c013806f1ffe06d40d982af056207bc64f8669029a03540e38221015a1bf437f86f90db21dec37884650a821eb403583f71aba0ee47e1408d804a118c6578d391a822c9c0ed858919ee0e942bc80430f0201c40b58c450dea001c013806b164a053464a40258d4a04a4012804300e2001c2b781b5023635440e88d3103e6166c16e808c82530094021807100b2014c0f9853b025231cc0e88c70825301c4029830900b20c44123816b12ee088c401411b804a010c038811b195e30e40e88cad03e6017402a8cbf196a319c65b83c91a49046e08d830f0612166c16c84df0b2a1b0c012856f008601c400381b50b360ac486185950a760c4418482490b32135c27285b705ce11ec88c904f0d6e0a2a08dc025008601c4003909b0ade06d400b819f09be0c2426b830f09ca129486181f305621afc23d86690ac2178486882dd05d2023429d86b70236015c0a781d1057a34e42458bc482370c441d3408d86220c2402a824d0385010e01c8212804b00942cd84e909be135c272804319ee40cc65580470d4e1a942528d011a12342c0a88489011a06ac1dc811b07c20f8c67f86df19f5046e68084df09ae39bc29786390a5630ba046cd0109be135c32485bf1cde14bc1eb852b1811010e0eb808d0086039e1888309038e443c81d40438612137c04686c11a9240cc65781970b3606842b7830f09ca354439d86a70b1a1adc69c84ab1a9a19a41ba848b0cba15b4021408d8b3606844fb8ce88087051c48c85c30ac100964508d0d039a33da002cce5000a010c0128cc7039a332a012c6a5004a17dc021820d0fda001c325831106123e243c740258c96137c18480250b8e34f2012c0430ade34a44d78d871b3e07343f6820d01e6039c01281b11ac6459414c83d31b360f0c09440438d4a1cec02181671aee227c0ad8d8709d214fc26b84df09ca32041dc811b208a04dc0a8808c82cf1f5c00b81f0826f011462e8d9f017e4294817411b8ade166c08d40438ade166c021811b8fda083400381b101570b7481840438d4a17dc325889f077214fc27484df0612135c27286c3008634046368d0b008a02ac250815b19fe30fc24280bf00de308461185f920ad02ae26f859b09ca058c055404389be166c2728163008602ae1be805d09023e7c3c684a5026e224a021d03309ca137c25083090bee1b0c02180ab1ade35ec65a848902a21adc5e282e314a102ae29f889f07721a9c021811b02ce018c055411b9912319c64286b70cba1642055c15b0772059c805877b0dfe1de402583750056065c61d806f0db202ac08d8ca882cf0ee48558c3b02b705841088167014600ec20983e68087227c1dc859b0a7e0aec24090310386001c02c823b0086056c3528d8b1912330c6bd81512156059c631415b8d4a367a021c53f09d2137c15d84810b36070c11d9031000e1fb402c8043113e0ee418484d709ca) (ReplayFast.packedGroup 6 0x223264dcd45193602826a4ce0f017e37326a2c011000e02826a0c51706a2061269ed07f06c20dc411f80a48e27175461243a78e260e9a69cd015184934c60f480911ed532a66548c26913f227c58b826d17d52bce090811d15e534b61c68fa29a53068c0d082489a4b445415f4d218af217b235cc6810d7134762268503071a11da594c6ad1651346613382731679345612682471a2316848184d0d8a063f12685c007016d342603c90ce9a0f018c51041058a0e0cdc0824d0388aa13aa680c72119ef1c3c0aa41098cf21414084435f86be449a61ccc3919ee2d52084c1091ecd33fe27b85d30d650be639282f899fb021c2ec81fc99f709640f087f099ef098412c8b1699e731540ff4ced80a604fa674c1e103f133863698a9699bb2c5c3698b3c99a70d5c0c947f1865617ec3f8878c827b148409e8194993f0d347b18735030e08c42858c9e999f31540fc47f58e361fd22eec5ff0bb9332e27184d508f1331e38b873103f9330e39881f8998313d466047c984de09cc5f547c58f921f12660c0eb02d932fe137825d16a9183e2d0860e9977136c047807c996f0cb41094cb58172375a658c20d1d0d32be1968f6e8523114c34586730521229605488a4832f065c1738bd88f0313543c04c2f9f9a30bc0c647f58fea1aca094c129042932b60c88053032532ae26c819085b30cd4542820b055e0b62654c6c518490aa61548316994f1d243884ca5a072403a651c6b11d11327e2fb86c0993b444c89e86bc9937002c0a24c999b8202fc6fe4c959e363c5c30d8f18832f0da40cb45c986c61722648c69305891cee2f2873a9917047416141978d92065a644c5171fc928d689e8f9b03820164253419785d20a640cb806300ce28d2642c2f106d517762ee90b88b93182c30485c89903179c10c41f1814a17fc0f84c7b8e3e214a0e4c3650a46072263cc307043931d618f821298e7014c0ac40f5826a0eac25340f18826194a000c0f5000203c2638c4d109c21082636d121184d319e0d289ae98cb0d8c29180a5047e064a620c27b1881318e35781e7062d087e3648c26825f04bc10f4c5f967a1e3c54b491981362462399cf7b0e451b9e06986e70e65317605c82811bbd1146095845098b33d940c2422b8e921cd40dc822a85930d340c3428f82ca0a3c7b840b185ee0b22057c0b1015d0416082914e90a702a41a6885298ab1cc438b4c53814e06aa115c2c105ee08aa628c19300ea1eea309c5230c2531360c98c4980f21eea622c0fb020a008a620c2110d1e181c239836303c629825d5c34106862aba0e4c1c900aa2eaa595c54520950c46162869313410c3618682ff06222caa128c0b504a102be0578022978306447bc81448cd328845e0811f15810a4614886689237246c48e8560964f0a443398fd894971a447d949af851e008a2e4c3351ee23e041488560832f065c5ec42a7837237d20cbcc27171e22140cb8a4b054e0a042e449198a0e05ea2e4c2a718720b7448c42a78c0e0a9c2ee85e3087a172432591410422147c344868f023626ba2e4c43d0c0e2c9a153c60706c60a9c326864b2282084426c84cf09be147c35586a30d1e0fbc2bb85f30b9231041cf82ad08f5310600389af9f3e0fb2153c60706c61aac8a080a50422136426782a7064209bc1b182dd0d461a3c5e28a610b9217cc2bb85751d323a4c1b58e8d0ec2117438389ae94c30924617824c9497309c5c78885032e292c5308280987f3acc73781cf1d01305e7ad8c1702f12986303836304a61aac8a080a514c12cae7c0908d062d2986285832105d20b742df8651087a0a9c5e2836b0ebe1d847b18707176e29843c78213165529864ea8fe514c12f161a1833f15810a9e26f84cf066e3d6c0bc82a7006e0c5c0f480a09497309c5c78bc5149530e6130826b160130de01c909a92330ba448c4bc5984e2f144424c3380aa40ea617c0552061305e01b80a0981305e47ad80371e292f1630385bf0ca52e0e2df8650914b06e46ee4197832e2f62320cef30d623bd20cbc197114a1904106864b04f6029405c88691bb6076c6f44b278b7e19624fbc0cd1b5d229659385d105d20b7405288a513ee0d8c7d248a58d5602e41b181e3114a44448044b2985220c5a593c60714970ba416e89f784de24664d08918935f2a541098c16923302e46ef886996d602a457347bb8322064c02980b6832f16fc3dd82dd05d2065c21e8fe30ca217fc30189190d620b74889826f05d20c8419a8f6113421db452586770ce60ac44d78307067a08741b5807f0ec231643838561051621a24d7c2dd2226292c35186ab135e137c81141978b7e1eec13782dd05d2065c74b89f7014a02e47658deb164e1a440e3901d1d0e215471e4b2785d20c8435e86bb060e0cf4267836b0ec21c1c59449f78f760b7417486471233444c75a8e871d8a26843b681cf1bd639d4061820b1b69065e2df826f0d6224640cb830909be1afc3518cec832f16fc3dd826f064218641dc89f7014a02e45938307067a0dac3b0870717061a8c0e38ec71d9e37b4744858502ce08a43e087cd032d2e0e17486bb099e2ca6354833505620acc10e8f5b00fe0a2c03189d4964f1aac54286bd0d46071c592ce891d8e073c73c4aed9eca0daa4fbc5bf0f7617fc301864713ed2a1619a82a5215927de16e911305d226843b68a4b0d46)))) (q (q (ReplayFast.packedGroup 6 0x434281cc04d20d140de2bd8fc4a06b25043dd5027821e0b9408a49b18baa17644d85011866605ca807c2af203540160ed81d51cd1400e198827f06e140062f386568b931aac2e44ff786b21afa7f9c51d06ae0642680c11d1a023f926aac2b11aa9127624e90fe9fd7082c2a04fe782a2121c25f4c37841630da2c9c59320013f663698fd78d8a2f727e8c4ff21e53e0e27f911697333e0c5cc4fcf86661f227e6c0dd13713f2e28184769f9311748394fc789fa11dc26c85329f8b13f47b34fb3995e3ff40c24fa98dc23ff41634fa386c61af27cec599075d05b6192816c88a314148a24387809a0e1a0c4c349031103e607c84508fb307ac3ec4c6789fa12a2449c32522b51e060b082af0f02224a622c337188a319c15c4d4d83b2072c77c40db8cf2353484c908901b611f257bc53b1619143e28785110a1a2bda7cdc50f0a2225627cbc343058d25e64bc894c859302a41644f8d8b4e1582685cd0b018a032c6d04db180760e6a64ccc991b4b03140658da49a1334246d880d11bc93e2e33b81ad0b01006600c800b01413c960cf8f249f0b3fb44498d4303aa343a7b8ce951ecb075473e4f2987aa3ca2798cc451eb53c960d182169b170f2c1ea8f249987330c1378d8a9dcb15e42f94e919366109c4d54e3183a2077477d4a298ae20e72513ca29144e12d45ef4a29897212b451444e98652099427449f7989a27da52cc08514b138ae1cd800d0ac125e64b8879912f136c60628d089b5f2d3c534821312e5362e4a58265198502ce00480070165359e79883cb1e7d35762bb83969a7334e406380bf1b61356e38e81849a7337940668da09a13377c0638e9094bf021c0418a5e91270aac4494ced99da076c0ea8ed699db3b940e68efa994b047c71c4c4d81a2032c6d849f793ee3a4257fcca515fd26be7c089af062d2bfe6268aff04ce25ca652c26f1949331e676826f198d33b64a6825b12a5331e12e8aa899872a64133895285830d1c1604ca99caa05347154ca584b609944ad4c5f8a1a12324a0c0111281313612e825512bd2fae6b88ffd0f312bce00980070229062628a81250311227e3388d5a8dbb095436e42d582c60b540ca46dd83c208b2141c5412252406c20e4207840e3c6a119c2890db9037661280dd0da62f6206ec2e719520d64119833306e208cc06e889f04f20a0a44fcca904660374199835905c2232c175824f028619a444f8e309197406c87681728e5f1cbc14e48698666416a334caf30cd11fde1a48f648dc7141437147c98a0a05e218ccecf1986158216ac2d5062d0b6666e8cec850702e44348f61198d037606e82e9046632a435582c5014a0d9483f852305063c6c46580dd032204ac16a87f70632324408c867f0f922f6436982d88fef05847c083170b9a1fdc12140dd99520d9464886ab0466148c1418f1b032232b40b0876301ba0bb419b8d09062e3dc46264bc780321d8a141cca90506317a3fbc7f7123b025407f81729197232c48e476386ca3244127814485ef3b1c33242d585aa0bda16ccbc717d62e64169c33f0ec50a0e65482c5014a16741b2852304660584199907f195a3194103828305b23292103c2c506660d94291819105a632b483f80a502c21aac17b83170486081c0b9824f1f9108ce11988849a33014c7fb81489a1736bc05f8dde934300246854233934208cc6548d0786b2362a670c009000e02d266ec019002602ca663c4471a723792661c11b003a02ca62fcc650509232e36988ca934322141198ca906b209e412789a105c20bac64e814318be21a405c8dd71bba37bc15e8d0698bf0b843528359193a02e44348b3d9bba07546f449a1995208cc13c8c9105d626823fbc0af0fed227e59e8b3085ef0374332423385ee337417b889f0466338453f4233832e08cc59ec1a9171d19963328296952f0a24529c3491ab90a0e632828285ef0bac0cb8b8f05ee2cc46638a8e85ef065c68c8a9714a62e6459e8c5f1f060cb46b380830e2e0bdc66140978a0e03fc04b491986722462663c2730352175466346b986961ae254ac0e915293e0e0d48b3c812f025c0ba44c989921aca7bdc66b0d513de6345869522393dd62d18ff29edf03b47754f658e421d3464546dd83c20c8c36e4f1b8666422a3f1c5e70fc5322e1448c8a8d670c9c3594af395e6291278cc2150b8e3bd62bc85ea9de73ff44294ecf803600540594ec78032004c05b4eb78d2240a2759c0e508fd3a267c686e09bef0c940748d630dc137ce1928d711f1a35ea6dcc66708aa0a5a6cfc289053d366e1ad8f849b2b15542ad860c8473098c11c46b98a261ae254ac0ed1529363e05b81949b170cc41b84d89867e0d145e44d87823e055239ed1310e790d762cc8560827b029c1ae813c9b031d0c39e4cf799ee1c52684c1630d560d94291907f014a093c0c88cad028a037418b824384863422629c2f30232314c1184d7f807235f62b981b48e270a54338900284671c4c663422f84660bd411747638ec63df26bdc0ef22751d8e3b1836a9aef19140524d71864a13d4077816c8f330d243cc4d6f82560a5a6b3c3271ace1e3a663c083198e1e3a6b5c0412129359e0748d638e2a1d0c14e4d5d824a145416191150309356e33a85608feb13ec19687f50515355e10d82171aab00e48504d518036003404f4d4d87020dec23b488d8c12) (q (ReplayFast.packedGroup 6 0xff41d2858907f602ec30c80710c1d009e00182b700a20fec1fe80bb0c32009c20c80710cde363462d87ad113215f463f8565207102ee01384190d56033c6c68c5b01761f543d640bb874a02ea028c003056e009c20c83a100e2014406780c31b1a08946a1863307d22fda112c0cf1b1a106c691856900e21aac3ea8fdb0f5a1de462b8f950061030e0138051083218d460940bb8d5e0c4c18586ab0c1a02ec2d0824680a3000c15b8027083201c430c80510186010c3378c57044a30d41d2c7ab071307540ee8d0e83a7311c0e98c428187014430c8003056e009c20c80710d5e1aac32d83a5018608941c4889903aa310a1c4c313061630d4105901b0f02028a112c5670b1240ac81c40c39b1a315c3d6857d0235014630c8003056e009c03886af0d56030c1c4865b074a08946c68c7d1a4615a4018823f00a21dac7f886170b3a365c8178d82844b0adc0388224874b08ec2d0861687130adc30c80c30006009c20c80710cde08946a181d118fa1eac69140c3809a030c1dd42258b120f32001cceb004e106415b83a1044a000c0388389019e363431083e517fd033e3578ef48007009c20c82b7044a18641d282b70086009c20c866f0d5e15e42f981ef0006033c1fe81dd188d033e0138419074201c41f28bf08007315c6a180cf00050e960138419056e1944112c0710d5e1ab40cf8573044a158447088e907f60ff42df86af0bd6241462d86270f5a351a112c57300e21abc2cd85b30bd60e2411287ad18b60ff42db8bf0844b0c4c185824904490e261fd861d1825089669382251a8d0ade013841900e21abc35686ab033e0e246af8573074a35842f5863d1aca1bc42b085970b6a0adc6b643a58712357c0138d590d5e1aac1d286190c3a34d46b243a5886e35942c7807108721f4c3bf804b074910de21b85d10712357c2b980271ab2106435783130d5a0c0c0cf85950ac2003c0d985c51896086c1ff864511e117161c48d5f0ae61eac68987ad03a234da21cc3891abe15cc0138d59083201c435786ad033e10e41ff8c4b0f5a34dc3bd85830b2a166c6b28d130b8a40f23bdc6af0d5a158447085bf120910e66098bf111d216d42b044378712357c2b980271ab201c40cf8c770f821dec3c88439086e34dc3d68c4a8f83013435786ad0d563f6c1d2900b1a26160c6b28fff0ee71834378c5bf11c110e606486af0d5a1aac3c887cf0872089c6b285950ac218ae363890a8713009c6ac841900e216241c48c7720721dfc3e381dd1a6e19bc3158d60886f0ffc06184368cdf1abc2bc820d0be50e262d58027074201c435583e903aa344c02a903b0f5635b46b282b78d6e3002055c02719b100c60188388809f112c8518eea804f1ab40bf80ab004e357c66f80711b2611742fe876b0ee23fc47de87731fce365c65e82d71a4607446a184010f95009e2c48cdf00e2009c0ea81dd1a2634dc40e84011aca35840b387c11fe21dcc0278d6d05ae32ca013c6ad004e05fe2be82b70562332c33e40278156337c1d083eb0b1201c426a84e308ee009c20086ab03ba353c22e817f0d8a301a013c0270cde07746a7466f8d62036e0ee8d46804f337c2c480271b3217f4378876a804f009c35880da804f337c40e8071108a36740b387c30f823e547f88027201631843378c86908b1624314817e906f1214699481b8d56206a40ec6470835206e52786c7149915962b285892055203603885b08f971ac46c646f19fe21bc2307cc7f1ac201342b38ee288371abc355823b0c1d09de2008ce682371ac46c940db83aa34ba055c277083602ac26e83a109c619fc25085730d5e1ab426a819f0b7e16dc2b0811b003a003c6be80db0f9634dc69f8485121e117c22e8c97056e353a3e5c4dd0742138c33f84a10f9612142458cb903a240cc68f47cb922a09cc40d40ab883609dc2b986af0d5a067c2db85610236003c6be86a50156354c0e88d328837106c327840104ee15cc35786ad09aa067c2db8561023600740078d7d01b61f2c36286ab11e6244c2e98d611b0a117c22e8ca1056e36623e5c81d00c60ba44224277a09641242b9865d00e20c4c18586ab101a1a9483c82490f961aac41b8c0d135609cc0318d0f146e0b8c13b48378bf226a412e86b71aa520362d9857300e21abc356819f0ac22d7c4068d7f00c60ba441b504b8ae6197467550498c9e106c2224f75980217e45ff4b5f8ae61abc18986ad0606067c2b086fb001e086c0d947cb96c21b145af407180e2335c1e48cde8cbb165486e441b8832139c26a8401186e108220cc4e709aa106c0218418844b189c1128b6c8b5f41140cf857f0b5b348469181d11a85048e27384d501e63fac20f407180e241148258d5f0772432c7e18d6b0562364c271866b055e4182038d04b07720f642d685af03aa01c47da8d1280e30df41d086af09ce0c5426e84d5033e01042a0857f1ad635a47e190cb03de34847ba82990b3e0fdc22c80711a6634ac3da90491a5e1f2c32e81228bb7171430d85daa0970f546719045833e15cc1ae4f8d8c8e1832690c6af0d5a0df47c64d1b8c6e18846a5435d8d5e1ab41be835c913300e41058f14880319346904027804e158c44c438988020e22038cd1b1a26345c0388d269a431abc1068d20a0871a542504d698d5e1ab40cf837b0afe15822b2c5670aca35a281fd0cb0876) (ReplayFast.packedGroup 6 0x3c7bc4763801e2232057c00f015d172600785c8861b003c18641f1801e07c2231c00f08c507ce00781f28e3b003c88e4601801e180209dc00f02751c2e00791608de3003c7d346b7801e401a2b0c00f0ac1008e00780228d5f3ee42a783f48cdf3efc00390ae8c8b147c34886ba8c7b15fc88290cb1f8613846b5867920c118ae1e983c91d3918860018cc88c3b000c68781cd19f117e66118b690bf2308230dcf7516b1183e22684768bdf01042a0909d212907f60d481fc87d3289c1f445db801e15e464745c58016407a1f4cbe117ce12c4515401d967212e44fd40179ee207740e88e84801f005c00788ff003a0fa22c7c51b0d75156626a84dd0a690c561ab9002802f003c47f8315001e23fc00b858f05d6018c2ac45af865233022d6c351058d16966db8e7703ee3b2a2d0c3590d79163e363882086fb0c4c1be458795da3e5a2acc6c710910fa636386d511a90df60018216830f1ccc0c3416784f20fa20a0c3051a2900862788558803b1b44482801782ce0df400e8021002e0504440883d11f212d4652440186c610022b2c365049d158e7b18798803b008400b801d0a460b3c1b287631b1d15760768d008ab314b43d088928aa71c74296454b869a3ea2255c6a50cb511ae0d482891bed10e61a0836a870335c4886846a86fb093c1b2837d0042005c1c0869d0a3e1a4409f84aa886f3ff46b84027804e388220dc25f1fd910666c0829c8803181c12643fd86ca45421bdc3650f750b462458e6082cf059c17588c483b3191c052416782ce003c2ac85530a960df42ae837b0daa1b4c48d85bf07d5059e00782d10daa238a007c3fd001e16fc0ec400f88023e0c4828401083215642a58021001e0dec00e85eb013e106c672816709fa10dc40b8ebd1d461b4c22f880b204e388a21bc017003a36d405f80cb1bd63a5c05a8c65016d106e48285d311d1051e7c4814688330584280816688032414362890a83b30df41bd83eb07f9072e0ec81cb1df5048e0918f0887fb0b4447043fb86ae435a1f4c3551fe90f3628e83bb8a0214ca1d2c36122a10e262678f5a870f0cc488d432f8a3e13aa18ac6d112090b4616883c905a20df41bd83d31d390b461be837b059b3a7c1e08ea88597074c65b42b784f64272112c3610321074e042878882ff0cbc1b841678d56146c7bb41239e3a122c72a411b8b0e0f443b440db859a0b2a067c3330e89030e74980c51bcd02ee1998462806315a401840ab9c7214ac71b40719bce14ac6f2405180a238d42448eae80a3121c2428e40804f009c70f845d1c4d009e230845f1d49000e0138cd9000635ac1588cdf000635ac2a081ef0afe441426a84e308f640fc86583e321a20fdc2078ce306f601c435786ad015636642b181d51a5e3ffc0288d9c81570ba4646846102a6206a013c0cf000602ac01380bb208a16bc0798d8c8177000c6b48d751ae603cc2cd8d3b03a2345a013c0030156033c0138d7501e6030a013c425000602ec0018d6b033e15fc69085ab004d02ae08d84250d5e000c1bd86ad0afe02ac7ff8d690b4a166c3558659024607746c88d970c4e036a091c4250cb21aac6a18d4b1aa6346c06d40ab819e000c6b481230156351c6a180430b2a311c6a586df2186325c0a98d3e8157000c6b4812302ce16540554167819e07446918d271a56010c62186df2186324c0a98d1e824716ac00180271ad5036e35b8c28819f17442128003019e02ec21280031ad2036c822859f0ca9036e0018d690b66000c2128d691ad601c432a85a10b3a009c26e84e3094210941f68d831a8635cc6cb80d1090a2692067c5d1084a000c6b480cf023616bc091816707da036a0b3c4dd09c6165c2cd84a102ce074469f8d3b1aa61214610416789ba138c2508d171a3e20dc61041238c6618746a185951a95046e00184250177048c05d40cf8ba2109406780db800615fc27384d509c63f0c865841f1aaa441483040cf8b5610940018d6b0afe067c1f68d21019e3fac01340cf8006135427384250ba2107c05dd0d1000615fc02084d509c617ba013c313062a0c2c0ee8f848007000c21280bb208a009c1f78fb4804f009c05d9045019e05fc08d40cf804e07540bf80da804f02ec8228003084a0fbc05d90450006109420c80270cde36340ea8fb51a4d009e01380bb208a067c6a18d4703aa15e46908d0e804f02ec822837d0006109420c86ad033e07740e88d8d1a46033c01385a72239036e3588d2e80a3059c3e285da80073364028800303a641146718cd900a2000c06d81d382fe074a06dc22519b233ac13b80db071109de35786ab0b3e3e32112ccd903ba02ec2c280510c3608943e18cd101b605fc7ca80510ac601c40ea8d131a5e00c42b58c431926082c807417f8d5a05fa112c0510ac620320e9c6b11af1036e26e84e30b4e120402e87bf05a21c2a05dc00319ad014600180511aea02ec6b984010187077469d40bb880234ec0218c4f0af21abc356819f0196074468b859b10261582028c19f208a01446c68579080216b2055c1d11a45014613b819f071234842bc80da804f1abc7724003815601c435786ad0d56067c00180270ae616543b98560804f0adc02883fb07fa009c6c6804318ad009e0138003056e01441fe86af0d5a1aac1d280bb008615e462381d3186a3ffc31583868177000c01382b700a2))) (q (q (ReplayFast.packedGroup 6 0x320c75788051d160104714802902a60f2442b8e9b0fda30dc84d8d7d1d9a36ec0f78209040a08f437786ed0de61be47f88fbd0b2601442248eb9019a1b7c1ff8ed1011608fc03680bd03161de2224c64f07c61124865852520ed08f661b8dbb009233bc03580cd0d9a08f475c4857907e39ec677880510ab0744745483f839a3a2c82381d71d3520ce7ed8eae9057320c757482987a63b0a411c05300ae014240fc43f0a6d206e13d8f7e828b002c00381449033140c6388eb2902f180c239422b868e08aa094c50302511eae25687aa851b000c14646ff8a221bfa402c00321891ffe00190b28ffb000c84b469b8a421a6a307c4fd0c1d0c36183830c86fb0c0c1be45e18bc221923fdc00319e91ece0018cf88f1b32b45e042ef85de06723c0c941193508ae12d822a8eff0cdc3bf42d386360b4a399c32d1af51bee195878c8d9b000c54246bf800642c2326c3db1b150c4e1a48c8a861b0c4c186462b8a3e1a6435f45f986b2093a2f9c1e30fc517b612c84de8b4b0d0c57687988a73216404188908a6b0c9410944df828e02a439944d7857a37721d3c0e910350dbe10e864d04290b3619f83a70f1d069628d9146834714447f2419f8232123a0a3c511059104a621e88a08143421c76b40278342009c0eb809f839a39f2013c19f034239a40e88e6a803f0e6c23c4015803e027c00680a1028e0ccc08681290ab615342af80150a3a205c877853309fe14e42f980271056208c41f80ef0a69009e01388b110c203a429a401581420b84050814706de007c00a809f027e0284094800d0036051c199809d034618ac05a8d0a834706840cf851921e6134426f84a4828f028404f81a10346005400f81a5033e0b8416684d1099e135426b831706ae04fc0a384a506da137e3528fee828f02840d182cd09ae069426a831706ae0d547678129001a006c0a3809d0c560db468542cd8252003400d8147013a007c04f810d0ab6153420585ed01420b842aa81a1034600542af81a5033e43cc88b8533028a1a7c26e84df0a3a0c5c05a8f9f1b2a0d542fc8e250b4a20a20a3c0a10a6e102c1708129013e15540d081a3002a007c2af81a50036058428090e9028e1f3c8798c170822137428e869f028a223c18b80b51f3e36541aa85f9059a38fc55d8832825302842aa854d0342068c0d2819f066204a40b0814709ba0c5c29b86cd0bea09fc79286fb1fdd1b361b6881e8bf317e40288e831c7221546f3412981420cc40d181a5033e04a429b86cd09fe14cc26e84df062e0db4792841304291b362ad854d0346067c6a885eb043918ae04f88050ff61ff43ff4129866200340d1819f003609fc0948f248a6b388c713866d111a176444d44c18bb2049a050c0a1081717d42ad85550a9a157c29b843f11c21e0446e82cd8c560b320a3c50121e6058404f800d003e157c877853502261ecc22b8f5b06060ce420584ea804f215c01340a1813e028422d82ec813f234404f82eb0ab6155435280a10a361afc45686ba81431b34260409f85d60b8c0508537101e15542a6800d0346005400f81a5033e006c2fa843f11c2027c0a388cd09a2133c26a881902b2234432786fb0d4a0864250833b02920c5c0c58d0a91a306840cf88e2919b003429b843f0a9a17d41cd801505c602840d0801f033e12a4879814902b204547e386a711c5130646686c511a10286050850111d60ee400a855521e63e7c254814b0a4a068400f819f11c60b8c35281491c9a23c40e68e711cda130473d48f19d0639fc2608e8a8143203c00a801b0a0212a405a85370aaa15340d0800d033e17d421f88e30c9e1bec68580a106723c92475c5550a9a06840cf85c111c523a627f902491c7401474281cd1ce5207e2ad854d1ec20ce42f58f249033003400f84fd0a020452403c68114a51ff640c87fd09f63ea41a88349103e116c40348e18aaa00542208fb891ab1a0430a48c5851237ca456c3630c21229e27e852e90af03ac0768856891701447548ec3091638e2342c6851c8a3b7a366c9070d9a240244bc51f1d6d223e21d853690fb21f405488a6909f3ee42534829911e20a4074884e852b225c1708267052a0a1c456819f034239a40ea8e730c961a9c73a86b11cf122b61708267052a0a1c0d088ad039a3a1432586a719463a1a456c1a1033e401244fc1cd199922662888517184d07de6ed81f71bd52236456866d11d5176e1b78f80852b068473e819f039a39aa149c35b03c609340b08339062e0a4c14a85db011e02540114881815e41fa424c087010a299a422c9b112c6174c4b5483d903a345241bc197134d20861268d29015d20760088007013d206e67b8cae902f43bc33e481389e61d5a1bdc52306f5182e347860b1f452036199850121ca20347ad4463832632b4231469b88aa04e425246998d361a642b0480d9fe6003c2c845db83c6091c7bf85db0429202e28d8ff688ef11ec68284768fbf147c35d47d38a0243ca3e7c501222d0e0627a80ef07011f2e39c822e806f07d4045400f80ea00dc00747c783260bec0bc445b8d26116a3e2c05707611f062e3859f0ac11efe32f846f0cf9031e75c80c71bdd1eae225850d091d1e463ef90ee8f1314446ad852c801f003c7b440bb801e02ea3c0c00f1c551dfe0078f308ef7003c6224779801e26ba3b9c00f113d04be007812e8ed3) (ReplayFast.packedGroup 6 0x1e2c042871b0515074e1b9837718ea13e40e9435d8eb61012155c537084a10ec22083c306ba242447386c905550f0e29b843b11ce14dc220842506e60ddc27b89031022174c201878b0e3632dc1d1c7cf10bd0e2e28a815f06f20ddc258881307150e861bc83750d0212520c2c15f06f20ddc266872703090e2e3cf82948713230c2fc88f68557057c1b9837906ee13dc3ac8783080610142e9807f119e43a4155436d89fe3eb21aec51712110aae155831989f613dc42e42ab82be0de41bb84cd0e36239c4088cb710bd0a9687b87a8852b0de41ba811f091d0a4e2128536851b148488541cb96da02a457440a18396028211fc6e1194e185211ec37706f21d5a025c38d02061144025844f00aa16d41f742278b7e10f41f7420d881e3572105c08703c2096437386fa841320dc5c3410d80460434089808f0f91081619c8178801b0034315400f801a003a0f9c00d0f8107c6006869883db003414941c5801a22020d8c00d08c50686006880c8177003405d418b801a0d7209dc00d0efd04be006877a825300343b940db801a04ba063c00d0ed103060068762815f003405740bd801a07c2046c00d03e5022e006871c80db0034300406b801a04ea02ac00d0e15014e00686f080a300342b04023801a008a026c0410f69012e09484e11a59011e2678190807b07440eb8df0804f192410b400d801a009a019cedb03b6073477f403183ee368200dc31b0b49005628c83e6801b005401e827f04fa203c2ad85550a9a0684006855f0036012c18c82950062027402380330a7222943d8403398760db40194047852a0684436886f1096011c4394031901e005401e804b0abe15342ad827d0aaa0c64199887d06da00c2025c80f002a00f413f829506ae058c13e81a1001a006c025809d006614e43d881b9199a176a025c35702c606841998f81113e1882023c083037236b201ec8c10daa00f447d4045824a375a01ec40b002900d628e81a50f75005600a8900806730f42ed4015802a1b4c460403198d231ac7c04015901e1b4406e82e7002900be28e83c28057444c89e86ba805319642e3865a800300a475380011d920f54015402d87120642015c0291d4e0004764856719de33c401681dd03aa076c74d8e8b1cf600ac0178ecd006616c43e18f95011a00c41fb8dbb0072082c6a286be806733c467780011d92077474d81d51d16076c73d802f0c523b32017c579041a1fb40d88009000e0aac15281c5046a153c0f680db038100ae000802f1d9100060148ea7105200ac0008e9a805700ac42a400180563a2c00090c3039a39ea000c02b1d163b0c0148ea700023b342b48e2907161dac7f88049039a39ec61b8dbb005a054c3ba86f500d602fc6f780cd00663ae2000cec300563a2c02480291d4e00b40e681d11cf63a6c86180430c9600f41068e291b760a64158845f02a63b4c23e856b0ee21dd438486f5000201ac04189f505ca0a1a019d0b5106500ae019802b1cf500ce0198cef006a3a6c06580c51b7637bc01c80550ff900d60199047186e37bc05f8dba8067014c0148ea700a238a401980351bde011402687750dea20a40354035806a014c0148ea700a238a401990b51d5e0f04025806b0dde3e5402640359d7200d475c80d1018e411c74d4035a066390402380291d4e0f3c02980511c5200cc03586ef1f2a15ac01a405380a238a40a690331c810146029802b805601b404583e100a23b0a045cec300da120c29f805080db00a475390331c8201343b88fbd0d4e3b0c76983d302a2117425f404d80523a9c3538ec30bfa3b4a01ac6a71da500ae75c80291d4e0f3c01a90331c821a9c761852b1da605447e4402980520134764802b00a7430c73d402b809a3b240158eaf217e02f2015c02b009a3b2476183c903ae073474d8e8b208e166c8198def0d0e390406381510116062a026c04d006e00a2026c1db1cf500de2bf9104805f162401b8eae805300a47648cef005e3abc0268e7b051a0754745404d8052076c76440378b1616147458ed100ba1f5a017c0291d9216247148ec307b600bc74d8cef03b639ec02087b51da611843be81d51c823a2c02c86be805f00a40ee8ec8805301b474d80291d5e42fc42a402980da3a6c0298def1c5200a475c90c707c636ec01780371f86075c73d4037a18e36ec03780c107c615c41fb840f1d9a00dc37b87cd0cba089c76840299c5201b474d80531bde01340648029078a0744745805300da3a6c6f780c91c5233bc761815303ae24bc73d815900821ffa014c3a107723b0c01481d102a63a2c03586ed1fe20e8c028d03300a101b676180531c5200a40a9806d1bde15c4102864f218e0f8c32e86391b763b4475783c9215508166f78eb9018e0f5c415818b808a01ac3768ff11fb6429c745902d1da101b67148ec302a600a40298def008a01b4720805b00b23abc74583c90316031c8528fda831715c486383e30cba36ec8558ed080db38a476181530052014c08c81591d8601b473d808b017b0734745408b9bde01142cd805d0d0e3abc02880c707924152036c0071d8637bc61b8dbb017e01b42538051126901b661b87ed0b320f7c8578687219618f43d340539c5201b4003805300ae01547208eaf1d16053401481cd1cf6074474d909b1afa3b0c41183c9047a1ddc2c9406d9d8633c4677883f1cf6)) (q (ReplayFast.packedGroup 6 0x1b1c07e807702ea061425c84b5122217e44864185908e21042fc84ad108505d603b81750daa20c20bac4b907bd01de27786d50a4e061441888d3097a12d445f88c900ee05d20c2c2e110760de41bb84bd096a061414685f9110e063c45d428d86f20ddc44488bd031f057c7fd8fe4830b0c644728077122d05d644b811909de230c43f83430a220612083c365049e23da07ec6d505d6230a03bc5210b861134282816101fa3d9c7ad847902ea19d417d830307221efc0c8807700d503f6290844d01fa041c0c786fd00d6008c1d5828c831f1484226850502c2063c0c987c700d60c2c8324047808e0d7636382aa801f003c0c84047808e24241c481018daa0aaa07dc27f1e3502ee22a813901f641d2027c5f91185012e3018644808f217c027804b008e0e2c1554047833e23f405d90110ada0e8408088110742239c286901100fe0dcc1bc837506ee10b420287830f0e1e743ac87970f56057c23381190cda011c17288708203143403f837306f20dd41bb881511da10b420287830f3a1d64247815f02320d7205dc2eb0556040c08080e50742143405d83a307bf1b5446343a386e60de41ba84690f261e7462f867f0daa1b1c43b82c511a50e860cf84ef09ee23ba177c4670fde17ea05dc15f0daa0bba025c04f0556143405d856d0742012c36a88088097057c1bb837909de1d5c3dc856d0daa14b436884250862233c02588be874302ec2b682ab01f21b5443b40f9820605dc04b80f8817723d4155850d1c9622bc66d80ba85df231c05d88a881f3413417e809101f2036c01182fb18e60632152c361015e0632135c26b003502ee1b9837906ee13cc33682a4809f20ec42f82ab05de013c05d838b8daa230a1aec047110502ee08c811f06ea21fc1ab818d041e0d7405d80571d510d76363891085df0d7415542c385de0b0a1aec50d09de336c1ef43198a4606c619983570361013e15586c7009d011e1ab804720f50b2e1738206809f0e2c42f819f06ee13cc165891f1112143436886d51242234c199835705ce400c45a88a3119606a4076866d198a013a165c87f09e60dcc1bc8375058a19fc15586d10daa317c3cf879508d2039407682cb059e230c16dc3650a46314480842cb919e0b9c45942ab833e23f20e9c119041d066e0dc819a833f067c48483a30596067c16d851505560d7418c81d3023e211a0e9c1d3033e0b6c155835d0a2a0c6409282df11790c6618c84f502ba0f7a1aec515063213d40ae81d308c6202a155c1d306320aac25784b111ca20d4172845b11562fac45b42db83a60c64155835d10f20b6c25882eb10690d7618c84af10fe0b6e0cf890903a60c641ba8ff3023213d41b98379101619fc249879f0f2a11a407580ef10760b94457419f83a60c641b983790596144c0cf815d09ea117c3c9835d074212bc22783e308d2046434080ef1fe621d416d88708743144c11e879f03a60c6415588791fe6046422783a1096222dc880883486bb0b2c2898319033e13d40ae823d0e3e074c1558351058e0d7441a879905be22da1aec19f06a20b2c289831909ea057411e871f058e117c3c9816903a60dcc1bc84af089e11a409282eb097d067e42f819f09fe1384165851303a60c6415581a106ba21e440084af091a0194413435d83a6067c27f907b01ca1384165831905560dcc1bc815f08be1e4c23484af11bd067e27082cb0a26074c18c82ab033e236442e84af0a020684246887b071620e20cfc4e10596144c0e9831905560dcc1bc835d02be100c3c187870f3a1e5c0cf8501034241ec43c80e5095e11a20cfc1d306320aac1bc837510b62134257819f1fe5100e14981d306e60ddc20184050ba6176403f90e910d6214418a884c86bb138416585130526074c1b9837708be0d743c18403080a17442ec807f21d221ac428833104fe424c80144e189e60c62246c1d306320dcc1bc837520f6039416f84690f261e7422f848d02be1a0443a44bf83a60c64412882f01de0b6c41644638cfe0f8a22fc37906ee144c3ac4319863223d487d890887c70de41ba83e28633074c18c845f0a3a0684877886288bf0b2c18c845f05560de41ba846310f2220c42685c30ada21c4170882710ea12dc090834b11aa1d44247446388c612fc2b688f4897f0c6442f446386a20b2c18c845f05560de41ba883b11ea217c46f811f096e123c2e182e10f4622bc45c875311a90b2e16588f688bf0b2c289851710ce0684443431985960c64285851321de243218cc537084a1b144818811087e0c64473444f8a260f7a18cc4f906310d761b9837906ee13dc22f41d383a6230a165c51907760a4c40882cb089d0c661b9837906ee0574042835c85970fdc18c885f06e60ddc165444f8a32113c299446187e2014222fc5d321e10f7e1bc837507bd114628c9028889f13fc47341d3889e207c0e988e6889f1b4c481444989fe12a2214c3af07621514003839a87ff0e6c30741d38556074c3e783fe87c30ebc87f83e083a7237c40881d310bd102e34184a30d2a0eca1ffc6c912110f8e11e90d483a710a40e943e18c06163a1e1c31f20d61b82155c811055614dc21d84250786239c0e983cd10bd0aae155887e87870f0c40843df847a1e7c24743c3878614da017c4ff005d0f0e220843b084a0aac1b983771186239c481887f09ee174c0d0840310be) (ReplayFast.packedGroup 6 0x440c25040b399ba02cc0894215843615e410a437f89c636e418b407d804611a403e436f83ca144a184cfe51691088e2298db918c601420bac1750cca318a0b8c0072042213a006c00d0daa265a096cf870d65046e14480e9054102563638bd2801b003403bc6d500e31b1c5ee400d8daa003428f91470aca093c322865f017201dc03885e7060e0bec21e86470c86088c10d8de908220f546f04077801a012c32285ff0b16093c184830705f6147c8a3856501721b5432f86910a4a159c04a85091bca18fc32386430436085c354837f0afa01da04ac04b0c8a093c184830705f61a442b2851f228e046c2dc80950cee1aa208dc5ff0b161a4428f86ab00a2114c05c865f0c32144c0008de507ea18fc323864306de13ac10d8de91bc21a6c0b8811b1ba9025602586450bfe162c127830705f6147c8a385650172197c348869d012a04b42218698812b17942dc8de50886191c04a82170d5240848504663897a1e222c5c1290cc5003600684bf8daa1b444ce400d801a10de36a86e6801b12fc28f91490d22093c17d8307061210dc22685030b161284367800c886f159425f8f6122921b5434d843705d21b4436644378da22f8c36f8b81086e2a02367c6750d5215bc2b98285042d12fe25f85c70a4a111c373856522921a6225fc6cf0dae30a436b8525088e171c2b29149039612fa373c6c70da22fba36fcb57028e2b3a36cc4d1099e1a5482186a907520eb411b46cd97c612e451646c384262e7235fccb714f51a6e05c865f1bcd1a6605c8de50cbf197c5644687926201a44d1467b8372262c213898c86df43441cf803b06dd162633d85888d071134250805b2051198e34886a90b7e198a13ac27504c22db2331c44d0a3e1a4444b87df1ee6128232fc0a916a1197625284a1026a41c2325c5b30c86298231ed0cb0431102e0998521081518ae2a885450d2a18a633e86a88c4318841e083d51d55188674e83cb1d4105960b28d0288ab11546f34611815a251449980e91305115605f8db2827726ec21589ac825b1a4419c80f5027604b40ab84548bf708a4741445588d205ca09dc6910a3e17cc25284550bf50256252813b0129164e3088593204518462a88557204518062888adc840b24dc25c89c08277129c2f983ab027608122fdc469040917ce268909e8bb7185c32945d79afa35ac1f545c7886a10b460945bb85661aa2154c003055116c62188c008b4b10c42168bf88b3316dc2de80508b270a5c631458ba2be17822c4c3931f951616218842d17e115b6047855b826a156a234c08f08d1025619c84d108aa08147ad8095022515ae2168c148ad310b451c41398a420d840c98191027202ba2b3c42d17a115863638ad08abf181c525455b825a008a2aac6c713d5153635b83168a731b1c36889c68a4f1b1c3688a56821b0d5c6568339016e3144004810d2021144e047807d09a6081209dc08f027513d636a86c7133d138623191530266129c34d868300ae13440118075040913361b883071aad12fe05c8de4892b004c00381128927023430185a0891f01b432b448d811a3e8a234c0950045101e34480c083ff021c2eb81fe81bf198c06f84568807101c01a89b704de2f5a1bac36103c60ce4231802d054a02bc06d8cbb032500b609580f700590d7640e9008806b090c1758295006a0d741ba8bd686bb06941ae4035852a0d745eb846906ea00d44db87e10806303c190906b18e900d64db8365006a002483f80a70fc2029463385f5017a14dc1cc85b9084a191c746838b1d263a5404283d117e911a65eb8375052a1f3c546435d86ba2f5a1bcc42f06f10a562038295183d119e1c9807f1031118e19c891c88bf1444572444f9ffa4552203c2eb0485101630886c285871b4406e42318586060433f87231ec6163c39b875f0bee08c2161c343023a06043908f630e9a1d7c16142f18e021c0c64f870705e2084a023c0470db1100e1a18341155910060428378847b09fc11e43e389e619b435943df84b2078437d42b786c2058c2f3833503c609ec39d82b716520df404c806d051e20821d1c349023a0e860758fb2872313fc21d905c87173d741454389a1a61b6c3f243798152034c38087031ec61e1420382c8844f0e34113437789f61b821bac6c918450dce13d85f286bb1b4c6104319868e1852185c0af1a610c0e04d8c808463321411842db86ca148c656820f228e2f1c3dd42c185120b02155c27f02fd0a5636a8bd6851b1b1c36a8be884930d54303827d1f46416c17f840118660922121ca4300c626da11ec5e71fc5081e12e82a683e31b4461041c1a26a070402c8ee883a71fdc7f2419f866641fc29183650d56058c1c38fdd040e34f412182ad05b5063e2dc8650830b232c73541078b46063a080c45300a103f62bd8396809f16ec32d4047808e0d74484404782020aac023850d0a22041c43b85f9110d011e0c2810101fa013c023815d055613c41bb8379099a1c9c47b879910fd03f6083804702ba0aac278823d0f3e0b1433f837906ea03f20c7cf9f076e015c0d541858202011c15584f102ba22e41af8c910d3a142c11e879f05560b8c1708831119221dc25a829482eb1a54345805081fb074c24a400f86ae148400783fa80d714840358194808f067c47e804710bd00360f8800d0fbe0d8c2cf861080ef197c0284047808e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f9c4c3462b823e0d2421687888bbf1c943fc86b8899b0074363824300e212d400e850f09da0b842da84cd0a5916d62da87b71ec63f9403189928b27148c1b28c4920fd14e6053822e8613214c18443198242047c4a842a982420c6210dca630dc22ada084c5750619025625a8d86803b1b5400e81090436452404a41e983d20aa210dc21b021217e436385de843700742af810904360f7e3638a3e8437007413e835502121b1c7cc855f05ce2e342778a8b05c200345da846b16590426084813b003a04242af84cc8213149410d83df021215942c941098bf20f7c2928447001a17c429c81090bb23ad21efc3df003a157c2e546158d8e24da1efc01d0d8e157c03189bc84370f7c10d85cb8d8e29220fec26703f9086e00e9149043616d603185a58d8e256210dc01d2292086a180c6d5060115ae36386d51635086e031821a8a4f1b445dc41098a4a1b1c084421b89ea14e400e821b099b1b1c293421b84fa13b4170835502fe133428885611fca04741a4871f0e421e243a0874d043616fc14f86c7130d0a7e1918615051206a433f8f7b053d15863638992899b0034363896c87bf452400e432b8c0a16920dfc1bf04950c0e36a856086031b1c54142c98a22172a145cfe5177108ce08e83490999082e1a381b90db908063638948803b0c042fc86c716de13bc18085f90d8e007460a410985862d0200ec00d0d8e0c0400e8527021215544fd89370a4215ac10541098d8e0074084820104661b1c29383010416029c1fd8aea8467003418089490b6a2562100c00d00c625b2084c3010d8e00742938109001a05a4181828b0e2e1cc411983df065207840ae8959132617641ab834706560804129817f130d08ce006813d8d8e2cd2084c00d027a15544fd8109126d04f68ac806312b1042609e820a803b0034363801d13f61bfc49b401d8d8e003429383010a220b24315834d05c218cc7f2811d0e3e1e2425c82330212270437f801c8467003459a834d02be1bfc11989868c67264c37f8b128c57299c37f8948859305a4181828b0e223d8c16489bc8bf710ac54845df8da23062195c53b011233ca100c32b0bb214ec04487110e2e1fd43aa87310401172e25c855c884f109c33145c7835207e22dac33306ae14840d88cd313423c541738191202605ca2d9c08714b10c261848a008b53379c2fd8ebe8b4b16d432c456b814e334a2a7c085010e2992181c849129202244b6426d813226f20ffc5a51d2101f635b807c829f09b40ff403d807a053a15ac6330605046e192811a8277171c09d42a9856a0aa2249c54f09250d2e1a5856a8b2710dc61842c38c320b0a2c5c00d080515ae09088d48acf13f43c8454d89e214b2180c6d50601149e2b589bc86fb0df432244cd81d23eca180c3010997159c4cb43018daa0c0403844658d8e2f3a1bfc6c717c90c062778301144a2b24127833d0d3a2e7c08e8789097219145ea86d117b60df602585ff0b150d4e2888ac8860f2bdc53a43018daa159403842058cda0a2407684ca82e326b42ec8964804f0a4433b8050801b003487a802680730dfc0b84027801a0bac00682e7040a0034183827f066217e401385bf060200e216cc6c71379009e00685f9060e09fc013830105b2086e3638937097a26aa102c20505d60032102c00d05ce0034183900306a60d5c10d80271f360814363893712b227044c3855d132508163638204865f147c34e802a860f009c00685f90a710c061708a34837b06f473742d99d26074474142238cca153210dc5f9001907b67e18465042d079e0e191130b36194a0e7c9a1201906f66a68eef039e3c420bacdff017e370a0b3c27902ce06f40f6416b800a05ac2e8830082e31aac19741658756017a086cded018a3a62013c00d21ea009a050c0a11dba3bc40e78f1681332bac0548b6e804f149c00683310dce0b842fc82e7146a009c2df809900730dc418380390d2a0ea435485a91aae18fc35940398dde194c10d82170c2e00e42a381b48133149c3738027001a08f42df82eb05ce0cc4170810d0bf21494315869b0a12058c290835702e20df432980990c2e172c0b241718bbe1794063808b04461aa4356866109d60c5c0f283f481330df432986170b26151c0ba4027801a0bac173852706621b9c1708525013216e42d986a503ce0dc40b880b9060e35f40138d0883cf0cc40b1852106ae088c36f84a481330bac173833105c217e404c86950c561aa422681e70886179c26641e78d2a19642cf9043094e148416c8d08813300a422185e70ca6185c2a381e70436085c04c81b48ddf177c06386ed82521aa2293c52700191b9e006827f0a4f17e417585268dbf42f4250452780c6149a36bc1b90f951396272837e8d9f15242a885c08d9b3c4c1818f450c463d2a181c61f0c5a3d1a00fc675003d043600690f5001a043407d830304fe0bac170869a8d6716fc1f683a900511a6e51a80b90b7e1a6a014c6590052185a34dc06302b6176e50080a913c50c0e006810d01f617e487a800d04fe1a6c2f389190fc60c0c88281e7218615142ed469b8172003413f85250d33110c684457d8d8e2ac22a9c5110aa6051a2bcc6c716c1144e3638a2289c71b1c50444538d8e28da086c00d05ce3d8400685250b8e111c87a845301723b1c290853d0219114e1fd8de50da2072a089c4d10be6) (q (ReplayFast.packedGroup 6 0x19062568640852f2d0c17382968ccf0d24320c1250f1110163d0915481171be4173808b16850a5e36a8b508117022c20286d505d62df2121c667052d022e20289810486101436a86f50a4a018c50680a5058a1674291835f1fc244f4505825d0372022c1618a14811709fc04586a30c811be620286d516f9090e2028981080a284420286d50dea1be41b2824f0a4a1bec12186fd0e020b0c585470189e212d428691550e0e1ee421a852c8dfb1b4453946fb85b61bd237cc2cb16f91b2e5c886cb172510d621a8b908def1b1c50b46f5880a1bce3638b928aaf26042188b84880b0ba4202404f887a013a202c31106f5003e283907b001e05e21bdc6d505ce01c20f2c1e51ed503e6107812b20fe0ff429186ab02c6141c07c837b00f613ac22b85490aa2155c34480bd08091a3634687128b0f0d0c2c346f18c0e196220cc289068e1062377c1d103ba36f2375c6b11bf514e614481b90f32049469244618e9e1cdc29c907e85fb10743d3839308c1038e17e80e28dcf002c00381488dc30f5c1ed83788dbf38840a88e168dbb00fc1cd46d79e9a075477e46c1a0a62cac33e46bd954606a455a46b98d821af426c84cf0d4611ea35bcca902a6054470c46b3828a406210dd1071ef90556074815504360a2a34dc1b916d5113622684768437086c386467b8e72405a205c40b22a5100618f84008cc70cb43368d710e3233fa319c9c9024a273a315c1251439180628e820f06ca116c2b290348bf7181c108868f14c117963e78a488bbf09bc1b5456389fa11ea293c5df0f3113de2dc85e50cb5109e1a0825b06d50e0633683808163291405889310a6e11040338a3085e30bc41d744238512201a200d06b1ae102260448ccf0a750de679583d31e7d0bc63e2859f1f6a092a116c4f9080102c6522842b016228f43628a3f08b6286c3e789d10a360b9c8778a0f118a28ea058c42b016217c452385d30d8a08b428081a10f9e27ac87982e114a2050c2138a22845b028c6da822d010e02144e54239837227ba116c9230112249a058ca39148e13dc2e986c5016243a40d087cf00fe43d41bc89ea816302c487a822d13d6282449b89d70b22098c2178085014e0e2a116cfdf06b2146c40585f7045a341c0e38239139216447f98cad192215944a084228473094c21785d3196e1c5c372863b0b56075465888e2845b146c491892519220b9c877892d1256231449940b18ba613dc87a80b106f224dc04289d681633f7c1ac85f7016208b411c82630152116c2fc89cf04861b5c3cc422d939a32dc22d85f90e2227f42b18a048163202c33f8fdf0bee05f4494834d08b617e4178892d1fd21c8c390825f03721cdc3a680b104590de6504893704c60de2178c45b0bf224b43cc89b6847302a4131808505e208e2215ca250da6291a213c1251c79059e348858e827707fc21381f102ce0074300842b0a4e0b2c2fd81a31ec61edc2888403027612d4277852c8c03059c17085268bf71b4456f41ff82ce07fc29345858b7201420ffc16703e2109c0cf801d08060b8417384ef171207fc3008baf15ba0a2425a83490f32074c16487890e4219fc3a685a104220afc30185ff0b0a16fc3768063136916162c2867b12e9109e0b384270a4f1b545e844ed899614b2263c11f0515109e17384268983441c105442783e213040b3801d048612d464884ef084e2eba260c2e7003a090c25a816705c207fc27784c105162a22260c167171110ae3688bb2884f04845448b890517109c370421b898e1baa0ffc121023e2af20f8c1670d8e30520b3c6d502cd060e18d836a82cf1b440ff8bdb02ce07fc0c182cb0611060e36881ff0276007412184b50a1a07fc031894700420b9c4c241678da207fc26081f117b61b4457486d1003a059c2f88403023e0b840a18b330bb238f20b3c4ed003a090c09d811f096a1444355852d0f121edc1a683491ec62ee40c180a702ce072c4be41f183fe07c43688bda83e300740f884b50a1a13b417082e70516086c38387b90a5a10ac5318ab7074e2b0a10dc6d104350a2e25a84ed023e149c286842b05161c7c383842b09da17ec3708b908a4f1e241a48526898307fc18444918f3e1242213c0e919ed0c2636886c7185107fe0ff82db003a130420184b503fe0c24303821108e640741558e3886130074260840303fe109c16e814305560c244a980b90cbe375a213c403084e0bb2184c4c109da007420182ab099612d4286852d0f121edc1a68f63061225e2260c01d080612d426082e10b6b050c71c44c18242047c1708abe884f1a4c23985ff0c062b2408f84ed16a22df41a682c7084e1c7c5e587950b7e13343768bd48557048408f8ab8853f095467441ff8c6607fc1558071003a0b9c1708403053e1b1c2da842d130e25b426089c08b6b12d428684ed0a5a1ee43ca85b5099a018c4c345b580c62702287c1a9037239a214fc33306ae14147e78c090f0206320ffc2ab00e20b9c00e84030a1e1b1c170862b0b6a10b40ff89590ac2261c2df811f06921e6438f87210e821d3414f45b5896a13b42da852c8c5712d42768aa712da18ac589463380e2007420186c705c20b9c31944cd8cda3dba155c01d099a01c407d82e106ae100c15586c70c6718cc03182008c6712d4319842d0ac2261c1d3c121074d18ce25a850d09da14b401087b9065a) (ReplayFast.packedGroup 6 0x164c3dd80f900120c5c19c8281035e3fba081c4ad082a0d8c10886070cfe10dc1448a530daa2b2c08186b8882b12b42958415089e115c36a8b9d168e2e8412e84df0206141403f86ff02f60ce4586441585221b540f4c1eb16a104b62018415059e310410891470cfe136421084370512294c66182890a1a294c277852d0f6e1ee43de8f630e5a1d043b3812d033a150c54c89530cd607a221bc6d5173d04b627782890f3206745638a99025a2b2a0cec31b0339105620a84218daa132a20ac41508061434210843708be113c22b846589de154a22fc1eb198e3a4a22bc6d51311113e36a8ab888431054201850d084210de277852d0f6e3d8c21187991691108e36a8aa8884302e421182991d62191c7e084210b51108e1408aff1d2510560b086ab053202f42918365032215242dc85930f7603e4004831706720a0457f81af082906b630581ad091910867d581c3227a15442a28628882b3c5c0ed8edc880b3a042958e8287d31b1c58942a3864606a415143a78ab644e4011426584ca13a40d482f501110e8e6b1816c872b0c9c0fd43818da22ada1bfc6d114290dee25a83a683f709540d481e1068e0a240fd86b10e790cde28985550dee108c0f58a0886171b1c4fd430380aa0c0a0f5c34d0a71042e89081eb02150c1e32186a50b410c0e32b865b0bfe1612180c6c713ad0bbe225838085670bfc5304107820e0b120c6c50d031a14b2095c7b70f723d8c3838799025507ae0f585fa825b0c8c09642a58cda0bba071c0e320990a3e27b80bc851b1a4432e864481130ca40444269868e1c02122c4f30999090e2b480b0801f0ccc007413b829604ea10ec4ef016108162a2849283cb0a5c5a24071853201c2070c0e10485024e04981e483e3052c0f841ff864e0812089c4cf022507a60d481c519fa2af2096c66d0bb206a409641c5864606a46cf41bf852e35c45a941318c0e451c26c84cf091a16e42ba86528217181c378810b0ade1232095c307173903e60988d6e81c7040c282854308f219d46d840db8b46418a04bc0f9012e038c095830b01b5038e1b082a5032203dc01684d901c506b618685ce8347113c429418d8f6e3d8c3cc8b9e8217181c32b40f18b66297c54e409fa062092a04ec7991439023604e808d053201c487a87031882172a04ec13b013a023414c8071013e09ec62085e71fc601a4078409f813a018c25f409d811a0a6487a8070811b1b54046818d03fe0b9c512408d831a0a640388525013a0b9c04f85cb06c6157c59391470422136434780550fb202342c4810a81cf279425689e6813f063414c8071013a172c1b18b2704221a3c02a87d9011a19dc76086b11d7902760c6829900e2027c25c84bd05ce039c2e1809d044e03c2073c2e70a4a039c303864502171b541f440e78daa0dfa04fc18d01ce1b5414c8071013e0b9c72380e502160c0c0d1828d012a0d441a481ac8347120c16e86d50a220b9c68081be8217141c19b83630c0e0b74322914704222c9c0a1868f00aa1f6404685b90ca210f424e81791c723aec208864d1575039e0c6829900e2068c1bd809d8cf2140c1b18607228e08440738b2709b2136c34780550fb202342dc839308fe10842c0810b03d202720d1c6d5053201c40c681c50346027c10e811f05ba16d210ec51105ce2f7c53e83a305ba2e8a0d1c2e70abe15ac36a82e70abe0c04241837f0b5e1c447b181a305ba06fe36381be838b027c0c6829900e20b9c18184ef06c6181c525914704222c9c09784d9099e1a3c02a87d9091a16e433b8651084a10f424e852d0f721c1c0e2839308fe18840728ac51eb229720e2c6d50df506fe5d3855f174506b616e8ba683270d441a48a22831b0b9c37c412f8a1a117a060c27104d2257a04fc29900e2027c06082cf056e04160f885ca8183027c14c8071025e0d8417384370d560a3c0b181e3066a2ca406082dd001a04141ca81c4825f0b9c09d8702820b0d840b181e3066a2ca417384370d56148c05285c9058a0a3c2f481ad0d4a115c7c58415043903c636a8464815f10142a6409f853201c404f82e700ee0b6c632829900e210dc05282c5048a1a9400b409f813e0a6403882e7050e0b3c03b409f853201c41b0817f013e04ec3638703059e1b54517409f853201c41b0817f05ba063405781051a62187c167856b09ea099c0788193025e06fc7358c2f013d064e84d81b30bb61aa2078c507066e19dc33982b3091e1a9c03680f102f5063614c807106c205fc83f818d032613d429086048c3f41fc21b4605828a250404e8d0a872b140c1ca810b0ede11fc0a28caa818319dc06080a4878b0f1479a448f8cee19cc353806d0cb10cae25a84ad096628ca027c43d06560154027848e8ad315a449841bf8c0a06fa05dcc950176187c3118f4c81773d443168f4e815f0d8405d8105015e34c4035469f8d8e293a2edc5490a8a1a7a055c5db126101c617386d5144a01c414b808b0daa2b2425a834d023e13bc3c4842509060b740a180aa812b0b1c390870f01291c0e36a86d114591bee54c8acb0b5e296a038c2e700e1082e12c901680e3100c37d82970daa01c42c5820a8e03078412a912484171a7417486450bee2c545128b9f03461ce410546fb81160a4636a8ac8804f0a44348804b0c8a17fc01380510b721aa237cc6d10daa2f6a37ac1cb1375))) (q (ReplayFast.packedGroup 6 0x158204ec00d00ee0034097809d03e20bac271412b8f4204aa097c00d013a07c40848299027a04bc199831511960bac18582e10382051a097c13d062a027400681f102120bac1ef83010a6a3154097413d801a02740f88299027a162c17082eb066d04f6006809d03e204f4175830a827b003404e81f102120bac1ef86ff0aa9027604e813d001a0424175806309c502767b0809c827b027428383330212003414c812d027a3c6c17582e10382238c0a3864f07d206e42024147801a143c0318512827b003409e810905d6018c191800d0aaa057c0fd82e10a2504b680d90ed02f50276096814708060274084800d0a7a05b204ec12d028e100c29e858b0212027429e815c825f0c94006812f0615051e0a386c7031b0034549414785d60424006818d028e08f42bc84310042138a0a3c18d05d6051a0c6c2eb02120574170823d035e1b1c0c641af801a0dec0cfc06708a506360068513175a10c4010415d82de1c5c398800d02ba018c185415d864a04be12c81e10106171a096c109001a0bac0ae858b025e04b40a3c109013b00340b787170e2a1cc43a186c714122c140748083013a0a8a097c00d02da00340b787111ec6051c097416f89e200348a6889306150576006815d0afa04b400686c709e2282425a84c682bb0424006815d02db018c180415d8212003414c84f102ba152c170833682bb0034097c0630aa904b63638a6c8257143421884b30a59042600682d8812b1b1c4e0404585ee0b52016c163067232b4231802d04450036022800d0df10116022852505860252073c125069212d42778788812b0034175804500c6291a02fc14701520d3433d40458da200344dd4021896a1434010400d801a011418a8095001a011464880a50bee0b1433f82cf033e017c17580631396273c09589cc80bf025400685f90806011464880a50bee0b1433f82cf09e2042407384b511260dec38887351692017c58740e7825a27b44fe80e722a904b64f9812b143902560068045062a00342fc8403008a0b3c64880a50bee0b1433f819f025a052c04a815d025e24e20aec04519220dec4c7412d808a324405285f7058a19fc167800d033e04b449c893b025f04ac49f412d808a0b3c648815d064a0424496892903f6249a057c4b5015d04ae26082c080bf03a40f0832504aa06a41458c530745011602f800d06b2011413e905b05fe17ea04ac97112520dec49d4045801a17e4022835905d63274201809512ee07ac4c74095828625444a68925024212d40dc8e4e808b011402fc2e100190116006820506b20114303827d0566416a022c00d0bf2100c02f810902860254006838701720d6464e8045015237746eb811f0c66068c11c4095801a04241c38359193a0252084c2eb0019039e04187170e2a1cc43a181c5013b1ac40fe4095813a2aaa02fc00d06b2081404a850505c2017c1088607228e09f434486a5022e136408485fa80bf003417585f905c2050c201835900be32740738aab008b018c05c80ab008a27f2073c09d00c6074a04ec063017202ac4ee89d9064e06e463781fa80bf003405c80950bf2100c1ac82eb040a09fc1708143193a014c09d80ab140204ec0e9812a80a7024c11e891900a60ebc02f4095801a17e4097840306b20bac10280950422181c890827d0cfe1a24352811702160154212813b09de027429684ad01ce2a5c50f409d82761edc7b1809d02dd025600682eb012a00341708aab16922d9c1648a00812b05b400685f908060bac1708095096a12b409680e6812b063429481af069a06fc0e980ed0129074e0f58a1c837f018c52041af957e278c5718a9f068e07840ff418d88ca05be03189e282db003405c85f908060d64175827f05c2327404d813b048613bc0b68a0313fa276c2568666813709fc11e809b065632620b6c0b9080604ec12184ef015604ac2a984ad025b07ac50f412b840e2772006c00d05b61b544cb86d5001a0d4c0958211224219fc5128b9f03a62b22095c6d5001a02e4095869d0806197c51284b51bcd04ae006829905d904a618d85de81f30e14152400d81f200342af8691065e040414082990251040632285ff0096147c2df85b902020a32094c6a921b63fba07cc2e301f204b436a812b09de0c9c2018b9f014a17dc162867f017a178c08382cf0a1a04a40b684b3095a0a440f481b905820974230416d814a17dc162867f017a15142a482cf0a5a10945a8830303720b0412984608253151c2a287b70f721d2438382c114d206fc0b7816d0252119a095c403031a04aa096c0f90806025c36a812d031b084433f818d159104b607c80970daa04ae2018b9f16a207ac56440f985c603e4201850d02560b3c16281070cfe04b425984ad0daa0a440f481af173d07a605e85b9132a07a44cc4291817a16e45a68b5303d30e3c1f541af85821d2c38386bf17a104b627783270daa132c29687b70f721d243838daf058229d43618456825704ac09682110cfe0a4436a818d952e2e7a096c52b025a1b540c681e9168d06360f58b9e825b331c36a8a5b158e254c042865f071504ae277850d025a31040c686d5025613b20c6c6d514b6254c54c84cb015d04b609686d509960632096c50d198e108c210852d0f7a1d9c5648103863610e207cc16108061aac14c812d02060b3c05e852306ca07240c885490b72) (q (ReplayFast.packedGroup 6 0x3fe59286b1006502be00680af133503e6006832106d61d7c39a8b6b176e1a6c054822e81c70ce40b080ff01ee01f4273822280fb03fc07b807c805b0ba417581170f9e00b407186c91725038e5be802d85d6045c3e78501020a12a42fa83bb0a6e136421f80e3071200b408482e3027604f40ae844b095e04ac36480f8825712bc74f83850d922cb4135812a82bb1b2460e40f9954e03e4570413d8d92300209dc13b0d92270209dc44b027612bc09e80f9135904f6364896c82771b244d54109805a045c08285f50776136429b843f01c62f542258b15179612bc5e880f989e603e2016c117020a17d41dd84d90a6e10fc07183890a16140425487cf005a0ce413d8f5b01ca0b8c08486c9025626f409e8ae115e22b6c1c284af04de3c12095cbad176a2efc1c284af1d3d04265ee8b9f0d022b240af812517aa2f445e5844b021212bc2484105820a045c28084a905c61f3c364813b0da62eec09e89c6820b041408bc00d171e0bac006802d00be045c364812b02ba05b4613800d01ba0b3c573416d801a03740b682110cfe2a5c5db416d801a2f241358b3e82bb003409580dd00be1b2408b802d06ea310457d8bc9027b09bc00d412b801a017c36986c9022e00b44c889c5138631041679147042225a44ab84d90cfe04947be874b0e820714335866d0a8626fa08bc00d005a017c36486d3022e03740068c6c822f00344e19121138900b6175812b022e00b4364913f16f904ae08b87cf227e00b45c94117801a00b404b819700ed02660068196812f00345c7402d81320f340068b6b001a00b410f8116805b003403b811701320a6435580970c26083c83f852306ca029408c80a718a217dc162904d0cfe00b460d800d04c20d04336812703c21fc4105821b1761049e0068b30815f003436989c2813b00345db4099815e049c095815d0f9e17d41dd85370172136421f80e3071204f43648af115b6026404e8ae0827b0eec26c80e30f9e04f20aec127028f0034573412b824e02bc09587cf02771b4c3648afc825700343698af8824f04ac093815d0275049e09380af028e04ee0068b6b024f04ac057813b024e05762fa83bb0a6e136421f80e2824f02bc09d81270f9e1b4c36489c682770c9c0508076825702bc095813b0f9e049c0ae85f501721b245b98b61013212bc6f3415d815e04ac09d8127028f1f3c36986c916ed049e1a1851506d202a4130812700fe3d7c62e413b801a2dac057812b064e0282095c0af025604ec09ec6d30d9214dc4e089c7087e110405c826d13660e2404e89aa8277003409580af025f1b244e2412d82be0c9c14482f9031104ae00687cf1371049e05482610526061a057c2eb022e02bc2fa83bb0a6e1364285843f01c6265c0938bd50cda2d445e88cfb1629049e21f83890256140419c8f5b01ca049a095c0b912a62b145638acb0cbe0272093c99716a22f545e8844b02be042463d411785d6017a085c00d01522daa084c4f30cda1e543f5881308da0fe41f140af85d602bc082c7cf1fae2f6a073c6c512b102be00680dd001a0bac4cd40a184c20d045768852813b0e142578e06813700345b54095801a0372046c00d12f62c045a582672255022e0068fcc80ef00344dc4071801a309a02fc00d17b1015619c84691efd014e32f8996809f451c26d82110d12181c0c781ac80431a2402a400d801a0ba4046400d8daa00840068b7c80430b9c027833100be008400686cb070234f4045404f809e017c010800d0d960e0402985f90596100c37e82eb0a1a10d4057837e809f0084027405f8042013c00686cb0bf2100c175837f086a039c170800d0da22dea029c00d0da22c2a027c00d0da22612010c02105ca0232010c021001a1bca010c02100ee0b940678070804300840068b07009e310414b404f801a008417580950bf2100c583822100be013c05c807706b208142fc82e10136050c64e8052812b00344c04021809e003455982eb06b200341028021052e0844303827d2242042c3448a61060e0c3408b85e300bf04ec508402180420bac00686ff00be04ec507405f80ee0ccc0f7825900be17dc7ee84cf025a1684344804f044202e40548205001a015404a85ed084a2e0c2ab409580aa07da03bc00d05d60e1c0468b0705d6013c0468021001a17e42018249052e2acc00681a314dd013e00682cf0115008600682e7130100763b386e9223e060a006c01d001a0c2200ec00d00ee027413e835500420a64175813d02c20ccc78d82e1012a0414201858b003a141c096812b0b7e10f402786590d5a1a2c3548661062e0904050852b0379041601082eb013a09f409e8f1b05c20254006810506e607c41ef821d0d3e15542898193085a1902082c2eb001a041404e827d05d604f478d833305c2051c0108095001a0a642838fe3025a17440848127025d051e01080950257003409585ca812b003430a80950b4a0b242b0413d827a0bac00680630b9504f601082e1001a080404a88c50ac104be3638c1c8043003403b809d019e0082095c00d00ca1b1c60041098906050c006830b0aaa144c0d48267024a390a010c00d004201dc87a809c8043003403b802108060bac04e8109001a018c13e801d033e013c3388d1c8043003417581050d8e04bc0c684f102de04ac113800d08a616c4010412f801a080449b837b05c2) (ReplayFast.packedGroup 6 0x7e611e821d04b608b20fbc207040a10040fe41d583aa3bdc0e68ee083ab076c0ea8ed4836306c41ec83d7078906c66b383db07923cca0d0c4d10a61065e75d81971e76122472d4197890a121c732415385f631e20a6c6df029a054c71c41918a32055625084d121e5045611b90bd0026001c0ac82e9022903c611c8187069a072a074c33f0bbd024e0aa84c5051501ae1d98fb9075e024c003806a80e7357431e401f94ca03a40c88127003e2a9403984fd222e2d041a885170eba2cec08f8fb280e729940938191003e2a9407482990296044459b8d710e221c547b1874300e6065c588407388b62d046a081190dbd007e2fa801f153629940748299029614dc4a5843f014603c46d38db3022212dc3ae8aa0803f17d414c814b034213f4877875d0a6e136421f8403023e01cc2e284772032007a039c0a314ca38e46d484b70c6201ca0d0ca650532052c0888b2f01d238842fa84bb163d065e14487328323049c28e819114ca03a414c814b21de044429984ff0146065c2019159034217d40d884bb00ca259a0d8cb1d12c202146d341a1966e23145884197896212dc59b85f51641064653280e90532052c710811118ce018c0cb4179813609f40454173813201da07dc02d0fa6100a041c0830715023608f81211585021e19181e104aa06a439781f880f30a2433684c8801f0a0403c82910a7a003c0588521036245640d0833301f602543a2818903ee08ac04385d9011a0b9c0f2408d81da023203cc22105220fec1ab8521032206c429e833302c226843dd8c5100f205cc0bc901309aa0ab2148c403005a06840c28063050103ee0d0828101f60252140c1a100ed03e680a80f884eb0a24074829c84db0ad436686270c6e3d52135c1d11db1098e10088c503a5097e75d84871d5509660d0813284af145408f83a0801b00345d5424d801a2a52058c00d016108260068208849300345cc4243801a19a2120c00d1b1108f60068cbe847300345e24231801a27a2117c00d13f108b6006897a845700345804223801a2aba10fc00d140d0876006899a843700346084217801a130a10ac00d1855082e0068b4a840f003453c4205801a2de2101c00d174908060068aee83ff003452641fd801a2ef20fdc00d17c107de0068b7083e3003461641e9801a2b020e9c00d1569072e0068acc838f003451541c5801a2c220e1c00d171507060068a12837f00345ca41bd801a2e5a0dcc00d16fd06be0068b9a835b003451041a3801a29520cfc00d13a9065e006896883270034551418f801a29fa0c6c00d14e106260068b64830f00345aa4185801a29120bdc00d17d905de0068b7482df00344d3416d801a2d720b2c00d1645057608e834304c202a41184141865a0c9c49e413b83c63c647bf41338a023db4057406d80da0c341264081810216fc0a08997025f1b4c4dd412b84be096c4ce4081825616f4084813b155604ec099812f0b7a04241c8851b0b7e16ac0408fdf077617e42fb840316c605740e585d314d609cc65b87170dca10bc31d415d83121c7c3838cb714d5020605c85bf050a197c5a78b5704e6174c70080810d4a1aea09dc133025e116c2db85bd0212070c1c885bf0276057405480b904ba06e46fa8141050905760848acf1fbe202c0dc906f0d4202e40e586eb1bf104ee099812f08b616dc2de8109038616fc131813b02831a94405413b81720a1432f82a682671f3c2de85bf0276042422d8133169104ee22d8bb882670e44095826308b62ebc53b8abf085e174c116412f8da616fc2de810916da16fc2de810904ea0da4142845b0b6e070c09581cb017237d40dc8bb882571a9416241098212045e1b190e08213101c8a1410585f6424a07cc00d184903de0068a8e80af015c84040af805a100c3e9800d17b200e601684030fa600b420180f50a3e0ff401c824f22920d7c32282fb067a01542fb828101f202bc0c240f5801a087a071c8991005037637080dd06f20f3c79640dd87b23ca202ac055018f003461c40af801a1af2047c00d162e099c4cd407d801a2ff202ac00d133625a412b897a80730bac01684030fa60034016840300aa0b8c1ba81e308c63d8419c80390d2202bc06e80c704f6206c10b808f0956110c03e83a7016a050203ec3ab0bad00e6006802d080601547b08339007201f407b8157015e17cc06e817904f611a407a81050d3101f623183391eb605cc2b685f2807300b4201805505c60dd40f184630672147c1b18a4b09ca197425280f50ab600e41b74055801a0ce40bb802d0806015433f86910d2e01f41e691530266029c02f83210d922dd45cd8c2d179208ac33682890e7e0a84072815880fb00b420187d3005a100c02a86970d220d9c03e80c70d2a118c7b080b906de156c35281c70212038c0ac4109867200b420181610026199463186170ca20594221407d805a100c3e9800d11090156016840309c202e4016840308c60dbc2ad85f321e600b4201846306de156c2f9820306723d6c03e80f500aa02bc0338108815f0034097899a80ab00b4201846306de156c10183390be63d6c03e80f5094e017402a81010d521ed44714055805a100c7b08445050a1f7468480ae8073078c19c802d080605841b18c4114963fe48048fbb0c121db402a821505c617ac2838038821300345e686c91815041609a8057094d)))) (q (q (ReplayFast.packedGroup 6 0xb8c0bd86a5000105ee171825305d606b400b82d700030004137817b0d02080a0d6c1dd040d069e1338b14827309cc5ed40b784de0bac5ea407580ea402409c80b6833f1464686417188ba17f43d2821682bf097c0d340cd819a05c40af827f12ca09f44bb82e105ce263c1ca898082e3067c066827f04fa25dc03b825312ca25544d6817103c2003c2c88943014e0a44395873504d206a6170898e833f033403b843f0a6e01da066c29b103e02ce175829b019a141c83d827f019a0a7407280b3045e003c118815f035205e40f0832708320b840d640b3819a003c14e829904fa067c0598333053605e42c69013028e02a46eb81511bcd067e14d822700cd0336066829d053206a413f822f0c320712066c29d064e0a640bc829b04fe0a841418e6f019a018c117819f053e31543c742a1853610f4033429d82e6025a14dc063052f0bac058429380c602c2148c32922650a3e0928c59084d097e12f82d11ea50a362f990f28517146425184d10a650a261258afe850337046d584871b7d097e24384851ccd04b67838f0b025a3c5a0eccf0503b23c0a06fc15d01be25ca103c25f1c7507de10282070a0607dc0fe827585e637ca10bc3b9042d007e1e9801e849f0f5400f424d87a2007a033c067003d0186030801e848f10cc00f424587ae007a11cc4b7003d08d6257801e84130f2c00f42018792007a0ecc3c7003d059e1e0801e827b0efc00f412d877a007a095c3db003d044e1ec801e803b0c6c00e41039f6e04f2080cc750471038e1a4812c80e7434c03940df84ba04aa025c25b020500ae24d80de804f00ac8a48167004e1a443ae90f30a6e06442f9805b20e23efc35485f50d8100ae015807706fa0252015c565011600ac348800103b201dc013851f0096451c1af824f017209ec17d811301c612547d78fb109ae375a071c1011eb6375428380b101c6074c0768200822707a40c081ac820304440778dd4805701dc28f808b228e0d7c08080b904f600ac59e402782e6147c348845b0aca08242dd8081004e14bc0d0828d0225009e34882090b76009c0408fd1088908262fc9149004e0a1412782fb060a452422d851f04120ae4353802b1fdd082601381670d220ac435480810b2a3f4a0ecc5f900bd06c625d801e8247048c24384851cb1069e79e8f391cba129c2448402831f394c09184891e19060e0f1833106aa0c5a0b6c00f0fa605b20b7c1110d6613f4226416d85c2050a032c065003d05960588537087e291c36285e482c319540c789ba82bb09bc139825d16ad05360ac814c81bb03741f7801e82ab000c7e190cb0812343209ec47520c6091a08dc43d051d03662f7821880d301a400f408787da06c400f407f80b6420203ec621003f04f45e582e7170a021c00f807f06ee2a1a00fc08705ce007c031897e803f1c447b1807d01b2007c0438bfb0f3216b408d401f80fa0bac00f80b10892278200fc07d003e05540ae91371801057638a8797003e01f463380d908061b141228c0482ab007c56c81550d8a30020aac07d0e2a1e5c06c8ad7048a43ec56a411b9752116c60040d985c22ea403e8519003e01fc54383250e2a1d0c17585f901b202c413a811b034e19ac0ae816106ae164487986d9076630bc0aa86a511c5058656c86c515b5057638a874300fe2a1c192827505121c443a4811d0692073415f40d99fa201f2043c2eb1461007e170801f175201f43888f6305d603640438c6717e21d247b180150fc2100c60087990696278206ccba9051201fc6f98a86810f01f45f9802f002a2b543cc8c02803f01fc54384fb17520a246f982eb07ee02c403e87110e92007c40581a50bf219fc189808718ce2b4a043cb5b0552300a00fc2eb07ee02c430c87111ec601fc5438087180e322456a831508d6007a043c2eb07ee02c403e87111ec6319c5698c89180101fe06c816f012a05740c1850720f603947c7807f01b23d840b28209019e0b840b68ba90512021a06cc53702ba1f3c17081830a0e43cc0078c011752100c34080010bb60ccc7b090e9053610fc20987f303b2186c1aa83710d4a441417380d907760574199816109ba08d447141d98a4e3b2c56c85d51535060e03e850121e6100c01680b100c6268a0aecbcb027b04f4126828100fa116c0c1815d017a072429b85b903b2005a126c13d0f9e01f20c1c6c9180201f40d28280829b053405840ef849a067c0e080ef03fd060613780e3045a0c6c2c3828b0805038e04c809702160d0c18d82910306161c3af84031ec6038c0c0869d023a0272148c26101350a2e2af80f4833b0264057415d950e2b4c3f089a317e2116c5d48cb70e0e2d643b0826102ba067405882e917090a063698bfe84db0e6c81b8398831f1b3413686350c5e3c7a02cc0591a220b5c7d1912c831b063c0dc831f0319063e18d8325031d09ee085814684cb072c0dc818f17d607ea047c26f011d0116022831684ab3a2408d41c5803e0712126c24d012d09261c683ea8473026429a81b883df09ec7d24121823e048455f414f8ff607443d9408983de02bc11c81b9031a14ec2748267063a1c5c17a8343068a0d04398808903a606bc0f2814f059e092211cc0af00be099407b422d8132025a01fc03f07fd08764dd86d3043900fe307803f1f890876362899e82ef05dc0c3834f02f505de1a2834102ed) (q (ReplayFast.packedGroup 6 0x7402f8189035e07c413a8400803b00ac013840300d600740f08077001a025c0b980f700f6094c016803b0166182c108804f004201c2059c0f10166098c196851500360a3c0f240b3840a07f40f4820b1de635c204bc1730271007603d825300d601dc00e819c80f701ac015807b005a00ec03b85bf030a1bc405c827b00be377c13080ca80f700b401d80770056085c2df86f101a101ae1ac80cd02fe01dc01386191a0e416c19982eb005e03bc08881c504ce3872016c077005a085c0328184805b00ac0b9806b004e100c016801d03c20b8c07b807b053a006c17781fc80f72b8c17781d2803b00ac0b98027080601dc0c2818115c6074c279866d1ede03b400e879a805b01ac03b802b005a448405c827b1bfa02cc02f402d80d6009c201802b00f606e40fd81cb04061454132802d0aba071a03dc06b004e100c01580cd028e02740928e5505d6050a035c027080601dc015806b046a2b8c0ff821705c607f40b981bf00360bac0fd406b836208e410a4045819a21a2015c2db041e046483f809700ee05cc057800d01ee085c291836502c61aac16782c50f76164c628867f005601ec022818f00be14240fb806b05a6079204bc2eb05b501ae11085e703860d942918097019a3f7410c811b0c060b14865806b0d4a01f204bc2210386179c07f8097083903fe0b4800d044207240b985e71ad608646bb80bd0af603fa04bc08b0442070c05282c50b3a0d942f3803b0c86191c0358219219607e404b41c3817234e40dec03b00cd06b64db802f0286044430883191c3502161e68084833b018c0e3418f8d56148c27541238246063a0a7c14f1d190216042800f033a01da0d3c03b088d064e2df808a810b0f3403b8095001e02120c4c6c900bd037e06f8271137504062ca85c121b21a940804177803e080474e414f82ce3a3a08bc49721fd04062c781171655004636e84710a8a04040088fb8827b3af4095801f04023b14751866f1d5904ce72481cd1ca104b679782011e4d04a687d86a90ace176c36e41018a8e0e4c1fa400d85c60034890808a801b1ad40538c9101ee0b7402f800d09f6063434e8101078604a412d822282533ea414a410183ca074c0de825b0b0d03a61238930805f02c40c281010fc2061408080b1005e2924521816513a604a44f9893109f6278c8a687111ec6350417080e8825302c401789e3019a10fc80085f70a4e0b8450e41038cda07fa080ca470d8a029a069c14f03ae1872053ca49014e061406981a501620e4489b40d3804e100c22d80d301d318ac4f140d38156009c22d81431969029e5248185016213fc82e8185004e02c41b2845b09fe148c35580a708121e32053c18506ca43843528027014a02c41c8904100f901160b1833b0089025e09681d9027a093478440898076110a038c21b00e205cc0c6808901ee017c03b82130e0e1d84074809c81130b8c081408585b6026a038c2eb020500ee220843d02060bac01d404b868a01c201dc44102e610f401d8077015e0a4a01dc441087a086c220843d007604cc02f842501ee05cc03b8089031a021410987170e0e1c143b080d306d6029c0258343067a025c30382cf03de064a04bc2e30481012e02f817300ee012c38280d3014e09ec0bb80970ec21c1c080821a812f04a404b4177a0fe05da025c7170eca04040e1804b031104ce220843d020702c4031807681a302e413d8dde813703d402f403b888201dc04d803b088201dc87a80d08137097404d40d184ce049a01dc4410075032e0c082228077081c03b400181a2000401d80ca81a314dc065c217019501ce03480b0800300040398065016101ce0008073019705cc176407380e6032c000826f04ce018c4f840cb80020bb4129843f200217dc0008015080601941378a1904ba27fc0d282b7145e149c4ef40a38146078c41e403b888201ca000c03b00023132012cdcd0256373a000c001042e0bac01d802501a2032c0628103003e069c85a8da28207032c6d28dc7216a04ca068c025019606b408180d0835b007c0958dc8834f032c00f82011b8904ce0b38dca8207032c1278dc681a3032c6e84025811e0094068843f04a608640d387e881a3094c0818445081e0862012c2530a823f0c6b58025087e42740ae403b842e0bac099800100760d7410b82eb01a210fc03940d18a6e085a01dc0c5042e0bac09980d103da00ec21f881d035a08ac00f82010256380c11b8e088457381c12781671c2608dc70641ada18e1ebc2a28fb9035900ee707801f040204ac7028e0b1c2200ec85780151f3907b60688253020605740f68e0f003e08040958e051c1618e470841ed83da08c4703824f02ce384c1158e0c8463007c100812b1c063824115c4810d4a092c08b90d883db078c20881ed103a0bec68a422784ba099c115421785d6081e137805e83c300b420141cf8076104480641ad9bc608246f441a799c2342a09cc265040502de1cc807c800306b409c851d04b2000412983e70bea12a463384d1016e102c2018235034e073c06141ad80020bac0ae41a7819636ca0bdc27304ba099c581413985d608f4000c00105d601ca081c26f04e6099c58c407384de04e2000c2eb0002094c039808f84de069a039c537103e17d41b091512202078c0818c6700e6192c03e400186c2094c1d282eb059e100c04781e30206) (ReplayFast.packedGroup 6 0x3394751842900e2004405b8009000e3ee43578545072e11bc01f410d9b1a35842b8818a806b03442048034821700e4204811682130424751401180221b6a084c12b0b56042429f86d6821304ac0898f4119ca01c40aa81db1dcd03fe122812b1e91006607f82010031040e7ce801681ef189407b40fb81f6093c0958e9e81ef03dc0b3812c82033aec1008eaa81ff3c5c1048f0881f73aec00f8ea081f304ac1048ea881eb03d401a842881eb3f541cb83990a8a04dc04340f181e20154222803905d6165c1428287017a013c04b840309b2122c00b80f502ae1a9c06240f79e6e007c09640f583c6431c2cd8595041a28a48658009000e054c12840f18c9e0152077c039009d0016002894281db00e403d40eb9dfe38541148f54808f011c39481ba809701c4269804a81cf04ac708400f8202003a00dc01b001d038e07d800e81c30a2c00740d7851a003a068c19f001d033e224800e819b05b400740cb82ca003a00ac015001d031e3a3800e818b158c00740bd8322003a05bc26d001d00fe01f800e8167068400740818102003a057c109001d02b61dd800e8153163c00740a187c2003a04ec36d001d026e8a1800e813323a400740978952003a04ac45b001d024e2b3800e8123223c007408b9f8a003a044d03f001d020e1f3800e80fb319c007407ba1e6003a03cd0ef001d01de884800e80eb17d400740718a32003a035c4fd001d017e28d800e80b710fc00740578876003a02ac537001d013e299800e809714bc00740458a02003a01cc4ff001d00d67c9800e8063156400740298f9e003a010c3eb00f9007600e83b500f900767cf83ea801f003c03b401782ee3aa40b38e9e801f005c175800e803304ac785401780be03d404a801d002e1a343498473102e17fc02885b90dd9005e04a8017003a0004190836b0ec21c1c00c8085017a03dc33a8c75195e039423e83930435006604a802708060004190801706d61d7c7b1809d0f32051a00bc04b06860d0419f8021059e44840f4400d807200340f0800f80c60612006c063001a00e416f8184801b00e4007801705d602c4006801921ea02e200cc065034e342403281a7019a09e407c827b1bc900360588065034e003405889f70032351409f90090051005e01c8333001e421417580171f5e016c01a803100ce064c12440358072026200bc03902e60bac199858d210a3e4401c804500ce005c68e849500ea04340148103038100a606181510069005e0c98027008a1a8c253808b002e0ea43a28028808b0334045403980c603ec0b240359bae03147194017802e022a018cf91210a163404880d72026008c09a81e0805b3c441228f1680572bcc7dc400d82f20334841400583520014175800d0161001601589ad000a00b44dd82e7052e052c073807709fa0aec27c81690692047436289871f52095411f89b70cd619fc7b3816f08a100ae01589b4805b00ac03b8c67136900ae14b82e7001a26ec0b480eb135a13e40a085d300f22602006c0770bea01a2002c2bb02d201dc405802705ce001400684590056253c33682eb0d4606b2015c459004e26dc03b82eb016202b408882db096200ac68388450be238b2015cc650c01003614b82e7000a01dc0068ae305763f7c2c887d11fe6009c0a582db028a009c7ef8057101614dc35284450bae238a006d0fb00ed00160168027136e049428a834905ce01dc405867f0a361aac15d89ad09f205a40a082eb01623ea41638fb313061c7c39080e509fa229c38387eb0e9a003429d89bb12ba174c67f866b08f600140cd80e1030600aa016c027136e0d2412b8296805724ec119896e803704a47e3401785d6020a006c03b001a06940168089002e09f43a282ff0035005e00681a500be00340d280770056005c0b980af01ee310404e82cd024d00ae00681a502fa005c01580770d6a017c0c080a68057069403b86070076033c2af85a1030a03dc12184030cfe08b411c8092803717740984017a242003600687cf037a003422d8943002e25dc1a68997131e0cb401384030a2a0a3a00bc00d1fbe0334321863f00360b7c0f380168037009c006843f0162100c08f803b047205f400d85c51c71006e006843f00760f8400d8fdf0c8602da00dd0fb001b003400d802b012e0152015c08900560034129801b0fc6077c03b810b013200d41708030806b097403b403183ca082c01380e3080500ae00d807b0019006e03b800d042e006c1c38070803701dc10b80b2801b01dc04c803506d200ac006818d00ee009c20180a103ca006c105402b806a0da403b8099007200ac054809a805705f401a836900ee026401c802b0076022405c8f611bc2377c03581b70fb610440184035806a011402f403580ee109407b805f070e042c027402b807600b41c1808305d600ac00680c7030e080c03b80990372085c01381eb0069031e0be808305d601dc10b803b005a0e0c015800d01ee0cb4078836b007600b41c1808300560bac0068077042e1d7c7b18027006a214c3cc820a8137026c10f40b380be09840c0821e813706040c340979ec20222041c18500ee00ec032407b80ee094c43480c680e301dc01d842501ee089c085808300d70194117404f8106049a015c6e303c10086111820b19220b8404d401d80be008403b801d0d92018c0d1402182e601dc05780f7042e))) (q (q (ReplayFast.packedGroup 6 0x240578081001e0e3c868809b047633b2005c02709060aac3698038801300340018081001e008401e80a506ca00d41cf8009001500f605c80051bce009602986d300490056369801480233f5c0084027807a100c0138015000a004200ac6c9002900f60028403004e3f6201dc027012a050a00dc455003500e602d804c8003000400d40378a9e006a01ac05b165500ce02d813a8063016c44e402f82ea006a016c063003500ae0b5801a804b016c37a40238186006a005c00b0f75006e002801b132d007e005804e8037016c097401982e2007a00bc05b0509001600582eb0006027405880ad00c60012007c00b01dd003603c800b80b6002c4dd86c50019002e005807100c6003a00ac05b18510036038800b00be0034611400b8016017c01a80650017015401d804700be018c10e40038016000c030400b802e002c01d83af002a1112005c0170006006c00583af002a006200dc00301ba005c00d802b0806438c82087c521fe009420b805b00de008a012c651148e01bc7a180ff091204ac72f4023804a24c200dc0030035005e00b80548033111400d400380b61b3c0018076802f03b402440158aa2000a008c05b17b5003e175802e800702440338687000600540078057002e0f940088598802f01d400a400f802a000c03a82eb001600640108573001e41e42e08023029e005c07b8d9b000226ea011c0f100410066175800b050a02d40a74015802a015200bc2eb0016023c0164015802a000c02b801700ae1a9400c84a70806103c01986a70d62057a00cc05700720b8c353815700f6025c04986e7145100560018015010e104401040158006021c02b8021081e0054011806705d6002c142823b05d6002c04d821c802b0084175800b0032086400a802d818226ea011c08700ae02da008c03907e23d5c02180c680070244008800301f500460768f9c8007000c7ce8071014d000e00880030b3e02f4011802d006200e420f804b208100c6018840d1f6a235c8208071007202cc275402d8afe432c3d682fc804741c40039041004602243da80370115008e13b8409007641c400390411f6a235c068839d004e1f52001cfb5000633b407690ff21c6100c095806c8007008c2048011000602242bf80411ad606cc2f080510b4600b403880d10d062252016c02d05d601a4017402d80760a147d182e9007d008e008802d004615fc3d6809880473ed4011402d9f6a03cc011cc3f048a33b2008cfb50022103c04f802d00fa09140504011804600440338160802300f47da803b21920044044804103661ed401b85ef020a031404584d90f8a438c201815b032a1bd405d823902b202aa008c03d2192102401d838300223ed4069803911ae3fb410c86ef03ea020c178824b00e23434275839d0932089467040839fda05ec4dd841b12b500f67da80d30a8a15fc2bd83b311ae00f4041810b0d51020e7f68c3f01920582011cfb52082437c038815b0046151c2bf8fed017e30fc04680c9010626ea05fd0410b3e00ec013860c804741c40038013208201c47da80d3073a008c66a8d0c817b15dc0f940b582ba037a053c0830c7102860e88ef880fb0774016c07d0059027e718807d1e2d023661f8fed03ae18dc135408580aa021401d8c130da62f42042c29b135901760398f6500ba169c445407d8256044c78740738b560084039807585d235aa039c1db1cd501b6676813309123c040e68eec806b002c01a406580161b143648bda80c303e4080400d937a01840068a9280c3018460e80790a16136403e8aeb00d613ec1708bbb024a0d247d980e501260c3c3358b9304aa0bac053406180c20b845dd406180c22a4c02d8c2900ca2bac17380cf1726198c60a406580c22a4c5f582e71725018624181e1010a032c06682e100c2236a02dc03b00a90126222803b8076016c005807280570194343401b81ba03d4043401582ba0364047400b80ea005420180550036016c024907d00123f5403e8007016a193c3248fc3218e08640058571002a3e74015806d05c60522036c6a5024500ae327864305d600ac036809f15fd01b63468aff06b601b2024c0150206006e00a840305d60ba4171801b004214fc1d890ff01420ebc87180070d5215442a281b50cfa01f405e8067011a049402440bd99da04ac099408d93121b244c9401b85c6005402a840300b610a404680bd00360e6205ec6a91f86001c81d80b783aa0804676408d88523f0c351857b01fa0e6c03e86e70d0a076c0cb4025804a352405f80e68057166c144401580e201e400a807505c600ac7ea8fc301fa0e641cb8d5d000e151401990310d622c92015c075005602dc0108075026a023205bc071015a01d43528115017902367dc849f0aa21514174862880570ba403880ad00f2038406b81590d2a00aa037c0e9148d01860908402807f00fc032821c809301244a9404d811a2f0c08e8af480931b244ac4047814e1b24512402387e20fcc02883ad004500fe058805b085500ce75e820100663ab201acbdd0da630a2019c0110066093c76240339f3a01c402a804f007204f2008c1091f6a3a8c0088eff033201240e8806100663c7c865804d006e3fac0458e2f1ba60ebc87187c5208243fc2c18e631c2a03ac76682bd01aa01bc02340119d460044084810d19ca3e7411b8007006a28a2008c109021a) (ReplayFast.packedGroup 4 0x4001809b047602044714001800a025400080030102002c0048005012a000404d8363015e000c040800f004e0bb4042800d00aa001c00b80a3039e008200bc281006e0cd4019400d800a02540008003010201647f640098006020404a80050012000400b800b80ba3a52004c00d0036025400780050002005c00480b1004606ac005801880470254002801b002e0024176800f016200ac00086ab017202941b280310d6e17341564019835600946ec4009800a02540008003010201540048027029601747908e570032121c78383dd1e15006e0048003010202540078005004e120c00080170036008c071805d1cae121c2448f0b1e46036c7d0881d005d008e007802d0161006e00d803b0d460b1200dc013000a005c04a80010012000c040802700e63c2c24286a31e450036188803a801300240068013804e120c03f83b70151003600280950002009c2418009020e000c040800f001a02bc00b8f171caa017409080b0801b002401384830a8a418c7cf800f000e038c40e801a800f003c01384830a8a3e7c0038013001a00a4087814c80130024011809518ca00140008e92804702540138483007234640018081004200d40114039812a003c0028e390072002c0584039800602040108003010202540028001006a01cc78b40358006)) (q (ReplayFast.packedGroup 1 0x42000c0270906000c0408009015e182c000857f000e0abc00f804500d62bcc00e40078012000c04080af000215fc007814d00260082000c0290012) (ReplayFast.packedGroup 0 0x8005002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23865 : (runProg 6 (evenMask 217) (s23865,get4 s23865 0) p23865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [12] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h16 h20 h39 h62 h64 h72 h80 h84 h92 h103 h108 h124 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s23865 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3983 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1120,(R (R Z4971 u39 39) u103 103),Z1120,Z1120⟩,⟨Z1943,(R (R Z5767 u39 39) u103 103),Z1943,Z1943⟩,⟨Z2817,Z7113,Z2817,Z2817⟩⟩,⟨⟨Z255,(R (R Z4224 u39 39) u103 103),Z255,Z255⟩,⟨(R (R Z1248 u72 72) u84 84),Z5144,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z2188 u108 108),Z6154,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3018,(R (R Z7415 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z497,(R (R Z4634 u39 39) u103 103),Z497,Z497⟩,⟨(R u93 Z1487 93),Z5426,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2359 109),(R Z6374 u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3392,Z7621,Z3392,Z3392⟩⟩,⟨⟨(R Z745 u16 16),(R (R (R Z4830 u39 39) u72 72) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5604,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2574,(R Z6630 u108 108),Z2574,Z2574⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4048 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1148,Z4997,Z1148,Z1148⟩,⟨Z1975,(R (R Z5824 u39 39) u103 103),Z1975,Z1975⟩,⟨Z2846,(R (R (R Z7195 u16 16) u80 80) u108 108),Z2846,Z2846⟩⟩,⟨⟨(R Z296 u72 72),Z4356,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1330 u28 28),Z5216,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2236 u108 108),Z6216,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3080 124),(R (R Z7447 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z522,Z4719,Z522,Z522⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5466,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2421 109),Z6426,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3463,Z7675,Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4859 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1765,Z5656,Z1765,Z1765⟩,⟨(R u113 Z2614 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4095,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1187,(R (R Z5029 u39 39) u103 103),Z1187,Z1187⟩,⟨Z2073,Z6050,Z2073,Z2073⟩,⟨Z2870,(R (R Z7305 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z356,(R (R Z4522 u39 39) u103 103),Z356,Z356⟩,⟨(R Z1382 u28 28),Z5253,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R Z2267 u60 60),Z6282,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3261 u128 128),(R (R (R Z7471 u16 16) u80 80) u108 108),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z560,(R Z4758 u72 72),Z560,Z560⟩,⟨(R u29 Z1555 29),Z5505,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2498 49),Z6470,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3564,(R Z7798 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R Z983 u84 84),(R Z4888 u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u4 Z1822 4),Z5693,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2677 u84 84),(R Z6975 u108 108),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3793⟩⟩,⟨⟨⟨(R u20 (R u4 Z157 4) 20),Z4162,(R u20 (R u4 Z157 4) 20),(R u20 (R u4 Z157 4) 20)⟩,⟨Z1209,Z5068,Z1209,Z1209⟩,⟨Z2152,Z6092,Z2152,Z2152⟩,⟨(R u113 Z2928 113),(R Z7380 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4560 u39 39) u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u124 (R u92 Z1446 92) 124),Z5284,(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R u109 Z2322 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3326,Z7533,Z3326,Z3326⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4803 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1593 93),Z5550,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2521 113),Z6552,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3615⟩,⟨⟨(R u29 Z1044 29),Z4927,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1850,Z5733,Z1850,Z1850⟩,⟨Z2770,(R (R Z7072 u16 16) u80 80),Z2770,Z2770⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4007 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1132,Z4978,Z1132,Z1132⟩,⟨Z1951,Z5774,Z1951,Z1951⟩,⟨Z2828,Z7131,Z2828,Z2828⟩⟩,⟨⟨Z267,Z4251,Z267,Z267⟩,⟨(R u29 Z1255 29),(R (R Z5157 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2199,Z6162,Z2199,Z2199⟩,⟨(R u124 Z3026 124),(R (R Z7420 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z504,(R (R Z4647 u39 39) u103 103),Z504,Z504⟩,⟨(R u93 Z1491 93),Z5438,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2381 u126 126),Z6390,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3417,(R Z7653 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z750,(R Z4838 u72 72),Z750,Z750⟩,⟨Z1735,(R (R Z5617 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u49 Z2578 49),(R Z6642 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4062,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1167,Z5006,Z1167,Z1167⟩,⟨Z2043,(R (R Z5834 u39 39) u103 103),Z2043,Z2043⟩,⟨(R u64 Z2851 64),(R (R Z7200 u16 16) u80 80),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z308,Z4427,Z308,Z308⟩,⟨Z1341,Z5224,Z1341,Z1341⟩,⟨(R Z2240 u108 108),(R (R Z6234 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R (R Z7454 u16 16) u80 80) u108 108),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨Z536,(R Z4737 u72 72),Z536,Z536⟩,⟨(R u29 Z1508 29),Z5475,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u64 Z2449 64),Z6434,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3500,(R Z7741 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u20 Z894 20),(R Z4864 u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1799,(R (R Z5664 u39 39) u103 103),Z1799,Z1799⟩,⟨Z2626,(R (R Z6917 u16 16) u80 80),Z2626,Z2626⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4120,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1196,(R (R Z5035 u39 39) u103 103),Z1196,Z1196⟩,⟨(R (R Z2081 u72 72) u103 103),Z6062,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2878,Z7314,Z2878,Z2878⟩⟩,⟨⟨Z363,Z4531,Z363,Z363⟩,⟨Z1386,(R (R Z5260 u39 39) u103 103),Z1386,Z1386⟩,⟨(R u45 Z2303 45),(R (R Z6296 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R (R Z7477 u16 16) u80 80),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z564,(R Z4767 u72 72),Z564,Z564⟩,⟨(R u29 Z1565 29),(R (R Z5524 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2508 113),Z6478,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3572,Z7806,Z3572,Z3572⟩⟩,⟨⟨Z988,Z4904,Z988,Z988⟩,⟨(R u4 Z1827 4),Z5701,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u113 Z2714 113),Z6995,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),Z4170,(R u20 (R u4 Z161 4) 20),(R u20 (R u4 Z161 4) 20)⟩,⟨(R u20 Z1214 20),Z5104,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2158,(R (R Z6110 u16 16) u80 80),Z2158,Z2158⟩,⟨Z2942,(R (R Z7398 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z471,(R (R Z4592 u39 39) u103 103),Z471,Z471⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R Z5288 u39 39) u103 103),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u109 Z2326 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3339,(R Z7550 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z671,(R Z4808 u72 72),Z671,Z671⟩,⟨Z1606,(R (R Z5560 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u49 Z2528 49),Z6560,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3620⟩,⟨⟨(R u93 Z1082 93),Z4932,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1867 u68 68),Z5742,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2779,(R (R Z7076 u16 16) u80 80),Z2779,Z2779⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4019 u39 39) u72 72) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1137,(R (R Z4983 u39 39) u103 103),Z1137,Z1137⟩,⟨Z1963,(R (R Z5791 u39 39) u103 103),Z1963,Z1963⟩,⟨(R Z2836 u103 103),Z7146,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z282,Z4322,Z282,Z282⟩,⟨(R u93 Z1287 93),(R (R Z5168 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2212,Z6182,Z2212,Z2212⟩,⟨(R u124 Z3031 124),(R (R Z7426 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z508,Z4671,Z508,Z508⟩,⟨(R u93 Z1496 93),Z5450,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),Z6410,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3451,Z7661,Z3451,Z3451⟩⟩,⟨⟨(R Z773 u80 80),(R Z4844 u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1753,(R (R Z5628 u39 39) u103 103),Z1753,Z1753⟩,⟨(R u49 Z2589 49),Z6660,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4079,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1172,(R (R Z5013 u39 39) u103 103),Z1172,Z1172⟩,⟨Z2048,Z5865,Z2048,Z2048⟩,⟨(R u64 Z2855 64),(R (R Z7293 u16 16) u80 80),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z343,Z4442,Z343,Z343⟩,⟨(R u92 Z1348 92),Z5234,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2246,Z6254,Z2246,Z2246⟩,⟨(R u64 (R u62 Z3169 62) 64),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨Z544,(R (R (R Z4743 u39 39) u72 72) u103 103),Z544,Z544⟩,⟨(R u93 Z1528 93),(R (R Z5483 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6442,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3531,(R Z7769 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R Z931 u84 84),(R Z4872 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1813 u103 103),Z5675,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2649 u60 60),(R (R Z6938 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4131,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1200,Z5046,Z1200,Z1200⟩,⟨(R u109 Z2116 109),Z6070,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2887 u128 128),Z7326,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u4 Z372 4),Z4550,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨(R u92 Z1395 92),Z5267,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2314 109),(R (R Z6304 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R (R Z7484 u16 16) u80 80),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u4 Z574 4),(R Z4772 u72 72),(R u4 Z574 4),(R u4 Z574 4)⟩,⟨(R u29 Z1569 29),(R (R Z5534 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2512 113),Z6486,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3578,(R Z7823 u108 108),Z3578,Z3578⟩⟩,⟨⟨(R u20 (R u4 Z995 4) 20),Z4912,(R u20 (R u4 Z995 4) 20),(R u20 (R u4 Z995 4) 20)⟩,⟨Z1832,(R (R Z5717 u39 39) u103 103),Z1832,Z1832⟩,⟨Z2734,(R Z7016 u108 108),Z2734,Z2734⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4203,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u20 Z1219 20),Z5122,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2171,Z6118,Z2171,Z2171⟩,⟨(R u124 Z2975 124),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z482,Z4608,Z482,Z482⟩,⟨(R u29 Z1470 29),Z5297,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2333 45),(R (R Z6344 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3353,(R Z7571 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z715,(R Z4814 u72 72),Z715,Z715⟩,⟨(R (R Z1656 u80 80) u128 128),Z5567,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2551 113),Z6578,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3637⟩,⟨⟨Z1107,Z4955,Z1107,Z1107⟩,⟨(R u109 Z1905 109),(R (R Z5753 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2784 u126 126),Z7082,(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4026 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1144,Z4991,Z1144,Z1144⟩,⟨Z1971,Z5813,Z1971,Z1971⟩,⟨Z2840,Z7176,Z2840,Z2840⟩⟩,⟨⟨Z292,(R (R Z4340 u39 39) u103 103),Z292,Z292⟩,⟨Z1307,Z5211,Z1307,Z1307⟩,⟨Z2230,Z6194,Z2230,Z2230⟩,⟨Z3037,(R (R Z7431 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨Z512,Z4692,Z512,Z512⟩,⟨Z1500,Z5460,Z1500,Z1500⟩,⟨(R u109 Z2409 109),Z6418,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3456,(R Z7668 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4852 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1760,Z5643,Z1760,Z1760⟩,⟨(R u113 Z2604 113),Z6680,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4087,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1180,(R (R Z5021 u39 39) u103 103),Z1180,Z1180⟩,⟨(R Z2055 u39 39),Z6038,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u64 Z2860 64),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4483 u39 39) u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1358,Z5247,Z1358,Z1358⟩,⟨Z2255,(R Z6268 u108 108),Z2255,Z2255⟩,⟨(R Z3237 u61 61),(R (R Z7466 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z551,(R Z4753 u72 72),Z551,Z551⟩,⟨(R u93 Z1534 93),Z5493,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6458,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨Z3542,(R Z7779 u108 108),Z3542,Z3542⟩⟩,⟨⟨(R u20 Z941 20),(R (R (R Z4878 u39 39) u72 72) u103 103),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1818,(R (R Z5683 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u124 Z2665 124),(R (R Z6943 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4142,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1204,Z5058,Z1204,Z1204⟩,⟨Z2136,Z6082,Z2136,Z2136⟩,⟨(R Z2891 u128 128),Z7341,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4555,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,Z5273,Z1412,Z1412⟩,⟨(R u109 Z2318 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3319,Z7495,Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R Z4783 u72 72),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1583 93),(R (R Z5543 u39 39) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2516 113),Z6540,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3593⟩,⟨⟨(R u20 Z1002 20),Z4922,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u4 Z1837 4),(R (R Z5727 u39 39) u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u62 Z2754 62),Z7056,(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4215,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1229,Z5133,Z1229,Z1229⟩,⟨(R Z2184 u108 108),(R Z6142 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z2988 124),(R (R Z7408 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z489,(R (R Z4628 u39 39) u103 103),Z489,Z489⟩,⟨(R (R u29 Z1483 29) u61 61),Z5303,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2338 45),Z6356,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3373,Z7606,Z3373,Z3373⟩⟩,⟨⟨(R Z721 u80 80),(R Z4820 u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5593,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),Z6592,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3644⟩,⟨⟨Z1116,Z4961,Z1116,Z1116⟩,⟨Z1930,Z5760,Z1930,Z1930⟩,⟨Z2796,Z7102,Z2796,Z2796⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3992 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1121,Z4972,Z1121,Z1121⟩,⟨Z1945,Z5768,Z1945,Z1945⟩,⟨Z2818,Z7128,Z2818,Z2818⟩⟩,⟨⟨Z261,Z4227,Z261,Z261⟩,⟨(R (R Z1250 u72 72) u84 84),Z5147,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2189,Z6156,Z2189,Z2189⟩,⟨(R Z3020 u60 60),(R (R (R Z7416 u16 16) u80 80) u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z498,(R (R Z4635 u39 39) u103 103),Z498,Z498⟩,⟨(R u93 Z1488 93),Z5427,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2360 109),Z6378,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3393,Z7643,Z3393,Z3393⟩⟩,⟨⟨(R Z746 u16 16),(R Z4831 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1712,Z5608,Z1712,Z1712⟩,⟨Z2575,(R Z6632 u108 108),Z2575,Z2575⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4050,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1154,Z5001,Z1154,Z1154⟩,⟨Z1976,(R (R Z5827 u39 39) u103 103),Z1976,Z1976⟩,⟨Z2847,(R (R Z7197 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R Z297 u72 72),Z4367,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1333 u28 28),Z5217,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2237 u108 108),Z6218,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R u92 Z3082 92) 124),(R (R Z7448 u16 16) u80 80),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨Z524,(R Z4733 u72 72),Z524,Z524⟩,⟨(R u29 Z1505 29),Z5468,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2424 109),Z6428,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3464,Z7676,Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4860 u39 39) u72 72) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1787 u39 39),Z5657,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2615 113),Z6891,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3724⟩⟩,⟨⟨⟨Z88,Z4099,Z88,Z88⟩,⟨Z1190,(R (R Z5030 u39 39) u103 103),Z1190,Z1190⟩,⟨(R (R Z2078 u72 72) u103 103),Z6052,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2872,Z7308,Z2872,Z2872⟩⟩,⟨⟨Z357,(R (R Z4523 u39 39) u103 103),Z357,Z357⟩,⟨(R Z1383 u28 28),Z5254,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2268 u60 60),Z6286,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3263,(R (R (R Z7472 u16 16) u80 80) u108 108),Z3263,Z3263⟩⟩,⟨⟨Z561,(R (R (R Z4760 u39 39) u72 72) u103 103),Z561,Z561⟩,⟨(R u29 Z1556 29),(R (R Z5513 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2505 49),Z6472,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3566,(R Z7799 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R Z984 u84 84),(R Z4894 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1824,Z5694,Z1824,Z1824⟩,⟨Z2681,Z6976,Z2681,Z2681⟩,Z3794⟩⟩,⟨⟨⟨(R u20 (R u4 Z158 4) 20),Z4163,(R u20 (R u4 Z158 4) 20),(R u20 (R u4 Z158 4) 20)⟩,⟨Z1211,Z5069,Z1211,Z1211⟩,⟨Z2154,Z6094,Z2154,Z2154⟩,⟨(R u113 Z2933 113),Z7383,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z455,Z4572,Z455,Z455⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R Z5285 u39 39) u103 103),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u109 Z2323 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3327,Z7537,Z3327,Z3327⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4804 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1594 93),(R (R Z5551 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),Z6554,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3616⟩,⟨⟨(R u93 Z1070 93),(R (R Z4929 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1856,Z5734,Z1856,Z1856⟩,⟨Z2772,(R (R Z7073 u16 16) u80 80),Z2772,Z2772⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4008 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1133,Z4979,Z1133,Z1133⟩,⟨Z1954,Z5782,Z1954,Z1954⟩,⟨Z2831,Z7137,Z2831,Z2831⟩⟩,⟨⟨Z270,Z4314,Z270,Z270⟩,⟨Z1278,Z5164,Z1278,Z1278⟩,⟨Z2209,Z6170,Z2209,Z2209⟩,⟨(R u124 Z3028 124),(R (R Z7421 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z505,(R (R Z4648 u39 39) u103 103),Z505,Z505⟩,⟨(R u93 Z1492 93),Z5439,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,Z6394,Z2382,Z2382⟩,⟨Z3422,Z7654,Z3422,Z3422⟩⟩,⟨⟨Z767,(R Z4839 u72 72),Z767,Z767⟩,⟨Z1736,Z5620,Z1736,Z1736⟩,⟨(R u49 Z2579 49),(R Z6646 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4070,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1169,Z5007,Z1169,Z1169⟩,⟨Z2044,Z5838,Z2044,Z2044⟩,⟨Z2852,(R Z7231 u108 108),Z2852,Z2852⟩⟩,⟨⟨(R Z322 u39 39),Z4431,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u92 Z1344 92),(R (R Z5227 u39 39) u103 103),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2241,Z6238,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7455 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z539,(R Z4738 u72 72),Z539,Z539⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5476,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u64 Z2452 64),Z6436,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3527,Z7742,Z3527,Z3527⟩⟩,⟨⟨Z926,(R Z4867 u72 72),Z926,Z926⟩,⟨Z1800,Z5666,Z1800,Z1800⟩,⟨Z2628,Z6920,Z2628,Z2628⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4122,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1197,Z5036,Z1197,Z1197⟩,⟨(R u45 Z2084 45),Z6064,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2879,Z7318,Z2879,Z2879⟩⟩,⟨⟨(R u4 Z365 4),Z4536,(R u4 Z365 4),(R u4 Z365 4)⟩,⟨(R u92 Z1388 92),Z5261,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2308 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u64 Z3272 64),(R (R Z7479 u16 16) u80 80),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z565,(R Z4769 u72 72),Z565,Z565⟩,⟨(R u29 Z1566 29),Z5527,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2509 113),Z6480,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3574,Z7808,Z3574,Z3574⟩⟩,⟨⟨(R u20 Z990 20),Z4906,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u4 Z1828 4),(R (R Z5709 u39 39) u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u113 Z2719 113),(R Z7002 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3814⟩⟩,⟨⟨⟨(R u4 Z163 4),Z4175,(R u4 Z163 4),(R u4 Z163 4)⟩,⟨Z1215,(R (R Z5107 u39 39) u103 103),Z1215,Z1215⟩,⟨Z2159,(R (R Z6112 u16 16) u80 80),Z2159,Z2159⟩,⟨Z2946,(R (R Z7399 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z472,Z4594,Z472,Z472⟩,⟨(R u124 (R u92 Z1458 92) 124),(R (R Z5291 u39 39) u103 103),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u109 Z2328 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3341,Z7552,Z3341,Z3341⟩⟩,⟨⟨Z688,(R Z4809 u72 72),Z688,Z688⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R Z5561 u39 39) u103 103),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2530 49),Z6562,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3632⟩,⟨⟨(R u93 Z1083 93),Z4936,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1868 u68 68) u108 108),Z5743,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R Z2781 u126 126),(R (R Z7077 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4020 u39 39) u72 72) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1140,Z4986,Z1140,Z1140⟩,⟨Z1966,(R (R Z5792 u39 39) u103 103),Z1966,Z1966⟩,⟨(R Z2837 u103 103),(R Z7152 u108 108),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z283,Z4334,Z283,Z283⟩,⟨(R u93 Z1292 93),(R (R Z5171 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2213,Z6184,Z2213,Z2213⟩,⟨(R u124 Z3032 124),(R (R (R Z7427 u16 16) u80 80) u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z509,Z4672,Z509,Z509⟩,⟨(R u93 Z1497 93),Z5453,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2394 45),Z6412,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3452,Z7662,Z3452,Z3452⟩⟩,⟨⟨(R Z774 u80 80),(R Z4848 u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1755,(R (R Z5631 u39 39) u103 103),Z1755,Z1755⟩,⟨(R u49 Z2591 49),Z6664,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4082,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1173,Z5014,Z1173,Z1173⟩,⟨Z2049,Z6030,Z2049,Z2049⟩,⟨Z2856,(R (R Z7295 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R Z347 u72 72),Z4455,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u92 Z1349 92),(R (R Z5239 u39 39) u103 103),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2247,Z6256,Z2247,Z2247⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7462 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z545,(R Z4744 u72 72),Z545,Z545⟩,⟨(R u93 Z1529 93),(R (R Z5484 u39 39) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6444,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3533,Z7770,Z3533,Z3533⟩⟩,⟨⟨(R Z932 u84 84),(R Z4875 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1814 u103 103),Z5676,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u124 Z2659 124),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4132,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1201,Z5047,Z1201,Z1201⟩,⟨(R u109 Z2121 109),(R Z6074 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2888 u128 128),Z7334,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z377 u16 16),Z4551,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u92 Z1396 92),(R (R Z5269 u39 39) u103 103),(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R u109 Z2315 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R (R Z7486 u16 16) u80 80),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u4 Z580 4),(R Z4773 u72 72),(R u4 Z580 4),(R u4 Z580 4)⟩,⟨(R u93 Z1580 93),Z5535,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2513 113),Z6488,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3579,(R Z7830 u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u20 Z996 20),(R (R Z4913 u39 39) u103 103),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u4 Z1833 4),Z5724,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u62 Z2748 62),Z7022,(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4206,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u20 Z1220 20),Z5123,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2179,Z6122,Z2179,Z2179⟩,⟨(R u124 Z2976 124),(R (R Z7405 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z483,Z4620,Z483,Z483⟩,⟨(R u29 Z1473 29),Z5298,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6350,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3355,Z7573,Z3355,Z3355⟩⟩,⟨⟨(R Z718 u80 80),(R Z4815 u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5571,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),Z6580,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3639⟩,⟨⟨Z1108,(R (R Z4958 u39 39) u103 103),Z1108,Z1108⟩,⟨(R u109 Z1906 109),Z5754,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2785 u126 126),Z7083,(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4028 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1145,Z4993,Z1145,Z1145⟩,⟨Z1972,(R (R Z5818 u39 39) u103 103),Z1972,Z1972⟩,⟨Z2841,Z7185,Z2841,Z2841⟩⟩,⟨⟨Z293,Z4342,Z293,Z293⟩,⟨Z1316,Z5212,Z1316,Z1316⟩,⟨Z2231,Z6198,Z2231,Z2231⟩,⟨Z3042,(R (R Z7432 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨Z513,Z4694,Z513,Z513⟩,⟨(R u29 Z1501 29),Z5463,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2411 109),Z6420,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3458,(R Z7669 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4854 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1761,Z5646,Z1761,Z1761⟩,⟨(R u113 Z2605 113),Z6690,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4091 u39 39) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1181,Z5022,Z1181,Z1181⟩,⟨Z2067,(R (R Z6042 u16 16) u80 80),Z2067,Z2067⟩,⟨Z2863,(R (R Z7301 u16 16) u80 80),Z2863,Z2863⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4491,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1360,Z5248,Z1360,Z1360⟩,⟨Z2257,Z6270,Z2257,Z2257⟩,⟨(R Z3258 u128 128),(R (R (R Z7468 u16 16) u80 80) u108 108),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z556,(R Z4754 u72 72),Z556,Z556⟩,⟨(R Z1552 u126 126),Z5495,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2490 49),Z6460,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3547,Z7785,Z3547,Z3547⟩⟩,⟨⟨Z962,(R (R (R Z4879 u39 39) u72 72) u103 103),Z962,Z962⟩,⟨Z1819,(R (R Z5686 u39 39) u103 103),Z1819,Z1819⟩,⟨Z2666,(R (R Z6944 u16 16) u80 80),Z2666,Z2666⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4151,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1206 20),Z5062,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2145,Z6084,Z2145,Z2145⟩,⟨(R Z2892 u128 128),Z7364,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u65 Z441 65),Z4556,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u92 Z1440 92),Z5276,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u109 Z2319 109),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3320,Z7496,Z3320,Z3320⟩⟩,⟨⟨Z618,(R Z4799 u72 72),Z618,Z618⟩,⟨(R u93 Z1590 93),Z5544,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),(R Z6542 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3595⟩,⟨⟨(R u20 (R u4 Z1005 4) 20),Z4923,(R u20 (R u4 Z1005 4) 20),(R u20 (R u4 Z1005 4) 20)⟩,⟨(R u4 Z1838 4),(R (R Z5728 u39 39) u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2757,(R (R Z7068 u16 16) u80 80),Z2757,Z2757⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4219,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1231,(R (R Z5140 u39 39) u103 103),Z1231,Z1231⟩,⟨(R Z2185 u108 108),Z6146,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2992,(R (R Z7409 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z491,(R (R Z4630 u39 39) u103 103),Z491,Z491⟩,⟨(R u93 Z1484 93),Z5306,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6362,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3375,(R Z7612 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z722,(R Z4821 u72 72),Z722,Z722⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5594,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),Z6594,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3645⟩,⟨⟨Z1117,Z4965,Z1117,Z1117⟩,⟨Z1936,(R (R Z5762 u39 39) u103 103),Z1936,Z1936⟩,⟨Z2809,Z7104,Z2809,Z2809⟩,(R Z3974 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3998 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1122,Z4973,Z1122,Z1122⟩,⟨Z1946,Z5770,Z1946,Z1946⟩,⟨Z2820,Z7129,Z2820,Z2820⟩⟩,⟨⟨Z262,Z4229,Z262,Z262⟩,⟨(R (R Z1252 u72 72) u84 84),Z5148,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2197,Z6158,Z2197,Z2197⟩,⟨(R Z3023 u60 60),(R (R Z7417 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z502,(R (R Z4636 u39 39) u103 103),Z502,Z502⟩,⟨(R u93 Z1489 93),Z5430,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2362 109),Z6382,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3395,(R Z7645 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R Z747 u16 16),(R Z4834 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1723,(R (R Z5609 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u49 Z2576 49),(R Z6636 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3672⟩⟩,⟨⟨⟨Z35,Z4051,Z35,Z35⟩,⟨Z1155,(R (R Z5004 u39 39) u103 103),Z1155,Z1155⟩,⟨Z2030,(R (R Z5828 u39 39) u103 103),Z2030,Z2030⟩,⟨(R u64 Z2849 64),(R (R Z7198 u16 16) u80 80),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z299 u72 72),Z4368,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u92 Z1335 92),Z5218,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R Z2238 u108 108),Z6222,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 (R u92 Z3087 92) 124),(R (R Z7450 u16 16) u80 80),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨Z531,(R Z4734 u72 72),Z531,Z531⟩,⟨(R u29 Z1506 29),(R (R Z5473 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,Z6430,Z2435,Z2435⟩,⟨Z3465,(R Z7734 u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4862 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1788 u39 39),Z5658,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2616 113),(R Z6894 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4108,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1193,(R (R Z5031 u39 39) u103 103),Z1193,Z1193⟩,⟨(R (R Z2079 u72 72) u103 103),Z6054,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2873,Z7311,Z2873,Z2873⟩⟩,⟨⟨(R u4 Z359 4),(R (R Z4524 u39 39) u103 103),(R u4 Z359 4),(R u4 Z359 4)⟩,⟨(R Z1384 u28 28),Z5258,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2297 45),(R (R Z6293 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R (R Z7474 u16 16) u80 80),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z562,(R Z4761 u72 72),Z562,Z562⟩,⟨(R u29 Z1557 29),Z5516,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2506 113),Z6474,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3569,Z7803,Z3569,Z3569⟩⟩,⟨⟨(R Z985 u84 84),(R Z4897 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u4 Z1825 4),Z5697,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u49 Z2682 49),Z6992,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3795⟩⟩,⟨⟨⟨(R u4 Z159 4),Z4165,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u20 Z1212 20),(R (R Z5094 u39 39) u103 103),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2156,Z6102,Z2156,Z2156⟩,⟨(R u113 Z2934 113),Z7386,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z459,Z4587,Z459,Z459⟩,⟨(R u92 Z1451 92),(R (R Z5286 u39 39) u103 103),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u109 Z2324 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3335,(R Z7546 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4805 u39 39) u72 72) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1595 93),Z5554,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2524 49),Z6556,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3617⟩,⟨⟨(R u93 Z1076 93),Z4930,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1865 u108 108),Z5737,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2773,(R (R Z7074 u16 16) u80 80),Z2773,Z2773⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4012 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1134,Z4980,Z1134,Z1134⟩,⟨Z1957,Z5785,Z1957,Z1957⟩,⟨(R Z2834 u103 103),(R Z7138 u108 108),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z273,Z4316,Z273,Z273⟩,⟨(R u93 Z1281 93),(R (R Z5166 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2210,(R (R Z6176 u16 16) u80 80),Z2210,Z2210⟩,⟨(R u124 Z3029 124),(R (R Z7424 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z506,Z4651,Z506,Z506⟩,⟨(R u93 Z1493 93),Z5443,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z6402,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3432,Z7658,Z3432,Z3432⟩⟩,⟨⟨(R Z771 u80 80),(R Z4840 u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1749,Z5624,Z1749,Z1749⟩,⟨(R u49 Z2586 49),Z6656,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4071,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1170,Z5008,Z1170,Z1170⟩,⟨Z2045,Z5846,Z2045,Z2045⟩,⟨Z2853,(R Z7273 u108 108),Z2853,Z2853⟩⟩,⟨⟨(R Z323 u39 39),Z4434,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u92 Z1345 92),Z5229,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2243,Z6242,Z2243,Z2243⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7456 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z542,(R Z4739 u72 72),Z542,Z542⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5480,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R Z2457 u16 16),Z6438,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3528,(R Z7748 u108 108),Z3528,Z3528⟩⟩,⟨⟨Z927,(R (R (R Z4868 u39 39) u72 72) u103 103),Z927,Z927⟩,⟨Z1811,Z5671,Z1811,Z1811⟩,⟨(R u20 Z2644 20),(R (R Z6933 u16 16) u80 80),(R u20 Z2644 20),(R u20 Z2644 20)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4123,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1198,Z5037,Z1198,Z1198⟩,⟨(R u109 Z2110 109),Z6066,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2882,Z7323,Z2882,Z2882⟩⟩,⟨⟨(R u4 Z366 4),Z4538,(R u4 Z366 4),(R u4 Z366 4)⟩,⟨(R u92 Z1391 92),Z5263,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6300 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u64 Z3273 64),(R (R Z7481 u16 16) u80 80),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R u4 Z567 4),(R Z4770 u72 72),(R u4 Z567 4),(R u4 Z567 4)⟩,⟨(R u29 Z1567 29),Z5532,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2510 113),Z6482,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3575,(R Z7818 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u20 (R u4 Z992 4) 20),Z4907,(R u20 (R u4 Z992 4) 20),(R u20 (R u4 Z992 4) 20)⟩,⟨Z1830,Z5712,Z1830,Z1830⟩,⟨(R u113 Z2720 113),(R Z7009 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3818⟩⟩,⟨⟨⟨Z194,Z4194,Z194,Z194⟩,⟨Z1217,Z5114,Z1217,Z1217⟩,⟨Z2161,Z6114,Z2161,Z2161⟩,⟨(R u62 Z2965 62),(R (R Z7402 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z475,Z4595,Z475,Z475⟩,⟨(R u92 (R Z1460 u84 84) 92),Z5292,(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨(R u45 Z2331 45),(R (R Z6338 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3351,Z7555,Z3351,Z3351⟩⟩,⟨⟨(R Z694 u16 16),(R Z4812 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u92 Z1637 92),(R (R Z5562 u39 39) u103 103),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u49 Z2531 49),Z6564,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3633⟩,⟨⟨Z1091,Z4952,Z1091,Z1091⟩,⟨(R (R Z1869 u68 68) u108 108),Z5746,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R Z2782 u126 126),(R (R Z7079 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4023 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1142,Z4987,Z1142,Z1142⟩,⟨Z1968,(R (R Z5795 u39 39) u103 103),Z1968,Z1968⟩,⟨(R Z2838 u103 103),Z7158,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z290,Z4336,Z290,Z290⟩,⟨(R u93 Z1293 93),Z5173,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2215,Z6186,Z2215,Z2215⟩,⟨(R u124 Z3033 124),(R (R Z7428 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z510,Z4680,Z510,Z510⟩,⟨(R u93 Z1498 93),(R (R Z5456 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2395 45),Z6414,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3454,Z7663,Z3454,Z3454⟩⟩,⟨⟨Z776,(R Z4849 u72 72),Z776,Z776⟩,⟨Z1756,Z5633,Z1756,Z1756⟩,⟨(R u113 Z2602 113),Z6666,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4083,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1175,Z5016,Z1175,Z1175⟩,⟨Z2050,Z6032,Z2050,Z2050⟩,⟨(R u64 Z2857 64),(R (R Z7298 u16 16) u80 80),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4467,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1350,Z5242,Z1350,Z1350⟩,⟨Z2249,Z6258,Z2249,Z2249⟩,⟨Z3211,(R (R Z7463 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z547,(R Z4745 u72 72),Z547,Z547⟩,⟨(R u93 Z1531 93),(R (R Z5487 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6454,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3536,(R Z7776 u108 108),Z3536,Z3536⟩⟩,⟨⟨(R Z933 u84 84),(R (R (R Z4876 u39 39) u72 72) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1815,Z5679,Z1815,Z1815⟩,⟨Z2660,(R (R Z6941 u16 16) u80 80),Z2660,Z2660⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4134,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1202 20),Z5050,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z2122 109),Z6078,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2889,(R Z7336 u108 108),Z2889,Z2889⟩⟩,⟨⟨(R u1 Z408 1),Z4552,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1402,Z5270,Z1402,Z1402⟩,⟨(R u109 Z2316 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7492,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (R Z4776 u39 39) u72 72) u103 103),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u93 Z1581 93),Z5537,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2514 113),Z6534,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3589,Z7833,Z3589,Z3589⟩⟩,⟨⟨(R u20 (R u4 Z999 4) 20),Z4916,(R u20 (R u4 Z999 4) 20),(R u20 (R u4 Z999 4) 20)⟩,⟨(R u4 Z1834 4),(R (R Z5725 u39 39) u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u62 Z2749 62),(R (R Z7038 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4207,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1221,Z5127,Z1221,Z1221⟩,⟨Z2180,Z6130,Z2180,Z2180⟩,⟨(R u124 Z2986 124),(R (R Z7406 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z485,(R (R Z4623 u39 39) u103 103),Z485,Z485⟩,⟨(R u29 Z1474 29),Z5299,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2336 45),Z6352,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3359,Z7575,Z3359,Z3359⟩⟩,⟨⟨(R Z719 u80 80),(R Z4817 u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5580,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),Z6584,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3641⟩,⟨⟨Z1111,Z4959,Z1111,Z1111⟩,⟨(R Z1920 u103 103),Z5755,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2786 u126 126),Z7095,(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4036 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1146,(R (R Z4994 u39 39) u103 103),Z1146,Z1146⟩,⟨Z1973,(R (R Z5822 u39 39) u103 103),Z1973,Z1973⟩,⟨Z2843,(R (R Z7190 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R Z294 u72 72),Z4345,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1328 u28 28),Z5213,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2232,(R Z6206 u108 108),Z2232,Z2232⟩,⟨Z3044,(R (R Z7444 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z518,Z4696,Z518,Z518⟩,⟨(R u29 Z1502 29),Z5464,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2412 109),(R Z6422 u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3460,(R Z7671 u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4855 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1762,Z5654,Z1762,Z1762⟩,⟨(R u113 Z2612 113),Z6692,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4092 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1182,Z5025,Z1182,Z1182⟩,⟨Z2068,(R (R Z6044 u16 16) u80 80),Z2068,Z2068⟩,⟨Z2867,(R (R Z7302 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R Z352 u103 103),Z4511,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1380,Z5249,Z1380,Z1380⟩,⟨Z2260,Z6272,Z2260,Z2260⟩,⟨(R Z3259 u128 128),(R (R (R Z7469 u16 16) u80 80) u108 108),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z557,(R Z4755 u72 72),Z557,Z557⟩,⟨Z1553,Z5499,Z1553,Z1553⟩,⟨(R u49 Z2492 49),(R Z6466 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3553,Z7794,Z3553,Z3553⟩⟩,⟨⟨Z979,(R (R (R Z4882 u39 39) u72 72) u103 103),Z979,Z979⟩,⟨Z1820,Z5688,Z1820,Z1820⟩,⟨(R u124 Z2668 124),Z6965,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4155,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1207 20),Z5063,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2150,Z6086,Z2150,Z2150⟩,⟨(R u49 Z2895 49),Z7367,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4558 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (R Z5277 u39 39) u103 103),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u109 Z2320 109),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3323,(R Z7505 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4800 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1591 93),Z5546,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2518 113),Z6546,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3613⟩,⟨⟨(R u20 (R u4 Z1008 4) 20),Z4925,(R u20 (R u4 Z1008 4) 20),(R u20 (R u4 Z1008 4) 20)⟩,⟨Z1845,(R (R Z5731 u39 39) u103 103),Z1845,Z1845⟩,⟨Z2763,(R (R Z7069 u16 16) u80 80),Z2763,Z2763⟩,Z3852⟩⟩,⟨⟨⟨Z244,(R (R Z4222 u39 39) u103 103),Z244,Z244⟩,⟨Z1236,Z5142,Z1236,Z1236⟩,⟨(R Z2186 u108 108),Z6148,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2997 u126 126),(R (R Z7411 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z492,(R (R Z4631 u39 39) u103 103),Z492,Z492⟩,⟨(R u93 Z1485 93),Z5309,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),Z6366,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3384,(R Z7613 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z724,(R Z4822 u72 72),Z724,Z724⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5600 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),Z6606,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3647⟩,⟨⟨Z1118,Z4967,Z1118,Z1118⟩,⟨Z1937,(R (R Z5763 u39 39) u103 103),Z1937,Z1937⟩,⟨(R Z2810 u39 39),(R Z7111 u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩,(R Z3978 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4002 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1124,Z4974,Z1124,Z1124⟩,⟨Z1948,Z5773,Z1948,Z1948⟩,⟨Z2822,(R Z7130 u108 108),Z2822,Z2822⟩⟩,⟨⟨Z263,Z4231,Z263,Z263⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5149 u39 39) u103 103),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2198,Z6160,Z2198,Z2198⟩,⟨Z3025,(R (R Z7418 u16 16) u80 80),Z3025,Z3025⟩⟩,⟨⟨Z503,(R (R Z4646 u39 39) u103 103),Z503,Z503⟩,⟨(R u93 Z1490 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),Z6386,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3397,Z7646,Z3397,Z3397⟩⟩,⟨⟨(R Z748 u16 16),(R Z4837 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1734,Z5612,Z1734,Z1734⟩,⟨(R u49 Z2577 49),(R Z6638 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3674⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4055,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1158,Z5005,Z1158,Z1158⟩,⟨Z2041,(R (R Z5831 u39 39) u103 103),Z2041,Z2041⟩,⟨Z2850,(R (R Z7199 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z300,(R (R Z4390 u39 39) u103 103),Z300,Z300⟩,⟨(R u92 Z1336 92),Z5221,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R Z2239 u108 108),Z6226,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 (R u92 Z3093 92) 124),(R (R Z7451 u16 16) u80 80),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨Z533,(R Z4736 u72 72),Z533,Z533⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5474,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u64 Z2441 64),Z6432,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3467,Z7737,Z3467,Z3467⟩⟩,⟨⟨Z883,(R Z4863 u72 72),Z883,Z883⟩,⟨Z1789,Z5662,Z1789,Z1789⟩,⟨(R u113 Z2617 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4119,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1195,(R (R Z5032 u39 39) u103 103),Z1195,Z1195⟩,⟨(R (R Z2080 u72 72) u103 103),Z6056,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2876,(R Z7313 u108 108),Z2876,Z2876⟩⟩,⟨⟨(R u4 Z360 4),Z4527,(R u4 Z360 4),(R u4 Z360 4)⟩,⟨(R Z1385 u28 28),Z5259,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2298 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R Z7476 u16 16) u80 80),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z563,(R Z4764 u72 72),Z563,Z563⟩,⟨(R u29 Z1564 29),Z5521,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),Z6476,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3570,Z7804,Z3570,Z3570⟩⟩,⟨⟨(R Z986 u84 84),(R Z4900 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1826,Z5698,Z1826,Z1826⟩,⟨(R u113 Z2708 113),(R Z6994 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),Z4167,(R u20 (R u4 Z160 4) 20),(R u20 (R u4 Z160 4) 20)⟩,⟨(R u20 Z1213 20),Z5101,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2157,Z6106,Z2157,Z2157⟩,⟨(R u113 Z2939 113),Z7395,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z466,(R (R Z4591 u39 39) u103 103),Z466,Z466⟩,⟨(R u124 (R u92 Z1452 92) 124),(R (R Z5287 u39 39) u103 103),(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u109 Z2325 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3337,(R Z7547 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4806 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1604,(R (R Z5559 u39 39) u103 103),Z1604,Z1604⟩,⟨(R u49 Z2525 49),Z6558,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3619⟩,⟨⟨(R u93 Z1077 93),Z4931,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1866 u68 68) u108 108),Z5738,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2776,(R (R (R Z7075 u16 16) u80 80) u108 108),Z2776,Z2776⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4018 u39 39) u72 72) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1135,Z4982,Z1135,Z1135⟩,⟨Z1962,(R (R Z5790 u39 39) u103 103),Z1962,Z1962⟩,⟨Z2835,(R Z7145 u108 108),Z2835,Z2835⟩⟩,⟨⟨Z281,Z4318,Z281,Z281⟩,⟨(R u93 Z1286 93),(R (R Z5167 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2211,Z6178,Z2211,Z2211⟩,⟨(R u124 Z3030 124),(R (R Z7425 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z507,Z4652,Z507,Z507⟩,⟨(R u93 Z1494 93),(R (R Z5446 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2385 45),Z6404,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3434,(R Z7660 u108 108),Z3434,Z3434⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4841 u39 39) u72 72) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1752,(R (R Z5627 u39 39) u103 103),Z1752,Z1752⟩,⟨(R u49 Z2587 49),Z6658,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4075,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1171,Z5011,Z1171,Z1171⟩,⟨Z2046,Z5853,Z2046,Z2046⟩,⟨(R u64 Z2854 64),Z7278,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z340,(R (R Z4439 u39 39) u103 103),Z340,Z340⟩,⟨(R u92 Z1347 92),Z5230,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2244,Z6246,Z2244,Z2244⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7459 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z543,(R Z4741 u72 72),Z543,Z543⟩,⟨(R u93 Z1527 93),(R (R Z5481 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6440,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3530,(R Z7750 u108 108),Z3530,Z3530⟩⟩,⟨⟨(R Z930 u84 84),(R Z4869 u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1812 u103 103),(R (R Z5672 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u20 Z2647 20),(R (R Z6934 u16 16) u80 80),(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4130,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1199,Z5041,Z1199,Z1199⟩,⟨(R u109 Z2115 109),Z6068,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2885,(R Z7325 u108 108),Z2885,Z2885⟩⟩,⟨⟨Z369,Z4539,Z369,Z369⟩,⟨(R u92 Z1394 92),Z5264,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2313 109),(R (R Z6302 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3274 64),(R (R Z7483 u16 16) u80 80),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z569,(R Z4771 u72 72),Z569,Z569⟩,⟨(R u29 Z1568 29),Z5533,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2511 113),Z6484,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3577,(R Z7819 u108 108),Z3577,Z3577⟩⟩,⟨⟨(R u20 Z993 20),Z4909,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u4 Z1831 4),Z5716,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2731,Z7010,Z2731,Z2731⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4198,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1218 20),(R (R Z5119 u39 39) u103 103),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2170,Z6117,Z2170,Z2170⟩,⟨(R Z2970 u60 60),(R (R Z7403 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z478,Z4603,Z478,Z478⟩,⟨(R u29 Z1469 29),Z5293,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6342 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3352,Z7570,Z3352,Z3352⟩⟩,⟨⟨(R Z695 u16 16),(R Z4813 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u92 Z1643 92),(R (R Z5565 u39 39) u103 103),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u113 Z2549 113),(R Z6574 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3635⟩,⟨⟨Z1095,Z4954,Z1095,Z1095⟩,⟨(R (R Z1870 u68 68) u108 108),Z5749,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2783,(R (R Z7080 u16 16) u80 80),Z2783,Z2783⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4024 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1143,Z4990,Z1143,Z1143⟩,⟨Z1969,Z5797,Z1969,Z1969⟩,⟨(R Z2839 u103 103),(R (R Z7173 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z291,(R (R Z4338 u39 39) u103 103),Z291,Z291⟩,⟨Z1304,Z5183,Z1304,Z1304⟩,⟨Z2229,Z6188,Z2229,Z2229⟩,⟨(R u124 Z3035 124),(R (R Z7429 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z511,Z4691,Z511,Z511⟩,⟨(R u93 Z1499 93),Z5459,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2398 45),Z6416,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3455,(R Z7667 u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4851 u39 39) u72 72) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1759,Z5638,Z1759,Z1759⟩,⟨(R u113 Z2603 113),Z6668,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4084,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1179,Z5020,Z1179,Z1179⟩,⟨(R Z2053 u39 39),Z6034,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2859,(R (R Z7299 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4475,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1353,Z5243,Z1353,Z1353⟩,⟨Z2251,(R Z6266 u108 108),Z2251,Z2251⟩,⟨(R u64 Z3216 64),(R (R Z7465 u16 16) u80 80),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z548,(R Z4750 u72 72),Z548,Z548⟩,⟨(R u93 Z1532 93),Z5490,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6456,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3540,(R Z7778 u108 108),Z3540,Z3540⟩⟩,⟨⟨Z934,(R (R (R Z4877 u39 39) u72 72) u103 103),Z934,Z934⟩,⟨(R Z1817 u103 103),(R (R Z5682 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u124 Z2662 124),(R (R Z6942 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4138,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1203,Z5053,Z1203,Z1203⟩,⟨Z2133,Z6080,Z2133,Z2133⟩,⟨(R Z2890 u128 128),Z7337,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4553,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1406,Z5271,Z1406,Z1406⟩,⟨(R u109 Z2317 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3284 64),(R Z7494 u108 108),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u92 Z594 92),(R Z4779 u72 72),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u93 Z1582 93),Z5538,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2515 113),Z6538,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3591⟩,⟨⟨(R u20 (R u4 Z1001 4) 20),Z4920,(R u20 (R u4 Z1001 4) 20),(R u20 (R u4 Z1001 4) 20)⟩,⟨(R u4 Z1836 4),(R (R Z5726 u39 39) u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2750,(R (R Z7053 u16 16) u80 80),Z2750,Z2750⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4211,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1225,(R (R Z5130 u39 39) u103 103),Z1225,Z1225⟩,⟨(R Z2183 u108 108),Z6132,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z2987 124),(R (R Z7407 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z486,(R (R Z4627 u39 39) u103 103),Z486,Z486⟩,⟨(R u29 Z1477 29),Z5302,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6354,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3372,Z7599,Z3372,Z3372⟩⟩,⟨⟨(R Z720 u80 80),(R (R (R Z4818 u39 39) u72 72) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5583,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),Z6586,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3642⟩,⟨⟨Z1114,Z4960,Z1114,Z1114⟩,⟨Z1924,Z5757,Z1924,Z1924⟩,⟨Z2787,Z7101,Z2787,Z2787⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4046 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1147,Z4995,Z1147,Z1147⟩,⟨Z1974,(R (R Z5823 u39 39) u103 103),Z1974,Z1974⟩,⟨Z2844,(R (R Z7192 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R Z295 u72 72),Z4348,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1329 u28 28),(R (R Z5214 u39 39) u103 103),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2235,Z6210,Z2235,Z2235⟩,⟨Z3051,(R (R (R Z7446 u16 16) u80 80) u108 108),Z3051,Z3051⟩⟩,⟨⟨Z519,Z4707,Z519,Z519⟩,⟨(R u29 Z1503 29),(R (R Z5465 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2420 109),(R Z6424 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3462,Z7673,Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4858 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1763,(R (R Z5655 u39 39) u103 103),Z1763,Z1763⟩,⟨(R u113 Z2613 113),Z6694,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4094,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1184,Z5028,Z1184,Z1184⟩,⟨Z2070,Z6046,Z2070,Z2070⟩,⟨Z2869,(R (R Z7303 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u4 Z354 4),Z4515,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨(R Z1381 u28 28),(R (R Z5250 u39 39) u103 103),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R Z2266 u60 60),Z6278,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3260 u128 128),(R (R (R Z7470 u16 16) u80 80) u108 108),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z559,(R Z4756 u72 72),Z559,Z559⟩,⟨(R u29 Z1554 29),Z5502,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2494 49),(R Z6468 u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3563,(R Z7797 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z981,(R Z4884 u72 72),Z981,Z981⟩,⟨Z1821,Z5692,Z1821,Z1821⟩,⟨(R u124 Z2671 124),Z6973,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3767⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4159 u39 39) u103 103),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u20 Z1208 20),Z5064,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2151,Z6090,Z2151,Z2151⟩,⟨(R u113 Z2927 113),Z7371,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4559 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u92 Z1445 92),Z5281,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u109 Z2321 109),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3324,(R Z7532 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4802 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1592 93),Z5547,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2519 113),Z6548,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3614⟩,⟨⟨Z1042,Z4926,Z1042,Z1042⟩,⟨Z1847,Z5732,Z1847,Z1847⟩,⟨Z2764,(R (R Z7070 u16 16) u80 80),Z2764,Z2764⟩,Z3854⟩⟩,⟨⟨⟨Z247,(R (R Z4223 u39 39) u103 103),Z247,Z247⟩,⟨Z1242,Z5143,Z1242,Z1242⟩,⟨Z2187,Z6152,Z2187,Z2187⟩,⟨Z2999,(R (R Z7414 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z496,(R (R Z4632 u39 39) u103 103),Z496,Z496⟩,⟨(R u93 Z1486 93),Z5420,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),Z6368,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3385,Z7618,Z3385,Z3385⟩⟩,⟨⟨Z741,(R Z4828 u72 72),Z741,Z741⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5603,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),Z6614,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3649⟩,⟨⟨Z1119,Z4968,Z1119,Z1119⟩,⟨Z1940,(R (R Z5764 u39 39) u103 103),Z1940,Z1940⟩,⟨Z2815,Z7112,Z2815,Z2815⟩,(R Z3982 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23865 ok23865)
