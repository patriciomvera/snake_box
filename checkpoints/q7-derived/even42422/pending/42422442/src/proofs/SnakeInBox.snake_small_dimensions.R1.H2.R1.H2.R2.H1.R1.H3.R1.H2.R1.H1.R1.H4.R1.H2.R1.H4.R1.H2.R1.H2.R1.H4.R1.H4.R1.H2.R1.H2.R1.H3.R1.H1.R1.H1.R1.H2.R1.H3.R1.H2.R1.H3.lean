import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s24918 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080930868) (lf 57349) (lf 57349)) (node (lf 95119165653132) (lf 9371756731943835041836) (lf 95119165653132) (lf 95119165653132)) (node (lf 990904631520952460) (lf 1130537660848177232) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584211049) (lf 114362363281476) (lf 7584211049) (lf 7584211049))) (node (node (lf 145136138895364) (lf 1116988376039227438) (lf 145136138895364) (lf 145136138895364)) (node (lf 65424767508519) (lf 1144024264971239496) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415255) (lf 7674593206973476683784) (lf 135804250415255) (lf 135804250415255)) (lf 140204444672215)) (node (node (lf 7748434236364146507923) (lf 98966650126366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685058205) (lf 10403020812) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 6051207674188580175886) (lf 1843297) (lf 1843297)) (lf 3219847)) (node (node (lf 1351717) (lf 123158187999296) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1130512369261789222) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 135249997512726) (lf 16577781959) (lf 16577781959)) (lf 3178821))) (node (node (node (lf 1204363) (lf 16107462768) (lf 1204363) (lf 1204363)) (node (lf 1071952929991475342) (lf 1080958476085739564) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62128917192781) (lf 1130538761970434152) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577880243) (lf 114362497499206) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476787339) (lf 1144014371850010678) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651826838) (lf 1144031961552699470) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769429) (lf 8560181037701221892104) (lf 66526963769429) (lf 66526963769429)) (lf 66528440393833)) (node (node (lf 1237015) (lf 105564659515436) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 85221681496078) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 108861181181966) (lf 1990885) (lf 1990885)) (lf 3162383)) (node (node (lf 1368103) (lf 123158993305676) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 1130512370469748792) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145189) (lf 7969885242734605287460) (lf 16175145189) (lf 16175145189)) (lf 3539285))) (node (node (node (lf 10000343173) (lf 819744752982736926) (lf 10000343173) (lf 10000343173)) (node (lf 16308953267) (lf 9371846805035894243374) (lf 16308953267) (lf 16308953267)) (node (lf 14430150867) (lf 16510050422) (lf 14430150867) (lf 14430150867)) (node (lf 136905641320661) (lf 127557308317776) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 112711552835717) (lf 1135019269370642508) (lf 112711552835717) (lf 112711552835717)) (node (lf 1414164371881738282) (lf 1130512367248523272) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1117015867454570696) (lf 1071931485487726600) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 136905641238745)) (node (node (lf 963870386419851398) (lf 11677581358) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1728707) (lf 1130534358286712852) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 7674737328758622568468) (lf 7047258181) (lf 7047258181)) (lf 3195173)) (node (node (lf 15637733541) (lf 123159664394326) (lf 15637733541) (lf 15637733541)) (node (lf 128107132035269) (lf 1130522266879852612) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727060930637) (lf 107763280150566) (lf 68727060930637) (lf 68727060930637)) (lf 3391851))) (node (node (node (lf 2617368583) (lf 954857689941966892) (lf 2617368583) (lf 2617368583)) (node (lf 134702859493557) (lf 8265096207105371308084) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704738771093) (lf 8781316786604770230280) (lf 134704738771093) (lf 134704738771093)) (node (lf 9298276040563618513076) (lf 16509747308) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9597722761) (lf 86871887822876) (lf 9597722761) (lf 9597722761)) (node (lf 9224227824150015983770) (lf 1130504670935449612) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832804045) (lf 91268860657676) (lf 14832804045) (lf 14832804045)) (lf 208915598770236)) (node (node (lf 855771350710796430) (lf 139650057355316) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7822338331541218279556) (lf 1130537656955863062) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986815079) (lf 91269531746326) (lf 7986815079) (lf 7986815079)) (lf 3424565)) (node (node (lf 11745468587) (lf 9297933718055750565916) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 1044943975603830854) (lf 1679437) (lf 1679437)) (node (lf 140203907735783) (lf 114361557975096) (lf 140203907735783) (lf 140203907735783)) (lf 3187075)))) (node (node (node (node (lf 548871) (lf 13423370312) (lf 548871) (lf 548871)) (node (lf 1433647) (lf 7379562415175108132908) (lf 1433647) (lf 1433647)) (node (lf 5436465167) (lf 1130531064315183192) (lf 5436465167) (lf 5436465167)) (node (lf 7584194641) (lf 1044942872938086468) (lf 7584194641) (lf 7584194641))) (node (node (lf 145140366778374) (lf 900818892459933748) (lf 145140366778374) (lf 145140366778374)) (node (lf 93696104730989123407855654) (lf 9371909869724328706120) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 91268592222216) (lf 135804116066455) (lf 135804116066455)) (lf 140204310421719)) (node (node (lf 10182981059645083369476) (lf 112160789856286) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16980091037) (lf 747682759824424974) (lf 16980091037) (lf 16980091037)) (node (lf 15101272273) (lf 7231862345302922264590) (lf 15101272273) (lf 15101272273)) (lf 3514795)) (node (node (lf 10773348927598900822020) (lf 139650862661696) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 40136939708425) (lf 1044926383417786406) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 8560036937906308562980) (lf 1908841) (lf 1908841)) (lf 3342661))) (node (node (node (lf 7158066364012550996100) (lf 16912769148) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362461229) (lf 9150593961442522431532) (lf 4362461229) (lf 4362461229)) (node (lf 12396716473473078771784) (lf 138004682096748) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 66528306159701) (lf 118760544075846) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 42333143932933) (lf 1080969474624847936) (lf 42333143932933) (lf 42333143932933)) (node (lf 66524279136309) (lf 9298167936022699835476) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709622509781) (lf 7969930263337716285448) (lf 123709622509781) (lf 123709622509781)) (lf 66528440164409)) (node (node (lf 10256777044238822162438) (lf 116559775957036) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 17114325151) (lf 10403037198) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 118756785979406) (lf 1990887) (lf 1990887)) (lf 3277077)) (node (node (lf 10847144907794593103878) (lf 14227767374) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745161) (lf 138001058201656) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712081641) (lf 9076689887159191650340) (lf 16712081641) (lf 16712081641)) (lf 3408225))) (node (node (node (lf 11074117765) (lf 963877533244899358) (lf 11074117765) (lf 11074117765)) (node (lf 64324987412501) (lf 8855392014166615818286) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 76974940848136) (lf 1744981) (lf 1744981)) (node (lf 134706483601589) (lf 130855843250256) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 9961448981879698046982) (lf 1080980469741125716) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1548443) (lf 1130531058946473992) (lf 1548443) (lf 1548443)) (node (lf 2056413) (lf 130851011411976) (lf 2056413) (lf 2056413)) (lf 1121531563521933528)) (node (node (lf 1269907) (lf 131953073193006) (lf 1269907) (lf 1269907)) (node (lf 97926681079912863791333380) (lf 16845537300) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 972858890620960788) (lf 7315693605) (lf 7315693605)) (lf 3326245)) (node (node (lf 12416491657) (lf 139652339056726) (lf 12416491657) (lf 12416491657)) (node (lf 128106595131529) (lf 138001863508036) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016382146554406048989228) (lf 114360350015526) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3285391))) (node (node (node (lf 4765048839) (lf 1080971124496269356) (lf 4765048839) (lf 4765048839)) (node (lf 103915996881045) (lf 9372080995515052818484) (lf 103915996881045) (lf 103915996881045)) (node (lf 8117540287063797563540) (lf 7674521149379438624776) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9298276040562678857908)) (node (node (lf 14026924169) (lf 105563585773596) (lf 14026924169) (lf 14026924169)) (node (lf 4362575901) (lf 1130512367516958732) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 891789699281633292) (lf 14832738461) (lf 14832738461)) (lf 139104999932092)) (node (node (lf 1581215) (lf 12214452278) (lf 1581215) (lf 1581215)) (node (lf 1630279) (lf 747687708499165220) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 107762206408726) (lf 7449927751) (lf 7449927751)) (lf 3211577)) (node (node (lf 15772016811) (lf 9371954881531346681884) (lf 15772016811) (lf 15772016811)) (node (lf 59928551661581) (lf 1071965573368102982) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773452463) (lf 134152767569976) (lf 140203773452463) (lf 140203773452463)) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 639043) (lf 1138821) (lf 1138821)) (node (lf 7449468967) (lf 8265042159511796252716) (lf 7449468967) (lf 7449468967)) (node (lf 44535523156041) (lf 1130538760896692312) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507124957392) (lf 130855037943876) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1122437) (lf 963877534721294388) (lf 1122437) (lf 1122437)) (node (lf 135802102669479) (lf 9298239987019668127816) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108003719927611542) (lf 7305793433487435923464) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 140204310192311)) (node (node (lf 117110136348821) (lf 123155906297886) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362592303) (lf 1130511268139532302) (lf 4362592303) (lf 4362592303)) (node (lf 827427) (lf 738668411462385678) (lf 827427) (lf 827427)) (lf 3227913)) (node (node (lf 15369347237) (lf 117661166649416) (lf 15369347237) (lf 15369347237)) (node (lf 57730333745223) (lf 1071947981182058534) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196222757368004680) (lf 7969822192339821985828) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3293511))) (node (node (node (lf 2483101701) (lf 878296495806578716) (lf 2483101701) (lf 2483101701)) (node (lf 167133283991596) (lf 7896026214343152943150) (lf 167133283991596) (lf 167133283991596)) (node (lf 132506252353741) (lf 2056300) (lf 132506252353741) (lf 132506252353741)) (node (lf 68727597867093) (lf 13288439878) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11610988683) (lf 1080973874818842696) (lf 11610988683) (lf 11610988683)) (node (lf 1405189058732695604) (lf 9298276029010826690656) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 136904298930391) (lf 9002947931467330224136) (lf 136904298930391) (lf 136904298930391)) (lf 13872496543863466033208)) (node (node (lf 100615985488007) (lf 136350985551916) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559225) (lf 1130494775867523092) (lf 12953559225) (lf 12953559225)) (node (lf 1925315) (lf 82473304375316) (lf 1925315) (lf 1925315)) (lf 3375389)) (node (node (lf 11745419399) (lf 16643981390) (lf 11745419399) (lf 11745419399)) (node (lf 110514274869385) (lf 1130538758749208632) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 972867686713983012) (lf 7449976939) (lf 7449976939)) (lf 3195235))) (node (node (node (lf 13221798021) (lf 810742495423397932) (lf 13221798021) (lf 13221798021)) (node (lf 64324987297813) (lf 9372026949020989390894) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 639585921125171208) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205973) (lf 1098997064119713880) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10671480971) (lf 1135024766928781398) (lf 10671480971) (lf 10671480971)) (node (lf 1564827) (lf 10402988040) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 78074720927756) (lf 1728667) (lf 1728667)) (lf 1121531562716496056)) (node (node (lf 156134677913612) (lf 105565196386356) (lf 156134677913612) (lf 156134677913612)) (node (lf 125907840344261) (lf 882790749182656534) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 134150351650836) (lf 16443580645) (lf 16443580645)) (lf 3260711)) (node (node (lf 101166211170440) (lf 139653010145376) (lf 101166211170440) (lf 101166211170440)) (node (lf 7969930299079227113608) (lf 1130537660042870852) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 69826572574767) (lf 127554489745446) (lf 69826572574767) (lf 69826572574767)) (lf 3342709))) (node (node (node (lf 13355786375) (lf 864786796906020910) (lf 13355786375) (lf 13355786375)) (node (lf 9002857885867424759956) (lf 1116992771199713334) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254343) (lf 6789140484234552836104) (lf 65426915254343) (lf 65426915254343)) (lf 66528440148023)) (node (node (lf 1712269) (lf 117658213859356) (lf 1712269) (lf 1712269)) (node (lf 8389107765) (lf 1130522263121756172) (lf 8389107765) (lf 8389107765)) (node (lf 1040481) (lf 114358605185036) (lf 1040481) (lf 1040481)) (lf 140204511772910)) (node (node (lf 123158188507292) (lf 131953610063926) (lf 123158188507292) (lf 123158188507292)) (node (lf 98531217821732469624815622) (lf 1044925283906158628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 972859990132588566) (lf 6912794663) (lf 6912794663)) (lf 3522875)) (node (node (lf 3020251173) (lf 8264925065921484406828) (lf 3020251173) (lf 3020251173)) (node (lf 112713566560397) (lf 13288824902) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144046262788374702) (lf 891820485607211076) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 14362632278) (lf 1138823) (lf 1138823)) (node (lf 131403384971407) (lf 8265060173910305767468) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843434569) (lf 138004279427176) (lf 62127843434569) (lf 62127843434569)) (node (lf 1990771) (lf 8560226107782356140102) (lf 1990771) (lf 1990771))) (node (node (lf 1006739467) (lf 1144021519816441908) (lf 1006739467) (lf 1006739467)) (node (lf 7010591510958326464662) (lf 1135019264605536332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348809) (lf 9002893888271801679880) (lf 53332287348809) (lf 53332287348809)) (lf 9150697582724241866934)) (node (node (lf 954862087519248530) (lf 139648580960286) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4228309023) (lf 1130517865209397262) (lf 4228309023) (lf 4228309023)) (node (lf 942187) (lf 90169483231246) (lf 942187) (lf 942187)) (lf 3178765)) (node (node (lf 99517413499013) (lf 138551887888456) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874309) (lf 11141341222) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175145191) (lf 7305793448880598712356) (lf 16175145191) (lf 16175145191)) (lf 3211601))) (node (node (node (lf 4630618117) (lf 107212853329948) (lf 4630618117) (lf 4630618117)) (node (lf 12282405043) (lf 9371765740242601426990) (lf 12282405043) (lf 12282405043)) (node (lf 15101206729) (lf 16846274670) (lf 15101206729) (lf 15101206729)) (node (lf 112434676557187077582258228) (lf 8560262142076933308496) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 11611119757) (lf 1144024267454660680) (lf 11611119757) (lf 11611119757)) (node (lf 12953526453) (lf 698139315229851656) (lf 12953526453) (lf 12953526453)) (node (lf 136904298930377) (lf 9002983960264349253640) (lf 136904298930377) (lf 136904298930377)) (lf 136905775554745)) (node (node (lf 819742003734659206) (lf 100067235512366) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 581699) (lf 1130512368053829652) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 828743702544842772) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490077)) (node (node (lf 100617059360903) (lf 123159530176596) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107668906183) (lf 1130512371275055172) (lf 128107668906183) (lf 128107668906183)) (node (lf 1126030764498567338) (lf 127554355527716) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3228009))) (node (node (node (lf 1543577607) (lf 918828892922937388) (lf 1543577607) (lf 1543577607)) (node (lf 99517816152213) (lf 7896107282434980642868) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 6124985639985762959368) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461493) (lf 15570141288) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11745353871) (lf 1135043456478969976) (lf 11745353871) (lf 11745353871)) (node (lf 2056371) (lf 698140415009931276) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 7969732107153134878732) (lf 15101305045) (lf 15101305045)) (lf 2056435)) (node (node (lf 8117414155484147122316) (lf 117659824472116) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377247941) (lf 1130522263792844822) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 8560027923010472411158) (lf 16443547813) (lf 16443547813)) (lf 3178801)) (node (node (lf 127555698196616) (lf 138555109113976) (lf 127555698196616) (lf 127555698196616)) (node (lf 8560262142083443753096) (lf 16845930564) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 69826438291535) (lf 107764488110136) (lf 69826438291535) (lf 69826438291535)) (lf 3342711))) (node (node (node (lf 11208417415) (lf 1008901984982138926) (lf 11208417415) (lf 11208417415)) (node (lf 1499191) (lf 8265042170506912530496) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 8781388844198808289288) (lf 119311441748167) (lf 119311441748167)) (lf 113038991888536552793096246)) (node (node (lf 1543675923) (lf 138548935098396) (lf 1543675923) (lf 1543675923)) (node (lf 12953559221) (lf 1130534357749841932) (lf 12953559221) (lf 12953559221)) (node (lf 712735) (lf 127552744914956) (lf 712735) (lf 712735)) (lf 1148555360443678910)) (node (node (lf 1351843) (lf 112163071557696) (lf 1351843) (lf 1351843)) (node (lf 963880284776317062) (lf 16845668388) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257831) (lf 1098960780235997206) (lf 15638257831) (lf 15638257831)) (lf 3440961)) (node (node (lf 7315234829) (lf 7896017206044386557996) (lf 7315234829) (lf 7315234829)) (node (lf 990906280989769924) (lf 1130531063778312272) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129856946281) (lf 936856481880997956) (lf 62129856946281) (lf 62129856946281)) (lf 10940039198))))) (node (node (node (node (node (lf 155653) (lf 12215148598) (lf 155653) (lf 155653)) (node (lf 103365704237196) (lf 7379517379178834346028) (lf 103365704237196) (lf 103365704237196)) (node (lf 990906280989720716) (lf 1130538760359821392) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7584211025) (lf 972885278900027460) (lf 7584211025) (lf 7584211025))) (node (node (lf 1188989884648439812) (lf 1135002774548742190) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 65424767508503) (lf 7896161336625625464904) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 7969741112153366380552) (lf 135804116164807) (lf 135804116164807)) (lf 140204444672183)) (node (node (lf 1220629) (lf 100066161770526) (lf 1220629) (lf 1220629)) (node (lf 16980091061) (lf 16845471756) (lf 16980091061) (lf 16980091061)) (node (lf 193520556769360) (lf 82472901722126) (lf 193520556769360) (lf 193520556769360)) (lf 3293443)) (node (node (lf 10773132750418740527108) (lf 131954281152576) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120453701) (lf 936839992360697894) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 6789149506826970382372) (lf 16577781927) (lf 16577781927)) (lf 3195205))) (node (node (node (lf 1597579) (lf 16107724912) (lf 1597579) (lf 1597579)) (node (lf 1071961176664260750) (lf 1135001672419491884) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192777) (lf 15570526312) (lf 62128917192777) (lf 62128917192777)) (node (lf 9224480056519836713138) (lf 8560262136579375169606) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624270987) (lf 1144021519950659638) (lf 13624270987) (lf 13624270987)) (node (lf 9076653868811560468630) (lf 1135030259721961550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769417) (lf 891787500258377736) (lf 66526963769417) (lf 66526963769417)) (lf 66528440393785)) (node (node (lf 30238650327059) (lf 109962706092076) (lf 30238650327059) (lf 30238650327059)) (node (lf 17114325175) (lf 1071941932995690510) (lf 17114325175) (lf 17114325175)) (node (lf 1876163) (lf 936826795067047950) (lf 1876163) (lf 1876163)) (lf 3211535)) (node (node (lf 30239724199943) (lf 131955086458956) (lf 30239724199943) (lf 30239724199943)) (node (lf 57730333810761) (lf 1130517868027969592) (lf 57730333810761) (lf 57730333810761)) (node (lf 16712016101) (lf 8560181053094384680996) (lf 16712016101) (lf 16712016101)) (lf 3277145))) (node (node (node (lf 11074084997) (lf 864780749256523806) (lf 11074084997) (lf 11074084997)) (node (lf 8929043885775664726162) (lf 963865983540903982) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295916691) (lf 16846340214) (lf 14295916691) (lf 14295916691)) (node (lf 136905641320629) (lf 1071971067906326608) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7527046286980775231620) (lf 1144026466477916236) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1564861) (lf 936833943771676680) (lf 1564861) (lf 1564861)) (node (lf 1117015867454554312) (lf 1098953083654602760) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 136905641238713)) (node (node (lf 7896026205551422750854) (lf 116559910174766) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1613893) (lf 1098963531162615828) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 108861583835156) (lf 7047258149) (lf 7047258149)) (lf 3227941)) (node (node (lf 12416508041) (lf 131955757547606) (lf 12416508041) (lf 12416508041)) (node (lf 114912455598217) (lf 1044942876092203076) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930605) (lf 7674737338654227218470) (lf 68727060930605) (lf 68727060930605)) (lf 3195245))) (node (node (node (lf 4764852231) (lf 963864889196724268) (lf 4764852231) (lf 4764852231)) (node (lf 101716973625493) (lf 9150593965840568942644) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 81372987424776) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618382004) (lf 135255903092846) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1171597) (lf 94568469331996) (lf 1171597) (lf 1171597)) (node (lf 1548349) (lf 882790748511567884) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 828739304498331660) (lf 16980353237) (lf 16980353237)) (lf 139105000128732)) (node (node (lf 1302685) (lf 105565330604086) (lf 1302685) (lf 1302685)) (node (lf 8412634141899923931268) (lf 1130538756467507222) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 9076626829067826954262) (lf 7047274567) (lf 7047274567)) (lf 3408183)) (node (node (lf 11611234443) (lf 8855220867485170778140) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162629) (lf 1130531063107223622) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192058031) (lf 118759604551736) (lf 132507192058031) (lf 132507192058031)) (lf 3219847)))) (node (node (node (node (lf 155659) (lf 13691543628) (lf 155659) (lf 155659)) (node (lf 3154468903) (lf 8265006130714777223212) (lf 3154468903) (lf 3154468903)) (node (lf 61028331806735) (lf 138003205685336) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584161873) (lf 127556503011396) (lf 7584161873) (lf 7584161873))) (node (node (lf 145140366778372) (lf 900827139937992756) (lf 145140366778372) (lf 145140366778372)) (node (lf 93696104730989123407855638) (lf 8855446071655795523656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108004270019068102) (lf 7305739390291907379208) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 140204310421687)) (node (node (lf 99516339626131) (lf 10603839518) (lf 99516339626131) (lf 99516339626131)) (node (lf 9298023808193998979228) (lf 1130494775464869902) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123709823844560) (lf 7305649321597894688782) (lf 123709823844560) (lf 123709823844560)) (lf 3547567)) (node (node (lf 88255274414894044026257412) (lf 112163608428616) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933703852103) (lf 1130531060959739942) (lf 48933703852103) (lf 48933703852103)) (node (lf 108807751488355205487820872) (lf 9076545771971115532324) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3162439))) (node (node (node (lf 1089541) (lf 16913031292) (lf 1089541) (lf 1089541)) (node (lf 7583686701) (lf 9298167914032467279916) (lf 7583686701) (lf 7583686701)) (node (lf 12396716473473078755400) (lf 134150821412972) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 68727329415253) (lf 1044943972449714246) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 42334217805837) (lf 918844288233209928) (lf 42334217805837) (lf 42334217805837)) (node (lf 66524816023607) (lf 9371954912317672259668) (lf 66524816023607) (lf 66524816023607)) (node (lf 119311441764553) (lf 8560226073697495678984) (lf 119311441764553) (lf 119311441764553)) (lf 66528306077785)) (node (node (lf 10256777044239291965446) (lf 117659287601196) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1581121) (lf 16845488142) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 127552879132686) (lf 1892547) (lf 1892547)) (lf 3162391)) (node (node (lf 10847144912192639614982) (lf 14362001486) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455614661) (lf 1071957876786708536) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145161) (lf 108862657576996) (lf 16175145161) (lf 16175145161)) (lf 3490145))) (node (node (node (lf 13221601413) (lf 1008895937332641822) (lf 13221601413) (lf 13221601413)) (node (lf 31339638464533) (lf 9371954891426951331886) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610181) (lf 6051171642093026263048) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104933028069) (lf 134154378182736) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9961593105863866925062) (lf 1117009266760155220) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 2056381) (lf 85221278842888) (lf 2056381) (lf 2056381)) (node (lf 1810587) (lf 134149546344456) (lf 1810587) (lf 1810587)) (lf 1121531563521933496)) (node (node (lf 1269899) (lf 136351119769646) (lf 1269899) (lf 1269899)) (node (lf 97926681115941660810297348) (lf 738675561106538518) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 118757188632596) (lf 7852564549) (lf 7852564549)) (lf 3162407)) (node (node (lf 15637880997) (lf 131956428636256) (lf 15637880997) (lf 15637880997)) (node (lf 128107668971721) (lf 1071964473856475204) (lf 128107668971721) (lf 128107668971721)) (node (lf 1957999) (lf 972868786225610790) (lf 1957999) (lf 1957999)) (lf 3482023))) (node (node (node (lf 9597689991) (lf 1116987276527599660) (lf 9597689991) (lf 9597689991)) (node (lf 134702322458773) (lf 900819986267308086) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 675614718144200712) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2023543)) (node (node (lf 1712271) (lf 109961632350236) (lf 1712271) (lf 1712271)) (node (lf 8389140541) (lf 936833944040112140) (lf 8389140541) (lf 8389140541)) (node (lf 16980353181) (lf 108861046964236) (lf 16980353181) (lf 16980353181)) (lf 1139548161054572732)) (node (node (lf 1843359) (lf 116560447045686) (lf 1843359) (lf 1843359)) (node (lf 47834058006599) (lf 882795697320525860) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927719) (lf 108861718052886) (lf 7449927719) (lf 7449927719)) (lf 3277113)) (node (node (lf 15771984011) (lf 7379481342685233922078) (lf 15771984011) (lf 15771984011)) (node (lf 1495254455284244492) (lf 1130534361642156102) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 1144046262788374758) (lf 135252279214136) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 1597518) (lf 1204357) (lf 1204357)) (node (lf 7449468943) (lf 8855337969871575646252) (lf 7449468943) (lf 7449468943)) (node (lf 53331750412365) (lf 14496784472) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175186128) (lf 134153572876356) (lf 16175186128) (lf 16175186128))) (node (node (lf 13490004101) (lf 1116991674574110772) (lf 13490004101) (lf 13490004101)) (node (lf 135802102669463) (lf 9372062992111659581512) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 7674728314962298044424) (lf 1777753) (lf 1777753)) (lf 9372063017957968363734)) (node (node (lf 117110136283269) (lf 131951999451166) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592287) (lf 891797947900542990) (lf 4362592287) (lf 4362592287)) (node (lf 876647) (lf 8781388847497343172622) (lf 876647) (lf 876647)) (lf 3260681)) (node (node (lf 12148056197) (lf 123158724870216) (lf 12148056197) (lf 12148056197)) (node (lf 48933166964745) (lf 1130534359494672422) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282196226605860044872) (lf 8560118002699601379364) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3342663))) (node (node (node (lf 4630585349) (lf 878297595318222876) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 8264961095818015064110) (lf 1466419) (lf 1466419)) (node (lf 15101206733) (lf 1130537662861443182) (lf 15101206733) (lf 15101206733)) (node (lf 68727597867061) (lf 130855172161606) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13758472331) (lf 1117002669690388552) (lf 13758472331) (lf 13758472331)) (node (lf 12416639157) (lf 9372063005305799114848) (lf 12416639157) (lf 12416639157)) (node (lf 123709622493385) (lf 114358336749576) (lf 123709622493385) (lf 123709622493385)) (lf 13872496543862660726840)) (node (node (lf 118208171532423) (lf 138550008840236) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115624304824) (lf 1130504671472320532) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925283) (lf 7305649324896429572116) (lf 1925283) (lf 1925283)) (lf 3391773)) (node (node (lf 15503581351) (lf 16912449614) (lf 15503581351) (lf 15503581351)) (node (lf 119311039013063) (lf 12349300792) (lf 119311039013063) (lf 119311039013063)) (node (lf 1630363545496281130) (lf 118758262374436) (lf 1630363545496281130) (lf 1630363545496281130)) (lf 3309923))) (node (node (node (lf 7231862348606289805445) (lf 864785697394393132) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 93091568025198314593337380) (lf 7896026217641687826484) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1531287650886656020) (lf 9002650693891923230728) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 136905641205941) (lf 14496399448) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11745222795) (lf 1135030264486920288) (lf 11745222795) (lf 11745222795)) (node (lf 2056383) (lf 16845438984) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 82472767504396) (lf 2056395) (lf 2056395)) (lf 1121530463204868280)) (node (node (lf 10537312397) (lf 109963242962996) (lf 10537312397) (lf 10537312397)) (node (lf 112713432342661) (lf 1130511268676403222) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 6125057705276382412822) (lf 15638241477) (lf 15638241477)) (lf 3309863)) (node (node (lf 127555698213028) (lf 136355548954736) (lf 127555698213028) (lf 127555698213028)) (node (lf 8560226109437932765320) (lf 1107993270875504708) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129856700463) (lf 11140956198) (lf 62129856700463) (lf 62129856700463)) (lf 3162487))) (node (node (node (lf 10134610055) (lf 900815593925050414) (lf 10134610055) (lf 10134610055)) (node (lf 9002839869819446395028) (lf 9150548930943806783542) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 7305649318299359805448) (lf 48934106488855) (lf 48934106488855)) (lf 69826975260727)) (node (node (lf 1712265) (lf 123155772080156) (lf 1712265) (lf 1712265)) (node (lf 4094009373) (lf 1044920335097200652) (lf 4094009373) (lf 4094009373)) (node (lf 794655) (lf 972854492574449676) (lf 794655) (lf 794655)) (lf 1148555360443678910)) (node (node (lf 303139) (lf 136351656640566) (lf 303139) (lf 303139)) (node (lf 98531217821735768159698950) (lf 90170356236324) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040927463) (lf 118757322850326) (lf 16040927463) (lf 16040927463)) (lf 3350935)) (node (node (lf 59926403964941) (lf 8855220876281263800364) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510062301381) (lf 16845946950) (lf 121510062301381) (lf 121510062301381)) (node (lf 1144046262788341934) (lf 9002902928456405270596) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 15033720928) (lf 1204359) (lf 1204359)) (node (lf 131403384938639) (lf 8855355984270085161004) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192783) (lf 1071984265065775208) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986913395) (lf 936857581392625734) (lf 7986913395) (lf 7986913395))) (node (node (lf 2885787659) (lf 900819991971561526) (lf 2885787659) (lf 2885787659)) (node (lf 9076653869361651925158) (lf 8855446073854818779212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769431) (lf 107761266884616) (lf 66526963769431) (lf 66526963769431)) (lf 9372063017957162926262)) (node (node (lf 954862087049461892) (lf 95669054717996) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575599) (lf 1130522263255973902) (lf 12953575599) (lf 12953575599)) (node (lf 106994141370981130044981282) (lf 91268994875406) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195149)) (node (node (lf 125906229502117) (lf 139651399532616) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 16845684774) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016103) (lf 8560172045895129923620) (lf 16712016103) (lf 16712016103)) (lf 3244369))) (node (node (node (lf 2483200005) (lf 1080971123422527516) (lf 2483200005) (lf 2483200005)) (node (lf 12148170899) (lf 8265006131814288850990) (lf 12148170899) (lf 12148170899)) (node (lf 16174948553) (lf 1130538762775740532) (lf 16174948553) (lf 16174948553)) (node (lf 112434528969722038816768052) (lf 972891875969794128) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13758603405) (lf 1144024269602144328) (lf 13758603405) (lf 13758603405)) (node (lf 16711622837) (lf 738675560167014408) (lf 16711622837) (lf 16711622837)) (node (lf 1008925627905638600) (lf 118756383326216) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 136905775456473)) (node (node (lf 963857191810515078) (lf 105564793733166) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1614019) (lf 1130517865612050452) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 101165002326036) (lf 1876069) (lf 1876069)) (lf 3522845)) (node (node (lf 8486322024707295297670) (lf 131955623329876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125705) (lf 936856485035114564) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727060930667) (lf 1098968476817391652) (lf 68727060930667) (lf 68727060930667)) (lf 3260777))) (node (node (node (lf 2617319431) (lf 918841537910636588) (lf 2617319431) (lf 2617319431)) (node (lf 134702322573477) (lf 8855337974269622157364) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510599237829) (lf 7305577260705321746440) (lf 121510599237829) (lf 121510599237829)) (node (lf 139104664330421) (lf 130857453863016) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 96217938911371) (lf 1135043458626453624) (lf 96217938911371) (lf 96217938911371)) (node (lf 1400987) (lf 738675560435449868) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 8560027917512914272268) (lf 15101305037) (lf 15101305037)) (lf 2056427)) (node (node (lf 1302559) (lf 123157382692916) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 1130531059885998102) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 90170020102166) (lf 15369543845) (lf 15369543845)) (lf 3211569)) (node (node (lf 1400875) (lf 139654620758136) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 936857584546742342) (lf 15772262603) (lf 15772262603)) (node (lf 69826438291503) (lf 891813888537444408) (lf 69826438291503) (lf 69826438291503)) (lf 3424633))) (node (node (node (lf 13355901063) (lf 1080959579020197934) (lf 13355901063) (lf 13355901063)) (node (lf 31339772796967) (lf 9150666030031676768320) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415315) (lf 9002749773083725561864) (lf 135804250415315) (lf 135804250415315)) (lf 140204444672243)) (node (node (lf 10134659219) (lf 139648446742556) (lf 10134659219) (lf 10134659219)) (node (lf 12953559213) (lf 1098963530625744908) (lf 12953559213) (lf 12953559213)) (node (lf 1040463) (lf 1098955282677858316) (lf 1040463) (lf 1040463)) (lf 3162371)) (node (node (lf 1368227) (lf 12885540928) (lf 1368227) (lf 1368227)) (node (lf 1035937878814244998) (lf 1130504672680280102) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577847527) (lf 10067214358) (lf 16577847527) (lf 16577847527)) (lf 3506497)) (node (node (lf 59926403915789) (lf 8264952087519248678956) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117504253868195217548) (lf 114359612047440) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856946257) (lf 8781587035567761784900) (lf 62129856946257) (lf 62129856946257)) (lf 10603749406))))) (node (node (node (node (node (lf 90119) (lf 12886237248) (lf 90119) (lf 90119)) (node (lf 846771849111306380) (lf 7527091331768779194412) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028331806791) (lf 13959913552) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129722695761) (lf 9002983993249698086980) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1188989884648439812) (lf 1135014320159031342) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 65424633159703) (lf 9150548940839411433544) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 747672312182259720) (lf 118211661586583) (lf 118211661586583)) (lf 136905775440087)) (node (node (lf 29139004465157) (lf 105563719991326) (lf 29139004465157) (lf 29139004465157)) (node (lf 12684992669) (lf 1130485979371716622) (lf 12684992669) (lf 12684992669)) (node (lf 15101305049) (lf 6125057700878335901710) (lf 15101305049) (lf 15101305049)) (lf 3350935)) (node (node (lf 10773348927599370608674) (lf 136352327729216) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 48933166964805) (lf 1130517866820010022) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 7305658340891777351716) (lf 15503777959) (lf 15503777959)) (lf 3227973))) (node (node (node (lf 1335443) (lf 16644333688) (lf 1335443) (lf 1335443)) (node (lf 1071961176664227982) (lf 9298113870836938735660) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12396716465226540220488) (lf 16846225512) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2007157) (lf 972886378411655238) (lf 2007157) (lf 2007157))) (node (node (lf 7453250302387237781643) (lf 900827140743299136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1515577) (lf 1144037459110920270) (lf 1515577) (lf 1515577)) (node (lf 12691900407449987498068) (lf 9002902895471056437256) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 66528440295513)) (node (node (lf 47832447049751) (lf 112161729380396) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226783) (lf 1130534357884059662) (lf 12819226783) (lf 12819226783)) (node (lf 1876131) (lf 114358739402766) (lf 1876131) (lf 1876131)) (lf 3244303)) (node (node (lf 10846928735012479320070) (lf 136353133035596) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852041) (lf 1130522266074546232) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241481) (lf 891802893421166628) (lf 15638241481) (lf 15638241481)) (lf 3342681))) (node (node (node (lf 13221568645) (lf 900827138461597726) (lf 13221568645) (lf 13221568645)) (node (lf 1482805) (lf 1008901980485697582) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 6051162634893771505672) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576213) (lf 1098992666073202768) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1171471) (lf 116561319460942) (lf 1171471) (lf 1171471)) (node (lf 1548467) (lf 1130517864806744072) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 9127690248) (lf 1810643) (lf 1810643)) (lf 136905641107641)) (node (node (lf 1286299) (lf 117659421818926) (lf 1286299) (lf 1286299)) (node (lf 46734412161093) (lf 1130537656821645332) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 936830093601931284) (lf 7852630117) (lf 7852630117)) (lf 3260709)) (node (node (lf 15637880999) (lf 136353804124246) (lf 15637880999) (lf 15637880999)) (node (lf 128107668906181) (lf 1130531062973005892) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722466349) (lf 108862791794726) (lf 62129722466349) (lf 62129722466349)) (lf 3244397))) (node (node (node (lf 2617434119) (lf 1008900885470511148) (lf 2617434119) (lf 2617434119)) (node (lf 134702591025317) (lf 9298167918430513791028) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 6124994647185017716744) (lf 134704470204565) (lf 134704470204565)) (lf 9150688575524852891828)) (node (node (lf 14026924173) (lf 95667980976156) (lf 14026924173) (lf 14026924173)) (node (lf 4362575925) (lf 1130511268005314572) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 101164465455116) (lf 14832803997) (lf 14832803997)) (lf 139105000128700)) (node (node (lf 12953313437) (lf 109963377180726) (lf 12953313437) (lf 12953313437)) (node (lf 8412670170696942895236) (lf 10403102742) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 101165136543766) (lf 7047274535) (lf 7047274535)) (lf 3424567)) (node (node (lf 15772000427) (lf 864776895597117468) (lf 15772000427) (lf 15772000427)) (node (lf 44535388872717) (lf 108862053908550) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735727) (lf 12348915768) (lf 140203907735727) (lf 140203907735727)) (lf 3375485)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13691805772) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154468879) (lf 9298023798844391161900) (lf 3154468879) (lf 3154468879)) (node (lf 61028197523471) (lf 1130534362850115672) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192074449) (lf 1098986069003436100) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1122439) (lf 954862087988478004) (lf 1122439) (lf 1122439)) (node (lf 93696104730988573316399126) (lf 9371954905720602493000) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 972895731106496662) (lf 828737105475076104) (lf 972895731106496662) (lf 972895731106496662)) (lf 140204310323415)) (node (node (lf 117110136283283) (lf 116558836432926) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564735) (lf 1130504671069667342) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 7969732108252646506510) (lf 843877) (lf 843877)) (lf 3178761)) (node (node (lf 12148121765) (lf 13422411848) (lf 12148121765) (lf 12148121765)) (node (lf 57729796874311) (lf 91269867864102) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196226605860044900) (lf 91270471270436) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3211591))) (node (node (node (lf 872488965) (lf 17046986878) (lf 872488965) (lf 872488965)) (node (lf 7583834159) (lf 9150666019036560490540) (lf 7583834159) (lf 7583834159)) (node (lf 123709085556937) (lf 138005084799084) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329415221) (lf 127556637229126) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9887797121270128132100) (lf 109964249645128) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 66524816023605) (lf 9371954913417183887446) (lf 66524816023605) (lf 66524816023605)) (node (lf 136903762043093) (lf 936823496532164616) (lf 136903762043093) (lf 136903762043093)) (lf 66528306077753)) (node (node (lf 100615985488019) (lf 123156845821996) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575929) (lf 1130485979774369812) (lf 4362575929) (lf 4362575929)) (node (lf 1892515) (lf 9530343438) (lf 1892515) (lf 1892515)) (lf 3277079)) (node (node (lf 88859811120685952352403462) (lf 15033172046) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502125765) (lf 1130534360702631992) (lf 119310502125765) (lf 119310502125765)) (node (lf 16712016073) (lf 114360215797796) (lf 16712016073) (lf 16712016073)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 783720904101576748) (lf 11074183301) (lf 11074183301)) (node (lf 64325255864357) (lf 9150666020136072118318) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972254741) (lf 6124958618387998687240) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104933028053) (lf 135253889826896) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9961593105864873598982) (lf 1135023665269669972) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1564851) (lf 137997836976136) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 135249057988616) (lf 1728715) (lf 1728715)) (lf 1121531563521802424)) (node (node (lf 1286173) (lf 138550143057966) (lf 1286173) (lf 1286173)) (node (lf 97926681115943859833552900) (lf 1130494776001740822) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 1044916484659019796) (lf 7852564517) (lf 7852564517)) (lf 3211559)) (node (node (lf 15637717129) (lf 136354475212896) (lf 15637717129) (lf 15637717129)) (node (lf 128107668906121) (lf 1130534361507938372) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826572574827) (lf 118758396592166) (lf 69826572574827) (lf 69826572574827)) (lf 3195253))) (node (node (node (lf 10134560903) (lf 1144008874291871788) (lf 10134560903) (lf 10134560903)) (node (lf 6936804533563976614036) (lf 7896107283534492270646) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 82472499068936) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 69827109511255)) (node (node (lf 1155209) (lf 112160655638556) (lf 1155209) (lf 1155209)) (node (lf 4094074925) (lf 1130517865075179532) (lf 4094074925) (lf 4094074925)) (node (lf 794711) (lf 7969930265536739541004) (lf 794711) (lf 794711)) (lf 2089087)) (node (node (lf 1843357) (lf 117659958689846) (lf 1843357) (lf 1843357)) (node (lf 98531217821735768226848834) (lf 891802896575283236) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986798663) (lf 936831193113559062) (lf 7986798663) (lf 7986798663)) (lf 3359035)) (node (node (lf 8633859947400709554314) (lf 6641611587432091074604) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082885) (lf 1130537660177088582) (lf 114912724082885) (lf 114912724082885)) (node (lf 9372026984762366017710) (lf 7674737355146901635140) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 14228414548) (lf 1335429) (lf 1335429)) (node (lf 61026049777679) (lf 9371846803936382615596) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843434573) (lf 16846094424) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507124957392) (lf 135253084520516) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1646729) (lf 1116999922052169780) (lf 1646729) (lf 1646729)) (node (lf 135801968418967) (lf 9372081006510169096264) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348821) (lf 8560172030501967134728) (lf 53332287348821) (lf 53332287348821)) (lf 9372063017957968363702)) (node (node (lf 810733704834072708) (lf 136350046027806) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8523358271) (lf 1130512367651176462) (lf 8523358271) (lf 8523358271)) (node (lf 942183) (lf 9002749776382260445198) (lf 942183) (lf 942183)) (lf 3293449)) (node (node (lf 15369412773) (lf 131954818023496) (lf 15369412773) (lf 15369412773)) (node (lf 57729259986953) (lf 1130537658029604902) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196226605860028488) (lf 828752498637864996) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3457357))) (node (node (node (lf 1409392645) (lf 900827138327379996) (lf 1409392645) (lf 1409392645)) (node (lf 3691421747) (lf 8855256906177794457646) (lf 3691421747) (lf 3691421747)) (node (lf 16174948557) (lf 1130538762373087342) (lf 16174948557) (lf 16174948557)) (node (lf 66528305913909) (lf 134153707094086) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11610988677) (lf 1117002671837872200) (lf 11610988677) (lf 11610988677)) (node (lf 136901614297269) (lf 9372063014101892137072) (lf 136901614297269) (lf 136901614297269)) (node (lf 136904298930389) (lf 8560262102494514708488) (lf 136904298930389) (lf 136904298930389)) (lf 136905775554793)) (node (node (lf 118209782210711) (lf 139649520484396) (lf 118209782210711) (lf 118209782210711)) (node (lf 1597507) (lf 882790749048438804) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 8560027921910960783380) (lf 1990851) (lf 1990851)) (lf 3440925)) (node (node (lf 12282290311) (lf 17046683726) (lf 12282290311) (lf 12282290311)) (node (lf 128107132035271) (lf 16845832248) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943819) (lf 1044925280752042020) (lf 16040943819) (lf 16040943819)) (lf 3178857))) (node (node (node (lf 1105927) (lf 900814494413422636) (lf 1105927) (lf 1105927)) (node (lf 93091568025198314593337364) (lf 9150404814656219037748) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1531287650685190164) (lf 78074452492296) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 136905641074869) (lf 130856380121176) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10671480967) (lf 1117024657037197347) (lf 10671480967) (lf 10671480967)) (node (lf 1466539) (lf 698136016963354636) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 6789140486433576091660) (lf 1663131) (lf 1663131)) (lf 2072827)) (node (node (lf 14832345229) (lf 112162266251316) (lf 14832345229) (lf 14832345229)) (node (lf 125908377215173) (lf 1130512368188047382) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 7305649325995941199894) (lf 15638241445) (lf 15638241445)) (lf 3326247)) (node (node (lf 127554490237064) (lf 138554572243056) (lf 127554490237064) (lf 127554490237064)) (node (lf 8560262138234951729288) (lf 1130538759554515012) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 69826438324303) (lf 130853024677926) (lf 69826438324303) (lf 69826438324303)) (lf 3252619))) (node (node (node (lf 11208351879) (lf 900827139535339566) (lf 11208351879) (lf 11208351879)) (node (lf 9002857884217955877012) (lf 9298122883533751631926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254295) (lf 7969732104954111623176) (lf 65426915254295) (lf 65426915254295)) (lf 69826975162423)) (node (node (lf 114358739894408) (lf 131951865233436) (lf 114358739894408) (lf 114358739894408)) (node (lf 8389107757) (lf 85221547278348) (lf 8389107757) (lf 8389107757)) (node (lf 712783) (lf 118756651761676) (lf 712783) (lf 712783)) (lf 140204511772862)) (node (node (lf 319523) (lf 138550679928886) (lf 319523) (lf 319523)) (node (lf 127008023060679) (lf 1071946881670430756) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 1044917584170647574) (lf 16577798375) (lf 16577798375)) (lf 3375425)) (node (node (lf 3020201997) (lf 7379508371979579588652) (lf 3020201997) (lf 3020201997)) (node (lf 114912724033677) (lf 1130522267685158992) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144045712696983726) (lf 108864805060676) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 10940022812)))) (node (node (node (node (lf 1335431) (lf 15033172035) (lf 1335431) (lf 1335431)) (node (lf 855780147877691534) (lf 9298077842039919706156) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750395977) (lf 1130534363923857512) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577896691) (lf 8781587036667273412678) (lf 16577896691) (lf 16577896691))) (node (node (lf 9597722763) (lf 900827140072210486) (lf 9597722763) (lf 9597722763)) (node (lf 9076653869361651925142) (lf 9298167931624653324364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882121) (lf 7674737322161552801800) (lf 66526426882121) (lf 66526426882121)) (lf 9372058511608756486326)) (node (node (lf 7822230220957683957892) (lf 98967589650476) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 17114341567) (lf 1044920335231418382) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 101164599672846) (lf 1892581) (lf 1892581)) (lf 3244301)) (node (node (lf 125906229436549) (lf 13690847308) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745221) (lf 882806692436803640) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257865) (lf 882795694166409252) (lf 15638257865) (lf 15638257865)) (lf 3293521))) (node (node (node (lf 4630683653) (lf 774708756708950046) (lf 4630683653) (lf 4630683653)) (node (lf 16308936883) (lf 900815588220796974) (lf 16308936883) (lf 16308936883)) (node (lf 16175079633) (lf 16375832692) (lf 16175079633) (lf 16175079633)) (node (lf 112434676557187076642734132) (lf 118761215164496) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 13758734477) (lf 954875282128011340) (lf 13758734477) (lf 13758734477)) (node (lf 1116998273120780468) (lf 1130493675550572552) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1117015867454570708) (lf 1044909887589253128) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 136905775456441)) (node (node (lf 963870386419851410) (lf 109962840309806) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1630403) (lf 1044920335634071572) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 7674728321559367811092) (lf 7315726437) (lf 7315726437)) (lf 3359007)) (node (node (lf 12416508069) (lf 136353669906516) (lf 12416508069) (lf 12416508069)) (node (lf 128106595147913) (lf 1130517868833275972) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478765) (lf 101166210285606) (lf 68726792478765) (lf 68726792478765)) (lf 3309929))) (node (node (node (lf 4764803079) (lf 94568939372588) (lf 4764803079) (lf 4764803079)) (node (lf 103916265447589) (lf 9150485879449511854132) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771141) (lf 7674512142180183867400) (lf 134704738771141) (lf 134704738771141)) (node (lf 134705544077493) (lf 135255500439656) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 96217938911367) (lf 1144052854756982908) (lf 96217938911367) (lf 96217938911367)) (node (lf 2056363) (lf 747682759690207244) (lf 2056363) (lf 2056363)) (node (lf 16980386013) (lf 9002749775282748817420) (lf 16980386013) (lf 16980386013)) (lf 2072701)) (node (node (lf 1288063580368977934) (lf 131953475846196) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 125907840311429) (lf 137998776500246) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 7305658333195195957270) (lf 1892455) (lf 1892455)) (lf 3244337)) (node (node (lf 3154485291) (lf 139654889193596) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 1130517868967493702) (lf 13758980235) (lf 13758980235)) (node (lf 140203907735787) (lf 108863999754296) (lf 140203907735787) (lf 140203907735787)) (lf 3449251))) (node (node (node (lf 13356032135) (lf 1080959575597277230) (lf 13356032135) (lf 13356032135)) (node (lf 34638441930791) (lf 9372081002112122585152) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415303) (lf 90169080578056) (lf 135804250415303) (lf 135804250415303)) (lf 136905775538391)) (node (node (lf 12013723795) (lf 94568603549726) (lf 12013723795) (lf 12013723795)) (node (lf 16980123837) (lf 1107970729880502284) (lf 16980123837) (lf 16980123837)) (node (lf 647199) (lf 134149814779916) (lf 647199) (lf 647199)) (lf 3187075)) (node (node (lf 1400995) (lf 116561118134336) (lf 1400995) (lf 1400995)) (node (lf 8486466154191170060422) (lf 882796796832153638) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 130851950936086) (lf 16040911047) (lf 16040911047)) (lf 3522881)) (node (node (lf 846771849111306380) (lf 8855247897879028072492) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 936861435992506508) (lf 138002668814416) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584211053) (lf 9002947964452679057476) (lf 7584211053) (lf 7584211053)) (lf 11544059948))))) (node (node (node (node (node (lf 155655) (lf 13423108168) (lf 155655) (lf 155655)) (node (lf 103365704188044) (lf 7896026213243641315372) (lf 103365704188044) (lf 103365704188044)) (node (lf 44535523106831) (lf 16846028880) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194665) (lf 118760409858116) (lf 7584194665) (lf 7584194665))) (node (node (lf 1188989884648439812) (lf 819754099167117364) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 93694038668630720082395158) (lf 9298122893429356281928) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164759) (lf 9002758780282980319240) (lf 135804116164759) (lf 135804116164759)) (lf 136905775308983)) (node (node (lf 46732801187861) (lf 109961766567966) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091053) (lf 738675560569667598) (lf 16980091053) (lf 16980091053)) (node (lf 15101305041) (lf 6789140487533087719438) (lf 15101305041) (lf 15101305041)) (lf 3449251)) (node (node (lf 10773348923200854310916) (lf 138551351017536) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259987013) (lf 1130522264866586662) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 7969741127546529169444) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293509))) (node (node (node (lf 1597587) (lf 16644595832) (lf 1597587) (lf 1597587)) (node (lf 8781505959233624260750) (lf 8855446056262632734764) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716473473078771788) (lf 130852286480492) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 68727597867123) (lf 9002983994349209714758) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1155085) (lf 1008911880586788928) (lf 1155085) (lf 1155085)) (node (lf 35737953558581) (lf 9150593983432754987092) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691900403601495457864) (lf 108860778528776) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 66528440295481)) (node (node (lf 10256777044239291965458) (lf 11543363628) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 17114325167) (lf 1130538755930636302) (lf 17114325167) (lf 17114325167)) (node (lf 1925351) (lf 972855592086077454) (lf 1925351) (lf 1925351)) (lf 3195157)) (node (node (lf 10847144912193109418018) (lf 139651667968076) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729796874249) (lf 1130531062167699512) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803273) (lf 9002902910864219226148) (lf 136905372803273) (lf 136905372803273)) (lf 3318163))) (node (node (node (lf 10000375941) (lf 89620801503262) (lf 10000375941) (lf 10000375941)) (node (lf 64325255864371) (lf 1116988373153202222) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430134419) (lf 630578721870413832) (lf 14430134419) (lf 14430134419)) (node (lf 139104664576181) (lf 13959528528) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 43433863667727) (lf 138551552344142) (lf 43433863667727) (lf 43433863667727)) (node (lf 1548459) (lf 1130522262853320712) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 9003083039456151584776) (lf 1810635) (lf 1810635)) (lf 136904835801273)) (node (node (lf 1302683) (lf 123156980039726) (lf 1302683) (lf 1302683)) (node (lf 97926681115943860034904130) (lf 1130538756333289492) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693637) (lf 114359142055956) (lf 7315693637) (lf 7315693637)) (lf 3309861)) (node (node (lf 15637733513) (lf 138552827412566) (lf 15637733513) (lf 15637733513)) (node (lf 119310502109321) (lf 107762542280772) (lf 119310502109321) (lf 119310502109321)) (node (lf 68726792233005) (lf 936839989206581286) (lf 68726792233005) (lf 68726792233005)) (lf 3309933))) (node (node (node (lf 4764917767) (lf 1080958479508570156) (lf 4764917767) (lf 4764917767)) (node (lf 134702591025301) (lf 9371954894725486215220) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406084) (lf 7305586267904576503816) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9298262528114529304756)) (node (node (lf 1171593) (lf 100066027552796) (lf 1171593) (lf 1171593)) (node (lf 4362575917) (lf 891797947766325260) (lf 4362575917) (lf 4362575917)) (node (lf 16980353229) (lf 107761535320076) (lf 16980353229) (lf 16980353229)) (lf 1139548161054572732)) (node (node (lf 15100797085) (lf 112162400469046) (lf 15100797085) (lf 15100797085)) (node (lf 8412670172895966150788) (lf 16845553686) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986864231) (lf 7674728322658879438870) (lf 7986864231) (lf 7986864231)) (lf 3178809)) (node (node (lf 11745452171) (lf 9298023790048298139676) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162573) (lf 138001997725766) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773485231) (lf 130854232637496) (lf 140203773485231) (lf 140203773485231)) (lf 3391869)))) (node (node (node (node (lf 1106053) (lf 1335374) (lf 1106053) (lf 1106053)) (node (lf 3154436111) (lf 7527172396562072010796) (lf 3154436111) (lf 3154436111)) (node (lf 1712209) (lf 1130537661385048152) (lf 1712209) (lf 1712209)) (node (lf 16175186152) (lf 13154222148) (lf 16175186152) (lf 16175186152))) (node (node (lf 13490004103) (lf 954870335466537012) (lf 13490004103) (lf 13490004103)) (node (lf 101717107859607) (lf 9150666034429723279432) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108004270019068054) (lf 101164197019656) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 140204310323383)) (node (node (lf 99516339626117) (lf 117658348077086) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362592311) (lf 882790748645785614) (lf 4362592311) (lf 4362592311)) (node (lf 942181) (lf 8560027918612425900046) (lf 942181) (lf 942181)) (lf 3211529)) (node (node (lf 11611185285) (lf 116561655005256) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453641) (lf 137999850242086) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282160193960349040712) (lf 7305739405685070168100) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3227975))) (node (node (node (lf 1409359877) (lf 774708756574732316) (lf 1409359877) (lf 1409359877)) (node (lf 7583834157) (lf 7379517380278345973806) (lf 7583834157) (lf 7583834157)) (node (lf 14027432137) (lf 1269868) (lf 14027432137) (lf 14027432137)) (node (lf 64329148440629) (lf 1098987168515063878) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 9887797121271134789636) (lf 954873085252239432) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1405189058262908980) (lf 9298240000213807661152) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 123709622509769) (lf 8781587002582412951560) (lf 123709622509769) (lf 123709622509769)) (lf 66527500640313)) (node (node (lf 118208171532435) (lf 131952938975276) (lf 118208171532435) (lf 118208171532435)) (node (lf 1441187619047702584) (lf 747682760227078164) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 135249460641806) (lf 1990891) (lf 1990891)) (lf 3326231)) (node (node (lf 12282355879) (lf 16107044942) (lf 12282355879) (lf 12282355879)) (node (lf 128106595147973) (lf 1130537659237564472) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579048063176) (lf 8560262117887677497380) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162467))) (node (node (node (lf 13221666949) (lf 878297596391964716) (lf 13221666949) (lf 13221666949)) (node (lf 64325255864341) (lf 9298239972726016966702) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610133) (lf 7969633025762309292040) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104933028021) (lf 1044953868054364248) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 81605370723245044522893318) (lf 1117010368419266646) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1564843) (lf 1071941932593037320) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 6051171644292049518604) (lf 2056403) (lf 2056403)) (lf 9187586568371679461560)) (node (node (lf 156134677913620) (lf 100067638165556) (lf 156134677913620) (lf 156134677913620)) (node (lf 117111747322053) (lf 1130504671606538262) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 1098959680724369428) (lf 6778560549) (lf 6778560549)) (lf 3227943)) (node (node (lf 15637880969) (lf 138553498501216) (lf 15637880969) (lf 15637880969)) (node (lf 8560262142083443769540) (lf 1098986071620747332) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 69826572574799) (lf 1044926380263669798) (lf 69826572574799) (lf 69826572574799)) (lf 3277173))) (node (node (node (lf 11208302727) (lf 819750800632234030) (lf 11208302727) (lf 11208302727)) (node (lf 9002857885867424759972) (lf 9371846809433940754486) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 6125057697579801018376) (lf 1761367) (lf 1761367)) (lf 69827109511223)) (node (node (lf 14026907785) (lf 10469621788) (lf 14026907785) (lf 14026907785)) (node (lf 4094074909) (lf 972862741059141644) (lf 4094074909) (lf 4094074909)) (node (lf 794703) (lf 936825695555420172) (lf 794703) (lf 794703)) (lf 1720444884563640382)) (node (node (lf 1843393) (lf 123157516910646) (lf 1843393) (lf 1843393)) (node (lf 98531217785703672605851654) (lf 1130512369127571492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798631) (lf 114359276273686) (lf 7986798631) (lf 7986798631)) (lf 3391803)) (node (node (lf 1417261) (lf 7527055302971760164908) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1130538759688732742) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080995317913796782) (lf 8560181070686570725444) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 14228676692) (lf 1597573) (lf 1597573)) (node (lf 131403384971431) (lf 7822338316140471222316) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750412361) (lf 127553751580776) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175136976) (lf 7969930297422576746566) (lf 16175136976) (lf 16175136976))) (node (node (lf 1138699) (lf 1135006073083625524) (lf 1138699) (lf 1138699)) (node (lf 135801968320663) (lf 1008918473160114252) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882133) (lf 882780301003620360) (lf 66526426882133) (lf 66526426882133)) (lf 9372063017957968232630)) (node (node (lf 954848892909928580) (lf 138549069316126) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4228309039) (lf 936833944174329870) (lf 4228309039) (lf 4228309039)) (node (lf 843843) (lf 9076536752677232869390) (lf 843843) (lf 843843)) (lf 3326217)) (node (node (lf 15369281669) (lf 136352864600136) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852101) (lf 1130538757541249062) (lf 48933703852101) (lf 48933703852101)) (node (lf 132506789404873) (lf 101166076067876) (lf 132506789404873) (lf 132506789404873)) (lf 3178833))) (node (node (node (lf 2483134469) (lf 918841536836894748) (lf 2483134469) (lf 2483134469)) (node (lf 3691405331) (lf 9150404811357684154414) (lf 3691405331) (lf 3691405331)) (node (lf 132506252353737) (lf 15973179502) (lf 132506252353737) (lf 132506252353737)) (node (lf 68727329169461) (lf 135253218738246) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13758472325) (lf 1135017070347386952) (lf 13758472325) (lf 13758472325)) (node (lf 16711622839) (lf 698134917183275016) (lf 16711622839) (lf 16711622839)) (node (lf 136903762026697) (lf 972852293551194120) (lf 136903762026697) (lf 136903762026697)) (lf 136905775554777)) (node (node (lf 118209782145159) (lf 98967723868206) (lf 118209782145159) (lf 118209782145159)) (node (lf 565315) (lf 1130511268542185492) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 738671709997269012) (lf 1990819) (lf 1990819)) (lf 3473693)) (node (node (lf 15503515783) (lf 117661971955796) (lf 15503515783) (lf 15503515783)) (node (lf 114912455614601) (lf 891820488761327684) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943787) (lf 9003056033251550101540) (lf 16040943787) (lf 16040943787)) (lf 3211625))) (node (node (node (lf 1006706695) (lf 900827139401121836) (lf 1006706695) (lf 1006706695)) (node (lf 101716973740197) (lf 7896071253637961613364) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307530437) (lf 6051198663690790535176) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664461525) (lf 134154915053656) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11745222791) (lf 1135039060579942512) (lf 11745222791) (lf 11745222791)) (node (lf 1466523) (lf 698139315498287116) (lf 1466523) (lf 1466523)) (node (lf 1126020867216195738) (lf 7305649320498383061004) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 2089211)) (node (node (lf 121506572181645) (lf 12080234548) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111478853765) (lf 1130517865746268182) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 7969732112650693017622) (lf 16443547845) (lf 16443547845)) (lf 3162411)) (node (node (lf 127555698213000) (lf 139654083887216) (lf 127555698213000) (lf 127555698213000)) (node (lf 8560262142083443769480) (lf 13154607172) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 61030076637231) (lf 882806689282687032) (lf 61030076637231) (lf 61030076637231)) (lf 3277175))) (node (node (node (lf 13355835527) (lf 918841538044854318) (lf 13355835527) (lf 13355835527)) (node (lf 9002857885867424645268) (lf 9150666024534118629430) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 738665112927502344) (lf 65426780905495) (lf 65426780905495)) (lf 69826975031351)) (node (node (lf 1204243) (lf 136349911810076) (lf 1204243) (lf 1204243)) (node (lf 8389107741) (lf 1071941932861472780) (lf 8389107741) (lf 8389107741)) (node (lf 1040471) (lf 1044912086612508684) (lf 1040471) (lf 1040471)) (lf 140204511707326)) (node (node (lf 352291) (lf 109964048269376) (lf 352291) (lf 352291)) (node (lf 1035945575462789314) (lf 11007123492) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257863) (lf 127553416003606) (lf 15638257863) (lf 15638257863)) (lf 3408193)) (node (node (lf 7315234853) (lf 7527082324569524437036) (lf 7315234853) (lf 7315234853)) (node (lf 121509793800333) (lf 1044949473161969744) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 8560226106682844512324) (lf 1974385) (lf 1974385)) (lf 13087506460)))) (node (node (node (node (lf 1597575) (lf 15033983072) (lf 1597575) (lf 1597575)) (node (lf 1071961176664260774) (lf 1008900880974069804) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843418185) (lf 1130537662458789992) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577880275) (lf 9002947965552190685254) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624254603) (lf 1116999922186387510) (lf 13624254603) (lf 13624254603)) (node (lf 9076626847213796245654) (lf 1008923970718318670) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 7969885227341442498568) (lf 53332287332425) (lf 53332287332425)) (lf 2039929)) (node (node (lf 954862087519248516) (lf 100067101294636) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819292335) (lf 1130531059349127182) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 107761669537806) (lf 1925349) (lf 1925349)) (lf 3293453)) (node (node (lf 8412526040113556504708) (lf 117661435084876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166948361) (lf 1130511270958104632) (lf 48933166948361) (lf 48933166948361)) (node (lf 136905372803301) (lf 107763145932836) (lf 136905372803301) (lf 136905372803301)) (lf 3424597))) (node (node (node (lf 4630814725) (lf 878296495940796446) (lf 4630814725) (lf 4630814725)) (node (lf 12282388627) (lf 8855337970971087274030) (lf 12282388627) (lf 12282388627)) (node (lf 1080987069898653896) (lf 16846323828) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 139104933028083) (lf 1044949470007853136) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 112710479093893) (lf 1080976073842098252) (lf 112710479093893) (lf 112710479093893)) (node (lf 516147) (lf 882790748243132424) (lf 516147) (lf 516147)) (node (lf 1117012018962530504) (lf 127552476479496) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 136905775325369)) (node (node (lf 963870385950048390) (lf 112161863598126) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1663171) (lf 85222084149268) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 107762072190996) (lf 7852597349) (lf 7852597349)) (lf 3178789)) (node (node (lf 11208532105) (lf 139652204838996) (lf 11208532105) (lf 11208532105)) (node (lf 119311039013061) (lf 972885282054144068) (lf 119311039013061) (lf 119311039013061)) (node (lf 62129722662989) (lf 7674728331454972461094) (lf 62129722662989) (lf 62129722662989)) (lf 3342697))) (node (node (node (lf 1543626759) (lf 107213927071788) (lf 1543626759) (lf 1543626759)) (node (lf 103916265447573) (lf 9371846808334429126708) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307415701) (lf 666607518889443336) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298276040563618513108) (lf 15972810860) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 783713206178758790) (lf 1144052856904466556) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056347) (lf 828747552983023628) (lf 2056347) (lf 2056347)) (node (lf 15101304989) (lf 90169349013516) (lf 15101304989) (lf 15101304989)) (lf 208915598835772)) (node (node (lf 10671546511) (lf 136351522422836) (lf 10671546511) (lf 10671546511)) (node (lf 8412670172896167502018) (lf 1130534358420930582) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 7674593214670058078230) (lf 7449944167) (lf 7449944167)) (lf 3309873)) (node (node (lf 90068884478223274941366282) (lf 7527046286976412385308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053954476615417994) (lf 1130522267014070342) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507192090799) (lf 936849884811231288) (lf 132507192090799) (lf 132507192090799)) (lf 3539321))) (node (node (node (lf 1122313) (lf 1080971124630487086) (lf 1122313) (lf 1122313)) (node (lf 31339772698647) (lf 8855355999663247949896) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 7305658325498614562824) (lf 119311441649815) (lf 119311441649815)) (lf 140204444672231)) (node (node (lf 14161207443) (lf 95668115193886) (lf 14161207443) (lf 14161207443)) (node (lf 12685058221) (lf 1130538755796418572) (lf 12685058221) (lf 12685058221)) (node (lf 1040415) (lf 6051198666989325418510) (lf 1040415) (lf 1040415)) (lf 3195139)) (node (node (lf 1466531) (lf 117660629778496) (lf 1466531) (lf 1466531)) (node (lf 1035945575395639430) (lf 1130511269750145062) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 134150485868566) (lf 16040911015) (lf 16040911015)) (lf 3547567)) (node (node (lf 103365704237220) (lf 9297969755648862617644) (lf 103365704237220) (lf 103365704237220)) (node (lf 990906280989769868) (lf 1130534362313244752) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129856913489) (lf 9076734940747651481668) (lf 62129856913489) (lf 62129856913489)) (lf 11678277678))))))
set_option maxRecDepth 524288 in
private def p24918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x163a7e6cf1d01011c5604081f90e2a08c43d3875e877301ec1dc4fcb867a01ec244837c9e9b01947a64fc989c211aa7d9c05b0ade1a8c7d94fc7893e26f23e1c7e30f853f1614086e701111c863f087209f3f07e42a383e91f3d3d2e02e80f91e953f0e78982309f83008406f4f4b850a11dc7a58f8c9f7f117425f47f18aa61fc23e8c7550c761dcc3e84f8b83f20fa405647f188be3e2a3b6c7f10eda0b02396c72d0f921c4a7ccc5771f313ef617f82749f1305d47c44fbb8c3a1a4a7dcc569081a0dba7dbc27f1f190dee19e8577077a0dea7dacf5501953ece044861b1f6319e43ec87549f4301a47d0436586760d927d7c36f1f5b032c392878e9f57147c2f74fa9899a122a7d3c3e903f22492789cf130e951cae3f0872a8a2314442868fa584fe06aa7d1c481052604f27d0cf831ef602260ba80889f3f16c42e44f5381f204a21dcc577067a0ee47a94f7b9ef61e423c1c7830fc61c3c04343f787ee0fc426b4f998aa63e627cec48309ad3b8e19e857507723b8a33dc67b0a713e6e02e8f828fb31dcc3ec47b18fc61ec428d47d38fc21f4a796c0030251022e0ba805b011315bc7964001811200040454f99875e16ba7cbc33700660d2a7cac46f04f204fa7c5c33b1f153e4e0f482e09f2300cc7b74f8f82ea15bc14281aa9f17013c7c54f8d82ea15c40d54f8b878a0d927c4c20f03513e1e10480de9f0b054c0238ef69f070ce42b6847106e11efe3df87549f0309fc356824f0dce3d627bfc00f003e155c22e83649efb11242614f7b8f4e1d4a7bcc53d0b213dde2bd869d0a5e17d27bac5911ee73c0c3da4f71842206a27b7c3370a96112c1a54f07867a0ec47834ebd80fa3af27b6c441091d3dae226834a9ed3155c22e8f089cdb0cec7364f67850a3d623dfc7730f7e16327b2c47313213d8e2b6847706e13d867a1805d1ebf1ef47aec0871eb71e9c38a42a18b0201c41be429f853e0b341504f5982ea3d3a7abc175041e06a40648f558e9e1c963ea87249ea711fc1be4f518026003c09c4f4f8aca01940d54377867a0dda7a6c17501f209fc0d58f4b82523d263a88f478f921cb213bc07706f509ce13b82c504e53d1623e83768283132419186f4827b050400d813c8cd303ec08a46638cd214843314f438ac616427a0c55b033d116622c84d69e7f18743304f3d8aae198279dc90512020a9c4814f39863e0a6279bc0fb02753cd63b987be830f05cc01b81fb030d1a6e07d811a8d2f1a5c294869a9e6705ec0ddc58303751dc6160877f0ee11d963ee87649e631a54349829709193cbe3db87cd8fc61f32796c28103553cae10485ee9e53007429c4f278ae20dbe19c836e9e4b0ce403483709e47016c0348ca49e431d143e7c7c90f9d3c7e0bd857f0a713c762f9870c9e3702143a0c7410fc61c3a78cc7b90ebb1f543ae4f178b1e06a478ac5f30f691e763d3879c9e271f843ac4f119e061e5a787c78b0fc21c32786c3a7071a2b02785c1e104391e7e3ee879e9e130cec1e38f07808a0d9230fc5390db2187c26b4f05878a16ba3edc1731d42062a383c2e9065d1ac63f586b10e0e1f6a1a4c33706913c0e3f0878a9e0305cc0c34eff8ae616ba77ec3370a820e641a44efb8e3a1d0a77cc541073a1642373c2af0e961f843b3465b8cb61b9a77bc0fb022d3bd619486f69de71b5c34886f48c8b195c322853885eb0bd42e386e08dd31b54271864d0dd5047e27386e882330464009811e8e03013c1b046ff801a1c0437f4ef18b6a0f7a1bfc07b06fd3bbe36b867b0de90dfe19e84890b020dfa776c3270de53bae2a9835e9dd318042af85929dcf150c0c34ec3867a3b0a772c3230de53b8e23e837c9dc313841ff4edf84720a6a76ec04f02353b6e76487689db31f843da4ed781f604fa3b5c7c90ed50de619e83789dab0cec0bc805100513b4e22084d69da30ebc7624ecf83c207f2393c7e30e4d2c8e5928b2309ad3b3676487b69d97156c02883628f0f1e9c3c34ec98fc61d021bcc47f07660de2763c3b51d8b15dc75f4ec388fe0ecc1be4749809a09ac08d47058e0a1d22052c14b01491e8e3e487a29d830cf41bc4ebf867a0dea75ec33d1d791be636b81bb0afe160c37c4ebd8b0a0dea75dc17b03753ae607d81389d6f07841114eb589c211a2759c33d06fd3ac619e858506fd3abe0bd858503753ab63c2871d8faa1c72394c7c90e511f163ea87c49d57187432f4ea989ba3a9e1818ea58daa1ba2751c7e30f05002600480010a8e17241a487c50faa1e12750c7870f4e1d1a74fc7610fba1cd274ec1e11cf51bce36b86f29d371e0c3f187b69d3318cc17886de9d2f1d843ee87ea9d2b15d42d74e938a3a1a52748c5290a5e17aa747c51d0a3e17aa746c7090fd93a2e0538e809d1315ec34a4e7785e639da743c63312a53a1615182d5044d3a0e0be817f05c13a060f082029cff1d2c3f087809cfb1b5418386ea85170c3c14547579ce20cba399c7770dfb1fa439941df8dfa1d5c0ef4e7b831a0bfc0fe4e79867e0d0426b4e778b861b8273ac2391ce7078417f82e09ce31f9c3bb4e6f855a254a145c235051539b62ab83648efb1cfc2f9c7e10e9517c62f885270be51c2e385877c8f5f1bf43d7851a9cd7110423547e78fd21f9a39ec7f10e791ce617f81fe8e131c2439c4e6985d2053a733c3db07f139962dc82db09ad) (q (ReplayFast.packedGroup 6 0x83c7da87a69dcf01c478b8fb69aa7354c0308f6b1aa93a162ba86b51f7536a623483fb899a0fea2cac71b0f09164e2ca850d0b25162e3da858a9b3711947364d9980e23b026c8c0711e2d336666b838b19b1360e6c7838b1b21355e6ab838b1aa935661ee80a496df2db45b784d69a6b35641c68d549a130c7c74247038e061d4a3e5c3e506911c961a4850d06dd1bfe0fc8da48813342c1c18d08819b018c7fa878f0e4a083c06640cb80da36b43e58ec10812071c0e78d831a0e363c2b88061041e101c065440980da3b043e58dad0dfe03b420481c31a0e363c214c407131910262148d350812342a6c9c09f07e23bc2667cda31a1636147b18565200e17cc3da858f0a7a369237fc06d1d821f2c6d68daf1ffe364c0e180ed1b3610642038da31b0a335c1cc90070aca02646cc85f31dce3efc3da815b1b4e3e8c29f8ffd1b51032e0d4874f0e4a032c04c80ed19a910a637f8429199e3c44280869f09823f6a788c4291e22333e7aa8d0f0c16333a7aacfef1eaa3dac6678d889e23126c4c84d9b9ffe1bfc1c68fef1b12366c66d44298852343c6858d050c163c4479344299eaa10a43cb85f31e0640246d18f271b1140268038d851fde158c1b7500780c2083c7b0c56503513d567b1860b1b1215c47aa8f611fed401638d8428a00715042c750018afa0df26c9cd93071a363a7ffcd0f071a342a7fec6a10b193fee68783991a113fe62b1860b06de3c4678884289fc734341d18d0e9eab018410781a91eaa03323e5cdad1fc61f2a7fbcf271fcb3dec7c64fe380da3b046d58d3500da3b040e38dab1fde346407681c71fc53cbe1078f2f1f193f8e6c68571041e06a4797c74f0e4a032c04c8cde9b37083c04c85711ead1bfe6858cd70132361410780610dfe032c07d8725027e1d3c13c81a48f9701b476087cb1b56263469ac4071a3134ce1f28efc8f9701b476082a503a61f2c69a8419082e34cc1c684071a1d34ce6d782a51b4634cc1cc8d991ed209cc6d386ad049e366c14b813d1b6f05ac4ad4d9b9b46369c29f8da90d96158430d8f2f097d1f2e6d78f370f9605ac25d84c108c21b2a69ac2a500da3b046d78fe5071a0e0c69a8d9b1ed209cc7f18db69fcb01b47608daf054a368c69983991b323da41398da71fc7093c4ab4f2f8b1a11247974fdb9fde34346c38f6b8ae2083c688cf6b1e4d333e2b185930f6a1ee4781871b06de10940318ccf07ce34427e7c53f0d5a16527e2c5a30d761b0431185388dff342c6c28d3319ae05d41078061006a026406587230e4a1d3c0d281a904f2145c09f80f70dfd3cbe797863a9f6f074c7988dae9f673fd42b8820f1ed53e7e74886929dff3a3c77f4f5781963d540d44daf9eae36841c68dae9ed71e4c3aa81a89ec7182c6d14f6182b609e409e4f5787460e2c6d14f318b0a0df278bc57706f93c162c18f309dcf01847ab4e65872a3d823f4c5651e2d1f8e29e8fce8fc315947f247dd80b63f1237cc17b0df11f5e36d8e648fab0cec7f147cb80f23daa3e4c3911fb51f061408fb28f6717f47cf47ad80b63e22288c0650a211eae19c8f628f4f01a47db479b82e63b9a32dc6d50cb51dfe2a98f04830b05cc0c2418b82e6062a0c1c173030506260b98188868f0cdc1a3434d866e0d32145c2a7051506b60ba81ac834b05d40d2437186720dc20d4c1750351069e0ba81a686e70ce41b9473b8efe1cea3b9c7ad0f551c5e3b987168e071e9c38147918f4e1e4238fc7a70e3d1e563e587948ec31f743b045b38fd216ca160c7e905811dbe3e487d68e371f543cd46fb8fc61c6a006c7e1001916ce3e085b28a371ecc28d42c18ede0b02006c6fb00191c0e381800c9feb15c4034840706dd3fce2be83769f73018c7dc4f8d80d23e32150c33d05413e6e1c98f9a84ef0cf413b4f4182f23d020c3c549030d3c9e0348f269de30cfc778411f8daa047a380c33b0e010de603d83789dd70cec7754ec380f63b0a080c1490201188e36c862283db05f40f646f18dae1bc237ac6d70de91bde36b86f687bf0cfc1ef4159828a05620cfc179033d0d8619d836086cf0cec1b345b98db616e2372c6d50dc91b8e36a86e286fb0cf41be424382fe090a0b0c14702c11bae36a86ea9fe30bdc36f436386760d8a1afc33b06bd3f2e2c08fca9de70c8c7794ef58dae3bd2757c07d1d5d3b2e19d8eca9cfb139c73e4fef80c601a46824fe387ea0d8a7bac2d5059e0a6a1b6c56306723dd41b64f4f8bee17aa3ecc0d10051081e1ce87d8835715940ba8fe30355080610082c7040d3d2603281751ea63d247a74fed8b023afa7f5c0711d7d3fa60388f958afa3afa76cc3bb067a11f4150474b8ac61d2c76c8f429ceb0c7c73a4f6b81f63daa3c5c24502351d563b987548e9705d419c874b0f1606ac7ca83709ed70a5c09f472f8c3611dc142872e9e2f05d410886011e2d1f6601e8ef91d363daa397c1290cf21f643974fe786d6255a7f2c6a701123f8e78a85909fc33dcc2c74fdf87b23afa7a2c5811e893dae19b85411ed53f5e019808688c70ce47eb445988c611621a5c33706953efe3628fbe9fbb05d40d54fa582ea15947d241bb80f205ec14b81ba9fb714fc3558f429fb300bc0434fd788e60dc27b8c1751ee13f562a0855f0c02163a7e9c073027d3ac603e8eb09e6b1c5c79a858e9fa33cd438b4fcf8c0e) (ReplayFast.packedGroup 6 0x1ef48038fa5164203a45fd4b3f86762f1c19e8be5070e16245c6806900722b2c0eb826304ca021459f8c2b0e1e3a8c204507f8292052c0bd802920fe30ba842c33b178e153c01c833d17ca071c565838920f9420e19e8be506762f1c1c3879b10ae1d1c04a8f5b1596420602e8084a0ff132c26a833b080221a426584d5067610040fb885b16020cec1f48bd6a0fb01748124869867a0cec83e81f910b60fa41f38bbb16d62edc0df81c1157e2f0c1ca860710ae10ec434507d95c62b9c56d8547037e070455b8af300660e8402e860720f7158c7f3507995ee2bd429e82c905b6080c0a482d102962b7410f8211109e07dc56d81791daa00a4571833d15ce01a41c387e8909f05240a5884f109a00a283bc1f715b53d760a581491daa2b8c2af817b20ea00a419e8ae7070e06fc2c78ab70f7a00cc02e8f5ca0eb052c0a48ed515c6010c55b83a120e73fbc2c7465b89c60c0c32d5071815605423bcc5ab03aa05e401481970a710a1e1878287065e1d963b28778a0df1b6c2da84d6a0db05f40bd821ca0d704bc0998028a0d3079c111506786760cfc1fc46478c8e196429c50658a52147433240bf817e05626fbcdf719560e2470c430986121baa82ac4eb20a9035e16382c30362035a831c559033d418619382258d021bd2110c225059e088282fc5e520bb0c9c37b505b888e040282cc6b11fe1415e34186f48ddf1744377505586123a92829c64f0dd541460dc8f38a09f1fbc819504d85e218dc36f504b860e3a9281fc307207d411605a9044a09307841938222a08f06341365045816200a2821c18d03a1410626683fe9d2f0bc474b86dea07f137475240d781ae08723d0c73b0f411f7e38587dea07b06ec0eb503b831a09ba81cc0bd0405342e2bd8d0aa06f16041bb4e979d2e095281ac6310dbd40ce3188ff0a06308d43b6502f81b2088a816c5811fd540ae1ef84d69abb11843314c7f835e0872633c07b1d8131966ae8c6700d2019c6324c679aba31fc0328c669abb016402d805d1ab93c3e02d83930ae2021c78783709b23153c7b143bd877a364276dcfb7049a3b6a706c5510aa638326c3c0570101055e07d80471b0d0476023811d028a055c26b502981f63b52813c5710351409678d8f629f833fbc2c9479980ea1e620a1c2790412057c0398fc10285408e305858ea0430ca437a501f80ee3e5280ec15f028510262288408a037156c1df87d4a03309140c44daf805e0e7c6d74ff98ab63fe280bc47f1d65404e2a6825120251e2e2a7878aa02b012407a501383123f6e7ed8746a02326bc20989caa01f012c1b040cd875a0332806c5431ec5402e2ad805106cd40263ae8230a00b158c1ca80310a863f9a800c5b703d93ffe297851f0cc93bc62a1855f0c023bc47b14ffd805a015c0424ffb88fe0eb47984ff980a20d926c4cd8903113fde1d587d49fdf1ef47ad80009fcf3d7c2c74f9f8abe17fc2028f9e9fc7154c1e087d49b37013c6cd47d580961f527d6c5531f593dc62b58f709fc31c340404ed180fa3b427dbc24d1f6d3f6e7ad80809f7701ec76243b58aee0ed27dbc54d03111f2e2a787ca9f6b0f6c2dc4edb9db60aba6c4cd8902113ece0428f1d03510ed61da82769f5b0ebc1b14fa58c160e342c74fa388de14242604f9f9fc20dba7b5c3e1087d3d8e01b81f51e013d663b582b09eab019413f8fdc9e6f11fc6cc4f2f807e0e1c0c48ecd1e853c661188f190b253c4628e8ebe9de33b243db858e9dcf101c7fc4ead80d215c47b84daf889a0d2a6d1c54f1e023a841a5437b80e20dea6c5c0711d89362639487449b0f118408d4d858042046a3c5c03f06960624224878a8807016c7ec43fd87fa131c20147d98ae201a410884051a211e6610d857f1d751c9607d87d91e6d118e0338462884b00e41f284250f321e5c7518f030e49032e04a80ca9b07018c7dc82131f59355e0f485389aab3a6c2c94d53851e04f2699c57b1f3d345e2a38099007207e40568ead0691345628081709a27119c08d4d0f8e420322686c4db0a15342e748869c9a0f13743714d018afa3aca67fc0651f49336e0308fb288530a0c23a896c8543150435781aa8197346415080cb00de3cc46d684291b5533660868100999f14fc35685908f1f00e469940cb9a320a846d68429019510262a5834a8197032c6c88daa8197032c68c40cd88be0d92065cd990542032c6d680cd080e333a066c40900be074c0768cd91322017c23b84731fb603346c48d8b0ac61afc305836f09821e3c2809004819b3fdc09280cc99b3368c6c28cd70aca026468644099aaa101c6a942a19b5a336c1508d0500de3cc40e38ffe8543032c66d8d011b5a33641508d9108121fc467f8f691a2a342c2b881cf1a0e09cc1278fe71e990a867ff8d0f1ff601c415090010aca3da468b8d131a2a0a1435085ff0a7e1efc7ac4cdb99b6071c66d806f1e6236b46d5838d1b7134d6022855306c5336e6c68cdb039e365c6d68d991b56101c0658d5b00be09fc6d580ed1e5d336e6cc8dad1aae360c6d680cb1a6a017c0768cdb013234342038daa9b0715942b88da29aaf36141c68d8899b7336c1c68cd69a1b083c7ab4cd99b5a355c66c8fe31a1a36441c58d0a9aaf01bc79881c71b5d33666d68cd91b32073c6d74cd99b5a032c7738d571b06017c0768cd9013236ac1c584071b0e))) (q (ReplayFast.packedGroup 6 0xf0e01584d5099613444318b750bfa1864118875f1eb60004040838100ba1f5a063c0a905920b6c10183c310c616fc2fe88330ad22aec063883116d1031e1e188330ad2031c55d82c905b6080c05485bf0bfa218c015814b028e186475d855f10a21c443ae87c70bb52146431802b09aa132c2688d8701022c1c02e8b6f076a0ffc6d683e71249157e01585fd157618640ec8b71051e2d2c02c80810abe14f42fe84d5099613443888f5b0eba1ef43e3858f160e0e041ca87d784ee2dba30cc55d0b0a15e45b68b7100ba14f41ca8fe68bb7037c5834569818e0b2416d820301520f0c2df88630bfa061c3a1875d0f8e052c0a380df1651031e41982c905b6080c05483c30b7e218c26584d509a21f5c0158adb156e1524780873f0be6031c56e82d780b63dc2063c5b10bfa2b6c2a4802b1e021d0c3e285c91d921edc3a38f5b0e7e1cac0b98015002e0b2416b885515e615e40e28ebb15be176c5718779066e031c3d786190a7215442d08afb04de09344fe40c78ad22b9c1da80c68bb72b7c56d8173002a005c16482d7009e154c56b826d0a72092c30c885113da1ebc2b385db15fa1a2c50048558abe163c1c083a1072a0ea45718ae715de013c7fd8f311d5e2b5c56c846f04f2213e02c8f529067024405447c7842608c22dfc86316ea2bdc01581870e8e3d6c2df8045159e135426584d10296051c6c380df164516fe57b84d5099610045e583e912490f0e16482db040613540a484cb02963b5420083c317963e9c57b43c3899613540a581491daa100405482c905b6080c2fe804d0086052c0a48ed50056064c1e181f90b7e2afc3e38b7d106308442b5805b04623c4c0d447c78296052476a81bd03822f0c2af87c7105f3fbc3f147c785a20b5c1c08395074e0ea45db8bbb177e3abc79885851d8611f414e45bf83f205141f485470f6627bc4ef89f70f8e08443c38349069a041c5978ab903820e8459e43c38bfa010c0a581491daa00ac5718ab70a8e0f0c56e81c115e6157c83a43c38296051c108856b00b606a43a98f5b01be031e6c38ad481530b2416d820309aa052416884cb0296031c054817903023b540148401067a0f0c2df81f910d22bdc5718ae715ba41e410f85fd04222bcc43f81cd0b562adc1c488748b7f0cf426584d508020b6c0a282d115ea309c5e38be50b7e087c5c6821110ee02ac41945bf8ad200e40df81c11596305c1c4805d010a18047e8900287870b2416d82030152052c0a484cb09aa3b5420080c705a220bc1e18af5184e2f1c1f28bfb0b7e213c07582228b7f084c0758b2087870b2416d8203099613540a5814901523b5420081790052060406382d110d2087c2df40a9818e0b2416d820302920b440a583c310c620bc4428223043e05ec014833b10aa218c0a2883115ea2dcc054885e910b218c0a4814b109e22142df8c2716e6084401b8b8d02f600a442fd083210a305a2dfc84f0296051c06f81490296217c0bd8029067616fa442c84f0296051c57b821301be2b52431c86320ee2bd21e1c0c705920b6c10184d502920b44265814b08020cec014817b043e216442f884f10c60f0c57a486383ea07e45b9485f90be084c1078b9090bf135426584d11612084459148598296051c06f43c395ba2b5456d820f03ee213a063c3c305920b6c101907f09aa0524265814b018e07dc0fc8adb02f23b54014840115c60cf457388590ef22bac3048383117e22ac42ec09510b716ac1e9485983f20cf4573814b029207dc56d8ed515c6132c26a840115ba0b6c168885b043a2b5442c820f0b8e21da42dc0690ae203a455b803307120f0242ccadd05b60b2416884cb043a2b541078ea511090f060a5814701be08247d940c785920b6c101907f07860f0426584d50802031c417885581d61de241fc313065d20be0a4814b10b2216c01447798ef20f9c1f18ae28ef32bac1f48bba818f0b6c0a482d10296051c10e884f0b7e00a442e883d018e21622dfc14710be216c41f80c7818e2c3c1f48ad487830f0c16482db040641fc26a81490996052c19d8ed5005214b442e885507820ffc42c9089012a0e040a2882f0a6614b429b814902961de443385bf082a2bac5618dad17b602a483e485585920b6c101814b02920cec014852520fe1354265836307fe052c0a4833b0052051c41e885d1daa0b4442a81d501d241b442780c716512156299852d05b60b4430685ef01d608721e1c2c905b6080c83f84d502920b44265814b15ea2e3459f802902f21494296853316e607d48438bc721122f9442e83c306c621541ff836b1856218c3a68ec9201a305c30685af044a17aa1e1c17905920b6c10184d50996422c42c83ff07830f041e181d4a11714cc296853702f205240a5809503aa1de41e08867082a2fea844cebf07620ebc0ea508785920b6c1018b8d02f22dcc57a81f50a5a135426583431b22100439f88590be60f945fd8c2b17ca3afc7638f87812a0752615c14b028e15c40348c2a967f0b2416d820320fe2e3457a814b028e0cec19e8bc717ca00e42b88069167e2dcc0fa854f1e023e1c39f4b3f971a0cf45f280690ae20cec5e380390a46052c0a3819f167e305c0e68acb071202143868f878be630ae7c481a91f0e2c8259fcb8d067a2f94034857106762f1c1c38541167e30ac3c8836f09ea0dc2615c5710ea6) (q (ReplayFast.packedGroup 6 0xb8474181e50a712df617f8b7c971b01e437c4b89804204fa5c1c0a103d92df60ff8b7584ae0b825b9c3290de52dc6088815896df17a429c4b6d8d1614e25b5c1e51f692da6187875696a30c841704b4b8b821b825a1c03b202510961c18424959f00ec5674abb8ae22aea50dc38d1435048e030812290ef016c43b485f8aca217a59fc39321012cf62a78f2e966b158c7d242a1873a0a8255bc53f156d28762a68a1c815300bc0544b2f85fe40ea201c3a908051f2e01b87ca964300fc6d141df80c23e220bbc17703bd2c7617990708c9f0c0c3274b1785ee0542589c069204d2c3e1cf8f90881300f420440cd809e0332584c33d1e891eae03387aa90eb0cf443a430989d60c22583c3c91a692bf603e8f3095f701447a04af7865e1ccc8384af5835e3ce2579c3230de92bbe26d84310a152bae2f28ef495cf0c7c63f464f8c9e1b92162c2d5058a2b8e0c681fe95bf0bac81a4add859e0b0c1014adb864e1794379467b8cfe19ea56cc3291dea1bd42f0867a95af0ca40b04ad58062150c7324acf889e09440844acb80b63d823c5cea31d921e2a561c3c91b152afe0368ed69577118c7bd8f5493bf05240a589de957315f42f54ab78ac21a842c84a1d84a2062250dc0691f3d285e0078ebe940b3dfc75f4a018bd61a0481b49ef8a9e27ba4f6c06913d927be01f89ee93ff15c403485f31e5606a24fec03f0a9e3c024fbc01f1e5127be1a48ea11e0127b62b88d1093bf05e40248028917f15c43d64885813222123ebc14902961f5a458c57b0bdd22962a682511b112216107800d1fc121fe2468f6490ef083c13f8d871e3a069230cc5570c311df63be8f0090eb05240a5817b00fa00a2434c54f007e145e78d8f00824708542b5840b1ead00360ba87210be606a40d280c90a2e048c00648638b2a0d2242fc53d0b1d216603a80de90af0bdc3704855871a3b9a428c02d05a120ce1088fc31ee11f1e01f854f0f8e3642418c48f1b311f5e291852500511f1e75083488f67403480487428f0707d46d647798292052c19d804500511d7e01680828c330efc30c47159df602b2388c857114a08bc458461988ba0d7a2edc05d200916fe03487e8881b02642068d828ad3018c7d744d580ba0dc2268c5610d4a1642265c281110d0f062388f0e800b001461740c787663e52054c059010101fe04c80ac800b0b2416d8203015200145688b0109aa132c022840101e601140fc8779124901363c480098e2e0002002cb01001202a401582c905b6080c002804d00fe017406382d1163a2164104821b171215c40d483c10e9a0e247648bc3030e01445b842d180ba181c29e839520f5031e02e802b05a2031c5e1805116e23f6c0c340c78712031a168c6070a7a0e542b18f351ff901fe015807f03f22f8430382d10e1e1d6c118820910b2361c58942d18a7a13540a484cb09a2052c7518ec9030e2dbc76a8bb707d20e841a4407f89aa132c2be8ebf07020eac1d9840100fe03ac0fc8b0f163a0fa4303843b143501fe02b80c7178601fc1078f611e3a3ff203fc05717862df45df86070a7a3ff48128f5b16d61ef40de85930d5e2e72026c00503f202a4015804d07ce1de45fb80510c0e36b480687430e8e1d747ad8231041221646c38b16809b013426a84cb07fe001403f8009015200ac16482db0406052c0a380f505a22fdc5ed901f0702037c10d8b8300b615941e042d183f215a2026c4d509960ffc00281f901520b2416d8203009a0b442b4c6090c2e286a168c05d06d201fc0a4814b17ee181c80283951b5a283c76a83d2809b01741f3877917ee014430390051b59001600480a9005601342a48f630e8e3d6c2b4855f0a923d8c3a38f5b0e861c740fc802b0b7e0e04040800500ae02b41f382d08b7f15247b187471eb61d0c38e81f9204a3ff400280ad07ce1de458b8bdb075e407a2b4c04d01523b1c2a48f630e8e3d6c0158bf10abf017404043cb815a001404042d1962e407c5ed404d801215cc0fc80a900560b2416d820309aa052426584d102960b445bb8ed5009a15540c981cb0802157c49283e90ef22e745be860d00b6020438685f301122f4c30e86b50cca16bc1e584688abf132c26a84010592051426886eb08da157c4fb89df143a285c31b81071685157e1f48779173a2f3c59a860d049e27f42e089fe87871e0c1a442d183822dda063c3e91a2d002606382090152002401582d10bfa0f0c55b804500862b8c4318adb0a8e08c47808ec90eb50f0e2fe81f904621d6c3e18ec90f66061c1e18051008a2aea1e1cabf00862daa168c091159d002616d82d1018e087c1118209015200ac00488630786152478087430eba08c42fe8c3680130b6c16880c7043e088c05482c9040613540a484cb02963b54200804d0296052476a8209005600242af85fd0ad21c5457183890b7d15a62fe814b02923b5404287110eba08c40fc8ae30a8e3d740e08af28abf082457b8bcb03f20fa40c981af037a07044fb8a051756306c154860707423c62004c14b02923b54002855f00021c3c3888ea30df61d740048af71f162f2a004c05900ba17f4004823103f22b8c56b8ae70a8e36bc2c2834915de3b0c3bc40098bfa16c456c8b5103f20fa4004455f80ba0e042df85690abe2fa22dfc3810abe2b9a2b4c5fd03f208c43ad87c30f662edc2afc58504ed) (ReplayFast.packedGroup 6 0xcc858808300ba01646ee8d650b5a3f2a590c05b01091b8685886bd0d6a37a46ec854b0d76378c3708b211bc203b467283e5068e1e2438290bc9e4b15c479250bd839a3d8c6cb4b21a1621ad435e86bb1bc61b846ec81cd1b2e2c840fa80ef19c942c635e8dd90d76378c2ba8381216142ee70083851c4142e66ec8e131b3e35a46e0827f049a0aba85bc63b0a2a3d5285ac1f713f93c867908188a16700fc7504ec780e23b1a370c6e11bd142c61c2839f191e3fac6ee50af89b2119a856c4cd098e119a855c787069942a627084668fb71f6c1a650a79b5a392c1268de09f4b006c7d250a5817a0802851c03f1f6e3a86750834ca14336ac1c28d9e9cd713642548e6aa13f029c1fe46b18d62309a17ec2fd023d42762bb8376a0770b9481d509b85de053a68bc2b51a2d21560318854967f00c459f4a0d85d2283284cc4f1153d287601d8a1c85b70b6c16482028e9700c46d6405f80d21d2a006c05f00191c9603987249f8b166c7e2472f80d21cba789c2e91e25425e23f90969f8f128c7e34a0d85e62832789cf1302a142462a990909d1b3a3417a470786261c1a84bc07b06f942562c28538a1271334263846a859b0b34161826ea11b05e48464a0d85ee2832272c30109c908ee221823a96a3051c5a84af785e62bda848c04b06c9423e1748150a11b05f40ff508b9ff20ff2677c04b07fd2bc60fb81f519dd2b1e5ef8af1158e302c4288c08a11315442aa826ea10f154c1b250858326013c13950838606191c375508189ce0fe283fc4e907f132a60bc8ca89c730d8c00a853899b302dc014423b8476336270bc04506c5362e32e826e97230bfc5c84ca982f607425bace171c720e546544a0f87d2283a4f0c2e905ce0bac4f049b784fe3b6a24dcd8b093612844db425d84ba2dd26c5c9c5092a26f203ac07300ea362a5e1c301028a3a0c5e182e0a0fb14a428e865e95bf2b7c175875697131dcc281464180322e2231ec6410c793cae2718f2aa0ef051c83b8160a0f7138c32286eaa0f31bf458b80a70401095631a8254955315643304a6194c22aa45324a618c6629827bac2b7035e3dd4573507784860b825fdc2bb17f541d619487af044a04fa838c2930579090e14a80fd0c42090a530c63114c1361611a8254847f08fc557461f8b02187a557c2b715e92a760088d849537071c3684a1994322a7451585c5155d286654d85c114312a6e54d8a26a0db0c1c08f4289846a0c3c7d787650511418e2ab86649b1316846c4425585de09547e140a381460f7a818c4e109ae0fc42364aa98c6a2aa218bc31720610906120829aa09f08d41294287846a0a1a7b2c3250a5a14cc2f58f64850f0a9c1434a9f89ee13ec54f412b85ca413a093c12b000e049a802c14f1fe2040c802504d9f863a34826505782f205ec0e950538c4a1b9212ac10704a903060c780c1040129162e78a44a0a315947ee504f862a40ee156832e83e707cc3b6464b89ce192a813c5ab0c2d40060e9900103ad076e0ed81a10439192e32586e298370c8c60d50138aee14e2795c64d0dc50c861908f2aa01316b40eb4fab9f562b9a802c6251e613eae16a8af484330bdc7d540a184320282800c04320c53ff60dc821c9ff708fc1704fe78aaa0802328c6510c822dba7f0c6510da53f0e1778107029d3ece3bb8faf861e0cba745c6fd1d162c5a7d5c6fd0fce053c1278ff09d3f154433042559d3e095231ec6510a710126024804704d918e631e850f0c712dbe2f38b6e9f4f150c0c44fa5801e045a7cfc04103a13ad61ad81131d693e4e2708401099a11b27c8c04507f92f3e5e789809537171c54d437586ea0f5a297c52f0a4e1a627c5c4ab08820d3c75a4f89826241427b2c17d02f6087a7b0c1b304413d7636d8f9285f30c6c17c4f57826204b40144f53808e01241394f458606414a769c4e11da502860509000817f13a418080be9d271874749865e9e83111c26b4f3982f205fc1374f358646415a799c26d0ab209c25a8c23916a13cc62568e6a9e5f39c47f84675847219d217cc2f906653cae09a81609e53160434a4f1b8b52185a78cc5e10de53c4e399832e8b2f165c30846ef862e1bba787c2ff0cb319643724ee78cde37aa6d7c2f7029d368e1c38c9c9b1708e414c4c2b85ee30aa5f4c2f717d136262cc85389b07040c1364d578aea1a5269ac2f7029e1cec82745d38ba62a9212cc25905c1345e11c868305353446036813e977f07640e9806f1e652dc61938bbe8f5f1a0c81046e18896376233ac135053913962728b708ce70f9c370458b8ce619d43d7858a98ff13ec4d64c3783c22b8e17f8ae29857053c7f88bbb82062eea37cc3290df1309e17586de98371a4437946ef8cde1bba60bc18d04012efe2f485e7177d2fee329819504e52b6677a85dd15b12f1e05381508df31be45e38b7297ef05fc5e14be98dc23a3458b4be58db607941704be18336194c1394bdb829208ec739410f85ee2f6c0a740bf821e02fa5edce8d1fe1042e085810f00512f4e32f8272979f2734155896e8df306ec37c807515ad2f2e28e8faa978f1e6437c807902c12e7616a82c705b62e72311c2d5058e09ba11ec23d0c4528662e18a18978708ec0144bbf85fe39cc741823d0a712eee312827496db1a3c5b64bb7836203741104bab864e1b5c347868b173b3a0c6ab82e09723)))) (q (q (ReplayFast.packedGroup 6 0x1440938c0518262ddc1d281cd15a1049e35d86b5000e00d413d805107023f2c113804b0b4615d434f827d1b6605e47fc8ecb089208dc12781271a9509f635d86b5000e00d413d805107023f2c113804b0b4615d434f827d074a36b40bc8ff91d96112411b824f1a8e049e1bb833b024d09f601a8ac30d761ad4003827b00a20e047e582270676012c2d185750d3e31f40bc8ff91d96112411b824f18c60ddc093c67d024e14e211bc27f055e1d9c11b85f30a2109ee72b8e4b074a2b0c665405180961aec00383811f96089c13f85a30d3e09342a6805106ca112415782378ed21d9c3e685f3216d089e6b78d73074a2b0c636412787b61162028c02b1db500d6003833b0702012c2d186bd0d6a15d435d82cb0db21b6c60a8c3f180e14e41d2838b02f205ec79c8ad317e62de45cd83bd1f9609343438b6704fe221a003c33b0b520e042d185751fc6001c1da8051006a0b4c16586d905ba1b6c5958a010a7230e40bc817b040a2de45cd8227186207ec10a884c806b014400383b507023f2c7f1804b006a2d945948ed11732049c56880710009049e0168876806b0e040038035000e0e042ba8a1680a3001c7f180511da23382028cfe300960e040038fcb19a62c0435a8cfd16061a7c13f80350056014476d8cde806b168c35a857506ca0d8c1f983ed08b23fd2005c03703ea01fc196871f0a1a1d1c7b1400781e61a7c35d86b50b46012c0038fe3006a08dc02d83cb005a3f3401a86bb1fc60f2c34f86b50b46012c003800b005a08dc02d8fad07023fe469d80af9fb63eda005c0350d763f8c1e5802d0d3e1ad42d1804b000e08dc09383ed07c2016c7d6844906b602bc040870f0e261bec3938ec90f9a1dac7db8d3b001609140cf82db04f60e4c60a845884f72fcc22c400b801606a428685150c75002e157827d04f6082c00540af88921aec35a8fad009602bc016805b05820e4c1588e30858300b472982b18102093c160870e815f352c1c98d42801718e415882eb045202b4057800b0eda0424398814e879733d41c98cea824f3eb41c083631d9600ac69d8fb70e8e3d6c09342379b9a0e4c6e241278056016c04040358d761ad47d6869f0b46012c0038fe30d7a329c6448571189232ec1c0869f03a23fe47658cc508920f841f983ed03f2049c636823718c63f247988035049e110c1468279065a3f4c62a432d83be01fc38e874e858300d40fc86fb0e4e042400580ac851b1b9c7c6423795a22b4c22c412788e61e9c13f87511e8e1e8c09384f30949001e7f18381038e070469d8fad000e013c1b2836308920f8411b80311f6e1d0c3a3871d1eb6157c0188ceb03ea0f2a11bc24d0a9a3124662818703ea00dc3a187451db61f1438e87cf04f201fc31d8c550a321e642e485fd1991001e66d828d000e318c6248035143a3b6c3a282371eb1001e01880071f6d0a3665d8e291a9601745a14237861e1d143e787290e7e15340d0866b000e318c624832d089e2b3c0fa863b001603e411b851918da0a340dd8763041205dc16040078e8e3d6c3a28729167e350c567800716853eb672b8ccb072638d26decdbd1f5a38a41c78e3c9f5b0e4c1d28e209b7b32ec659838b194d34ee63e8db3072636aa370c6e11c4237d41cb8e2899b7092c1268d50991f0e7c0198dcd10ee35ca5d9cdf5073e38a2442cd29073e347a3d6c7ad193632ec1cb8cb28f5b1eb41d2839f1c011eb6703839b1c791e9621a86128eab1d5465d83891c0d1d561c2839319351b863708e07070638f2370c369071642ea1d7d0a11b65050e05d83fc810707ec0e68db28097012c37086bd0d76378c2d183810106323c1d283931bc237747fb83b51f963b446728d1d1aca36f401680571109020e56181cd038e37746cb8dbd071615c46f08fe31bca33940c3873f0be6077c0748d1c80971b8435e86b51bd21aec2d1804b191e011458383c915860d946ee80831aca01b40e681c71b2e36f42a6814301f60ebc6728f630e7e17cc7818f8d1e4a09e42378d10875f2b0c6ee8fe301c2378466d8d1c828713846f48d3b1f923cc450e8443027e1cfc13c85f31f19020e35e86e10096323c5618ddd0d76378c35a8de908e607340e38d971b7a15342b88f250f1a1e4c76487551ec6077c67280e11a390026004879280971af437086bb1bc6012c6b280831bba1ad46f485a30d3e16b40a190b100121e92041c6bd0dc21ad40258d65075e1eb47d683e100b2168c5d98de11fee0ed46728de51a3a00b404c80830e1e1bec812c1f901592ece2ba86b50d7a168c37083af0f5a3eb4207902506ca2ecc5da90bd07e2116285ec6e10b460ebc35a86bd0f5a0d947d684e10b4615d41ff90371d8a0f6c33e89f6a04b1eb41b284e11feb3cc41bb47ad9bd2013c02882731a76365c1288952828711242278365009e34ea025c6e10d7a012c6ee83af1f95012e35e805d0096050c6de404b8dc21af435a8de90b4616b42d481c11b2e1534018902519ca3f8c0258de106c6379430481f7017a284a0a1c6e10d7a1eb438685f31e063c9423785710d7a077c7c68b13028634723d6c05d0f5a1e4c7fa8de11fc642f27fac05d1fea347407190bd8ebe33923d6c5710eaa42f43d68d1ca17b01cc3aa815f00ba3f647c68d3b04f23ae2858c473094d1b8635e8dd90d76378c35a8de90dc2323c58787890e2e) (q (ReplayFast.packedGroup 6 0xcf402186db0db2132426781790a3214e45bf8559032a2e542048b31157e03ec23f8d128e270cf436d84d305be13240bc85811db23f2c30f8519170e0edc2ac8b7f170a2e3c1a38b948347068c38980951f951c4e2a385f30e52039c3894729837e2e04031871f81ce2c2a0d1c1bf0a8e17cc0d180e70e262e040318b0a8e27401c0348b148dcf2e840348b7a8347039c0d14639812a407a0d1c639037e0b74169821d0346025449e41a383461b6c36b8b0b04262e4c340c57d0be919f635386a5174918e604a81bf03920b64169829b0dae29bc27d8a6a8bdb0eec79b455f81ce08722a3c1cd037e07243da82c1184915162bd85f48a331b6c36c81790676156c29c43478a8a112c1f183468a2b08242fa445997160a0416e82d30afa087c60e82111271110e19e8b8b174e1b6c16e84d30db20b7c16984c905b205e42ad83b10c3e14e4610829b0afa0a0410f8c1d042228ba160c6db09a61b6416f84c902f20b0419e84430ab6187c29c855d0afa11643f18ccf0a221abc3538c111ed230ea288cee9185111665d88459156e2e947b48bae88871b6c36b844316f62e7c2b28fd520062eb42fb8ab888870cf436d84d30db20b7c26481790886187c29c855d0afa14445e68bd50d4e3ba2288c5411faa16443538c34894b30a47ea8bc8888715641fd8565171e2e543038fce87f71f8c6678c2c8583010c36d86d707f6110c28b851104122ed41608b7f094a400c2bd8f4e85832fcc58987530f223c942378bd900d21b5c2a0900305821f842fb869f1a66310a288c5170dae14545cf85112005145e2b185651701145636d86d70a2a15ec2f685f720062f6228acc430dae1a9c2c985118bee17c2252cb8116fe2e5c35382c088871b6c36c81790676156c29c855d0af6110c3f18b8e8887110c22c87e31cc23e845f344599762134429e8ba88887110c5d28bb11ed22adc5d744438fc6333c6058f6918590fee16e82d3043e0fec5d08b8117d615ac7748fd5199e1abc5dc8bed1ed22f7a1fdcc390ac63ba43008fd50b1e14ec29e853f17b21a7c30083fb00d21f641088f710ea61e44792846f17521abc60583c71ed20d8c51f8c01086213021fdcb7b172a1abc7b48b8687e708444f643f19e0617cc8038b931f722e021e5c5410a7e2f421d7c3e30a8e218c215432d83ee3c02160c541070e3d0a158c5730afe0752146c44b0a9618ea13ec5650b2108de27083fb08d9089e36b8b70824f0aac7d740518a9e1f6a01ac1f70a2d001e17f8e7317ca17ba001c04b0d7a1ad435d869f000e00d40018051038e03cc6e440518d76001c02880838eaa2ecc65340518d6a012c1c0800700061aec3aa87ad00a20ed40418ebd1911020e019839f110a395c6e68d8703821c3c6d98ec91f6d01467098dc1193637d40e083b51b3e347c0188d870e823eda001c69f0d761ad435e804b000e014401a8e010702020c68f8061041e03cc3aa8c9b1bea3f2c6b4827f10ee069400187511e8e04a4237903681070ed46fa80f30ea9014634f86bb0d6a012c00386bd006a01441c0839f070a020c7e586e1194e38d40e6854b08960ebc01f824d1f6e1cfc3a285f30f9e18ec28a81df01d23482041c69f0d761ad402585a9000e1af401a8051070a0e7c1c081270a96112c04181cd0f5a31b465383b504fe019462a820f034a1d343a88ea31e8e1e8c81b846f0252129400185011ed60d32093c69f0d761ad402580070d7a00d40288385073e38d47258ec71995020e34f86bb0d6a012c00386bd006a01441c2844b01060ebc6b5824d046d020e34f86bb0d6a012c00386bd006a0144225854b073e020c01f824d1f6e08dc39f87451ade17cc3e783b50c76340c28a81de81070e042ba8feb18f901460d083811c0e395c71e80510eaa32ec7148fcb076a323c4424051839a36cc01f8fb70e7e17cc0288fcb1c5215c40ef80e91a5101464db8d72806b0e0420787ad0dc207340e383bd1f9611bc01a80511c0e395c6d98d73007e09fc0328fb70e7e17cc7b881a51caa083c80f8d2880a30e5c7098d9f217235a43b3827f00ca1cac7968eda806b37041cb8dcc800f1aec0038035010601446e6408381060e2c0938dbd038e3712093cac3074a3b4464440839b9201460e38ed11b7900d601a8007067616a41c0804b0b461af435a85750d761a7c0288dbd008a073458383650892138409380831c9636b48538e210a9a089c11b8d6f04fa19f4340845907e20f6c72382010a7217ac0fb88670bfa392213ecabf04f23e343a68ec91ec609ee0768cf0844f392c224869f08d63cc42218237051a09f46b740838d76001c02881271b7a2c1c2d18381008a0d9427081cd006a012c35a82271cae38a46d9824d0a9a09ec39f85f31f1a1e9c13c8d73010611ac79884431a21020e0418abe84f706140fb8e5281071aec0e685a90b4615d433e8b07067611641f883db1ca633d410085390c12020c43342278d76001c0288dbd160e168c1c0804506ca13840e680350b52012c35a869f071609ec1138f3084f70e2c1c08dab1c6a09342a6827b0e7e17cc6de804506ca11243a287cf0c7614547aa8d6b0ed61384113846b08860abc13ec2791a2109ee0c281f71c61089e1c08dbd008a0d946d5812709c2116428583f11c62080430481f71442105c5134127980a2fc41c58c1280a3001c35a86bb04f6) (ReplayFast.packedGroup 6 0x110a340c2cb05b209c4373863b16622e54127895e88b30b642bd851705a60a6434284590f6a17cc34086e796f62eb43738f708d032e6c31dc0690f4e3dc45af463997e60e1c5ec454788c2197a22cc6d90dae1a5c34e869f0af6110e0d2858c82470fc40d18067070207240df81cd099e048c28b84910886151c22c863917e60e041c38b5316fe2e7c67f827f08ee1a9c28487511e9a12ec3b78b370cf2118430d8bd08c732fbc1c38bd48a8f133c2488ff91ed2112422f854717622e5c5b18b471f0230ea2a3c2cb05b209c428b82d30532151c5bd8b4f17422ccc5d780f90d421cba2a3c5170a8e2d345c08b31172a0a0c23b824f14a5151e35382810a8e2d845968b550a7e093c30d87d11f19151e3538cff0ea21dbc2a384770c5b2fb47c08b388a8f0a0436a8f4d14ea294c33c862d1689110e26784910a2e0b641698299070210a42218bdf1ff22e845c08b5517de151c13f84751e9a29cc59c84650d9d048e1f880670702133c41883f10346019c0e481bf01e601c419e80430db60b7426982d30dae0b64267817901da039c10e80a5005203dc08086390c761a04091463b866e0e645ab8b8517462bb458c806519fe05d401c80990e05048e5bf8ae5177a2c445e68099024518e62ad80cc8bdb2ed4253c6a718850fc6033838107e2129c2b5c47f18cd129e033838107e23f2c03681a3039206fc25386390c7617dc2f68b87174a30442b286a71f2a15aa31dc3810e260e747ca863a8e270b64169829b07022e1c5d28c1105021a9c53b86011fd2303231cc4a700ce0e041f88fcb067a068c0e481bf039a1b6c36c81790d3e1b3c2ac85390aba15f431c863b073a3034300856a8c770b74169821f05b20a6c5ea8b7f173e2f341408601042228d231cc69f0bee15ac2f6c39d074603cc5de456b970e2e946088c0d17820a0410885410f7e069a253c2d905a606fc0e4806707020fc47e5829b0346073416e85190afa087c2538b87174a304460682810d4e08443688a36894f06fc1f885190afa019c1c081c91f96068c0e683a301e6129a28ac1a50a29151e35286af176114565168a4d045229ea253c2dd05a6087c16c829b18062e145d18bff05021804108861114690fc60d183f100cd116622c838d07322ee222ccbdd070e2ef2221c391170e2e946088c0b00d21a9c044853d0c0e1efa214c429070e0e445e0442997be0e745dc43f197e60e341be43b78faa080a1bec0f3180d0d1e29e82c18a7e30b2109c2310eb21d742f987b91626163429f8b94834b180461c41a3839a309209ec6db0dae1a02033c1c9037e073416982d90a8e17cc0338ba7171604f45ad81a517c6068c76c83bb18420a6c22c9096834b019c0e685470be606fc5c58f030dae01a42b88b131f1a3c947b881df041209e42f6846f1eee30720d1c067039a151c2f981c9174e06fc5c5813d16b61b6436b81a3163e083c03081df034a02242ae82790e2630820d1c1cd037e07240338443067a151c2f98ba717161b6c16e84d305be0b4c26481790c72087c60e80f30ad608440d381a30502187c61041a3983a2f1460484c9099e156460c8c1f08ce112c2fe8611149104f636d86d700ca3d5413f8f710aba069428a8c1c80cf151c78185f3039206fc36d82d30dae0b6416087b71d4604f414c80670aca401c10981a30db21b5c2678b4f160a2d64035837d16c60d1c5aa848d00d21a747b8857b16bd0d1e36d84d305be13240bc833d0b02187c28c855916a62d745b0834716ae0edc13b437d96b2133c33582811f42123c0d38b55042234045af4213a00e15941098b4f160a0df45b182811f1a069c5aa82110776407c5af437d8dae3b645aa806916263c947b8820908de3ddc5af42138aca1b6c36b81a380ca3d547b381a91ee22eb45d882090a89019e0df82d905a6072409e82990a8e3c0c36c86d7169a068c28b8b8100ce1eac1b8836f172e11bc34e857b07e22e4c585840501d22e120d1c13d037e2d340e48b7b05b20b4c14c854705821eec3d187d305ba133c0d185810afa2e5c10f8b930506084c5c3848f0851084e1dd8a2f04261c7a0d1c4a700e20cf436d86d902f2146429c8b7f0ab22e5435681a3172e0a0c30d867908de11d41be83bb170d068e36c86d70d3a3b6423781a2894f0cf436d86d90dae05e42ae85610a3214e45cb8b7f0ab21a7434a8ed9172a11bc34f81a3970e112c253413d837e072416087b71d4604f42ae85650e52145a09ec5470be61b6436b81a3027a401c7ee82790bda18ec2c0871389121a7231dcf030be63dc47ee8279200e134c36c84c90dae133c31d869d0af6039c591463b88de0dc40738b148bdb07242f680e7161917b62a385f30112039c593413d834606fc0e485471e060b4c16c85ed17020dc4237863b0abe0a6c09e455f8db60b7416986d70af6157c2fa463b87e21c7a09ec1bf157e2cc45c081c916f6151c16087b70f9a3a8c7818b971f062e1c09e80950c762dfc2a0803d069611240b584ba8c771a9c7fc8f6908922e5429f861b049e18ea2f6c1bf03922dec0d1854705821eec3d187b71d461c8402182d305b205e4389829b172e1a9c394851d0e562cc42f68b7f07623c1c2248c6708de11fc2538b868bdb081c2f68b868e5715f45c9833d00da2afc75c906b02b6025c0688b0b04260322394c2d905a606fc0e487130536))) (q (ReplayFast.packedGroup 6 0x5e41a38628834b069428ac46b0796016c28a83f117a21aac5e045158aca09f42c683a907421804214446b8db21b5413285590cce11245ec83ab8a820e847cb41a58db21b541d5853d068e0994554869f034a164c1d48c0a8757159436c86d507560994554869f034a16321d5c46b07020eac2d9446b8ab60b7416584c9099e3fe43ea846b04061ca2221c09d0be61ed43a687030aca067c0e582a5059613240bc8493066e145c19d855b0a320d1c314859d077e110c80d82b30576098c15c81590dde181c2c685150e3e15ec5f686a117dd1456303856502ea0b7416986d50dae087c3078515042216c443e8a5113c6293c51a87b10cde189c82c46ef8db60b7426982df05a613246168be70e3e187c10f8c290c1e398430082110d422932314c629074e408a314c6db09a60b7c2648bdd1802187c2be8c0317fe1a84300858c8a2f067c19b809d0be61ed43a98f5b0e060f2c28b8629074e0e845de46298aca163c314860b177918a602d8fd68a2f067c19b809d0be61ed43a68ea30e06159428b8381076616ce3978be68a2f0f2c5ec83a11f2e1644224869f01cb1424261409d80b61c0c0cf81cb013a0e041d383a907420e5407283370c52065415d818d0572145c5dc8f710b65145e02d86ef200e3dc428b46ef9d960cec02d8acb04121b5c0bc8f710a2a10d42f845158db6134c16f84c918662fac307861f0a2a1a8461a4629a00e3dc428b859d177216ce38f8bcc8b3b110c57d451797fe2f7480f8b1888870b741658712834b17dc0d2844317e50cde36c86d504ca1b1455440e59ee210a204ec703033e027419b8bd90066039219bc19f0e06027419b851700b61c0c04e87bd1eb61ed47818f71200e15947ee8279159608245e68b110b3a3d9c5a98073027a2ee4792846f1dae02140178b368b3b2f3436d86d70a8a2f5219bc3cb00b63dc42b28fdd04f22b2c104872f0b1e16442fb869f0b662adc3148033066e2b2c116820b00b63dc42b28fdd02ea2c843878f5b1d4616747cb46298db21b5c5ea8e89179916ce36b85f11865167636a86d70c6a18c4314851b0b661fcc3778a7d057229a2072c5410db21b5413285590cce2aa4224869f06963a6c13e409d80b61c0c2b2819f03963dc4072859d17fe182c04e826504c630cc5a0853f005e161e2c78fd11641027602d8f710ab60cec2b28fdd04f21b6c26982df09921b5c0bc809d186a187c5f580010e1a3d6c78187bd1e4a164c237869f0d2d027602d8f71200e2c9428c86d90daa19ac7b3858716be01dc04e8af90ebe3d6c3de8ab70b2630cc34f8aa8813b016c04e8c291daa217c07d87bd16823d6c7ec472b84ca30b22cec703033e159402d8fdd01ca14642bd859d1596082400085650db21b5436b870d1eb63c0c3de8f250be217dc2c9858f0d3e19c429f872b1875167628c857b0afa401c36c86d5162a2fbc5ee8f670c162d542ce8f5b0f7a2adc2c98bed0d3e1cae1328aa88b3b01cc02d875f010a2ba4017809d20522ce2072c05b1ee21c0c80385190e561ef47ad875f0e8215f42ce8b1501ca2ba22cec5190e061594803805b1ee21cac3da87bd1eb61d7c3a0857b0afa3c0c7ee8279033e072c03382dd05961b5c792859d0e8a0efc80d8aff040619c433b8afb05762a4a3a2d007158e039458d459d9e4a11bc2b2846308063e6c5b18b470b3a2c9a3a0cb2501ca2be2395c05b1ee21464381819f03961cbc395857b18511cae397805b1ee21464614857d0e551cbe303885e8e57146456582090dae161c2f885f710be30c2394c26315f51c7e36d82dd05a61b5c2be901f043a17d2389d01b04051c0e0cf81cb184917f62fe8832833f019c0cf81d68b3b01cc07d901c83471b6436b86930d2a11bc13c8702833f1b9c5da806705960b4c16c87130b3615d42ce85730536067c19981a28c7719b462141a3932e25941558976833f0b64169829b02f2155434084cf033e3fe438f8b8117de068c237848b0f8218ea38fc393071e0b7416582d9182a301c3f8845d1fc609c41018afa8e2705e42aa86810dce2ed436d86d90a3214e45f982d305b22f641c487130536310c38f85ad113a0a045cd471f85b20b4c14d86d717360a04451889f0cda1c0a389cbd90712132426787130d6a1aec2d68467115e30542258c3e8e272f641c486d90dae1a4c34a846f04f22e6c381cfe51e491b9e0338ad28d0b120434946818db61b6419e90128cfb1abc3568c0e8c7711745f6463980f611fc1d68ec08c5b1b5434f86a10cfa2ebc22e907c8a2f016c22cc7bd1eb60fc2221c6db0dae2ae2214cbdf178230342be851887e30e847eb43b788fa1a720e4c53d0bf216320d1c2dd05a6087c36b8b8117d60a041088a37146219b451c419f97e6048e5ec838915a5019e0df81c900ce0e040d183f1024640b40cf82d905a60a641c0804305ba1b6436b84cf0a2e123421486970d3a156c1b1869f0af6087c1db844317022d545f58bdf04fe180410883a3146a28c45ee8431093228ca221c391170e3034605863b0c0214f43df43b7974a0e445d0419f8702010c16582d91db218e42ad85191ff23da422f8271033e0edc5d08b810c5a2d521dbced90c72117c7b4851705b20b4c14c838105ba0b2c36b838d068e110c34f869708de11641db8ba288b31ab45ca8b451e9a2d82221c57b08b2145c34085f30f6a) (q (ReplayFast.packedGroup 6 0x103c370833b0a0a10a22cec7151ec5164e690800b19d5161e1d08da28a9b08e417f90468a1b3a3458e44a58a2a207c067c50d019e11662848505180a301c73c40cf8a1a202421c8e3d094a033c22c8816894b20242ad84b30949033e286833b019e3802206c33d06762172067c33b067a37d42868443103e2024298852b087603c407980eb19ce326c68f802d00ba02642068e110bde0824042870d09e613bc39080ce8887153428384428a9b0cec7004511820636ba286c8090a1a153428885870972207a2c3c587102e153428884b3103d161e36e85230a6a112432f8827067618c470945118a22161a286c50d0b0f156c207851910191536207855b0a321534286880c8a9b156c252814d004e005c207833d06760f441e7854d0b4e045c29a86dd0a46197c7038df51c2634fc073844f1a3e101c4624565862a0cba2adc515103d153628a840f103e145c28cc4db20cd145e411880d082a204a28ac4ef1025144e17b86fd0fce19cc58b45118826204a286c3e507c62fa2252c33b068213642528469094f1894081810e894b0cec1a090ae88e71414235c6d71cf111960538be888b3112c226810e88870cec214cbd717b239e2212c6c30cc11026228834c806b152401a43fb81e603b43c18cec87f3077c28985c887e30a0410881a6851b153401f8f2105190f5602c83d487cf150c2c743d58062021a1e5c1f5006e0f9c0c38efb00fd0abe35482ae87870f943e343b78d5a3b6a1d9cea520aa13740b8434b807e0d2a1d8cbb50d5e30921b7c2f70eae215a168c3b11b310b062b2860b0b0d04f6104813c84d73af438f426580c6101c21241bd81e60f520cbc6d90dae160c148869482af30943508c3e818f1b1c261409d9e1a2b141ca8bdc80cf16c42fc85c880131b6436b8581076d000604e800107023af40008009013a07040338ac117c60e9c1d483a117ba2f7c1328bb8800300240008bf2809b01641f8400182f202741a38195032e156403e858507860b4413586e7037a070436d86d7009a0dbc06384290001031e04e81c1037a1b9c1358179068e156416883c30b0a01f40cb8195009a0dbc0c8853b00661b5460f8c1916b60164042870f1d460d2458783e118120ecc1fd400180fa00045d78b4f00b2055c2c98fd50d562eb40638ba480030b040008f5b0f7a164c7ea86af1866031c607436f97f22e8c600836f17f901360268bf9174630045fe83cb0d5a181c59d85931d361022026c6db0dae3b0c02683f9085317dc30386010bd630a2026c033183e30240268f6e87f300cc1fc8baf174a1aac6aa8f6e87f300047ad87bd0cfa164a1e1c2d10dce002404e81bd038205e45dc8b9f178a0d1c2ac8bc917a20dbe30382c085a31b9c004809d037a070436d86d902f20cec2ad85191e3e0d1c2c18beb17422f8c5f786010d4e3f02135c179013a09ac2ac834700122f9c04e81c1001205e41358559068e2f8c305840f00ce1b6c26986d909920b441fc83d317720f8c4558a7f1e3e1842168c6e7013a00240bc826b0ab20d1c0e08be30a321574417426b8dce02740e0806702f209ac168836f0b0a0d1c28c853b08520f0c302907287872f145ad803307c601641e1442980fa161480b840f0b0a01f47ef43fb9332262c2e389228797132426780fb202e344a1b7c26b0dce002404e81bd03822e841b78be285a30b4413586e7013a06f45d4836f9fde0fea1a3c6db0db20cf484a426b8dce02740de81c10aba14641358c19013a07040de86e70aba1464135834717520b0461643478c160b4604e81c1183109ae304826b173e2f145e882c18d5a3f02135c50d00660f8c02683488013019c0048ad284cb02740de82cb05b20efc7fc845d08be09c42ce4009801202740e08c248013027436d86d90ac60e54004833b0ab6146478f858304ca09ac2538f790a2109ae1ca8fee84cb027400485190b061b6c36c855b06763c7c1ca856300ba06f45d68bb10c0218b42c987b51e060dbc7cd8405174a2e8c80d8ae110a22ea20abc0331ebd00261608009187e1504019805d0db21b542ac83f11cca1c3c34f8ea30cbe11241d54009872a158c00484d508de0b045e8809d072a158c02e826516a60cdc5ea8f9b17820b4457283470f7a3d6c043802f166e09ac0ab43478fc62f22168c02d05a22f2219bc6d90dae160c14b869c84cb11bc36c86d708e61eac5e08bd50d6e0992160c3950ac602740de82c1173e3fbc66742c1813a06f41ca805d08b2158c6678bb484cb160c349409d813a2e6a0cfc6d90dae1afc0cf41a58db21b5c794409d80ce0274569419f8b0211f4349409d8e06067c04e874d1d4609942358703013a17cc3da81a5072a099439783cb05822adc61642c18e0602742f987b5034a0e542b2858f0bee3d0c34f805b04ca1fa439782c11cc215ec25242c18db61b5c2f581a3186909960cf8703013a1d4c7ad85f30f6a06941ca82650f223c94237872f05821f2461642c18e060cdc1a382c118150d1e34f8703033e1b5c159872b0d2e1a8473042c18b3a2ff41608b34866f1c0c0cf8f430b2614fc3058c0f0e56167460042658ab61b6436a82650cce0cdc23285171829069604e85f30f6a1d4c7ad874d1d461c0c2b2819f0db21b5422181a50a2a0d0c2ad834704ca199c55484650d3e145c5fa8429074e3ba228bc40316910d1e28c855b0676) (ReplayFast.packedGroup 6 0x2de42a183331d921edc2c683378c0e30c2199c00116f240340778b02834f301c305838d0c2e2a3a09ec13d17363af400b817b182a00045bc8bb505960b4c19986db05ba1b6436b84cf17e6069c1f883370916160c78282970a72071c34f86d30aae309461881ff17b207dc59e8a03054e282219bcc1517e6069c1f88bb5066e310c354847115362a121f8cbf3182a133c43f8b66834f005c0bd86db0db20e441c28c2517b215e42a98538827b30545da813d16ce069c5f987a715761d3476483f0834f005c5b38bb504fe0b4c16c81a105321b6c36c81a7034a160420080030b46226c29c440183420f3e00081d2834f068400084cf091e3c5c0e9413d834230540008bb5027a1d343a88ec90ede069c7e58c430d5215bc14081d300022de478b846f0cf2143c7b182af81da2c0a0d3cbb5182a04f43a987910ea21dac3a68ec917e60abc1e78c3907e23ee40d343f180022de41c58391070a301c6128bd91fc62c0c0c38c3087c7000436c86d7145e2efc0018d56855f068460a8bb500022de416982d9099e310c14d848b05022afc5a4824b055d0f3e0d0855e86e315ec36c86d71d121a7423783710722000c612413d827a2fcc2b881df034f039c595413d9f96310c2b7828107e2069c09e8c3882972f64618800116f20b7426982cb09922c0c102840103f6283a03ac4410952119a002c1e115ce0c7c1708af500e600140ff4049802e0c7c0f082391cea2f6c0a582db009200a403a8ffc86830b54163826c867b07d43d9433b802e02cc66c4005802e277c002418b85d2049a0b3c0d9064a3ada0a6c325205d033e1748564804f02e40fe402383ee30c200fc38d074e324200bc515103e005c0b3801f004e1b7428a881f002e137c1e780cf0a4614d421488bb004612cc25c865e803f145440f80cf0852007c27f84af1089009e415833d002d008e013846a802f05340c580170a2a207c0b5814d08520d04283401f89fe13dc4244017802e145440f903f08b2008c00f80cf07c630bc2394023906e1294460401f819e0cec5eb8472802f145440f80170046030c00f80ce89d3036419044438a8e09b20c5c4e903150cfe0fb89ee829b0cfc19d8459081e145c8408519103e1164221814d094a235c20d85308887146440f851708b2103c221833f067641fa28cc459081e146428bc51708b114164ff873f216911662ad84590b91007e36b801f000a141473c42f385e607e40a845d780020b7416581fe8b93033c2ad45bd85d62d2a28dc3050a3516ce1ca8c928b630cac0b8453190721294463452b8652089228dc0b91d0113a621a84e720cd114e7e187a108a50fae20a83ea82b339c441f40bb89d202ec0ac440d89ce3d121a0c43b08190cf636a814509d639e2162c2c5165d0cd6399814e8593169c30b41ad860e1b92013c0271cf20b24375814503171fdc252882a804f16c419d8bd900020b2c36a86d705b214ac01380170a6a06b422484511692045c08d826f03160aec34984bd18860cd431888df0cda234219ac6d70a6a14ac3498c43067a2fcc013801f119e11dc5b381670275062e0d68449004e005c19d8bd908a22d2408d85c908de0b2c00082d9035a1124013801706762f642288b49023609bc2d985b10a960cf45f986d506820e0428d88db0c5614c4621856d03161e3479284d51736070c569418b86762f640008b79007e05cc19a8ec90f62062c2de8c308a631b5c295853505661a5228dc4af0daa1b5c31888d309e2237a1a0c6d50cce22dc31888b4835b16c419d8bd90a9606b42d9866706762f640008b79007e14c20d6c62906762f640008b79007e152c16582d9068211b40d6824504de044428d83810a630d2c3c487050311146e36a862d067a2fcc19d8bd9070e048c0e78c24835b06b428d84ab0cce222a28dc6d71132225429585350d2618ec44841ad80022de40b9833b17b2152c19e8bf30dae14c42958335004e007c29a824d176a19cc1c084ab06961a4c3c08787188617cc781856d0c361eac28d8b67027e0a3c13c8b9b00d206b479382090bae17d461c46738daa199c45b8633116918a631484b71012199e19e8bf306762f641c1837d0245172600082cb05b21722314c00105960b642d9888f0b930aec13745b380022de40138017048a094408d8b488b630cec5ec834108ce172460a446b867e0d0461e8c3f09ad110e2d8883a837b0c8c68b40cf8ce6033c2d581bc819f007c19f8341019e1b5426e84d70cfa142a067c0cf0dae007c22185b30a161a9c33343cf828a137c23540cf8a6214ac2f585b3079e1a5c06786ab115a22ec455862d0b9e105426f8bff0c511aae2d983cf0d4f0cf419d809507a1033e2d988d7019e05b441d46978b6614641e7c01f079e110e33e8442879f000416e82cb02de10e40ff8710837b0cec19e8673037a0f3a33ec0f1000919ce2d988088ccf137426f862d916e129441a46299cf2051c283431b86363c2a2d9c5b30c510cb62a4832c8c530cec19e86e08b6703cc2d9462797121fb2028c03f00a1172622588168b670cec19e808288870cfc1a084428b63106c41c4507917613fc42244a5894a156c214c429067a0cfc1a0850708b214141c18bf117e6135a283c429067a16c42838c13070a2fc22d8c429067a30541c28bf28a0f0cf419f833b06821b84221c50709ad10a619e833b0886))))) (q (q (q (ReplayFast.packedGroup 6 0x11c0a54035809615dc612803507520e8c1be8ad2806b010402585850aee00d403d800116f230942a18b9b1886134403787b70f6a2b4c76485f300d500d66218c250d4a2e6c24982d305b2133c5b3848f054611d41428a731e9200d4364404b8082310c0258c2500022de42a1806109a21ed42f987b71d9201ac569803100461e6a037c00116f2310c612854309a21edc7648031031209143de8f5b0f6a17cc2b084930012016c2018fdd169209e46cd804f0cd23ae43648165057901ae004800116f2070c5cd9007201a2cac0708b0280c30104621804b184a1a942b0800907522b4c0388f9504ee30e46188b2b0392070c3da8b9b0be6085403081a880971b6c36c855313ee3afa020c009054a0104612804b07e201ac00486d90daa0acc74f8c3f13323a1c4cb406b80120104612819f182a16047f686db0db201c44fb8ad30aa60e7c5ec40418b0201047f58ad280833f2c5b38009033e30540008b79006201641d480870e1a17cc020869f032e06945cd827920a10106004819f182a3f2c5b3800116f200c41d48059010e3d6c3de854304fa3af45cd40359b362d22004c009008200040ec4009801200d45da800116f2010456982cb05b201ac60a806f188601f461f826f0d9a093430d8a5d11261f74146839317362f645f98553068d01f600b806f18860104569806b182a00045bc80310db61b642a8807d0a721a042bc8bf307822e6a03ec06f188601045698bb500d63054004803500022de40bd8b9b05021f7444d824b073e2d246cd8bd880df005c0048bb500022de436d86d905960b642ba83f10b461ad40018539187e09bc126888880d700240358c430d760fc2035c017176a00045bc804115a600c436d82d9099e01ac3608c3f1f6e1cfc2f9808b173605ec7e2406b802e2ed42148009006a010400086db0db20b2c16c844304de297452a889305020a0c5cd8b670af2425c29c8bf30aa6048a01acbb50d3e00d41f88c430d461aa461f8443182900d634f8bb500021b6416586d50dae0b6461283b10d5a17b460a8c3f0d2a3a4c28e83ce801301ac0378bf315fa00246128035076217b423e8c14806b01045698009184a01ac0bd806f17e60d1c0008b79176a00c413c83b7187e155c5ec83a11862161403e8b6700b200d203ecfcb212e1b444cb400980d605ec0378bf3068e16140048bb500022de40208ad300620b4c16c85510aa630fc5ec8fb70e8e1e1c5878c151dc6425c14e406f802e01ac0bd8041176a00045bc86db05ba1b6416582d900de30942bc85390aa2154c8448c3f024630c40ff824d03ee27d2037c36900d62ed40008b7900822b4c01886d905a61b5c16c84cf072a150c0378b67053a0f5456a870f0d3e3b247828333031101be0008b7900822b4c03582970bda2b52035c279176a00045bc804115a600c416986d705b22e6c14d82991f962fcc7c6874d0ea63b247ad8fb7167e30fc60a8333090206247428543184900265da800116f20104569803105a61b5c16c800904f201ac0378b9b053204dc03d8bf31f1a1d343a98ec91eb63edc59f8c3f182a3a141998fa7184901be0da800880d70b4c16c829b00f20a72004cbb500822b4c36d86d9099e002403e807917e62d9c0358c4309220a0c23b8a6d036e048c1ca89f70aa63092035c07d17e62b4c0008b790db61b6436b858313ee1a542d1869f15aa3092004c01700aa00745da86db09a60b7c2648b9b00d6310c0378bf300f600240d2861f16ce30542d186d30aae09fc61282a117b101be0358c4317362ed436d86d70ae201bc3a98b131eaa08245b38073165608542a28c3880df2e6c2b8806b18862ed40008b7900822b4c01886d90dae3d6c3c38b3f182a01bc61f8fb70e7e17cc5898f5516ce01cc2408b2b0d3a08542bd8c3880df1b5436b86b71d263dfc1f8844917b20eac612406b976a00045bc804115a600c45cd80551f9a0222020cbb505ba0b4c16c84cf008201ac037807100da2cac10e8b9b17e62d9c14c820f04fe0f8c621849108ee28c2020cbb505a60b6409e80410852069c22c86bb038e0a6a22ccbb5027a010421481a7038e1b6416986d705b20a6c14c85750d09110e00086d905961b5416c8442885300045bc86d90daa09141268c3f0d823a7a0d3c041027a000416586d90daa0b640d38429088715442218e9e88530fc46218bb500020b2c16c8c3f04de071c5cd84018d460a0452a43f18db21b5c6ab41a7808204f40008bb505960b64360826f002e1aec62186db05b2133c0e38fc509962e6a020cbb5027a010419981a6879f3cfc230826c866700045bc86d5048a09341258c3f16921adc6ae41a7984a04f40208ed917e6158c0008b790a86069c1998f6917b200fc1c381891d921edc3f18c308667309409e80411db22fcc2b18bb500020b2c16c8c3f04de1ab41998a5d071a301a0d3cc25027a010476c8bf30ac6000416582d90d3e1adc199826f180e182c1c6861714b50106612813d00022de45da82d305b2310c2f681a70d963da45ec83cf07e20a740208b3d17e6161484b404180022de4122824b16920104230869a87e33da45ec800116f20b7416584011692010423083f1048a046c07d8c3103fe2d9c0fb8283123d0fc600083f116f110060008b7904960fc659e8ebd17e5069e00081d3184a310c2b085ed1d7a2fcc0d383338002) (q (ReplayFast.packedGroup 6 0x2020c1c5a90c29005e00b8e3882e7005c5c84165802e420a0abc01717ed052e00b8bc2827b005c83d410b802e042a09bc0170c79048e00b8f5681df005c5b740c7802e194204ec017044d022e00b8b9c810f005c56c4085802e2db203fc017175501f600b867a80e7005c8354071802e191a037c017208901b600b872480d7005c3224067802e14e2014c0170051018675f852707bd017e22f8edc809b101c2b4404b854e3eba020c0171952362201ac09d17f22b241c78be28047000455e81f7159900260208035184a008c5f98009009a012c60a404d8012008c5f98035184a07145cd857100462fcc0348041006a3094004800116f21b5c0e78ad3024600c41c785530fe2301c3ea8b49160607d4026873f0be606a47b88209187218342f8404d80022de436c86d5143a060c61f82450849012e1c981cf15a5010601a8c250012012c00b800900462fcc01a8c250082019c36d86d90dae013461c857300be14e403088b880cf1af43638c4308e23052030c46f0db21b5c349863b1165017e2b9800116f21b6c2a985a117b21414618404d802e172c0d08035184a008c5f986db05ba1b6416986d7043e08441f988731482173c6c48a3e809707145cd4041806a30940118bf3001200045bc81c5039e2e6c5698f2500621e4c38b8b20806b008c5f98339001200045bc81730dae133c2a18035182a0e440208c390096310c24584710d4a2a24542836d056e173c2ea858b14d9012e0208c3900462fcc01a8c150012012c0cb8b9b00462fcc0208c39006a30541c8800116f2150c2df404b8722158c0008b790a861a7c35c8591187e1edc3da8ec91e0628742318fb916922d9c59580fb052601cc02f813f173611bc0e184d515a501060118bf3006a30541c8856300121b6436b84cf00822e6c2bf804b1e0a0a440e186b90d3a2b4c61f846f09aa3dcc3e4404b802e1b6436d802317e600d460a804117363c7c2bf817b0722162400482a50daa133c621848b08e21a945438a850d92194c312863d0aae29645418bd9089a3a5c11a82b714d901061c8800116f2150c0348041188613447b98f82808301a40008b790722158c2a1857b03461a7c13e81ab0f6a09e47818370806b008c5f9856300022de42a1858900120b7436c82cb0daa1b5c01a86bf032e2e6c0208ad300960e1c5ec8f69187e30c40ff860703ee013474482791f1a1d342f98ec90f6a01840c2858d169218cc31a845f144901360008b79186207dc16e82cb03fe2e6c1698c39043e183c10889f28097002401a86bf032e2e6c0008b790a86008c5f981a30af616fc61c4041801200d435f81971736008c5f9856300022de42a18395034615ec61c8a1b180e01047d184d4808300045bc87910f7a0f9c2fc8c30806b00d4569802317e60e542b1800116f2010419b83e680830e540008b7900ba00c47af40359886002401a81c300462fcc5cd80090082012c5ec806f180e03bc0a5404b80da00045bc85430b123da461f8157156e017c3db80fb1d9201845a440419736008c5f985630b1200045bc8387071a2f646038f6901de055c6188b0301d207ec3038b2b041e084a01acc4300462fcc0008b7905ba0b2c16982d9099e2d9c2488477006a2e6c151828503fe30c40fb8a06806b070c0044023802e010462180090db61b6416982d9006a3054011804b184a15dc1dc855316ce071429c8b9b05460a14401404b804600d460a8041188600240008b790b12150c2b0804b009a2d240308ec90f6e019c60383a715a63da40ab860b0b19019e0048035182a008c0008b790a8601345a480611d921edc3a187c50082310c1358c3900d60fd40338b0280d715842c4861902ae0724618406780022de42a183e1186207ec033404d80022de40118035182a033422f851d0e0230c41f0804d160600dc0fd818704ee1d0c595871d00fd01360118035182a117c380804b07ea301c1d380ed15a5012e0008b790a86008c01a8c150082310c00484d30992012c0268b6700d601845a4845f0e020ffc076815315a60464018901880d71cfc76485f30f6e3d9c55b8b9b187e05ec2ab834680c300045bc803b0db21b540c48a1d048a30fc3628f3c809b00d460a80230082310c004800116f2425c23f851d1f7e033461f8b49156e3b3450e404b806a305428486d7133613c44c94023806a30540208c4317b201840258ad300d6008c612804d06f22d9a026c04d0ac200045bc854f007e1b543878f5b1d463b243de834b03122adc2c88449048a30fc34f8662804700040118b7880d7012c569806100022de45ec8035182a01ac612802387722d9c02c802310d101ae0258ad3180e01840008b7917b2153c01f8035182a010462185610582182c8018b9b0f7a2bf47ad847f010a01645b3404b80c22f640258c2500d6301c037c00116f20f0c157406b80022de47f480ef18723bc4581406197b200045bc8061184a0e841cc8ad3180e3fa461c80ef16063fac2c28b9b0c02084419e406180022de45ec854f007e00d460a800900962b4c1cd8c07186242d43a387870a12031c224834d07d203c4581404b839e002201ac04118860b4c16c84cf092600d45ec804b16ce123c23a8afd17360a8c1428a6d073a0e7c61283bd15a5012e01a80411886012c7dd8c24809700045bc8bd90ac21a941ce82071df22d243db80fb0f16) (ReplayFast.packedGroup 6 0x197c0128015022e0edc0bf817904ea12bc1b28493076200744128adf0c620c4c18a86b10cd6099a00ec2790862007484f8f12803b0c4c1494017802e0074092410f904a0aac40140758a4a0054012853702f2045c5e9401d9052007414d87f50a4a0054012853704be20a400b83330fe9007614c801704fe0bfc3fa88290ffa14344058aef0695005e14d87f500ea19ac0878299056a20a4401830f05320ad415282e9002a009400e82cd022e189400b410f8fea0a6c15282e902d620a43fc8825062620fc56f82cd0eee2054312837c80eb01d414d87f51052043c14c82b5054a0ba400a8025003a045c00b862504c20b346208c43061a3a0a00bc29902fe05e413a82c3044a005c14c401d85320ba400e84d908821954798819f091e040c75c8777034614ac7d788a0821f1fd414d8829021e0c54189807504cf1fe4810882c821f0a94174817f02f20cbc16687770c4a1bf43f38daf020639ac08783b704ea0ec413390331049099e5778278822318941bc407580ea0aec14c4017854a0ba42928015004a0444577801706ce045c1db8267062a068c166827908a2113c7034279917a14344304267918614344364111854a20b41d8834480eb01d4414829b0fea149400a80250a6e044412fc661022a39ac0874111854a0ba40bf817902221a441d8828d04f20cbc16687770c4a1bf4288827482230a944168315068a0bfc12f8261075639ac464822f10c101d6296853700ea1a5415282b305361fd42928015004a14dc33081151cd6043c16081a311b901d614d832b002a00943488aef057a099c00b8117076e044200bc5330a5a149429b84d900ea005c1ce426795de14cc29685250a6e197c13384d908820e742348017886e005a1d5c2e902f20b341978f1315be0dbc3bb86fd1b5e040c22783b71b6607ec435437d8dfa0df2199c2ff0755043e19982c1021d0ede0bf81791f790ec617f834b86961ff20ffc2b303fd0eae0bf817906db09bc136c4a704d90d1618a82e902fe05e41668bbb03450b7e15382d985d62da436f42a18c62125c358415985d60ab40ac8e9884fb04440b6816305b1044613e882505be0444312812505760adc150864d100a200440187f5040e2052150c1110c4a049415282df100a27841a2882910060a843fa43458a4a14dc15982b70cc10b36797832e84fb04443128125054a0b7c29285370d3e09f433082b3100a20a440187f513c20a867978fae851b051c1a2427d854209f414687f8854309f434f8111024a0b7c0b882a104c20eca150c525002a009429b8665022a0a8213ec2df04fa2012088c2cd022209f61b8827d0ff90c2627386e284f30c4c187884082230b341b68125054a1ff417387f9104a0c4c41f87770fce0eac184882915be309c40a8279060204421d5c7fd05ce1fe441f87770dfa0c4c16f81710fea2bdc40584db0dc620a4179836e873b12a428542a189520a821becdaf06f3040c735411182fe05e4088827486e305ec0be8325066d0db609282bb05320b64092836d05760a641a3881a86db05ec00e802502f241d48108ad70d7a039c0ea434789e220b21a2c6d706523a0a166c2df10090b061608814824b04946548095100d04ee1a3832e824b32a41c082cd05be201441287fd024a04ec1a2881a868f1f7c35943459952039c1a384a305ce200c093877b0ee60d14281434782fa0db209dcca9003a039c29690570a4a16bc0be802502d61fe409d836d027104ee412834702750db6573827c868f0d1c34884ff10590d1e29685370d2a417c13ec2290ffd04ee0bd829f10060aac11487ff04421794773882c824b209400e852d004a14dc40c834702d604ec3fc827d10061a641558671024a358a1a3c825103212741c081790982206c1fd8345882e203a166d0570b5232a416f817b02fa05e407680f301ce0d1c1a2821d15ce0b341418de11bca365c68e83cb19c90d1e07382df02f605f435a834706e20db413f437185be0a640b890211eca0d12141c28310050d1e0b68163068d0db6161821d06890d1e16f83470696229c2798842869708bc4104347907a13cc4324345868a2134438822f10f50d161a28853045a219a1a2c229045622a219ec1f903ee337219cc33311b2225c31a88cc86670ccc446863111250cde06c821c866b36540fa8ce2866718cc31b88ca85bf05bc0b482d9903613cc3fc42d39a72353c1268d3685970c1c84642c19002041c3fa42af854e0a8e83c8fb2853305b414c8025002a05b408a816b102a1fe425a828d05431364299852d0a4a14dc220850b08d210cc21c8016853b136425a850a85330a644008829209a1fd214cc29909620a6e40c816b09f21fe214cc16d10023cac3fa881509ba041c7e187350f3e142c6838433087218944058807068a1152149c16b0ff10a46216850a851b13e440c428390020a9c402427f802a00940bf817904de09b432a811684fb14b40bd853702fe0a6414f83230d2509e641288010c6620a2135c4ff09fa2a92113c6f705860b3c75284c70b71084e0428ee484231a343784207854e36120ffc1af1dbd072628081c92022268a0e4c41b084226720dbc6871ee906ae0f48fb48353111c097848e834f1a343448066834b029c73d41a385d20cd4067419f8dfa1f9c8024197820e114a0c3c03100b61df47ee407780ee3b020c2c057005a))) (q (ReplayFast.packedGroup 6 0x14344d9419989e606640b484a289ab0804078861689a713f427f89b489a3255c27e8900893f024407a441d89e2127a12dc41d04b5133e27789b4893f266c24f89be837706ec24544ab936a13f448c446391fe13f44a043f39f8e265c250898e84d30fcc4ab400184d20002177c2e505dd07fe18f81fe82fb152c0be42cd85d20b3201dc03b1149012617f8048888b0c3c4b8425b882626320ccc19907e10726113825a833307240cc841309e6242a12dc30300e21b920e4c3f103320724209852b088907260b181c90332133c2098941136623bc4d8831105d6144c3bb903b095613c4197895712d226d415282dc8393066420984cf0392250412d84630889133e0cc84cb92f2104c4bd44c989fa25ea263c0b909c906662798198895726cc16789b08333066425144a58a021272251c4ef1215127682a8170893708b4233c229125d06660cc83f189de26720ccc45908ce058c238819907e2246c472850d12990fc6277825a833313bc47789b3033214ac4d8419983360fc44d4813512d20aac16c86330332255a247c4ef128111d62788473845224d2233c46708e313bc222446b982e255a234c22d13ad119e2778459040a110e4a0825b8452249a102cef5065214ac0a383070336118c82586e50886138c2db8fff17ca096c102446383360ca41138201035a156400b4203845a274a0cdc329016a02c4071830483330bfc10082030332066c0f181e5067111861818658859310ec164445989de25ea21cca0d02a10b8e60d8691087104d609a869105c5115609b86ce830f15bc0c344538bae2df2227c6071c8d11362d08066888f15c41b9444589e226d2221c5f111621bd221cc21b053d10c636b84d688530d0473d4287850e17ba212c8e5162e25320ddc1bb09190f9e0eb83e703a10ac60ea82b11d7510860c686231cf50bbe17882ef13cd105e32e83c088131104245807b1ed9100e0818f8a87e725a415489a887e340cc250862687cf15542d743e39b7a011437043d59c8217e472343cf82923d020d1c6d703c2068a144c56f0a9e061a143c1e50405028e2da80a284b30a1c12c8962850f09644b982ad129d096614482868003000412c43cb9bee05ec2d98dec87870c4456f43c186b242a21dec021088e40aa0c7c18f0401012e172804a876f26c425089a88237006c007811a8763126c4e0420d841a185a1d5c9c5055a256207ec0fd04390e7603e8eec85470aac151435386a60ff21bec08520410a3614687b086f3136c21684b90a150dc62848cba86db1424703436789de26aa1b0c34f0982424a1afc5750c29089625a822486970bfc0c6823906d90d1e0c6907881fb03f403c813e868b15ec36a88b1000e193c11c852e85e71cc43f282f310ad0be615c82f88677138413f835b1b510ce60d382fa851b0a3427788108667138c03586e28657079c091431b81560c4c789423d888a08f2154c23505520952113c5dd044d0b8e5b9844105c62b5a186c69115b50c1603981608423178410842fb88820ca40398b7302c20b8e7b684910956407a16ec3290d2219d2146c28d10390b3e17581268597408424084891c510b0606a80d100510ad61ed806682231f9c37e8daf02223fc2157c3771d821474007836285370d841af800f1e210a360b5828c832f18d40cb428d851a1fea14cc2eb107d0a4626d82908527170442b428d89fa20420c3c285030d0a2615582a912a10a1e4af82a713090a0e5308a63154e18dc55840db81b20882002c00501b506e600281b8802f001400b4213800a084a0d3c005034d0126002804884ff001419d427d800a1a020b2c00502c904f6002813c821700140854137800a04da091c005024503be00280ee818f00140634087800a021a042c005010901f6002807c84f300143bc4073800a01ca038c00500e101be002806e80db0014036406b800a01aa033c00500cd00a6002802880cb01947c7426792c6247c1148938848f00ec123400584fa07bc00242618b563e1a08bc0990a92045a11fc099022d037622084a9091d036e06e80db0052048c11f425f8b52075c02181d284bb0e0c3e5424781f22292112c5a31fc108362a886e28027004c007813e8417078457341b9863e078410e81b90daa0c1c0cf806f02923fea0cfc3071d0105fe19386f4824b0b94092417d807a10220bdc3990b0d05e626c839c81170b3c0454125854e0a22087c2e5050d0386000825c81170b740454017834e1bd200ac31d044900163fe800505f64232002c0050ffa05f40bc908d04021ce41718307060a201440080a70fea00541888f131052029c0bd8179162e1cc439d87ef1fe2091c126876d041608340718d04802b00543fa8179110621e40928b1710de1cec00b87ef1d322202002c0050ffa05ec0be8179100a0bec0cf831a800b1ff40be8179004e1fd40bc82e9000a038441f877720f20b2c41440e1859605e40be802706e2005442584ef108d0016152817902fa009c1958ca9012a0024002828315ce03841004005854a05fc17f800504fe043a0d1c32705c1067e07181fc824b0ba41574027860a009a08bc0370b3901d60538f12804b1894103401d820e0ab40d14017802e00542d840178f5e0d1a00ac015004a0a6c00b84a9022e007416084b109520ce429285370cbe354200ec7f510520a6c00b84a9096201d415285250a6e) (q (ReplayFast.packedGroup 6 0x1c4103cc7f13a108160b188f2820f26044a38311139a2444055892d0766273c0ac895b020e068e4e6898105d625bc5e7812715be1ddc4dc8347098e23ca083c0b902e102ae4c0809d8452251a013c02702d202ac08840278156260401382e3020e08140b188f3135a068c18386e91e6a02744dc896f12b6414c103420582e213ac8254107815626b408381a389f62742083c0ab1342272c01382e307d6058c4d6841511e6051c4c089cd060e408477a904b0af6138c4dc809d12b604641568255020e351c11980f103460a1a04ec3291dea40840a38f0f013a08141a243eb804e0b8c1d9c30707650b8e0558981018b272c117892c815705bc06280ab084906960d2891285b708ac490427582d62382055c27512f224842e2816d11d22c7405587370f2a0fac4bd42cf89f224aa13ac27502d6146a13ac4fd08e109b60b58914842705ac48c406186c600440078060841701dc2be8ebd0441053e49d814f129507f66ec8ce507ca3782062d03f004f0314013815182d2044648884fd135903160b78026814713fc47e4027804e273c296804989fa26ca013c4e50092272c4d082750fde1c2c1168947004e26b427e891102c60364479850d08c1009e11689470b8225bc025822f12b624b40c682ff03c2009c0fe846511e5012627282130dae028c4d180c51e6a2694269815102da23b40ac895502220bfc74580490eee0a9414c40c589a603140a8c22f124903160628111845a24fa062c16d11da259c17580c5134a049c0ac85310eed031683084f9133d028e10984e502a203140518110829f0ab449b411182d623f4286816d11c1028e79a816d014604444e9894911ea0c440a7895d02bb18cc15682cc829f0c4411c81730eee0572088c22d0449028e0b683230dae05ac48988e1121617046178e751202413448681af0416136406980a309ea135c220890e818b0314167822f09fa249a062c3131e6a0bac0b680c5029e274c47a815912ba08e40ae87770fce40d44dd81110349057617f82eb065e0a94597818d04d9053e18982eb16961fb43f7822d0e121c2c472894b029e0cbc0ac8103054a153449b40c586261b5c06289d311ea05644ae8e7500920b6c1528074818b0c4c17586d70b822d2c61787e50fde39d439e870b065e0a9410580c502ba048427c82e30755054610984e502a2109614983f189fa26ba167c92f0a1a05b447a41a589f2270a0a8c2eb16961fb43f787090e1608b40a881a5044b05ac47f41a582d6240c7d7822f1e7623f417f818d02da3b3c5e388e082a31fbc385822d0fda1c24175822f05320a940a8893912360fc402588e5084a24dc0a780a7031a040c21441518fde1c2c0a882cf09f24184495415185d61fbc38582990fda1c240b681e102a21a7c1558259034a239a0a8c1e105d61fbc38582990fda1c24299814f02a2040c05382251cf60962112c327054a418482e86f50bce01f45f08535209a0a9c112896a8a6b13e44ac453391ee13e483088f08a630d1c4aa44e59302111626484e48427084c222816d13a11116109816309fe05b448843f182da251a109c21313a205ac2554213842611141f8452f89fe14b60b58916888b11144c0852589fe13960b5890489ab13fc269c16b12111116117822d09f6111420944cb89fe2382222c44502d60364230c20b125911160b58946882713fc48543f1939613fc149c16b1225084e109829302d62682149c213052605ac4e7429387e2084c149816b11e50a4e149816b12dd0a4e22282930fde1c2c20985c117d2029c286822d02d624b474e89468827104c222c16b1301104e0258db687e3084c0b589ca8427084c2698913120a246447089170b820c542868be906de23f411680a71e763a7447f432b89fe277214ac4fd136909d64e589cf0b7a2602109c9a709fe242203fc29500fd06b60d68ad683db167c15d8195177d06d681081b50d3106f611381650a3a06f20f1c461010906f62f0821282e708e40c682ff02e5001e3418b73037a15fc11c814706461b5c00341ad81d6185a038cef50bc2177481081ad00e20ccc30e81e30cc906d677a85dd15d6408419481470dae187431081ad05c207b45c181b484bf2b6c2f280d901b60a5c56b425b865203f456b41e38ab2154426a41678bca059a0dac64115ad042e0c6810a80e306b411390211dea15ec03841738fce1bf4615410b8dae0bfc5a881e3064608e40a38be5021609d4324865d02e602142f08b728217044c086812305822b5a05cc0b90566063473d834103c6042c04681b5208506960d28150800b0adc0d7825f000a2b9c1958faa83b313b42778aa080df01bc1f84199888a0cba037c1d90826103c28c8199064a03640b08133025e058c0b483210996096c4b488ef061e01bc49384e515ee0aac15389b10c9e255a037c06f0a450766292851902d20764277847192f6249c11789ae83b3066428c84710a5607840cd832501b20c8473d90490bce05a412c82bd03b1149628c819915d611c2222c22f0889076600b8de11fce064407981d8843f064c0ec40a38146087c1ef4523812a03d228dc22f11f9146627984a28a2f146c0b8451591c6247c48e82a912510b3e4998931059e247a289c5e31ec1144621d85e30b2d009e0f08026843f07a410f450f856e06bc04a90088a0f02e40cf45058372038c0cf44e591de) (ReplayFast.packedGroup 6 0x13bc4ab41a9817a422c8524007800e123a09dc4ed09de290a003c007027606a4276806f036b08b44e141a9827606d40d480bd05fe408477a857b050d06a624d813b827606a20dbc4ef11dd06a6277815182c623ba09dc1e30d3e06d4188806f036e10d4277815112d24084335843505d20aac09d85890c2d059e15589b315be26a20a8c49303520eda0a0c4f103b1001e00381b4818b13bc4d84007800e193c101864f0189001e0b381f30282080c037800702c61be40a8821109da23c2108c2bb208603b41084141828207ca108c2bb037107ce0b3849a83db08bc471416782ce05040f2c06f03c5059e0b387af010e07b481041e389da0d9a0edc12d047506de15982dc83531b5c0a38ed307ba0f6c2208417034e0bec20481a902260cea0dac4f1036a01bc0ec41b589e211d423482ff086a40e40f287a50bea15cc30b4151845a27520a0c0bd182d04f633882a0825710d478d412585e60dbc0f98f12823f17542ec828c822b0ff477083590569024e6558b7507223272047c093011e00a2083c2831bd1040608082c102c103a60078114804b009c8368025060603a2062c14106063bd40a885e1036901f627386e30c7e047c161864b044e01f478c8066813b089c08f8333058617841af86f2810b034c834402583c624b44ad8981093a415404280c5004e23cc4b784e7013a273479580250dc502764b78235061e0bb415489b9020e2744095866f013a1dd409280d9064a076c3b64107844e408477a857b066503a608f8026810b078c0628085020e06bc15b85a90a1e3c6c0eb900101d21b4c79581b70975041e0428107093a03641909098820f415404281af018a417c5338ab313d2127406c80db0a262b9c19085df058e2ab4083813d1555081e13f81bc810b31fc06289d11e6a081c113905502e2408483880850b4206b2105cafb07f9081e113905502e2408404285a10c2e06b4079903c83fb07f42e98a4a840b025421780f483fb174452241e385fa009a062c027018a0bf44c0414d9d2205320e4c303023d06f61fe83ff06b60f7401441ab8cae0f020d1c3270c96068c77780ef0356019a0d1c5270bd20e720a8c2110391050611381bd03c60502083c497032d028e05184671305028e11682da80e325a433b89aa804f009c0b780708093252c3368944804f01c401380a30092041c0a881e120be40fc0b5816d034607f418a8205122a23840ae8ae31201081681f905f02d605b40d184ff03fb276c48c88fb0626057461b896083470cac48b404980e201240d1899c83a7167c30b41a389fa134a024c07100921112055c43d06462bcc37b868b0d1e177430b8fe700cd012603880270146054402484ff04da40fc27f852d05d60c54055815d03a6029c8478f130e760a943f786df0c4a0b140d141d3a07e13fc29683150156057460b81a28373063473d8421094e0d020d1c16b120102ae0b68274809302ac10980ab04da02ac0b6843d0092029c0b588ff11c20c4478982ab0c26185c48185dd0b4202145794049815601240d183110449068e0b6843d04ea05740b986130c2e305c10085dd1fce068c76581cb03f9068e480837d04b102ae024816d034602ac0ac831302b60bac0dc908f1e261cec15287ef0dbe189416284d0837313f447741a3809202ac053815909fa11aa024d03f0a5a40fc02440ab89fa26c2051c071004e028c0554173886e409a051c0a320be13544d340a38146041e82f85251311028e0b5905f020e028a0a7c20b06ed041e0b5816d029e041c297850d0995041e0b68151029e05ac08384ff1229041e26e831502d613fc4708af7055a3a9c083414f82d6417c255410789fe2402055c14f004e01c4055816b020e05cc48d850d02da23920b9c1730147028c49a41738452068c482410782d6053c0b6843d02a2041c48d850d11c9041e083816589922412083c311045223f4498816504ce0aac56f84f9125205e408341659de60b3a055c07102d601c401380ab02a310f478d40ab80e2009c055814f92f22494114893e815702ac06784dd1d4e0542055c0ab02da042c1228165029e05cc0d1c4ff131105ce1568167845224c20b2c1651276246c18d88e482cb132427f8472815702ac0b28049122d059611384dd087a05440b285e106be1bc20a8c951123a08a449b40ab8156033e4c3893304522532055c16d087a02ac067810b920a23f411488fe819f033c0858111930a24c4114894a8217099c12284f90552041c0bc8515128608a44be410792fe24ac1148944819f23a4471822911c902ae113843d09ba2bcc106808480e305440388111040e14ac4e084f51359009601289b880e3009c4d0898100e202ac0f080cf139e145c06c816713a20c545738172819f02ac03889810a0e067c47980a7211e1bf43bb810712222bac06c89d103722f3c0674107a0be09aa055c071139a260449682e70156273c2e3850d05ea30bc47987ef0e16049c4b7831f02c624440ac829912b60a9418081ff047213fc0d78f5d13a202140ca85a103a502ae4c0892d00e2127457580d913a20c540558bcf15ee0812055c321153d01c64c089470622041c055892d00e2273c0b9810b040d05ce4e6898112de2f3c0d182d90c66256a085c9cd13020bac0b188f302ba256c0b982ff0472042c0c6877713720cbc69a82a51b0501c608380ab125a)))) (q (q (ReplayFast.packedGroup 6 0x13b4037807d209a13bc0a386d7135626a40638ed3095a014c856407d80fa06da062c0b300d607940d182068167146427680b300d614ac0da40b38446146403584ed0a5625fa03ec1630a3101ae06280b3021a035c06781e502221ddc3bd86fd0ee601f424981e3028e1b5c2208ed303560f6c1ee81a700a62dcc7d490ad0afa01aa03ec1e500fa140c11384ed03ca106c21181511356065c4c6411189da0ab417281e500fa012c81d8311022208bc0cc8135138504460888135123e067c49c411192da24ac282894481af043405982450446079403e8163027604440ac822f11c6035c494415980fa0c1c05e8e7d1d023ffc83285ef16e618743328559040104ee47a80d7137504464be80d711d1043611184a50167031410380cf0166079405e82f10c663a640d982ad0fd60afc3b0825303020802067c22308b102ce06280b3019e13b4319810d02b20b7c0b1890f1de6240a086c0b31d321fac3b087ef0c6613b406782f1048a088c490897f02c63bcc482825912c6029411a904f03e21dc2059c0cf02c602ca067c223019e23a427688f711f2080c4788633055a408434882d911cd033e11182ef0476033c82684ed08b20444498825d021a25ca088c6331d320ab40ae87eb0fda0afc3b0870904a610e40fa8224819f033c111823b204219ac177898713b213b406c89c715ae0c84090897505161d9409340cf8446033c47488e511ee06f447c40cf8476088c17784ed019e04ec0888e990fca1fbc385818b03ba24820c5c18b04cd04ee826822304b609740ae8311027604d44a1425d937a04d44e2425b92fa04d44bf40cf8446033a11dc2231a29077649d81dd12c5080e10188e8844f13bc4d7422589de249a111c1690a31087e2bc829e83bb077418b420d81ce032a0e9c1d30c25076633f8f18800f001c0ec420789de26ca0cfc0bd033d080e47088f902b223da0edc0d9064a10d40f080bd214a080c10e41d7825607920dac1b51289005e82e85e7002d06f618881b3a07639c474c41b189c206f20cec435035101f60e4807c829305241de41978806426a0cacaf11b5904967018d4908a23942086c30f05d208d408640c7818e3bd2089c1f71bbd0436153812481af12840cb40d386ca02d62a98616816713cc48b40b18bca1e92003c4f3000e128a052c3130632258a045c44f1c8101be0f380d307ba02cc052402b9cce17aa003c02b00de0914003808b064a051c17f81e101b23a0405a80b108a60784192821d0caa2cbc0d8815680df022c32d806f02c613b40ce406f80de04ac015406f81ae05a4276806e81af00ac15d8245000e00ac045820701b21954192811303b6043456b820d1dea3bbc077819517f6035c76b410d864a195406c811303b6081c086809d02c10436192865501b2044c0ed8207036604341398271058e087411181c103ad06ce06c81b301ae087a0d9c325028e3d74138826f0002079c014808d0365076e06c823903b63e2410fc2270051081e256822504a9044e1ad81131ea63e4a0d9cbb7036617aa037c06f138625fc117892a833b01bc0ce4203837e03d2045c08b03c9075e68586ca836706cc2cd81d6811700ac095808a829b02dc1014141886a185a08bc38f1c4503f626290408117022c122800701b22b5c192802b1dde3bd407787af0a56004c0b18ef717f5022e12280070056022c11c80fd155d022e01582bb02c60914003802b0a0205042d6859b043e12ec04586cd0d3a045c0e086230299045e74880da8117140401585ad0976168c122800701b20f8419286430116081c0e381c1022e39b4041823b1b66394c19f8e06822f0f8405b841d022d087e01585ad048a001c06c840d05f20f841928161026604bc12a827f0326127c207841d0a06045c3d486c10dfa09cc081821f09e239a447d421f930e36bc47441179b6634a47298cf503f2045a0a0c245000e087c0a0825581b20c940b08133025e0c14113c27f044d087e048821e8117088410e8573011508ee4c884950932263a07ec0d901f9010e0219014846707a4111402b89da00aa07ec1af15ce04c4159812d03ce03f4014420d85aa08e412d40fd83263e7c1a0409d85aa03f2029c441028e138421883db013900ae01580530465081e06c83251d62036c10e8e911d1e15f404540c99a02036a029c245000e0364192806f02c204cc097827f044e0c140298225093e0f8406c815b041203cc21783f31a5232ec02b80c880a701bc13f850100a609fc1a984c309c2081a029c06f0a0203cc21784c302260d6c0c98052833b267c10688f080570914003802b06cd032607880f319ea32ec04c802d01921c8c37d90251ca500ae06c8ad720420dfc77a85e7064a08240378481090e069c099812f07c214ec20b827f044e0c14015835d033a08ec1f9842f011e0f4211dd02115ae12040ad82cb1a5233d47038db300c6026406487231d461bec1a4825d015a0fec041423389e22722113c1e71ab108962208eb48427148428e869c81770c0405d421189f22412106c92b0a1a271a0ddceaf0375001e27980070945074e2ee81d300cd07ce27086fd0fce36bc58b8ff10206029c31283ff099a07ca101c0f31f2106560ca8d8a83e713841b0846c800f13bc003816912f504f6155813c813b0d6c1ac833880fb4084273843500fa0c2404e861d041a1992003c00703b3) (q (ReplayFast.packedGroup 6 0x2652083c05313350416159834a81870f84013405389f62632010cd07004900060e181c5018600041ec80530042035a029c10700a504063058e5880a70a3c0e281c300020f5c0828101090a0f6401383f7051e0714102879900a504160a38f5110e902ee1ef85b5046500060e181c50176030c14780791d76070c000810d021e045408882a502d207c406c80f5014e041208ac16b021f000448384ff09fa2a02086c19f11d6137c28540c3838604040e283750b0a160c049848b098a142c0cf40538c22014c0da400182020a3c06181c30001030e03c86f9037603fc09c402186a2009a000c101051e043415d8001004102ee75e8092800330dc0b5800080430434147807902020c9c15c8f511d7204e401087990ded008636b832717b6008406181710176052c07a81e902aa0522061c0f502da3434061410d82020434147831d171a1b5c03c833120ba1bd43cc82170bce090c83b81a705c23d443eb410d82020a3c15e852b00f204e407f9061037504067588d53020207140e183d7017d041e28584db004d04060e281c30125038e21a802681ab10ec2914093812604040718107193d02b60f281dd0b862572037c06f004d01fe1f2878f0b2a088a029c0d507aa17ec2ff8e58800f16642264003800605a4056400380fe08ec0038003064a03640f0833700a602f40134053840206fc08a80f4800f0364029807f021a001c11d410d80a606f403f810d03c6036456b8121064a043c0d0823b03c20cda03fc22f0219014e086805300fd04562178026821b05a4101410782020e3465a41018126038c1d1838b1941038e1d383a5022d024e0498b7507520e4c70c401f81c60f2c0bd801e81df041c76540e38796038c1cd83831941038e64a838f1bdd03865848ff30de1035672f8e5b0c0a3922068c0270143136c05040c5852606d2056c203045a089a033c5c30475001e56b83290dae051c0f08e731cf6066c04e400382d202fc2fb80ad000e17c407080c516d602f405f8e5f15ba429430381911cb607040e58dd51bce01b4001859b1cc6019c1408241037902b6104832501b2038c0f0821d1d7a009c0f780bf02b60f8405e90a5037e07040688d2b1c5a33e465f8063013200b406a80ac81c701fc10140e181c2038a062c5f7087e031472440e3846a08b40c540e1845608bc0a840d59a1e1c62068c6071c62181c1ca8cc4818b106420f8224817f05ac0cf40b98866009a050c4330a15020e06b84d680e70664318818080db0a9412c80270406068c15681e300e6051405c830102c602fc11d8249045e08a40da822709fe01b40db407384060a940d182ad03c606cc12c8171004e00940d580730476020c0da80a10452089a050c25f09d2024684c81b68107009c01281ab00e601fe117823a80e702f40dc406d847217940d78af503fe0c3403f822100da3cca000c025008205a481086891dea15ec12c8329028e01cc041816101aa034406c80e301d602843cc88b10a3e16d401383fd022a0ffc75584c50122074406290850002055c08040918af60af407082b1031e1dfc2464083804e020c37c804102d24084097815f026601cc77a8329028e09fc2bd820507ce0af4458851f0b6e16bc07082b0810701040b4902109021224097815f026601cc3448ef501de009c13f820504aa0d74041813b03e208bc0864073804a01040b482590652039c076809102c201cc09e825503ce096c10e81c31bc904f68108ef5004e35640f588b0808305a4295832900820584099812f04b2009401381ab040606f40d1827f086a0c3c0d88adf040d010629580e703264084344813d1dea177402041ad87fa009a0c9c15f035904f606c86f902be05a407380d101aa0af409e81d504ae098c0c9905b005104f62d081a70bba3bd2093c027035606cc0eb8203037a068c09e82eb024e081c0f9c1f30eed099e054872d109d063e35e8f98816302dc058412b8256009a05bc4fd029902c61a18025016e09240b18169036606ac1018daf0dfa1cec3bb87ef031e009c133823b0452089c27b80b1036d063e10180250356009c0da8e77045a08ec11380bd1d3a078c0a6804b09f606f402981b6816f0d0c01381d7049205a4101826b044e095405b826d036a08bc0c7823a84db009c05b80d9086a127a135c027045208b411d81b504cf02f421a83fc84bb0f24022836483fb0e6c12e4007800e07f2012c0070049097600383ae84b7001c50c4259800e2f3a129c00710a9092600389108477001c4964235800e27c2113c007128d08960038a968447001c2154207800e26e2101c007130107c60038a7883cb001c4fd41e3800e256a0eec00714c9075e00389c0837b001c4b741b7800e27420dac007139506ce00388f28357001c4e741a3800e27320cfc007132506660038a2a832f001c50f418b800e282a0c0c007145105de003842682b3001c5514151800e28ea0a6c007135904ee0038a8a8223001c546410d800e2842083c4b32015041618a8f1281af1b6436d8066804f001c01340cf866a07dc0fc8cd481370bac3838f13059a0dbc3ba87770b76170437e8daf020a09243b6809b015a1c641168176818f0fd480740c5800e198c08340b3829a03d2003c4f1000e133a03ece7f069901ae117892280a7078419380d9043a2b5c14b9020800f001c03581d70a3201ac05980c503ca) (ReplayFast.packedGroup 6 0x4446d681c50b4214ec0d481430232091415c818901461cfc3a385f31eb6020464e8b13190103761dc8555003e073c2a981111b5a07142d285a30a3a009c1f083fd213a3afc58480dd0a76130c224814703ee391a0a3cf010e8e1e1c1a68c931b7e359c0c38dfe81bb0374082414588a2091a09fcb09076a0714110817f1dfd04f609e8c9d19023ab4657413d812e04dc16b8dc28277386c04b8cac814f369c04b8c7a803f168400f80c4810f02fc662401f8b4a103c2aa8553003e009c1fe8143214a029c04381b317d2033c2e18196810f155401390a5081e154c0a1801f0b4a05bc0438609081e11941fe4087819e07b44f2401f803e1694067816f010d007e2d280cf003e021e0128158803f1694067801f0aaa15440438d07153242941178a22810f154468389868033147404380191d7d04e67008cb301aa390209bc097017e387209ace491992396c050909d1c6504ce81b8ff318ce3422098c1310122028464d4131994e02fc6fa40b98172387c65880971bf904be78e8184825b331471880971c1d049e0938e03011e3822093c0d50096393a091c123194632dc0498c968247048c70180ab1be1048e02580971c4904466d6874b007e324a05cc0b91be6028464c40b9817e0442043c51f06b20f7a036ce3b1c36425c6b6406b80d6381c71e80bf197501ae0358e010172326a035c06b009632ca020ce011966025c71040038082000c062404182461bb40438041040e000411381a302d201b41e182028083048c013816303660bdc0008227086a1bb4043816900da080c188804103e60cba020c1350081048e0b581aa822f05bc0eb8169022d048627d814c8217187483140c587e20312080c6090201021e08a80870242005601381230216417c00a81a502de03ee07d851b045e0b3a085c127021605bc26484fd0885042e093816f0215049e013812388660a741bc81a882430454043801503ae045e27c8248810f04540b580270652000c0da808703b210d429081d2822b0a5448c816b036d01ee304807a821f326c0498ca6813f027c0874111994a0244658410f87de0f7a086c0811e3a0192083c065050a3ec2082c1531f4903fe007836481f708444bf406780ce06d2074c3810b1d036e1c0822281b30e041a4404b873e012a06ac3a10095033e20c804a8193104402540bf8736012a05dc399009502e61d2804a81670e5402540ab8726012a050c38f009502761c6804a81370e2c02540978712012a04ac3870095024e1c2804a81230e0c025408f8752012a042c3a70095020e1d1804a808305ac020407f873201fa03dc03303f901e6079820c80eb154c12e406f9d520092029c01b01d10056029801480d70e5c0254015a0c2089c00a812b0369005611680150405014e01384b1014101360f7820b019d010e0fb8549041e08c43ad87590f8617cc1fc4035a0ca3afa00fc41f0095004e1b5804a800b001466b81f719d100160fa86fe80030c9406c816b000606d40008161026604bc013843504fe02cc12a400182d6000c0da80e302d603640008005000606d400985ab0096053c03a84c11f56073c6de401382d6000c30b81b4800b05ac0018f1b03690006009800102d6000c00281b48003004c0008c6700de048c025816b09820f8a000c013026205ac00181b5000203641928381003e025c04281e70bbe178c680821d051e0a5c01a85a7096e115201ac16902d60364104806d0099007e009812d026205ac00181b50002048c04783570a223acc42d40138c82000402180791d6204fc07f801302d6000c0da80d9064a051c28980950b560f5c029845b069e0d5405d80828027058c0b4816b004a049c0b58003036a060c025804300f204fc07f80fb1d6205ac00181b501b200040a385df0bc6085c09b85a9003e03b40df81c304e601ac0b58003036a2bac03c813f01fe03ec009832501b2027432080350d9e3f241098362806b116c004816302d205ac00181b5004a0364192814705c2135c18581db0175007e07a8093006a007c22d8d9309ad010e0b58003036a010c06d406b846e009a021c5e5012100060b58003036a000425d82c9097900060b58003036a00040258c670dc20f8c069400182d6000c0da80010b4e010c07683d71d6201ec064404382d6000c0da80d901a900060b58003036a0364192807504be01ac000833703ce048c021826080d705ac0b4806d1bc601ac1d8407582d205ac0128163024d01ae27b81b6809b37846f58d1d1bba15b4026405387a6007c025c04b12ee05bc0cf404b80a608b405f804b13d613f451e40538096067c03580b9132e014c51f8a91062208a41758a1302da026c4754053809624f40298311045226644918997033e05b4475810712ca04140558e6f00e9041e0cf816d11d605741558f13014e305c4a94053932e012c029819f14822a54188822905d628540b688eb02ba041c52f40b9809624f44ca80b90452248c0cf829d033a009a035c04b00d608a449e406b80d6067a05cc0b9033d026e04d8107820a063415189648097012c117810d020d026e548815d14b5012e083819f02da067c025806ba07e248a025c09b0eee02fc48388eb05d2417c41f804b00d6284a025cc371cde265c79a89650096254a04dc8eb1332417c4ca80bf120e043c189809a821f01ac61b89528137086404d410da0be))) (q (q (ReplayFast.packedGroup 6 0x8e3c2871b01b5007e0fc8c448007000c09081b680070094001400d8aaa007c0118dad001a154c2a885a10b4a147401881d11fd6391c7008dc91c4200a40fb80690e7e17f42f981431c9100c600f80230aa616940e38ebd008100a601f89fd02263edc0fb8e44804703cc00685550aa616842d285a30a76014c75e803b087e0f840118123007a130c2248029191a376c04b8dd6805300c485180288063369463b80971b3900a66f88c9700ba00c2011c03b0aaa16942d0843f214a008c01285550aa600a40cc81f71b3d00a62d08066804700ec2aa85a50b4210fc85283e1004a014c75e800d0aa615442d1853b005201ac011805700a231d202bc1f700e6015a035c03b0b4a168421f83e10b4614ec0358f7d00ad01ae2d285a1007610fc2aa90a5004a014c75e800d0aa2029c035807d015a09cc08180b080fb093c058406b98e2025c6c74057a16642d201dc509007500f62a88e2f1c1a025c661403b8b4a014c75e8553007a00ea029c00d0b4216942d1851d07cd014604b8da0806300c405740298096124c0118093089631cc8518c8a804700a4011403d821e02ac0258df4805300a464c8093194900ee1b8836d012e38a2014c0ab009637ca011ce051c4e025c65c400d80a2008c107800c804700a40e28dd2801b16942a88555039e00ec011803d005242747dd80c300ae11bc29d806b001a39446bc8dbb1612398414481f501e233ea006c03d0a7616942a88555039e008c0148fbb0186427423780510a3a3afc02b806b006600341a687810f1217cc38281df0ade39845848db1143a36440c48d4919e609140a98052801b168c2d281cf0076008c01e80291f76015c224800d01ca35c2006c03d08a2112429d85a50aa215540e7802300523eec061909d08de168c01d80510a3a3afc02b806b0066154c006807d1b6234dc7d2816d09850036224873f0be6003403280991cc22c24092810519e501f622480330a3a3afc00d846f0a3e14ec6c88189048a18bc31a806d1cc22c242418c0b024a33cc04f811c80db15bc083406b98ee31ac6618cb7007e2c24730856f0c360194142874d0ea23a8c764876f069a062431a867880af012c662402980a200ec0e785550a7600a463e80c301e207dc11f8c48805301ac01e803300ae008c1dc8051007a00ec0e285550a1236346ad820f005203c43c08cdf01320032035c06b007a073c2aa85510a7631f46658cbb007e04da035c03d0aaa16940258db300af014402b804680a300f401d8023076a1694028804b1a52168c2d2803b004601ac02881c507720ed42aa853b0a12130468c8d1b1a0611f40fb81871a5d01ae1da8d2c80a300f401d8023076a07140e785550aa216842d285a30a3a14ec6268c4b18a2314c01f90b50e7e1d1c2f987871d7e030c02a834d1ee2112c028813f189d011e0188146807b154c70785530aaa073c01d8023076a326c6cf8031065a1d1c7ad8d871a3d008e2d285530aaa00ec011803d039e04b46fa8c9b1b3e00c4196873f01d617cc45f8d1e807b07146e0402380d6030c011803d0066169404b803b0aaa15442d085a30a760084284843f1b5638d402390a503ee1d1c03990aa80d7008c2d280971c61011e6d590b51c6100f62d28023012e012c7144023839e15542a8853b004631cc6528ca3007e42d43a38787007a327c22580dc807b073c2aa802318e6328c85a87470f0e00fc01d8509005316942d1853b0051008e0e281cf0aaa16942d1853b0126008c0368c8318de321401f90b50e8e1e1c03580298986112406e40238f021cfc01e803b039e15542d285a30a3e14ec061807d007e27f485a81891ec60d340118cb7048a311c224811b02322a74023809f097e130c26f83cf005101f60e78c7c80db01a42f98b131ee20824028c1cf0b422f2c664403d838a073c2aa85510b421694036803d00a2029c6528c8719860cb4791873f0be62c4c7b882091796331a036cc5b18b2315c62f8069007e0cb439f85f316263dc41048bcb18c101460368451039e15546398ca304a207dc061805080db114401e81c5039e15542d0853b01860d343c087890be61c1450e8c6f00d22c4c7b88209179631e2035c5090075016e0348446807707140e7801f0aaa154c2d085a51b5a044401d8081065a1cfc2f9813d0b4a16842a9801f039e07142aa8dad00d601f401d855101720444040832d0e7e17cc02d87470f0e025c6a080c302f9016e6498dbf1bda0b5c58980a31bf500ee035807d0aaa007c6d681c5039e154c2a885a50b4614ec1dc805b1bf2324c6df8dfd1a7a359c0fb80f9030e00ec6ff844908fa12fa02dc06b06d201f42498555003e36b42a885a50a3a016c722806d028a351202dc01f038a01ac1dc813b00b615540e78553022236b40a3cfdb0659016e02d80591abd04ee035807d0aaa007c0e78dad0aa232c462e814518d101ae0e785530b4a01aa09bc32d08961d1c3c380dd81860d3203ec07d004d020609d8df880fb03742aa801f039e154c0888dad038a16842d283fd00fa3e14040407d87c214ec224807d028e05243a682d7026e2f2c1048b131c3637b4750832c82933a8c764834d065a37e203ec53b192601f409e4081838a03740e78c650101051e6df80971b8504de09b8dfa827b324c64e8c81027a050e58980a384122f2a040c5530b4a03742aa801f039e) (ReplayFast.packedGroup 6 0x7ec7558931126624a43188e4a803300940018e01005200cc75e8b091b92393402c810c800f00940018023005e01a401480ab0bee15dc05f8bd7006a032475e8ec5213a2c2413b8dc1003611bc00a84791c2a347c142840b1c22006413380431a7e367c7d2811b0e9201f411e906f000d00d60148069014a02aa017c0250006028403087f11a8600bc07c8059007e011c0548dab0e1e3fe40e58727089211746ee8109049e38d2011c027017e01b4027802500d2000c0118afd1ba201dc81b8ff301c234ac08a8e5d026a102c10a807102660122011cc23009e002400a847d08f20fdc7fc8e5d19f236e475e80351ba215240fd81868007000c05a8d6e8007009c0018d69081e008c028855300d635ac04d80a11ae631b403487f11e12071c7b48d31002a35846bf8013039e07340188d650076356c1398d8104961002035c0510046000c6b4840f00c33b1484e800f002a421a028c02307c2000c6b4840f1aee021404e808318da35ac6b98f691db201a47f4808d1afe36046be853f0d42159c30d85ff0b1a18543db87b911aa014455a4023800635a404b80ac800701840118027000631b403d8d7a80c3008c1a1840f017e01841bd8c6c8047029c0358022814f35dc03f8cd280d7182c6bb402381da103c0358d7718da009c01983e100463bf203fc60b00fd025e1e38c6d077e35bc1d68d6b078a35dc04b83e1075a35ac1e28d770ac60efc6b78d7b0a7a181406d879d0f7a03a204bc0a71ab6176c3028d7a811b3b647f486f080b73e347bd805a8027019c0528013009b13f4487401f8032065405081f7003d00f610d8858801b04ac04b802501c60234059845708ba117c13c803d001a166458381cf039a035c8188273214a029400980b912560834139804d0496093419e82d2817301cc09580e314ae27e41d5804c816703b407181ac8163424407e4021804201bc08540ab8aee014a052c073016604540138067004a02ac34f80a3016212fc77980b9039225ec48580a502ce25a205cc025014602ac34f80b1097e3bcc02e80ab04d223ba058c06701c6005405840b380ce104a058c90b09f226aa055c12b1361025e25f80248127391c71880911c1d023e71b8e4d01423332045ce211c5a02ec6fa40878ac2163478a8064810302fc05d8cbe80db326c0428e0a80d735bc05d8d7680d3015c78d802a80c302c46b5404f80c202e402780a1197d01867208e21016632ca027c09d0171012e6fa809d1c15010601380b507f900de05a8040805b02d40144019803200b401f4035805a006401a8ca3195a027465e4035806a02140508e2a806b38fc0598e1a805b015c00c8cc51c6202ac72940198032331401a804b005900d60438e46805b015c7294019804e006401b80351c1e013c75e8dcf185e00942b58b091aea398414280650e9a1d447648f4700c211bc23c809f109e0fdc7fc8d4d19ee36d4066802d0a7614740c48ebf048a046a030c0251612398475e8dcf0ad635d403287531eb6033c22f80a91a99013e7078027003200dc617909d1d8a003c8438ed307da005201bcc191792154c13e40358032325c65e85530aee00d450b8362806b01ac2a98acd185e4274762800f06ca027c76983ed0101006600c8c97004a013c04f829b009e027c7fc8c770a8611fc635847d1cc211e4049846f159a30bc1fb8c471d7a00dc64280650e9a3b240c4824500be330c7bf803480bf1a84036404f95fa321402b80cf195a025c22e8cc300ee31442b58b091fe631ac7308cc1050a1a8410a840b14e204cc5234019818a0214047805f1c76006457e8dcb18ce40dc15780771ae239841fa8d2700ca04bc6794019811e021402f8e3b181630bc027808b0882135c1f6801900c1013e14d8ebd1b96031c679846f181630bc03583ed09ae3e742428e611ae20a1403287510ea63d1c7ad884f030a3524693804f00d209da02fc08500ae0344237809f08fa11fc7fc8e611ada36b43a58ebd00b2150c6e3828500ca1d343a88ec91e8e06244278129048a351407b805e81a3015c57e8dc7019e025c22e8e4500ee15ac5848ff31a4635b47308e43042a0a14350894b026625ca067cec106ee147407f40c5810a162409380571bf102f602b80750c2e00aa05cce2d010a329a036c61b00d902be2a781f5015d009605a8025004d02de2b98052816b038c01540b19ad202446b740af87ca08fa012c06b0101000e0128002815b0a4400140a781de000a051c1730005027e2548002812f12d400140938962000a045c4d900050206285800280fb137c001406b89b6000a015c0c50003000c000802708660404045401582f2000a000c00301a2000c0358001004e10cc00a802b20ba045403e8e49019e104a03ec5cf082500ae00184af002a01ac82e8115000213fc27b890e802b000c2fb802700d600042198573002a1dfc1fe8003004e02f403585f7086615cc000801500a6000c257811701f500560018573004e136c25c84b5002a00ac2f590870b6a33ba039c16f000501ae001816b02de118c11681648057000c26d8573005501a628e836480cf05ac001405d82da000a02bc5090005014e00685ae802f0c9c00b4051823e1c6c0bb4003800602dc1244041816a385a01fccc51c8e0284718403d81c6185a01dc031043e16ba018c00d1d2900a60988040804b10b426d83cd0a15)) (q (ReplayFast.packedGroup 5 0x1c23f8002800f00040168005800e001405a8001009d001e01286390005001601580a509ea00ac0028025014a027c033804c800b00ac2a9802500d202d425f8ff9212201d47759087214a03d4033805d00e600440078613203e00f406f81d1002e0014471800300d23d44159811512622484494801d1239001605a801f0009000601280e70012001c1e383cd016a03b40008e411c02349467880c3013200e42a080b501b21e1438e90251c8d000600582531c1633e40008264801734ac668807f1a3d002600383bb078e0f3405a8e211bea38b403f8020800f02d40018f370016001c1a18091011607346d580e701da004a003c00b00063cdc00380090095001e0018f37001a0054003400d80063cdc005801901ce01a46fa8d1f00c6101c01181770f2e17cc781801b001a11bc24083730ada385200dc053039e00c42bc801b1c2a02246e040238bee180c05b8e1080330f845838018801702d40118e01001600241f08b06804702d40018f37004603b4678834307d2024a005c0b5002a002407381cd038e03b403c8d251b92002c6784023816a388404a8e41039a36b42a7827b016a07d411f80e71a4900860768cea803737740488dd8802702d46fa8e211a4202bc67540038026000c00cc0ed0081004e0018045016a0064001801b000f001c009802a803700941688015816a005405e4007800e002200cc01501a600aa004c02b028200da003c0b5160e01d40e383e1002a039c6e281cd01da164c0654003804a015c0128003000e16240278009003632cc05d8c9b0b12013c0348019097e11bc23e8ccd1d7a3afc6448f7f00be332a00dc00301aa02147008b091c9a006c5028e4a8037021400c8069097e11bc75e805f1b91006600a83768013001c2c4804f004a000c2ae857d0b0a1604378801901aa02147008e491b92393400481751c96019408a853f0c361a843a680870b9a0a3200cc589009e16042c2857d196633246448ccd017617fc64d8009199614fc350808680131474294806908ba4194037865e800f001c65f80250006009c0048ca700c23af4762909d1612322402a846f002a333414280650ea23d1c09483fd01f204146314009800e32fc01280690006009c004805319660da40098131002a154c00d90871ff2424401f8021018231f462481fb1d5624c449989290c62332a004ccb30af215cc2bb857519123324653808f050a101423b805a800f009400180071c8200643f88d47004e018471080091c9a006c2bc8f4b1b91006e03080690efe004c00a80b1092100260048c05004e0184710855300d200c4009801508f60fdc8438ff91c8e008467880c11b5a) (ReplayFast.packedGroup 1 0x2028c01540018002000c002909d000d001600280b5027202040364003804a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24918 : (runProg 6 (evenMask 217) (s24918,get4 s24918 0) p24918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h46 h47 h64 h72 h76 h80 h84 h88 h103 h118 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u41 := (R u47 (R u45 Z2302 45) 47)
  have u37 := (R u47 (R u45 Z2303 45) 47)
  have u61 := (R u47 (R u45 Z2304 45) 47)
  have u13 := (R u47 (R u45 Z2305 45) 47)
  have u111 := (R u47 Z2382 47)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24918 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4070 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1144 u88 88) u118 118),Z5442,(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨(R Z1975 u118 118),Z6620,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u24 Z2847 24),(R (R Z7747 u64 64) u128 128),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z4410,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1369,(R Z5767 u103 103),Z1369,Z1369⟩,⟨Z2225,Z6810,Z2225,Z2225⟩,Z3031⟩,⟨⟨Z455,(R (R Z4924 u12 12) u76 76),Z455,Z455⟩,⟨(R u93 Z1532 93),(R (R Z6098 u64 64) u128 128),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2435,Z7054,Z2435,Z2435⟩,Z3320⟩,⟨⟨Z883,(R (R Z5007 u12 12) u76 76),Z883,Z883⟩,⟨Z1818,Z6416,Z1818,Z1818⟩,⟨(R u113 Z2615 113),(R (R Z7397 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4106 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1197 u88 88),(R Z5484 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2044,Z6668,Z2044,Z2044⟩,⟨(R u113 Z2934 113),(R (R Z7775 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4510,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1411,(R Z5827 u103 103),Z1411,Z1411⟩,⟨Z2254,Z6850,Z2254,Z2254⟩,Z3054⟩,⟨⟨Z512,(R (R Z4955 u12 12) u76 76),Z512,Z512⟩,⟨(R u93 Z1591 93),(R Z6150 u118 118),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2508 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3382⟩,⟨⟨Z936,(R (R Z5024 u12 12) u76 76),Z936,Z936⟩,⟨Z1834,Z6500,Z1834,Z1834⟩,⟨(R u84 Z2667 84),Z7532,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4206,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1293 93),Z5550,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2110 109),(R (R Z6710 u64 64) u128 128),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2975,(R (R Z7807 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z292,Z4616,Z292,Z292⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5996,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R Z2293 u76 76),(R Z6874 u118 118),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3092⟩,⟨⟨(R Z563 u76 76),(R (R (R Z4971 u12 12) u76 76) u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6220,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),Z7257,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3489⟩,⟨⟨(R u84 Z1019 84),(R (R Z5042 u12 12) u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1856,Z6544,Z1856,Z1856⟩,⟨Z2748,(R (R Z7596 u64 64) u128 128),Z2748,Z2748⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4342,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1346,Z5633,Z1346,Z1346⟩,⟨Z2178,Z6760,Z2178,Z2178⟩,⟨Z2994,(R (R (R Z7848 u64 64) u118 118) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4904 u12 12) u76 76),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1499 93),Z6060,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2360 109),(R (R Z6970 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R Z776 u111 111),(R (R Z4990 u12 12) u76 76),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1760,Z6284,Z1760,Z1760⟩,⟨(R u49 Z2577 49),(R (R Z7331 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3566⟩,⟨⟨(R u93 Z1070 93),Z5100,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1924,Z6578,Z1924,Z1924⟩,⟨Z2818,(R (R Z7711 u64 64) u128 128),Z2818,Z2818⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4084 u12 12) u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1148,Z5454,Z1148,Z1148⟩,⟨(R u47 Z1986 47),Z6632,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u24 Z2856 24),(R Z7754 u118 118),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z4430,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1382,Z5778,Z1382,Z1382⟩,⟨Z2235,(R (R Z6817 u64 64) u128 128),Z2235,Z2235⟩,Z3037⟩,⟨⟨(R Z483 u12 12),(R (R Z4928 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1536 93),Z6118,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u80 Z2479 80),Z7085,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3337⟩,⟨⟨(R Z907 u20 20),(R (R Z5011 u12 12) u76 76),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1822,Z6426,Z1822,Z1822⟩,⟨Z2628,Z7495,Z2628,Z2628⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4114 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1203 24),Z5500,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2055 u8 8),(R Z6676 u118 118),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2949,(R (R Z7781 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨Z265,Z4538,Z265,Z265⟩,⟨Z1417,Z5845,Z1417,Z1417⟩,⟨Z2269,Z6856,Z2269,Z2269⟩,Z3062⟩,⟨⟨(R Z536 u12 12),(R (R Z4959 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1595 93),(R (R Z6166 u64 64) u128 128),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2512 113),(R (R Z7157 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3417⟩,⟨⟨(R Z959 u20 20),(R (R (R Z5029 u12 12) u76 76) u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1838,(R Z6516 u118 118),Z1838,Z1838⟩,⟨(R u84 Z2672 84),Z7537,(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4232,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1317,Z5568,Z1317,Z1317⟩,⟨Z2136,(R (R Z6730 u64 64) u128 128),Z2136,Z2136⟩,⟨Z2982,(R (R Z7814 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨(R Z321 u8 8),Z4658,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1487 93),Z6008,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2316 109),(R (R Z6880 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4975 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1735,(R (R Z6232 u64 64) u128 128),Z1735,Z1735⟩,⟨(R u49 Z2529 49),(R Z7273 u118 118),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3496⟩,⟨⟨(R u84 Z1029 84),(R (R Z5046 u12 12) u76 76),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1860,(R Z6552 u118 118),Z1860,Z1860⟩,⟨Z2757,(R (R Z7611 u64 64) u128 128),Z2757,Z2757⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4356,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1350,Z5652,Z1350,Z1350⟩,⟨Z2184,Z6771,Z2184,Z2184⟩,Z2998⟩,⟨⟨(R u72 Z386 72),(R (R Z4910 u12 12) u76 76),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u29 Z1503 29),Z6068,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2364 109),(R Z7004 u118 118),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R (R Z4994 u12 12) u76 76) u103 103),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1765,Z6350,Z1765,Z1765⟩,⟨(R u49 Z2587 49),(R (R Z7361 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3582⟩,⟨⟨(R u93 Z1083 93),Z5186,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1943,Z6586,Z1943,Z1943⟩,⟨Z2831,(R (R Z7731 u64 64) u128 128),Z2831,Z2831⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4091 u12 12) u76 76) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1155 24),Z5468,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2031,Z6648,Z2031,Z2031⟩,⟨(R (R Z2889 u88 88) u118 118),(R (R Z7765 u64 64) u128 128),(R (R Z2889 u88 88) u118 118),(R (R Z2889 u88 88) u118 118)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z4448,(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1395,Z5784,Z1395,Z1395⟩,⟨(R Z2241 u111 111),Z6839,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3044⟩,⟨⟨Z504,(R (R Z4932 u12 12) u76 76),Z504,Z504⟩,⟨(R u29 Z1555 29),Z6132,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2494 49),(R Z7090 u118 118),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3353⟩,⟨⟨(R u84 Z922 84),(R (R Z5015 u12 12) u76 76),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1826,Z6434,Z1826,Z1826⟩,⟨(R Z2652 u20 20),Z7515,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4132,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),Z5526,(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨Z2070,(R (R (R Z6688 u64 64) u118 118) u128 128),Z2070,Z2070⟩,⟨Z2958,(R (R (R Z7790 u64 64) u118 118) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u72 Z276 72),Z4576,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R (R Z1439 u12 12) u20 20),Z5866,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨Z2274,Z6860,Z2274,Z2274⟩,(R Z3075 u64 64)⟩,⟨⟨Z555,(R (R Z4963 u12 12) u76 76),Z555,Z555⟩,⟨(R u80 Z1644 80),Z6184,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2516 113),(R (R Z7187 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3451⟩,⟨⟨(R u84 Z968 84),(R (R (R Z5033 u12 12) u76 76) u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1848,Z6528,Z1848,Z1848⟩,⟨(R u49 Z2682 49),(R Z7547 u118 118),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4319,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1327,Z5583,Z1327,Z1327⟩,⟨Z2156,(R Z6743 u118 118),Z2156,Z2156⟩,⟨Z2986,(R Z7824 u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u72 Z328 72),Z4688,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1491 93),(R (R Z6026 u64 64) u128 128),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),(R (R Z6900 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3103 u128 128)⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),(R (R Z4980 u12 12) u76 76),(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨Z1750,Z6254,Z1750,Z1750⟩,⟨(R u113 Z2550 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3503⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R (R Z5050 u12 12) u76 76),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1866,Z6560,Z1866,Z1866⟩,⟨Z2796,(R (R Z7622 u64 64) u128 128),Z2796,Z2796⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4378,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1356,(R Z5684 u103 103),Z1356,Z1356⟩,⟨Z2197,Z6795,Z2197,Z2197⟩,Z3009⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z4915 u12 12) u76 76),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 Z1507 29),Z6076,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u47 (R u45 Z2385 45) 47),(R (R Z7015 u64 64) u128 128),(R u47 (R u45 Z2385 45) 47),(R u47 (R u45 Z2385 45) 47)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4998 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1789,Z6378,Z1789,Z1789⟩,⟨(R u49 Z2591 49),(R Z7378 u118 118),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3596⟩,⟨⟨(R u24 Z1096 24),Z5426,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1957,(R (R Z6598 u64 64) u128 128),Z1957,Z1957⟩,⟨(R Z2837 u103 103),(R Z7736 u118 118),(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4098 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1190,Z5476,Z1190,Z1190⟩,⟨Z2036,(R Z6656 u118 118),Z2036,Z2036⟩,⟨Z2893,Z7770,Z2893,Z2893⟩⟩,⟨⟨(R u1 Z195 1),Z4468,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1407,(R Z5794 u103 103),Z1407,Z1407⟩,⟨Z2247,Z6845,Z2247,Z2247⟩,Z3049⟩,⟨⟨(R Z508 u76 76),(R (R Z4936 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1565 29),Z6140,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2499 49),(R (R Z7094 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3372⟩,⟨⟨Z926,(R (R Z5019 u12 12) u76 76),Z926,Z926⟩,⟨Z1830,(R (R Z6446 u64 64) u128 128),Z1830,Z1830⟩,⟨(R u84 Z2661 84),Z7522,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4160 u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1281 93),Z5531,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u72 Z2074 72),(R (R Z6700 u64 64) u128 128),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2969,Z7797,Z2969,Z2969⟩⟩,⟨⟨(R u72 Z287 72),Z4586,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u84 Z1450 84),Z5962,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2285,Z6866,Z2285,Z2285⟩,Z3082⟩,⟨⟨(R Z559 u76 76),(R (R Z4967 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6200,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),(R Z7243 u118 118),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3456⟩,⟨⟨Z979,(R (R Z5037 u12 12) u76 76),Z979,Z979⟩,⟨Z1852,Z6536,Z1852,Z1852⟩,⟨(R Z2731 u118 118),(R (R Z7556 u64 64) u128 128),(R Z2731 u118 118),(R Z2731 u118 118)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4334,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1341,Z5611,Z1341,Z1341⟩,⟨Z2171,Z6751,Z2171,Z2171⟩,⟨Z2990,(R (R (R Z7836 u64 64) u118 118) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u72 Z334 72),Z4722,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1495 93),Z6038,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),Z6952,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z722,(R (R Z4985 u12 12) u76 76),Z722,Z722⟩,⟨Z1755,Z6268,Z1755,Z1755⟩,⟨(R u113 Z2557 113),Z7314,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3545⟩,⟨⟨(R (R u84 Z1041 84) u88 88),(R (R Z5054 u12 12) u76 76),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1870,(R (R Z6568 u64 64) u128 128),Z1870,Z1870⟩,⟨Z2804,(R (R Z7696 u64 64) u128 128),Z2804,Z2804⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4402,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1360,Z5712,Z1360,Z1360⟩,⟨Z2217,Z6802,Z2217,Z2217⟩,Z3023⟩,⟨⟨(R u1 Z408 1),(R (R Z4919 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1527 93),Z6088,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u47 (R u45 Z2395 45) 47),(R (R Z7026 u64 64) u128 128),(R u47 (R u45 Z2395 45) 47),(R u47 (R u45 Z2395 45) 47)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5003 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1813 u103 103),(R (R Z6400 u64 64) u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2605 113),(R Z7389 u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3616⟩,⟨⟨(R u24 Z1111 24),Z5437,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1971 u118 118),Z6608,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2841,(R Z7743 u118 118),Z2841,Z2841⟩,(R (R Z4054 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4074 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1145 u88 88) u118 118),Z5444,(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨(R Z1976 u118 118),Z6624,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u24 Z2850 24),(R Z7749 u118 118),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z4414,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1370,Z5768,Z1370,Z1370⟩,⟨Z2229,Z6811,Z2229,Z2229⟩,Z3032⟩,⟨⟨Z459,(R (R Z4925 u12 12) u76 76),Z459,Z459⟩,⟨(R u93 Z1533 93),(R (R Z6100 u64 64) u128 128),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z7067 u64 64) u128 128),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3325⟩,⟨⟨(R Z904 u20 20),(R (R Z5008 u12 12) u76 76),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1819,Z6418,Z1819,Z1819⟩,⟨(R u113 Z2616 113),Z7490,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4108 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1198 u88 88),(R Z5486 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2047,(R (R Z6670 u64 64) u128 128),Z2047,Z2047⟩,⟨Z2942,Z7776,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z233 65),Z4512,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1412,(R Z5830 u103 103),Z1412,Z1412⟩,⟨Z2259,(R Z6851 u118 118),Z2259,Z2259⟩,Z3056⟩,⟨⟨Z524,(R (R Z4956 u12 12) u76 76),Z524,Z524⟩,⟨(R u93 Z1592 93),Z6154,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2509 113),(R Z7147 u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3384⟩,⟨⟨Z953,(R (R Z5025 u12 12) u76 76),Z953,Z953⟩,⟨Z1835,Z6504,Z1835,Z1835⟩,⟨(R u84 Z2669 84),Z7533,(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4210,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1304,(R Z5560 u103 103),Z1304,Z1304⟩,⟨(R u109 Z2116 109),(R (R Z6712 u64 64) u128 128),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2976,(R Z7808 u118 118),Z2976,Z2976⟩⟩,⟨⟨Z298,Z4618,Z298,Z298⟩,⟨(R u93 Z1484 93),Z5998,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2294 u76 76),(R Z6875 u118 118),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3093⟩,⟨⟨Z564,(R (R Z4972 u12 12) u76 76),Z564,Z564⟩,⟨Z1712,Z6222,Z1712,Z1712⟩,⟨(R u49 Z2526 49),(R (R Z7264 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3491⟩,⟨⟨(R u84 Z1023 84),(R (R Z5043 u12 12) u76 76),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1857,Z6546,Z1857,Z1857⟩,⟨Z2749,Z7597,Z2749,Z2749⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4346,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1347,Z5644,Z1347,Z1347⟩,⟨Z2180,(R (R Z6763 u64 64) u128 128),Z2180,Z2180⟩,⟨Z2995,(R (R Z7851 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4906 u12 12) u76 76),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1500,Z6062,Z1500,Z1500⟩,⟨(R u109 Z2361 109),(R Z6987 u118 118),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z4991 u12 12) u76 76),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1761,Z6288,Z1761,Z1761⟩,⟨(R u49 Z2578 49),Z7351,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3574⟩,⟨⟨(R u93 Z1076 93),Z5111,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1936,Z6580,Z1936,Z1936⟩,⟨Z2820,(R (R Z7717 u64 64) u128 128),Z2820,Z2820⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4086 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z1149 24),Z5459,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1987,(R Z6636 u118 118),Z1987,Z1987⟩,⟨(R u24 Z2859 24),(R (R Z7758 u64 64) u128 128),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z4432,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1383,Z5779,Z1383,Z1383⟩,⟨(R Z2236 u111 111),Z6830,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3038⟩,⟨⟨Z491,(R (R (R Z4929 u12 12) u76 76) u103 103),Z491,Z491⟩,⟨Z1552,Z6120,Z1552,Z1552⟩,⟨(R (R Z2482 u111 111) u128 128),Z7086,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,Z3339⟩,⟨⟨Z908,(R (R Z5012 u12 12) u76 76),Z908,Z908⟩,⟨Z1823,Z6428,Z1823,Z1823⟩,⟨Z2649,Z7499,Z2649,Z2649⟩,Z3642⟩⟩,⟨⟨⟨Z35,(R (R Z4116 u12 12) u76 76),Z35,Z35⟩,⟨(R u24 Z1205 24),Z5501,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2056 u8 8),(R Z6678 u118 118),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2952,(R Z7782 u118 118),Z2952,Z2952⟩⟩,⟨⟨Z267,Z4556,Z267,Z267⟩,⟨Z1420,Z5846,Z1420,Z1420⟩,⟨Z2270,Z6857,Z2270,Z2270⟩,Z3066⟩,⟨⟨(R Z537 u12 12),(R (R Z4960 u12 12) u76 76),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1606,(R (R Z6168 u64 64) u128 128),Z1606,Z1606⟩,⟨(R u113 Z2513 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3422⟩,⟨⟨(R Z960 u20 20),(R (R (R Z5030 u12 12) u76 76) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1845,Z6518,Z1845,Z1845⟩,⟨(R u84 Z2673 84),(R (R Z7538 u64 64) u128 128),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4234,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1321,Z5580,Z1321,Z1321⟩,⟨Z2150,Z6734,Z2150,Z2150⟩,⟨Z2983,(R (R Z7816 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R Z323 u8 8),Z4662,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1488 93),(R Z6010 u118 118),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2317 109),(R (R Z6882 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4976 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1736,Z6238,Z1736,Z1736⟩,⟨(R u49 Z2530 49),(R (R Z7277 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3498⟩,⟨⟨(R u84 Z1030 84),(R (R Z5047 u12 12) u76 76),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1861,Z6554,Z1861,Z1861⟩,⟨Z2787,(R Z7613 u118 118),Z2787,Z2787⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4358,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1353,(R Z5664 u103 103),Z1353,Z1353⟩,⟨Z2185,(R Z6774 u118 118),Z2185,Z2185⟩,Z2999⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z4911 u12 12) u76 76),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1504 29),Z6070,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2365 109),(R (R Z7008 u64 64) u128 128),(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R Z3209 u118 118)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4995 u12 12) u76 76),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1770,Z6362,Z1770,Z1770⟩,⟨(R u49 Z2588 49),(R (R Z7369 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3585⟩,⟨⟨(R u93 Z1088 93),Z5225,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z1948 u37 37) u46 46),Z6588,(R (R Z1948 u37 37) u46 46),(R (R Z1948 u37 37) u46 46)⟩,⟨(R Z2834 u103 103),(R (R Z7732 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4092 u12 12) u76 76) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1158 24),Z5469,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2032,(R (R Z6650 u64 64) u128 128),Z2032,Z2032⟩,⟨(R (R (R Z2890 u88 88) u118 118) u128 128),(R (R Z7767 u64 64) u128 128),(R (R (R Z2890 u88 88) u118 118) u128 128),(R (R (R Z2890 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u72 Z180 72),Z4458,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1396,Z5787,Z1396,Z1396⟩,⟨Z2242,Z6840,Z2242,Z2242⟩,Z3046⟩,⟨⟨Z505,(R (R Z4933 u12 12) u76 76),Z505,Z505⟩,⟨(R u29 Z1556 29),Z6134,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2495 49),Z7091,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3355⟩,⟨⟨(R u84 Z923 84),(R (R Z5016 u12 12) u76 76),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1827,Z6436,Z1827,Z1827⟩,⟨(R Z2653 u20 20),Z7516,(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4136,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1254,Z5527,Z1254,Z1254⟩,⟨(R u72 Z2071 72),Z6692,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2959,(R (R Z7793 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u72 Z277 72),Z4578,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u84 Z1441 84),Z5867,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2279,(R (R Z6862 u64 64) u128 128),Z2279,Z2279⟩,(R Z3077 u64 64)⟩,⟨⟨Z556,(R (R Z4964 u12 12) u76 76),Z556,Z556⟩,⟨(R (R Z1654 u88 88) u128 128),Z6192,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2517 113),Z7206,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3452⟩,⟨⟨(R u84 Z969 84),(R (R (R Z5034 u12 12) u76 76) u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1849,(R (R Z6530 u64 64) u128 128),Z1849,Z1849⟩,⟨(R (R Z2705 u37 37) u61 61),(R (R Z7551 u64 64) u128 128),(R (R Z2705 u37 37) u61 61),(R (R Z2705 u37 37) u61 61)⟩,Z3773⟩⟩,⟨⟨⟨Z87,Z4326,Z87,Z87⟩,⟨Z1329,Z5592,Z1329,Z1329⟩,⟨(R (R Z2159 u41 41) u46 46),Z6745,(R (R Z2159 u41 41) u46 46),(R (R Z2159 u41 41) u46 46)⟩,⟨Z2987,(R (R (R Z7826 u64 64) u118 118) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u72 Z329 72),Z4704,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1492 93),(R (R Z6028 u64 64) u128 128),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),(R (R Z6931 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u80 Z708 80),(R (R Z4981 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1751,Z6256,Z1751,Z1751⟩,⟨(R u113 Z2551 113),Z7307,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3505⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R Z5051 u12 12) u76 76),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1867,Z6562,Z1867,Z1867⟩,⟨Z2797,(R (R (R Z7626 u64 64) u118 118) u128 128),Z2797,Z2797⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4382,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1357,Z5695,Z1357,Z1357⟩,⟨Z2198,Z6797,Z2198,Z2198⟩,Z3012⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z4916 u12 12) u76 76),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 Z1508 29),Z6078,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u47 (R u45 Z2386 45) 47),(R Z7017 u118 118),(R u47 (R u45 Z2386 45) 47),(R u47 (R u45 Z2386 45) 47)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4999 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1791,(R Z6382 u118 118),Z1791,Z1791⟩,⟨(R u113 Z2602 113),(R (R Z7382 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3613⟩,⟨⟨Z1105,Z5427,Z1105,Z1105⟩,⟨Z1961,(R (R Z6600 u64 64) u128 128),Z1961,Z1961⟩,⟨(R Z2838 u103 103),Z7738,(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4102 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1193,Z5477,Z1193,Z1193⟩,⟨Z2038,Z6658,Z2038,Z2038⟩,⟨(R u49 Z2895 49),(R Z7771 u118 118),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4474,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1408,Z5807,Z1408,Z1408⟩,⟨Z2248,(R (R Z6847 u64 64) u128 128),Z2248,Z2248⟩,Z3050⟩,⟨⟨(R Z509 u76 76),(R (R Z4952 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1581 93),Z6144,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2505 49),(R (R Z7106 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3373⟩,⟨⟨Z927,(R (R Z5020 u12 12) u76 76),Z927,Z927⟩,⟨Z1831,(R (R Z6448 u64 64) u128 128),Z1831,Z1831⟩,⟨(R u84 Z2663 84),Z7525,(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4176,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1286 93),Z5537,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u72 Z2075 72),Z6704,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2970,(R Z7798 u118 118),Z2970,Z2970⟩⟩,⟨⟨(R u72 Z288 72),Z4588,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u84 Z1454 84),Z5974,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R Z2290 u76 76),(R (R Z6868 u64 64) u128 128),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3086⟩,⟨⟨(R Z560 u76 76),(R (R Z4968 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6204,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,(R (R Z7247 u64 64) u128 128),Z2522,Z2522⟩,Z3458⟩,⟨⟨Z988,(R (R Z5038 u12 12) u76 76),Z988,Z988⟩,⟨Z1853,Z6538,Z1853,Z1853⟩,⟨Z2736,(R Z7558 u118 118),Z2736,Z2736⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4336,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1342,Z5613,Z1342,Z1342⟩,⟨Z2173,Z6755,Z2173,Z2173⟩,⟨Z2991,(R (R Z7839 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨Z340,Z4724,Z340,Z340⟩,⟨(R u93 Z1496 93),Z6046,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),Z6953,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z724,(R (R Z4986 u12 12) u76 76),Z724,Z724⟩,⟨Z1756,Z6272,Z1756,Z1756⟩,⟨(R u113 Z2558 113),(R (R Z7319 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3546⟩,⟨⟨Z1042,(R (R Z5055 u12 12) u76 76),Z1042,Z1042⟩,⟨(R u109 Z1905 109),Z6570,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2805,(R Z7700 u118 118),Z2805,Z2805⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4406,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1362,Z5747,Z1362,Z1362⟩,⟨Z2218,Z6803,Z2218,Z2218⟩,Z3026⟩,⟨⟨(R u65 Z434 65),(R (R Z4920 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1528 93),Z6090,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u47 (R u45 Z2396 45) 47),(R Z7028 u118 118),(R u47 (R u45 Z2396 45) 47),(R u47 (R u45 Z2396 45) 47)⟩,Z3317⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1814 u103 103),Z6408,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2612 113),(R (R (R Z7391 u64 64) u118 118) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3618⟩,⟨⟨Z1114,Z5438,Z1114,Z1114⟩,⟨Z1972,(R Z6610 u118 118),Z1972,Z1972⟩,⟨Z2843,Z7744,Z2843,Z2843⟩,(R (R Z4055 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4078 u12 12) u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1146 u118 118),Z5445,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1983,(R (R Z6626 u64 64) u128 128),Z1983,Z1983⟩,⟨Z2852,Z7751,Z2852,Z2852⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z4416,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1380,Z5776,Z1380,Z1380⟩,⟨Z2230,(R Z6813 u118 118),Z2230,Z2230⟩,Z3033⟩,⟨⟨Z476,(R (R Z4926 u12 12) u76 76),Z476,Z476⟩,⟨(R u93 Z1534 93),Z6108,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u80 Z2474 80),Z7082,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3328⟩,⟨⟨(R Z905 u20 20),(R (R Z5009 u12 12) u76 76),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1820,Z6420,Z1820,Z1820⟩,⟨(R u113 Z2617 113),Z7492,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4110 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1199 u88 88),Z5492,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2053 u8 8),(R (R Z6672 u64 64) u128 128),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2946,(R Z7777 u118 118),Z2946,Z2946⟩⟩,⟨⟨Z244,Z4516,Z244,Z244⟩,⟨Z1413,(R Z5831 u103 103),Z1413,Z1413⟩,⟨(R Z2265 u12 12),Z6853,(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3060⟩,⟨⟨Z531,(R (R Z4957 u12 12) u76 76),Z531,Z531⟩,⟨(R u93 Z1593 93),Z6156,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2510 113),(R (R Z7151 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3385⟩,⟨⟨(R Z957 u20 20),(R (R Z5026 u12 12) u76 76),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1836,Z6508,Z1836,Z1836⟩,⟨(R u84 Z2670 84),(R Z7534 u118 118),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4216,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1307,(R Z5561 u103 103),Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z6717,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2978,(R Z7809 u118 118),Z2978,Z2978⟩⟩,⟨⟨Z300,(R Z4624 u103 103),Z300,Z300⟩,⟨(R u93 Z1485 93),Z6000,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),(R (R (R Z6877 u64 64) u118 118) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3094⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4973 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1723,Z6224,Z1723,Z1723⟩,⟨(R u49 Z2527 49),(R Z7267 u118 118),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3493⟩,⟨⟨(R u84 Z1024 84),(R (R Z5044 u12 12) u76 76),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1858,Z6548,Z1858,Z1858⟩,⟨Z2750,(R (R Z7604 u64 64) u128 128),Z2750,Z2750⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4350,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1348,Z5645,Z1348,Z1348⟩,⟨Z2182,Z6766,Z2182,Z2182⟩,Z2996⟩,⟨⟨(R u72 Z383 72),(R (R Z4907 u12 12) u76 76),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 Z1501 29),Z6064,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),(R (R Z6991 u64 64) u128 128),(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨(R u80 Z806 80),(R (R Z4992 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1762,(R (R Z6290 u64 64) u128 128),Z1762,Z1762⟩,⟨(R u49 Z2579 49),(R (R Z7352 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3575⟩,⟨⟨(R u93 Z1077 93),(R Z5140 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1937,(R Z6582 u118 118),Z1937,Z1937⟩,⟨Z2822,(R (R (R Z7726 u64 64) u118 118) u128 128),Z2822,Z2822⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4088 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1151 24),Z5462,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1996,Z6640,Z1996,Z1996⟩,⟨Z2872,(R Z7760 u118 118),Z2872,Z2872⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z4442,(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1386,Z5782,Z1386,Z1386⟩,⟨(R Z2237 u111 111),(R Z6834 u118 118),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3042⟩,⟨⟨Z495,(R (R Z4930 u12 12) u76 76),Z495,Z495⟩,⟨Z1553,Z6128,Z1553,Z1553⟩,⟨(R u49 Z2490 49),Z7088,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3351⟩,⟨⟨(R u84 Z920 84),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1824,(R Z6430 u118 118),Z1824,Z1824⟩,⟨(R Z2650 u20 20),(R (R Z7500 u64 64) u128 128),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4118 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1210 24),Z5503,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2067,(R Z6680 u118 118),Z2067,Z2067⟩,⟨Z2953,(R (R Z7786 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R Z270 u8 8),(R Z4560 u103 103),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1426,Z5856,Z1426,Z1426⟩,⟨Z2271,(R Z6858 u118 118),Z2271,Z2271⟩,Z3067⟩,⟨⟨Z550,(R (R Z4961 u12 12) u76 76),Z550,Z550⟩,⟨(R u24 Z1617 24),Z6172,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2514 113),(R (R (R Z7166 u64 64) u118 118) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3427⟩,⟨⟨Z962,(R (R (R Z5031 u12 12) u76 76) u103 103),Z962,Z962⟩,⟨Z1846,Z6520,Z1846,Z1846⟩,⟨(R u84 Z2674 84),(R (R Z7545 u64 64) u128 128),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4314,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1322,Z5581,Z1322,Z1322⟩,⟨Z2151,Z6735,Z2151,Z2151⟩,⟨Z2984,(R (R Z7817 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R Z325 u8 8),Z4666,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1489 93),(R Z6012 u118 118),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),(R (R Z6883 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3101 u128 128)⟩,⟨⟨Z671,(R (R Z4977 u12 12) u76 76),Z671,Z671⟩,⟨Z1737,Z6244,Z1737,Z1737⟩,⟨(R u49 Z2531 49),(R Z7278 u118 118),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3500⟩,⟨⟨(R u84 Z1031 84),(R (R Z5048 u12 12) u76 76),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1864,Z6556,Z1864,Z1864⟩,⟨Z2789,(R (R Z7617 u64 64) u128 128),Z2789,Z2789⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4366,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1354,Z5666,Z1354,Z1354⟩,⟨Z2187,(R (R Z6778 u64 64) u128 128),Z2187,Z2187⟩,Z3005⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4912 u12 12) u76 76),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1505 29),Z6072,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u47 (R u45 Z2383 45) 47),Z7009,(R u47 (R u45 Z2383 45) 47),(R u47 (R u45 Z2383 45) 47)⟩,Z3211⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z4996 u12 12) u76 76),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1786,Z6366,Z1786,Z1786⟩,⟨(R u49 Z2589 49),(R Z7372 u118 118),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3589⟩,⟨⟨Z1091,Z5418,Z1091,Z1091⟩,⟨Z1951,Z6592,Z1951,Z1951⟩,⟨Z2835,Z7733,Z2835,Z2835⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4094 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1167,Z5472,Z1167,Z1167⟩,⟨Z2033,(R (R Z6652 u64 64) u128 128),Z2033,Z2033⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z7768 u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z4460,(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1402,Z5788,Z1402,Z1402⟩,⟨Z2243,Z6842,Z2243,Z2243⟩,Z3047⟩,⟨⟨(R Z506 u76 76),(R (R Z4934 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1557 29),Z6136,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2496 49),Z7092,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3357⟩,⟨⟨(R u84 Z924 84),(R (R Z5017 u12 12) u76 76),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1828,Z6440,Z1828,Z1828⟩,⟨(R Z2654 u20 20),(R Z7517 u118 118),(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4152,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1255 29),Z5528,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u72 Z2072 72),Z6696,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2962,(R (R Z7795 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u72 Z285 72),Z4580,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1443,Z5870,Z1443,Z1443⟩,⟨Z2280,Z6863,Z2280,Z2280⟩,Z3080⟩,⟨⟨Z557,(R (R Z4965 u12 12) u76 76),Z557,Z557⟩,⟨Z1659,Z6194,Z1659,Z1659⟩,⟨(R u113 Z2518 113),Z7209,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3454⟩,⟨⟨(R u84 Z970 84),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1850,(R (R Z6532 u64 64) u128 128),Z1850,Z1850⟩,⟨(R u113 Z2719 113),(R Z7552 u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3793⟩⟩,⟨⟨⟨Z88,Z4330,Z88,Z88⟩,⟨Z1330,Z5595,Z1330,Z1330⟩,⟨(R (R Z2161 u41 41) u46 46),(R (R Z6747 u64 64) u128 128),(R (R Z2161 u41 41) u46 46),(R (R Z2161 u41 41) u46 46)⟩,⟨Z2988,(R (R Z7829 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R u72 Z331 72),Z4709,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1493 93),Z6030,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z6948,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u80 Z712 80),(R (R Z4982 u12 12) u76 76),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1752,Z6260,Z1752,Z1752⟩,⟨(R u113 Z2552 113),Z7311,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3506⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R (R Z5052 u12 12) u76 76),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1868,Z6564,Z1868,Z1868⟩,⟨Z2801,(R (R Z7629 u64 64) u128 128),Z2801,Z2801⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4384,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1358,Z5696,Z1358,Z1358⟩,⟨Z2199,Z6799,Z2199,Z2199⟩,Z3017⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4917 u12 12) u76 76),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 Z1509 29),(R Z6082 u118 118),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u47 (R u45 Z2393 45) 47),(R (R Z7021 u64 64) u128 128),(R u47 (R u45 Z2393 45) 47),(R u47 (R u45 Z2393 45) 47)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5000 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1799,Z6386,Z1799,Z1799⟩,⟨(R u113 Z2603 113),(R Z7383 u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3614⟩,⟨⟨(R u24 Z1107 24),Z5433,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1963,Z6604,Z1963,Z1963⟩,⟨(R Z2839 u103 103),(R (R Z7740 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R (R Z4050 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4103 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1195 u88 88),Z5479,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2041,Z6660,Z2041,Z2041⟩,⟨(R u113 Z2921 113),Z7772,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4476,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1409,Z5809,Z1409,Z1409⟩,⟨Z2250,Z6848,Z2250,Z2250⟩,Z3051⟩,⟨⟨Z510,(R (R Z4953 u12 12) u76 76),Z510,Z510⟩,⟨(R u93 Z1583 93),Z6146,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2506 113),(R (R Z7127 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3375⟩,⟨⟨Z929,(R (R (R Z5021 u12 12) u76 76) u103 103),Z929,Z929⟩,⟨Z1832,Z6494,Z1832,Z1832⟩,⟨(R u84 Z2664 84),(R Z7526 u118 118),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4194,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1287 93),(R Z5543 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u72 Z2076 72),(R (R Z6706 u64 64) u128 128),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2972,(R (R Z7802 u64 64) u128 128),Z2972,Z2972⟩⟩,⟨⟨(R u72 Z289 72),Z4594,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1462 u76 76),Z5976,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R Z2291 u76 76),(R Z6869 u118 118),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3087⟩,⟨⟨(R Z561 u76 76),(R (R Z4969 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6210,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),Z7249,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3460⟩,⟨⟨(R u84 Z1017 84),(R (R Z5039 u12 12) u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1854,Z6540,Z1854,Z1854⟩,⟨Z2743,(R (R Z7587 u64 64) u128 128),Z2743,Z2743⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4338 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1344,Z5614,Z1344,Z1344⟩,⟨Z2176,Z6756,Z2176,Z2176⟩,⟨Z2992,(R (R Z7842 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨Z343,Z4730,Z343,Z343⟩,⟨(R u93 Z1497 93),Z6050,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2358 109),Z6956,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3158⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4987 u12 12) u76 76),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1757,(R Z6276 u118 118),Z1757,Z1757⟩,⟨Z2575,Z7323,Z2575,Z2575⟩,Z3547⟩,⟨⟨(R u29 Z1044 29),(R (R Z5056 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1906 109),Z6572,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2815,(R (R Z7704 u64 64) u128 128),Z2815,Z2815⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4407,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1365,Z5752,Z1365,Z1365⟩,⟨Z2223,(R (R Z6805 u64 64) u128 128),Z2223,Z2223⟩,Z3028⟩,⟨⟨(R u65 Z446 65),(R (R Z4922 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1530 93),Z6094,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u47 (R u45 Z2397 45) 47),(R (R Z7035 u64 64) u128 128),(R u47 (R u45 Z2397 45) 47),(R u47 (R u45 Z2397 45) 47)⟩,Z3318⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5005 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1815,Z6410,Z1815,Z1815⟩,⟨(R u113 Z2613 113),(R (R Z7394 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3619⟩,⟨⟨(R Z1142 u88 88),Z5439,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1973 u118 118),(R Z6612 u118 118),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u24 Z2844 24),Z7745,(R u24 Z2844 24),(R u24 Z2844 24)⟩,(R (R Z4062 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4082 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1147 u88 88) u118 118),Z5448,(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨Z1984,(R (R Z6628 u64 64) u128 128),Z1984,Z1984⟩,⟨(R u24 Z2853 24),(R (R Z7753 u64 64) u128 128),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z4422,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1381,Z5777,Z1381,Z1381⟩,⟨Z2231,Z6815,Z2231,Z2231⟩,Z3035⟩,⟨⟨Z478,(R (R Z4927 u12 12) u76 76),Z478,Z478⟩,⟨(R u93 Z1535 93),Z6114,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2476 80),Z7084,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3333⟩,⟨⟨(R Z906 u20 20),(R (R Z5010 u12 12) u76 76),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1821,Z6424,Z1821,Z1821⟩,⟨Z2626,Z7494,Z2626,Z2626⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4112 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1200,Z5499,Z1200,Z1200⟩,⟨(R Z2054 u8 8),(R Z6674 u118 118),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2947,Z7779,Z2947,Z2947⟩⟩,⟨⟨Z247,Z4534,Z247,Z247⟩,⟨Z1414,Z5844,Z1414,Z1414⟩,⟨(R Z2266 u12 12),(R (R Z6855 u64 64) u128 128),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3061⟩,⟨⟨(R Z535 u12 12),(R (R (R Z4958 u12 12) u76 76) u103 103),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1594 93),Z6164,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2511 113),(R Z7153 u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3413⟩,⟨⟨(R Z958 u20 20),(R (R Z5028 u12 12) u76 76),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1837,Z6512,Z1837,Z1837⟩,⟨Z2671,Z7536,Z2671,Z2671⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4222 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1311,(R Z5563 u103 103),Z1311,Z1311⟩,⟨(R u109 Z2122 109),(R Z6726 u118 118),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2979,(R (R (R Z7811 u64 64) u118 118) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z320,(R Z4644 u103 103),Z320,Z320⟩,⟨(R u93 Z1486 93),Z6004,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),Z6878,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3098⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4974 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1733,Z6228,Z1733,Z1733⟩,⟨(R u49 Z2528 49),(R (R Z7271 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3495⟩,⟨⟨(R u84 Z1025 84),(R (R Z5045 u12 12) u76 76),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1859,(R Z6550 u118 118),Z1859,Z1859⟩,⟨Z2754,(R Z7607 u118 118),Z2754,Z2754⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4354,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1349,Z5646,Z1349,Z1349⟩,⟨Z2183,Z6770,Z2183,Z2183⟩,Z2997⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4909 u12 12) u76 76),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1502 29),Z6066,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2363 109),(R (R Z7000 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u80 Z807 80),(R (R Z4993 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1763,(R (R Z6292 u64 64) u128 128),Z1763,Z1763⟩,⟨(R u49 Z2586 49),Z7354,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3581⟩,⟨⟨(R u93 Z1082 93),Z5146,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1940,(R Z6584 u118 118),Z1940,Z1940⟩,⟨Z2828,(R (R Z7729 u64 64) u128 128),Z2828,Z2828⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4090 u12 12) u76 76) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1154 24),Z5464,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2030,Z6644,Z2030,Z2030⟩,⟨(R (R (R Z2888 u88 88) u118 118) u128 128),(R (R (R Z7762 u64 64) u118 118) u128 128),(R (R (R Z2888 u88 88) u118 118) u128 128),(R (R (R Z2888 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u72 Z174 72),Z4444,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1394,Z5783,Z1394,Z1394⟩,⟨(R Z2238 u111 111),(R (R Z6838 u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3043⟩,⟨⟨Z502,(R (R Z4931 u12 12) u76 76),Z502,Z502⟩,⟨(R u29 Z1554 29),Z6130,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2492 49),Z7089,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3352⟩,⟨⟨(R u84 Z921 84),(R (R Z5014 u12 12) u76 76),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1825,(R Z6432 u118 118),Z1825,Z1825⟩,⟨(R Z2651 u20 20),Z7513,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4130,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1216 24),Z5522,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u72 Z2069 72),(R (R (R Z6686 u64 64) u118 118) u128 128),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2956,(R Z7788 u118 118),Z2956,Z2956⟩⟩,⟨⟨(R Z273 u8 8),Z4564,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R (R Z1437 u12 12) u20 20),Z5864,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2273,Z6859,Z2273,Z2273⟩,Z3072⟩,⟨⟨Z551,(R (R Z4962 u12 12) u76 76),Z551,Z551⟩,⟨(R (R Z1629 u16 16) u64 64),Z6182,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z7172 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3430⟩,⟨⟨(R u84 Z967 84),(R (R (R Z5032 u12 12) u76 76) u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1847,Z6524,Z1847,Z1847⟩,⟨Z2675,Z7546,Z2675,Z2675⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4316,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1323,Z5582,Z1323,Z1323⟩,⟨Z2152,Z6741,Z2152,Z2152⟩,⟨Z2985,(R Z7818 u118 118),Z2985,Z2985⟩⟩,⟨⟨Z326,Z4684,Z326,Z326⟩,⟨(R u93 Z1490 93),Z6014,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),Z6887,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3102⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),(R (R Z4979 u12 12) u76 76),(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨Z1749,Z6252,Z1749,Z1749⟩,⟨(R u49 Z2532 49),(R Z7284 u118 118),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3501⟩,⟨⟨(R u84 Z1035 84),(R (R Z5049 u12 12) u76 76),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1865,Z6558,Z1865,Z1865⟩,⟨Z2795,(R Z7618 u118 118),Z2795,Z2795⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4374,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1355,Z5671,Z1355,Z1355⟩,⟨Z2189,Z6793,Z2189,Z2189⟩,Z3006⟩,⟨⟨(R u72 Z392 72),(R (R (R Z4913 u12 12) u76 76) u103 103),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u29 Z1506 29),Z6074,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u47 (R u45 Z2384 45) 47),(R Z7011 u118 118),(R u47 (R u45 Z2384 45) 47),(R u47 (R u45 Z2384 45) 47)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4997 u12 12) u76 76),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1788,Z6368,Z1788,Z1788⟩,⟨(R u49 Z2590 49),(R (R Z7376 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3591⟩,⟨⟨Z1095,Z5422,Z1095,Z1095⟩,⟨Z1954,Z6596,Z1954,Z1954⟩,⟨(R Z2836 u103 103),Z7735,(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4096 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1187,Z5474,Z1187,Z1187⟩,⟨Z2035,(R Z6654 u118 118),Z2035,Z2035⟩,⟨(R (R (R Z2892 u88 88) u118 118) u128 128),Z7769,(R (R (R Z2892 u88 88) u118 118) u128 128),(R (R (R Z2892 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z194,Z4462,Z194,Z194⟩,⟨Z1406,(R Z5791 u103 103),Z1406,Z1406⟩,⟨Z2245,(R Z6843 u118 118),Z2245,Z2245⟩,Z3048⟩,⟨⟨(R Z507 u76 76),(R (R Z4935 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1564 29),Z6138,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2497 49),Z7093,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3359⟩,⟨⟨(R u84 Z925 84),(R (R Z5018 u12 12) u76 76),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1829,Z6444,Z1829,Z1829⟩,⟨Z2660,(R (R Z7521 u64 64) u128 128),Z2660,Z2660⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4156,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1266 29),Z5529,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2073,(R (R Z6698 u64 64) u128 128),Z2073,Z2073⟩,⟨Z2965,(R (R Z7796 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u72 Z286 72),Z4584,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u84 Z1448 84),Z5954,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2282,(R Z6864 u118 118),Z2282,Z2282⟩,Z3081⟩,⟨⟨Z558,(R (R Z4966 u12 12) u76 76),Z558,Z558⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6196,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),(R Z7210 u118 118),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3455⟩,⟨⟨(R u84 Z972 84),(R (R Z5036 u12 12) u76 76),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1851,Z6534,Z1851,Z1851⟩,⟨(R u113 Z2720 113),Z7554,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4332,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1335,Z5602,Z1335,Z1335⟩,⟨Z2164,Z6750,Z2164,Z2164⟩,⟨Z2989,(R (R Z7831 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u72 Z332 72),Z4716,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1494 93),Z6034,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R u109 Z2328 109) u111 111),Z6950,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z715,(R (R (R Z4983 u12 12) u76 76) u103 103),Z715,Z715⟩,⟨Z1753,Z6264,Z1753,Z1753⟩,⟨(R u113 Z2556 113),Z7313,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3517⟩,⟨⟨(R (R u84 Z1040 84) u88 88),(R (R Z5053 u12 12) u76 76),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1869,(R (R Z6566 u64 64) u128 128),Z1869,Z1869⟩,⟨Z2803,(R Z7692 u118 118),Z2803,Z2803⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4388,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1359,Z5702,Z1359,Z1359⟩,⟨Z2209,(R Z6801 u118 118),Z2209,Z2209⟩,Z3018⟩,⟨⟨Z406,(R (R Z4918 u12 12) u76 76),Z406,Z406⟩,⟨(R u29 Z1510 29),Z6086,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u47 (R u45 Z2394 45) 47),(R Z7022 u118 118),(R u47 (R u45 Z2394 45) 47),(R u47 (R u45 Z2394 45) 47)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5002 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1812 u103 103),(R (R Z6398 u64 64) u128 128),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2604 113),(R (R Z7387 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3615⟩,⟨⟨(R u24 Z1108 24),Z5434,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1968,Z6606,Z1968,Z1968⟩,⟨Z2840,Z7742,Z2840,Z2840⟩,(R (R Z4052 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4104 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1196 u88 88),(R Z5483 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2042,Z6664,Z2042,Z2042⟩,⟨(R u113 Z2933 113),Z7773,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4504,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1410,(R Z5823 u103 103),Z1410,Z1410⟩,⟨Z2253,Z6849,Z2253,Z2253⟩,Z3052⟩,⟨⟨(R Z511 u76 76),(R (R Z4954 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1590 93),Z6148,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),(R (R Z7136 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3378⟩,⟨⟨Z934,(R (R Z5023 u12 12) u76 76),Z934,Z934⟩,⟨Z1833,Z6496,Z1833,Z1833⟩,⟨Z2665,(R (R Z7530 u64 64) u128 128),Z2665,Z2665⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4196,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1292 93),Z5547,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2077 u103 103),(R (R Z6708 u64 64) u128 128),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2973,(R Z7803 u118 118),Z2973,Z2973⟩⟩,⟨⟨Z291,Z4608,Z291,Z291⟩,⟨(R u29 Z1473 29),Z5990,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2292 u76 76),(R (R Z6873 u64 64) u128 128),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3088⟩,⟨⟨(R Z562 u76 76),(R (R Z4970 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6214 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z7256 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3488⟩,⟨⟨(R u84 Z1018 84),(R (R Z5041 u12 12) u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1855,Z6542,Z1855,Z1855⟩,⟨Z2746,Z7589,Z2746,Z2746⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4340 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1345,Z5616,Z1345,Z1345⟩,⟨Z2177,(R Z6759 u118 118),Z2177,Z2177⟩,⟨Z2993,(R (R (R Z7845 u64 64) u118 118) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R Z352 u103 103),Z4732,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1498 93),Z6058,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2359 109),(R (R Z6958 u64 64) u128 128),(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R (R (R Z3181 u46 46) u61 61) u64 64)⟩,⟨⟨(R u80 Z755 80),(R (R Z4988 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1759,Z6280,Z1759,Z1759⟩,⟨(R u49 Z2576 49),Z7324,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3550⟩,⟨⟨Z1065,Z5093,Z1065,Z1065⟩,⟨(R Z1920 u103 103),Z6576,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2817,(R Z7707 u118 118),Z2817,Z2817⟩,Z3864⟩⟩,⟨⟨⟨Z141,Z4408,Z141,Z141⟩,⟨Z1368,Z5757,Z1368,Z1368⟩,⟨Z2224,Z6809,Z2224,Z2224⟩,Z3030⟩,⟨⟨(R u65 Z447 65),(R (R Z4923 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1531 93),Z6096,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u47 (R u45 Z2398 45) 47),Z7039,(R u47 (R u45 Z2398 45) 47),(R u47 (R u45 Z2398 45) 47)⟩,Z3319⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5006 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1817 u103 103),Z6412,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),(R (R Z7396 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3620⟩,⟨⟨(R (R Z1143 u88 88) u118 118),Z5441,(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨(R Z1974 u118 118),Z6616,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2846,Z7746,Z2846,Z2846⟩,(R (R Z4066 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24918 ok24918)
