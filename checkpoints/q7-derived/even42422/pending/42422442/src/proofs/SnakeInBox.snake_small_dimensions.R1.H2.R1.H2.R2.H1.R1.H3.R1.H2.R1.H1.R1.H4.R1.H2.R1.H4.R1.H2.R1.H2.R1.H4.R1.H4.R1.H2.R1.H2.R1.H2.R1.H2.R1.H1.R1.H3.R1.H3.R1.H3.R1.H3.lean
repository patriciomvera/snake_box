import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s31989 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140754603131118) (lf 8560262135479863541828) (lf 57349)) (node (lf 99517413499013) (lf 1144009971319988270) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564861) (lf 7084360467899201519662) (lf 1564861) (lf 1564861)) (node (lf 104576584825608356753915930) (lf 1044913185855504398) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 13355901063) (lf 3506477) (lf 13355901063) (lf 13355901063)) (node (lf 130303739125901) (lf 918813493921382416) (lf 130303739125901) (lf 130303739125901)) (node (lf 1613893) (lf 7527172407557188288576) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 7969822184643240591382) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731956871) (lf 3539287) (lf 9731956871) (lf 9731956871)) (node (lf 35737416605713) (lf 9371909838938003128336) (lf 35737416605713) (lf 35737416605713)) (node (lf 972888033719779464) (lf 675614716265152520) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507057823917) (lf 891802891542118436) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12282159251) (lf 783715955024183312) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 8265105201110486532124) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 9076464693983683182604) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896691) (lf 9076626843361478115376) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1597575) (lf 3162371) (lf 1153056757825585222) (lf 1597575)) (node (lf 1035927981531652258) (lf 105558753960000) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953559197) (lf 9371810776238875213870) (lf 12953559197) (lf 12953559197)) (node (lf 1810589) (lf 747678907372978196) (lf 1810589) (lf 1810589))) (node (node (lf 1138699) (lf 3473719) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 9371720687753653223440) (lf 1433647) (lf 1433647)) (node (lf 12027664485213765386246) (lf 8855401031261475225664) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6912794663) (lf 9076770944255903072278) (lf 6912794663) (lf 6912794663))) (node (node (lf 44531361898505) (lf 3211625) (lf 44531361898505) (lf 44531361898505)) (node (lf 132504104607917) (lf 6715389547731715719196) (lf 132504104607917) (lf 132504104607917)) (node (lf 100344237589254090412032012) (lf 7305658325498614562824) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194347) (lf 8781623046772594769956) (lf 16175194347) (lf 16175194347))) (node (node (lf 466965) (lf 1008895936393117712) (lf 466965) (lf 466965)) (node (lf 135802505339063) (lf 864790088797028392) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441748167) (lf 9076545758776975998988) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798679) (lf 8781623053369664536624) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 4630683653) (lf 3178765) (lf 1153052362060709992) (lf 4630683653)) (node (lf 57727649128485) (lf 1008918473160097859) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953575599) (lf 7527136372163099492404) (lf 12953575599) (lf 12953575599)) (node (lf 827459) (lf 8560172037099036901396) (lf 827459) (lf 827459))) (node (node (lf 81000834017453136398098442) (lf 3227973) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 105015240155303) (lf 8855247882485865283600) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729796874311) (lf 1144046255204073556) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807456308923179341512744) (lf 9002758795676143108132) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 97316511015049) (lf 3441009) (lf 97316511015049) (lf 97316511015049)) (node (lf 16308953267) (lf 9371729701549977747484) (lf 16308953267) (lf 16308953267)) (node (lf 16040648847) (lf 8560117987306438590472) (lf 16040648847) (lf 16040648847)) (node (lf 62129856946257) (lf 8560081975002093977638) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 120956816359564) (lf 918841536836894748) (lf 120956816359564) (lf 120956816359564)) (node (lf 35737953558581) (lf 1080981565829988392) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348821) (lf 972854491232206860) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986913385) (lf 1153029269094957112) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2617319431) (lf 3195173) (lf 2617319431) (lf 2617319431)) (node (lf 11745452171) (lf 6420169578360718196752) (lf 11745452171) (lf 11745452171)) (node (lf 106115557171377) (lf 7896071254737473241142) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990819) (lf 9076861015148939018260) (lf 1990819) (lf 1990819))) (node (node (lf 112711552966797) (lf 3457357) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781505959783715618958) (lf 9371810759746200797200) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 99135164195684672269221896) (lf 6789032397843495747592) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15772246187) (lf 828752496758816804) (lf 15772246187) (lf 15772246187))) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 134702322573477) (lf 864776895999770652) (lf 134702322573477) (lf 134702322573477)) (node (lf 12396716473473078755400) (lf 1062924286098538504) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192107185) (lf 972868784883367974) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 794641) (lf 131952334995496) (lf 794641) (lf 794641)) (node (lf 532537) (lf 8265006130714777223212) (lf 532537) (lf 532537)) (node (lf 123159866687688) (lf 7305649321597894688782) (lf 123159866687688) (lf 123159866687688)) (node (lf 17248985277) (lf 9003056044246666379320) (lf 17248985277) (lf 17248985277))))) (node (node (node (node (lf 286727) (lf 140204243271870) (lf 1153049061109858372) (lf 286727)) (node (lf 1026915284114751620) (lf 1080962874132160564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1564843) (lf 7084369475098456277038) (lf 1564843) (lf 1564843)) (node (lf 14765670602) (lf 9076861011850404134926) (lf 14765670602) (lf 14765670602))) (node (node (lf 2751602697) (lf 3178801) (lf 2751602697) (lf 2751602697)) (node (lf 103915728511117) (lf 1080943082922639376) (lf 103915728511117) (lf 103915728511117)) (node (lf 97926681079912863791333380) (lf 8855337980866691924032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 882787995705966614) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171595) (lf 3490139) (lf 1171595) (lf 1171595)) (node (lf 62126769446953) (lf 774704900767809564) (lf 62126769446953) (lf 62126769446953)) (node (lf 1663051) (lf 6125057697579801018376) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 9002902910864219226148) (lf 15906676941) (lf 15906676941))) (node (node (lf 14429642887) (lf 819734301515366416) (lf 14429642887) (lf 14429642887)) (node (lf 65424633258023) (lf 9371954881531346681884) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762974726248130400518164) (lf 6493992581253686394892) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880243) (lf 7969876242132420296752) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1335443) (lf 3318163) (lf 1108004263508508752) (lf 1335443)) (node (lf 26940786663461) (lf 1008913531800387648) (lf 26940786663461) (lf 26940786663461)) (node (lf 1548469) (lf 9371864819434403758126) (lf 1548469) (lf 1548469)) (node (lf 1843297) (lf 7231952420594004721684) (lf 1843297) (lf 1843297))) (node (node (lf 13624254603) (lf 3391803) (lf 13624254603) (lf 13624254603)) (node (lf 25841409253391) (lf 7527055287578597376016) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430052551) (lf 9372026958916594040896) (lf 14430052551) (lf 14430052551)) (node (lf 15638257831) (lf 1153051257046138902) (lf 15638257831) (lf 15638257831))) (node (node (lf 1140957193) (lf 3359083) (lf 1140957193) (lf 1140957193)) (node (lf 1080969475564880044) (lf 7895981168451274506268) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100344827939109294114897932) (lf 8781397851398063046664) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507192058031) (lf 8707908128071660404772) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 466953) (lf 1080943082922860560) (lf 466953) (lf 466953)) (node (lf 100617327796375) (lf 900825483422728232) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 7969786150348663422988) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310421719) (lf 9076861030542101807152) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 11074084997) (lf 3162383) (lf 1153056760375722092) (lf 11074084997)) (node (lf 31339370061833) (lf 117658683621460) (lf 31339370061833) (lf 31339370061833)) (node (lf 1564855) (lf 8855301945472603127860) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 8560181044298291658772) (lf 1925349) (lf 1925349))) (node (node (lf 112709673787531) (lf 3211591) (lf 112709673787531) (lf 112709673787531)) (node (lf 131404458762415) (lf 7527091316375616405520) (lf 131404458762415) (lf 131404458762415)) (node (lf 57729259986953) (lf 882780298318929928) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957033582820) (lf 7231916400593078714404) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 792713258540826760) (lf 3359091) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 29140480991253) (lf 810733700471226396) (lf 29140480991253) (lf 29140480991253)) (node (lf 15973531790) (lf 882780299124572168) (lf 15973531790) (lf 15973531790)) (node (lf 62129856716849) (lf 7969822193439333613606) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12819030159) (lf 1008892084880957468) (lf 12819030159) (lf 12819030159)) (node (lf 4362543159) (lf 783720898799976492) (lf 4362543159) (lf 4362543159)) (node (lf 6510288983) (lf 8707836057283482812428) (lf 6510288983) (lf 6510288983)) (node (lf 7986815033) (lf 1153030368606601272) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4764852231) (lf 3162407) (lf 4764852231) (lf 4764852231)) (node (lf 26941055082509) (lf 7379400270195359711248) (lf 26941055082509) (lf 26941055082509)) (node (lf 1153027620231151800) (lf 900819986669961270) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315726437) (lf 6789140491931134230550) (lf 7315726437) (lf 7315726437))) (node (node (lf 7527046286980976582794) (lf 3244369) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737416622125) (lf 9371846788543219826704) (lf 35737416622125) (lf 35737416622125)) (node (lf 99135754527527676485861384) (lf 6051198663690790535176) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129722662989) (lf 9002839860469435924516) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5704687637) (lf 3383707) (lf 5704687637) (lf 5704687637)) (node (lf 134702859493557) (lf 9371810766343270563868) (lf 134702859493557) (lf 134702859493557)) (node (lf 12396716473473078722576) (lf 8560262102494514708488) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141303419347177) (lf 8781623047872106397734) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 319523) (lf 864785697394393132) (lf 319523) (lf 319523)) (node (lf 105565532897460) (lf 8265042159511796252716) (lf 105565532897460) (lf 105565532897460)) (node (lf 123159866687688) (lf 8707601871202370748430) (lf 123159866687688) (lf 123159866687688)) (node (lf 140753864720572) (lf 1153056756886061112) (lf 140753864720572) (lf 140753864720572))))) (node (node (node (node (lf 1106053) (lf 141304358904033) (lf 1044943972181082182) (lf 1106053)) (node (lf 30239724216359) (lf 900827140072210486) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362575925) (lf 8855256906177794457646) (lf 4362575925) (lf 4362575925)) (node (lf 6241820749) (lf 6493992585651732906004) (lf 6241820749) (lf 6241820749))) (node (node (lf 110510650499207) (lf 3375413) (lf 110510650499207) (lf 110510650499207)) (node (lf 130304812884133) (lf 6715389541134645952528) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713432342661) (lf 8265060184905422045248) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986815079) (lf 891795194960723990) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745222791) (lf 3440993) (lf 11745222791) (lf 11745222791)) (node (lf 91882494649641645491159056) (lf 900805692213231644) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1663115) (lf 738665111048454152) (lf 1663115) (lf 1663115)) (node (lf 8855504637150434525356) (lf 1044925280483409956) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1543675913) (lf 900799095143424016) (lf 1543675913) (lf 1543675913)) (node (lf 93696104730989123407855638) (lf 864785690750451752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254295) (lf 738667310071709708) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852433461) (lf 8560181059691454447664) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 872488965) (lf 3514795) (lf 1108015258624950352) (lf 872488965)) (node (lf 31339370061863) (lf 1144019866924638272) (lf 31339370061863) (lf 31339370061863)) (node (lf 1564735) (lf 8855401021365870575662) (lf 1564735) (lf 1564735)) (node (lf 140752589652184) (lf 8560117993903508357140) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 1155085) (lf 3408193) (lf 1155085) (lf 1155085)) (node (lf 91276186993368266130636814) (lf 8855220860888101011472) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14430036103) (lf 9371954905720602493000) (lf 14430036103) (lf 14430036103)) (node (lf 16577781959) (lf 6789149506826970382372) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435957261) (lf 3309933) (lf 5435957261) (lf 5435957261)) (node (lf 1080969475564863632) (lf 6715398554930970476572) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1062970472097464516) (lf 7969786148149640167432) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114718443) (lf 1153049058962374692) (lf 17114718443) (lf 17114718443))) (node (node (lf 10330573028832359645192) (lf 774704902311346204) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 135801968320663) (lf 1008911876090232872) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 8707691942095406694412) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310323383) (lf 1153056756349190192) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13221601413) (lf 3277079) (lf 13221601413) (lf 13221601413)) (node (lf 89464347826474012186542088) (lf 139646433132611) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 2089151) (lf 1008905279020630068) (lf 2089151) (lf 2089151)) (node (lf 1925351) (lf 1044916484390387732) (lf 1925351) (lf 1925351))) (node (node (lf 95117487743109) (lf 3342663) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384971407) (lf 8855256889685120040976) (lf 131403384971407) (lf 131403384971407)) (node (lf 57730333745221) (lf 828743703551475732) (lf 57730333745221) (lf 57730333745221)) (node (lf 131957033566408) (lf 8560081973902582349860) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 64324987297813) (lf 7379517370382741323804) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535388905489) (lf 1153029265873731592) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129454063665) (lf 7305793449980110340134) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1556622) (lf 94568939094056) (lf 1556622) (lf 1556622)) (node (lf 466999) (lf 9371729710346070769708) (lf 466999) (lf 466999)) (node (lf 6510288981) (lf 1153052355886694412) (lf 6510288981) (lf 6510288981)) (node (lf 7852466233) (lf 1098979471933440056) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 9597689991) (lf 3309863) (lf 9597689991) (lf 9597689991)) (node (lf 90671650296583557193433100) (lf 8264843985735028801552) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 565315) (lf 9371846809433940754486) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 7969732112650693017622) (lf 7852630117) (lf 7852630117))) (node (node (lf 9961448974183116652550) (lf 3424597) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 26941189333009) (lf 8855355968876922372112) (lf 26941189333009) (lf 26941189333009)) (node (lf 128107668906183) (lf 666607517010395144) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175177963) (lf 882795692287361060) (lf 16175177963) (lf 16175177963))) (node (node (lf 810733704834072708) (lf 3506559) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103915996881045) (lf 9371846795140289593372) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309215443) (lf 9076861008551869251592) (lf 16309215443) (lf 16309215443)) (node (lf 1085498367919587504) (lf 9076861025044543668262) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1368227) (lf 1080958476085649452) (lf 1368227) (lf 1368227)) (node (lf 12886417588) (lf 8855355984270085161004) (lf 12886417588) (lf 12886417588)) (node (lf 761931) (lf 1153011674090078222) (lf 761931) (lf 761931)) (node (lf 14093884496544902529118) (lf 8707755023276515573828) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1597573) (lf 17248952513) (lf 8560262136579375169606) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 900825483422752832) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4094074909) (lf 864786791604420654) (lf 4094074909) (lf 4094074909)) (node (lf 1843421) (lf 7969732111551181389844) (lf 1843421) (lf 1843421))) (node (node (lf 900799099506311300) (lf 3522869) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707655931444491223180) (lf 774698306382430224) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1026930679425286276) (lf 1008911876090396736) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927751) (lf 1044917583902015510) (lf 7449927751) (lf 7449927751))) (node (node (lf 26939175854093) (lf 3162467) (lf 26939175854093) (lf 26939175854093)) (node (lf 132503030849709) (lf 1008892084880736284) (lf 132503030849709) (lf 132503030849709)) (node (lf 44535388872717) (lf 1153011673687425032) (lf 44535388872717) (lf 44535388872717)) (node (lf 110621361578709332567834670) (lf 1107975676206120996) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 729111) (lf 918813493921603600) (lf 729111) (lf 729111)) (node (lf 101717107957911) (lf 900815587817930792) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 8781388846397831544844) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134706416615604) (lf 1062946276331094064) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 1409392645) (lf 3211529) (lf 9076861052532334362712) (lf 1409392645)) (node (lf 57728185999399) (lf 1080973869248479299) (lf 57728185999399) (lf 57728185999399)) (node (lf 4228309039) (lf 7084369478396991160372) (lf 4228309039) (lf 4228309039)) (node (lf 17181712600) (lf 1153022669609173012) (lf 17181712600) (lf 17181712600))) (node (node (lf 42334217805837) (lf 3522881) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122137102) (lf 7527082309176361648144) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48933166964805) (lf 9372026965513663807564) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584161895) (lf 7969741127546529169444) (lf 7584161895) (lf 7584161895))) (node (node (lf 44533509398537) (lf 3285391) (lf 44533509398537) (lf 44533509398537)) (node (lf 12282405043) (lf 783712102706954268) (lf 12282405043) (lf 12282405043)) (node (lf 1062970472097415308) (lf 7231952413996934955016) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17114718383) (lf 1153056755543883812) (lf 17114718383) (lf 17114718383))) (node (node (lf 85837127663780156267462668) (lf 864776894858919964) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9076626847213796245654) (lf 1008918473160097832) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108004270019068054) (lf 7969876222341210996748) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1144050111280365750) (lf 8560172056890246201400) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 7231862348606289805445) (lf 3473693) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7181033515) (lf 1144037459110920259) (lf 7181033515) (lf 7181033515)) (node (lf 11806208975238779568176) (lf 9372026952319524274228) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990891) (lf 9076770943156391444500) (lf 1990891) (lf 1990891))) (node (node (lf 112711552868493) (lf 3490121) (lf 112711552868493) (lf 112711552868493)) (node (lf 7010555477762724118670) (lf 864770298930003984) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933703852041) (lf 972886377069330459) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960235) (lf 9076590807967389319204) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161191059) (lf 3424633) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740197) (lf 8855256896282189807644) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192777) (lf 8707754990291166740488) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488242360368) (lf 1153029267886997542) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 794653) (lf 109964249595944) (lf 794653) (lf 794653)) (node (lf 3825639465) (lf 8264961094718503436332) (lf 3825639465) (lf 3825639465)) (node (lf 729173) (lf 6125057700878335901710) (lf 729173) (lf 729173)) (node (lf 1040507) (lf 9002983986652628320312) (lf 1040507) (lf 1040507)))) (node (node (node (lf 10134610055) (lf 3375405) (lf 10134610055) (lf 10134610055)) (node (lf 97318390292621) (lf 783705503087001616) (lf 97318390292621) (lf 97318390292621)) (node (lf 1614019) (lf 8855401025763917086774) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 6789149499130388987926) (lf 15906709733) (lf 15906709733))) (node (node (lf 1215997189231337478) (lf 3408215) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 62125695688721) (lf 1080943082922999824) (lf 62125695688721) (lf 62125695688721)) (node (lf 119310502109321) (lf 6124994647185017716744) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726061) (lf 8781532974780047196196) (lf 15906726061) (lf 15906726061))) (node (node (lf 98966516703364) (lf 878287698908119056) (lf 98966516703364) (lf 98966516703364)) (node (lf 9002857885867424759956) (lf 8855355975473992138780) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 46734814781461) (lf 6051198665889813790732) (lf 46734814781461) (lf 46734814781461)) (node (lf 1990771) (lf 7969822198936891752496) (lf 1990771) (lf 1990771))) (node (node (lf 29140078370853) (lf 900815587818102830) (lf 29140078370853) (lf 29140078370853)) (node (lf 516147) (lf 8265105209906579554348) (lf 516147) (lf 516147)) (node (lf 680011) (lf 8707691943194918322190) (lf 680011) (lf 680011)) (node (lf 115457101795695841518534718) (lf 1044942872669454404) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 90117) (lf 1153061708850118846) (lf 8707836088069808390212) (lf 90117)) (node (lf 125906229502117) (lf 864790088998453300) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548467) (lf 7896017207143898185774) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 140747018469390) (lf 1810643) (lf 1810643))) (node (node (lf 13356032135) (lf 3359023) (lf 13356032135) (lf 13356032135)) (node (lf 103915728511141) (lf 79170474672144) (lf 103915728511141) (lf 103915728511141)) (node (lf 46734412161093) (lf 900825484228100160) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 9076626829067826954262) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745239183) (lf 3359067) (lf 11745239183) (lf 11745239183)) (node (lf 62126769446957) (lf 8855446040869469945872) (lf 62126769446957) (lf 62126769446957)) (node (lf 1044945627757707400) (lf 8559964864919107715080) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175177933) (lf 7969885242734605287460) (lf 16175177933) (lf 16175177933))) (node (node (lf 14429642899) (lf 783705504496336912) (lf 14429642899) (lf 14429642899)) (node (lf 31339772698647) (lf 8855401011470265925660) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762089264516544363790356) (lf 1153002877862707212) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662547) (lf 1153022671488221232) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1204363) (lf 3187075) (lf 1044953867785797712) (lf 1204363)) (node (lf 1035923583015338118) (lf 963875879145463872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1581245) (lf 7896125293534955274286) (lf 1581245) (lf 1581245)) (node (lf 6510338135) (lf 7969741118750436147220) (lf 6510338135) (lf 6510338135))) (node (node (lf 1006739467) (lf 3506487) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 6715398548333900709904) (lf 26941189316623) (lf 26941189316623)) (node (lf 12027736542807803314182) (lf 9371909865326282195008) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040927463) (lf 8707908120375079010326) (lf 16040927463) (lf 16040927463))) (node (node (lf 3288473615) (lf 3228009) (lf 3288473615) (lf 3288473615)) (node (lf 132503030833297) (lf 7084324429206577840156) (lf 132503030833297) (lf 132503030833297)) (node (lf 100344827885064449117683724) (lf 747672310303211528) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507192090799) (lf 9002983975657512042532) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 729109) (lf 1008885487811190800) (lf 729109) (lf 729109)) (node (lf 101717107859607) (lf 98961684070440) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415315) (lf 1153012773467504652) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986667575) (lf 9076770958549554233392) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630814725) (lf 3195149) (lf 1153055660595642472) (lf 4630814725)) (node (lf 31338833158153) (lf 1080976071694614604) (lf 31338833158153) (lf 31338833158153)) (node (lf 1581247) (lf 864790090139303988) (lf 1581247) (lf 1581247)) (node (lf 843843) (lf 9076680871163843870740) (lf 843843) (lf 843843))) (node (node (lf 81000834017453136398098436) (lf 3293509) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 97318524477583) (lf 9371756716550672252944) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535120453641) (lf 9371954913417183887446) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404873) (lf 9076545771971115532324) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 97316510998665) (lf 3457393) (lf 97316510998665) (lf 97316510998665)) (node (lf 16308920467) (lf 7084360458003596869660) (lf 16308920467) (lf 16308920467)) (node (lf 15973564614) (lf 9076626821371245559816) (lf 15973564614) (lf 15973564614)) (node (lf 62129856946225) (lf 9076590809066900946982) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 120958896808084) (lf 85767544659996) (lf 120958896808084) (lf 120958896808084)) (node (lf 31339772813353) (lf 1080987063388209192) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106603593) (lf 1044912086343876620) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986913369) (lf 891813886658396216) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 4764803079) (lf 3227941) (lf 4764803079) (lf 4764803079)) (node (lf 15772016811) (lf 6641530507245635469328) (lf 15772016811) (lf 15772016811)) (node (lf 141300197728441) (lf 8265006136212335362102) (lf 141300197728441) (lf 141300197728441)) (node (lf 1597603) (lf 1153052356423565332) (lf 1597603) (lf 1597603))) (node (node (lf 6346382602072256233604) (lf 3490125) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959233624260750) (lf 900799095949033488) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 99135754491495030974873608) (lf 630578719991365640) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1071986469458493610) (lf 7969822192339821985828) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5704425491) (lf 3219847) (lf 5704425491) (lf 5704425491)) (node (lf 134702322573461) (lf 7896071240443822080028) (lf 134702322573461) (lf 134702322573461)) (node (lf 12396644407632368042000) (lf 1098953083654373384) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 141303419363561) (lf 1044926379995037734) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 794689) (lf 139648916504616) (lf 794689) (lf 794689)) (node (lf 466985) (lf 8855301941074556616748) (lf 466985) (lf 466985)) (node (lf 123159866687688) (lf 738668409583337486) (lf 123159866687688) (lf 123159866687688)) (node (lf 17248919773) (lf 1153049060304551992) (lf 17248919773) (lf 17248919773))))) (node (node (node (node (lf 155659) (lf 17249067249) (lf 9076861041537218084932) (lf 155659)) (node (lf 1026919682161262724) (lf 864791194952532022) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1466539) (lf 819750795330633774) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 8707538824106122330132) (lf 6510321749) (lf 6510321749))) (node (node (lf 4899086345) (lf 3211569) (lf 4899086345) (lf 4899086345)) (node (lf 130304812916909) (lf 1143993478645350416) (lf 130304812916909) (lf 130304812916909)) (node (lf 97926681115941660810297348) (lf 9371846814931498893376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 8560172038198548529174) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745222795) (lf 3318163) (lf 11745222795) (lf 11745222795)) (node (lf 62125695639569) (lf 810733698323644444) (lf 62125695639569) (lf 62125695639569)) (node (lf 7181279307) (lf 6493992579054663139336) (lf 7181279307) (lf 7181279307)) (node (lf 15906676909) (lf 9076689887159191650340) (lf 15906676909) (lf 15906676909))) (node (node (lf 14429905047) (lf 864780748316999696) (lf 14429905047) (lf 14429905047)) (node (lf 65424633159703) (lf 9372026939125384740892) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 6789140486433576091660) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 8560172052492199690288) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1597587) (lf 3350935) (lf 1062977062656868432) (lf 1597587)) (node (lf 31338833174565) (lf 1080969474624847936) (lf 31338833174565) (lf 31338833174565)) (node (lf 12684992669) (lf 963865983540953134) (lf 12684992669) (lf 12684992669)) (node (lf 6510288977) (lf 7305739396888977145876) (lf 6510288977) (lf 6510288977))) (node (node (lf 11476787339) (lf 3473723) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810471) (lf 783705505637187600) (lf 61026049810471) (lf 61026049810471)) (node (lf 15503794375) (lf 9371864833728054919240) (lf 15503794375) (lf 15503794375)) (node (lf 16577847527) (lf 1153052356557783062) (lf 16577847527) (lf 16577847527))) (node (node (lf 26939175837705) (lf 3391851) (lf 26939175837705) (lf 26939175837705)) (node (lf 1080961229026328720) (lf 8264916049926136627228) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 130305886871749) (lf 1153012773199069192) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114734831) (lf 8781695104366632828964) (lf 17114734831) (lf 17114734831))) (node (node (lf 729097) (lf 1144003925214478352) (lf 729097) (lf 729097)) (node (lf 135801968418967) (lf 918839882200645672) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415255) (lf 1153018271025725452) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310421687) (lf 1153051258790969392) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13221568645) (lf 3211535) (lf 13221568645) (lf 13221568645)) (node (lf 57728186064937) (lf 117653516222531) (lf 57728186064937) (lf 57728186064937)) (node (lf 17114325175) (lf 9371810779537410097204) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 9076689878363098628116) (lf 1990885) (lf 1990885))) (node (node (lf 95118293049483) (lf 3227975) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403519221903) (lf 819734302656217104) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933703852101) (lf 891787497707888648) (lf 48933703852101) (lf 48933703852101)) (node (lf 1080992019110461640) (lf 7305703376888051138596) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 96766755192972) (lf 3178869) (lf 96766755192972) (lf 96766755192972)) (node (lf 31339638464533) (lf 8264952078723155656732) (lf 31339638464533) (lf 31339638464533)) (node (lf 130855441318030) (lf 7969876220142187741192) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129722695761) (lf 8560118003799113007142) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12751913102) (lf 1008913529384468508) (lf 12751913102) (lf 12751913102)) (node (lf 4362543159) (lf 7895990184446622285868) (lf 4362543159) (lf 4362543159)) (node (lf 6510288983) (lf 1153049057351761932) (lf 6510288983) (lf 6510288983)) (node (lf 7986683961) (lf 972878680488017976) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 2617434119) (lf 3211559) (lf 2617434119) (lf 2617434119)) (node (lf 59926672416805) (lf 7526974222785304559632) (lf 59926672416805) (lf 59926672416805)) (node (lf 1153027620231151792) (lf 7896107283534492270646) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852597349) (lf 7231862349700968775702) (lf 7852597349) (lf 7852597349))) (node (node (lf 7527046286980775231620) (lf 3342673) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941189365777) (lf 918813494458548240) (lf 26941189365777) (lf 26941189365777)) (node (lf 119310502125765) (lf 6789068426640514777096) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129722466349) (lf 9076626836764408348708) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46732801187861) (lf 3408255) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 900805693018800156) (lf 101716973625493) (lf 101716973625493)) (node (lf 101553901350691461164236816) (lf 8707836055084459556872) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507057856689) (lf 1153040263003439142) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 352291) (lf 918828892922937388) (lf 352291) (lf 352291)) (node (lf 105565532897460) (lf 8855337969871575646252) (lf 105565532897460) (lf 105565532897460)) (node (lf 15034163400) (lf 8781388847497343172622) (lf 15034163400) (lf 15034163400)) (node (lf 140753327849660) (lf 891820483728162884) (lf 140753327849660) (lf 140753327849660))))) (node (node (node (node (lf 1138821) (lf 141304358904001) (lf 1062958370958999622) (lf 1138821)) (node (lf 56628540203047) (lf 963870381587324982) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362575917) (lf 9371765740242601426990) (lf 4362575917) (lf 4362575917)) (node (lf 6241820701) (lf 6789140490831622602772) (lf 6241820701) (lf 6241820701))) (node (node (lf 110510650499205) (lf 3391797) (lf 110510650499205) (lf 110510650499205)) (node (lf 130303739076749) (lf 7084324422609508073488) (lf 130303739076749) (lf 130303739076749)) (node (lf 1026932878649893058) (lf 8855355995265201438784) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047274567) (lf 8560181045397803286550) (lf 7047274567) (lf 7047274567))) (node (node (lf 1433743) (lf 3473761) (lf 1433743) (lf 1433743)) (node (lf 91882494649641645356941328) (lf 918820090991149084) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1679437) (lf 7969732104954111623176) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 1062939679261327396) (lf 1957999) (lf 1957999))) (node (node (lf 5972877333) (lf 900799095143686160) (lf 5972877333) (lf 5972877333)) (node (lf 93696104703966975552176150) (lf 900814488306286632) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426780905495) (lf 7969732107153134878732) (lf 65426780905495) (lf 65426780905495)) (node (lf 13724904574675183108148) (lf 1153030368069730352) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 140753326932048) (lf 1409359877)) (node (lf 26940786663433) (lf 918844280247222339) (lf 26940786663433) (lf 26940786663433)) (node (lf 4362592311) (lf 9371909855430677545006) (lf 4362592311) (lf 4362592311)) (node (lf 15101296856) (lf 8781478922788425629716) (lf 15101296856) (lf 15101296856))) (node (node (lf 24740957921293) (lf 3440961) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943850287122169894) (lf 9371729694952907980816) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8486466154191170060422) (lf 8855401037858544992332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 7231871364596804927524) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398541) (lf 3162479) (lf 44533509398541) (lf 44533509398541)) (node (lf 1466419) (lf 7084333436405832597532) (lf 1466419) (lf 1466419)) (node (lf 990904631520952460) (lf 8560081958509419560968) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943791) (lf 9076861023945032040484) (lf 16040943791) (lf 16040943791))) (node (node (lf 237595) (lf 783712101566103580) (lf 237595) (lf 237595)) (node (lf 7010591510958326464662) (lf 1080969471201902632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 9076626823570268815372) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310192311) (lf 7305793459875714990136) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 11074183301) (lf 3424537) (lf 11074183301) (lf 11074183301)) (node (lf 89464347826477860678565896) (lf 1008923970718318659) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1581121) (lf 8855401024664405458996) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 1107966880113098772) (lf 1990887) (lf 1990887))) (node (node (lf 112709673787525) (lf 3408201) (lf 112709673787525) (lf 112709673787525)) (node (lf 105015105872015) (lf 9371765723749927010320) (lf 105015105872015) (lf 105015105872015)) (node (lf 48933166948361) (lf 1107986671322202139) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 8707655926492527198244) (lf 1925227) (lf 1925227))) (node (node (lf 1543675923) (lf 3309943) (lf 1543675923) (lf 1543675923)) (node (lf 93089501971846011145191444) (lf 7527091322972686172188) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62128917192781) (lf 891787498379329544) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992464) (lf 882796791798988838) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12751913102) (lf 95668450738216) (lf 12751913102) (lf 12751913102)) (node (lf 35737953542185) (lf 810742496564248620) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288981) (lf 6051198666989325418510) (lf 6510288981) (lf 6510288981)) (node (lf 7047159865) (lf 1107986671322398776) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 10134560903) (lf 3326247) (lf 10134560903) (lf 10134560903)) (node (lf 90673421238059478307651596) (lf 8855139796094808195088) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 581699) (lf 8265060179407863906358) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 8560027923010472411158) (lf 7315693637) (lf 7315693637))) (node (node (lf 1215980696489771014) (lf 3490133) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 62125695688745) (lf 9371864802941729341456) (lf 62125695688745) (lf 62125695688745)) (node (lf 119310502125705) (lf 8559955857719852957704) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507057873101) (lf 7969876235535350530084) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 85771907383428) (lf 3539327) (lf 85771907383428) (lf 85771907383428)) (node (lf 134702322458773) (lf 918820091528314908) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 1153051256106614792) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731837104) (lf 1153051258119880742) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1400995) (lf 1144008871808360492) (lf 1400995) (lf 1400995)) (node (lf 516157) (lf 9371864818334892130348) (lf 516157) (lf 516157)) (node (lf 778323) (lf 7969741115451901263886) (lf 778323) (lf 778323)) (node (lf 14093884496544902529086) (lf 9076689904751377694788) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1138823) (lf 17248821441) (lf 8707908146763358076998) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 918839882200670272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4094009373) (lf 7896071250339426730030) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 8560027921910960783380) (lf 15101304989) (lf 15101304989))) (node (node (lf 109960357789828) (lf 3359031) (lf 109960357789828) (lf 109960357789828)) (node (lf 8707709976289488486540) (lf 7895981161854204739600) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1026932878448541828) (lf 1080969471202066496) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927719) (lf 1062931982679932950) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361898509) (lf 3195235) (lf 44531361898509) (lf 44531361898509)) (node (lf 132504104607919) (lf 1144000075715117084) (lf 132504104607919) (lf 132504104607919)) (node (lf 59928820162573) (lf 6494001586253917896712) (lf 59928820162573) (lf 59928820162573)) (node (lf 13503521126143666995246) (lf 140748494864420) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3825393673) (lf 918841536031588368) (lf 3825393673) (lf 3825393673)) (node (lf 135802102669491) (lf 95663149137960) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511405016791359471638) (lf 9002749775282748817420) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023543) (lf 1107982273275887664) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483134469) (lf 3227913) (lf 1153056759033544792) (lf 2483134469)) (node (lf 57727112241161) (lf 1144024264971190339) (lf 57727112241161) (lf 57727112241161)) (node (lf 8523341879) (lf 8264961099116549947444) (lf 8523341879) (lf 8523341879)) (node (lf 843877) (lf 7305793440084505690132) (lf 843877) (lf 843877))) (node (node (lf 80999653353768227677749252) (lf 3547567) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318524510375) (lf 810727103401459728) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729259987013) (lf 1008923970718318676) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161893) (lf 8560036937906308562980) (lf 7584161893) (lf 7584161893))) (node (node (lf 5436219409) (lf 3342703) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 7895990175650529263644) (lf 12148170899) (lf 12148170899)) (node (lf 16040681671) (lf 7305739390291907379208) (lf 16040681671) (lf 16040681671)) (node (lf 9372026984762366017710) (lf 6789194543922755797030) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 103914386137229) (lf 878307490923020316) (lf 103914386137229) (lf 103914386137229)) (node (lf 9076653869361651826838) (lf 117653516222504) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108004270018969750) (lf 1153029266142167052) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1144050111280234678) (lf 8707746009480191049784) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 1105927) (lf 3490077) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 1144046255204073539) (lf 11745468587) (lf 11745468587)) (node (lf 106115691389105) (lf 7379562420672666271798) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925315) (lf 1153040261795479572) (lf 1925315) (lf 1925315))) (node (node (lf 95118293049477) (lf 3539273) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959783715651750) (lf 7896071233846752313360) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 57729796874249) (lf 1108015258624950299) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 1153018272636338212) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013723795) (lf 3449251) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 9371765730346996776988) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750363153) (lf 1153030365385375752) (lf 53331750363153) (lf 53331750363153)) (node (lf 13577312604388730732592) (lf 891803991053746214) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 6509797393) (lf 112155286855720) (lf 6509797393) (lf 6509797393)) (node (lf 466997) (lf 8855256905078282829868) (lf 466997) (lf 466997)) (node (lf 794713) (lf 6493992582353198022670) (lf 794713) (lf 794713)) (node (lf 1007723) (lf 9076770962947600744504) (lf 1007723) (lf 1007723)))) (node (node (node (lf 11208351879) (lf 3391789) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577771) (lf 819734300642836496) (lf 130304007577771) (lf 130304007577771)) (node (lf 1630403) (lf 8855446061760190873654) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 7305658333195195957270) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731956875) (lf 3424599) (lf 9731956875) (lf 9731956875)) (node (lf 35737416605737) (lf 1143993478645710864) (lf 35737416605737) (lf 35737416605737)) (node (lf 128106595131529) (lf 6789077433839769534472) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900154029) (lf 9002893903664964468772) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1237015) (lf 79167521841168) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 9371864809538799108124) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327403610181) (lf 6124985642184786214924) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913395) (lf 8560118009296671146032) (lf 7986913395) (lf 7986913395))) (node (node (lf 88253503491431971867082756) (lf 900827139535339566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 516139) (lf 8855446056262632734764) (lf 516139) (lf 516139)) (node (lf 679963) (lf 7969876223440722624526) (lf 679963) (lf 679963)) (node (lf 141304358953199) (lf 1062957271447371844) (lf 141304358953199) (lf 141304358953199)))))) (node (node (node (node (node (lf 155653) (lf 140754603131070) (lf 9076770969544670511172) (lf 155653)) (node (lf 810742502000967812) (lf 900818886352986164) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1548459) (lf 8855247898978539700270) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 8560262105793049591822) (lf 1810635) (lf 1810635))) (node (node (lf 1122313) (lf 3440943) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 963849490866176016) (lf 97318390243469) (lf 97318390243469)) (node (lf 97926681115943860034904130) (lf 7896107289032050409536) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676901) (lf 1153022669743390742) (lf 15906676901) (lf 15906676901))) (node (node (lf 1187983) (lf 3391835) (lf 1187983) (lf 1187983)) (node (lf 62125695672337) (lf 9371954874934276915216) (lf 62125695672337) (lf 62125695672337)) (node (lf 1044953874296258696) (lf 8707538817509052563464) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175177901) (lf 8560181053094384680996) (lf 16175177901) (lf 16175177901))) (node (node (lf 118209782145171) (lf 810737552788455440) (lf 118209782145171) (lf 118209782145171)) (node (lf 65424767508519) (lf 9371909845535072895004) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632852) (lf 1153003977374351372) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 7305793455477668479024) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1335435) (lf 3195139) (lf 1062968266563715152) (lf 1335435)) (node (lf 1035927981061849222) (lf 1008911880586788928) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12685058221) (lf 8265060175009817395246) (lf 12685058221) (lf 12685058221)) (node (lf 8523620447) (lf 6789194534027151147028) (lf 8523620447) (lf 8523620447))) (node (node (lf 9597722763) (lf 3522871) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060967) (lf 7084333429808762830864) (lf 61026184060967) (lf 61026184060967)) (node (lf 98531217821732469624815622) (lf 8855446067257749012544) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 1153049058022850582) (lf 16577798375) (lf 16577798375))) (node (node (lf 5435957263) (lf 3309929) (lf 5435957263) (lf 5435957263)) (node (lf 132504104607889) (lf 7379472334386467536924) (lf 132504104607889) (lf 132504104607889)) (node (lf 100344827939109294114947084) (lf 7969741112153366380552) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203907735783) (lf 9076770951952484466724) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3825377289) (lf 1008913528579162128) (lf 3825377289) (lf 3825377289)) (node (lf 135802102669479) (lf 864791188308672552) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748119) (lf 6789194529629104635916) (lf 119311441748119) (lf 119311441748119)) (node (lf 69826975031351) (lf 1153040263674527792) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 9463472261) (lf 3244301) (lf 9076870070726705397868) (lf 9463472261)) (node (lf 57728185999397) (lf 1080976068271767619) (lf 57728185999397) (lf 57728185999397)) (node (lf 17114341567) (lf 7896071253637961613364) (lf 17114341567) (lf 17114341567)) (node (lf 106994141370981130044981282) (lf 1153029266679037972) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 86321394720907) (lf 3342661) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403519221927) (lf 7084369458605781860368) (lf 131403519221927) (lf 131403519221927)) (node (lf 57730333745223) (lf 9372026971011221946454) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789388489) (lf 1153012775078117412) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 792713258540826760) (lf 3482023) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8929043885775664726162) (lf 7379508363183486566428) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 13557612686) (lf 1153022668803866632) (lf 13557612686) (lf 13557612686)) (node (lf 62129856913489) (lf 1153018272770555942) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 120958896808076) (lf 963856087936163868) (lf 120958896808076) (lf 120958896808076)) (node (lf 3825655861) (lf 1144037459110920232) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 140746884251660) (lf 5973401685) (lf 5973401685)) (node (lf 7986913337) (lf 8560181064089500958776) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1543626759) (lf 3309861) (lf 1543626759) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 6715317483540607893520) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 141300197695665) (lf 8855301946572114755638) (lf 141300197695665) (lf 141300197695665)) (node (lf 8929278100447367282850) (lf 6125057705276382412822) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7526974222789667537028) (lf 3178833) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 8265042144118633463824) (lf 1450033) (lf 1450033)) (node (lf 99135754527523827993837576) (lf 7969624018563054534664) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1941613) (lf 8560118002699601379364) (lf 1941613) (lf 1941613))) (node (node (lf 3557007381) (lf 3416479) (lf 3557007381) (lf 3557007381)) (node (lf 103916265447589) (lf 8265006121918684200988) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396716465226405969936) (lf 1107960283043332104) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507192074417) (lf 140748629082150) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6510092305) (lf 783720904101576748) (lf 6510092305) (lf 6510092305)) (node (lf 106115288719541) (lf 9371810775139363586092) (lf 106115288719541) (lf 106115288719541)) (node (lf 15034163414) (lf 7969732108252646506510) (lf 15034163414) (lf 15034163414)) (node (lf 140753864851676) (lf 9076861034940148318264) (lf 140753864851676) (lf 140753864851676))))) (node (node (node (node (lf 286731) (lf 17249067233) (lf 1153051260133146692) (lf 286731)) (node (lf 8412526040113556504708) (lf 864791188510081078) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 104466222563498) (lf 7896026214343152943150) (lf 104466222563498) (lf 104466222563498)) (node (lf 6510321741) (lf 1153003977911222292) (lf 6510321741) (lf 6510321741))) (node (node (lf 4899282953) (lf 3244337) (lf 4899282953) (lf 4899282953)) (node (lf 130304007577741) (lf 6420241635954756255760) (lf 130304007577741) (lf 130304007577741)) (node (lf 97926681115943859833552900) (lf 918839882737614912) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 8707745990788493377558) (lf 1892455) (lf 1892455))) (node (node (lf 11745222791) (lf 3375457) (lf 11745222791) (lf 11745222791)) (node (lf 62126769446929) (lf 819740897712603164) (lf 62126769446929) (lf 62126769446929)) (node (lf 1679563) (lf 6789140484234552836104) (lf 1679563) (lf 1679563)) (node (lf 130307497500845) (lf 1153030367264423972) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 963870385950048390) (lf 864770297789153296) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 93694038668630720082395158) (lf 783720896249823272) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254343) (lf 7231862344203410636812) (lf 65426915254343) (lf 65426915254343)) (node (lf 1108019665060905138) (lf 1153029268558086192) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 1108013059601662032) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 1080969471201927232) (lf 22542605918217) (lf 22542605918217)) (node (lf 1548461) (lf 1080959575597416494) (lf 1548461) (lf 1548461)) (node (lf 12986944728738600517712) (lf 828743700665794580) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624270987) (lf 3350935) (lf 13624270987) (lf 13624270987)) (node (lf 34637770711055) (lf 7895990169053459496976) (lf 34637770711055) (lf 34637770711055)) (node (lf 13490512007) (lf 1008916274136907848) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 1153056754604359702) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361882121) (lf 3457387) (lf 44531361882121) (lf 44531361882121)) (node (lf 8855301943827497320592) (lf 8855211860285916020764) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 130306960629957) (lf 6789194527430081380360) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203907735727) (lf 9003056033251550101540) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 729145) (lf 1143993478645571600) (lf 729145) (lf 729145)) (node (lf 105015642742935) (lf 105558753935400) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164807) (lf 7231952416195958210572) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805995245751) (lf 9076870037741356564528) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 10000375941) (lf 3244303) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128457) (lf 123151745450051) (lf 57727649128457) (lf 57727649128457)) (node (lf 1564847) (lf 900818887158333492) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 1153030366190682132) (lf 1876163) (lf 1876163))) (node (node (lf 112710479093899) (lf 3260743) (lf 112710479093899) (lf 112710479093899)) (node (lf 96218744414351) (lf 7896026197850478526480) (lf 96218744414351) (lf 96218744414351)) (node (lf 57729796874309) (lf 972852292208517128) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108541542600) (lf 792723699739787300) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 96766755192968) (lf 3195253) (lf 96766755192968) (lf 96766755192968)) (node (lf 64325255864357) (lf 8855247889082935050268) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395977) (lf 8560172030501967134728) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695729) (lf 9076626837863919976486) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1228942) (lf 1080949679992627228) (lf 1228942) (lf 1228942)) (node (lf 3825655849) (lf 8264925065921484406828) (lf 3825655849) (lf 3825655849)) (node (lf 5973401673) (lf 9076861010750892507148) (lf 5973401673) (lf 5973401673)) (node (lf 7852597337) (lf 1044936275599687736) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 4764917767) (lf 3227943) (lf 4764917767) (lf 4764917767)) (node (lf 59926672416781) (lf 702640712344371216) (lf 59926672416781) (lf 59926672416781)) (node (lf 1153027620231119024) (lf 8265042165009354391606) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047258181) (lf 7305649325995941199894) (lf 7047258181) (lf 7047258181))) (node (node (lf 7527046286980976582788) (lf 3375445) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 62125695688749) (lf 7896125277042280857616) (lf 62125695688749) (lf 62125695688749)) (node (lf 128106595147973) (lf 7231790284410349322248) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429734148749317144620) (lf 1153022670682914852) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 99516339626131) (lf 3441023) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025317) (lf 8265042150715703230492) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 8707908112678497615880) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347121) (lf 8781695105466144456742) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 417827) (lf 918828887084392492) (lf 417827) (lf 417827)) (node (lf 12416630964) (lf 9371846803936382615596) (lf 12416630964) (lf 12416630964)) (node (lf 778333) (lf 9002749776382260445198) (lf 778333) (lf 778333)) (node (lf 134156258083004) (lf 7969885260326791331908) (lf 134156258083004) (lf 134156258083004))))) (node (node (node (node (lf 1204357) (lf 141304358772929) (lf 1107994367903793222) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 1008906378532118582) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362575901) (lf 7379562416274619760686) (lf 4362575901) (lf 4362575901)) (node (lf 6241755165) (lf 7305649324896429572116) (lf 6241755165) (lf 6241755165))) (node (node (lf 79174032212100) (lf 3424565) (lf 79174032212100) (lf 79174032212100)) (node (lf 6936768500368374268044) (lf 7379472327789397770256) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 918844288368394372) (lf 9371864829330008408128) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274535) (lf 1153030366324899862) (lf 7047274535) (lf 7047274535))) (node (node (lf 1187857) (lf 3490145) (lf 1187857) (lf 1187857)) (node (lf 106114751783085) (lf 85767544438812) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535388921925) (lf 8560027915313891016712) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929839) (lf 1071946878650286116) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 188425) (lf 900827137522073616) (lf 188425) (lf 188425)) (node (lf 93696104730989123407757334) (lf 918828887084204072) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151174) (lf 8560027917512914272268) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662517) (lf 972874282441506864) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 140753863868496) (lf 2483101701)) (node (lf 57727649128487) (lf 918844288233209928) (lf 57727649128487) (lf 57727649128487)) (node (lf 4362592303) (lf 8855446057362144362542) (lf 4362592303) (lf 4362592303)) (node (lf 140752589652184) (lf 9002839851673342902292) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 42333143965709) (lf 3473729) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957880799342247591950) (lf 7084360451406527102992) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1646665) (lf 8855446073854818779212) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 7305658340891777351716) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288473609) (lf 3211631) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 7379481341585722294300) (lf 3691421747) (lf 3691421747)) (node (lf 1062962225558880396) (lf 9076590792574226530312) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718439) (lf 1153051257985663012) (lf 17114718439) (lf 17114718439))) (node (node (lf 1286173) (lf 819740898585133084) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651925158) (lf 1144019866924613672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108004270019068102) (lf 1153022669072302092) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 135805189939383) (lf 882806687403638840) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13221666949) (lf 3375389) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 1080981565829988419) (lf 1400875) (lf 1400875)) (node (lf 4362575921) (lf 8855446060660679245876) (lf 4362575921) (lf 4362575921)) (node (lf 1892547) (lf 140747421122580) (lf 1892547) (lf 1892547))) (node (node (lf 95118293082253) (lf 3424585) (lf 95118293082253) (lf 95118293082253)) (node (lf 131404458746023) (lf 7379562399781945344016) (lf 131404458746023) (lf 131404458746023)) (node (lf 57729259970569) (lf 891820483057057819) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 8781442902787499622436) (lf 7449976939) (lf 7449976939))) (node (node (lf 10134659219) (lf 3375481) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 7896026204447548293148) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750395921) (lf 7969885227341442498568) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312605488510992432) (lf 7969876236634862157862) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 237585) (lf 100066497314856) (lf 237585) (lf 237585)) (node (lf 4362543157) (lf 8855247897879028072492) (lf 4362543157) (lf 4362543157)) (node (lf 5973385289) (lf 6051207674188580175886) (lf 5973385289) (lf 5973385289)) (node (lf 1693418338862694456) (lf 140749837041720) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 11208302727) (lf 3506473) (lf 11208302727) (lf 11208302727)) (node (lf 90673421238059478307602444) (lf 9371648630159615164432) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 614467) (lf 8855355989767643299894) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 9076536757075279380502) (lf 7852564549) (lf 7852564549))) (node (node (lf 9961448974183116652550) (lf 3539285) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 35737416622097) (lf 963849490866536464) (lf 35737416622097) (lf 35737416622097)) (node (lf 128106595147913) (lf 8707529810309797806088) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057873069) (lf 8560172045895129923620) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 98966516703378) (lf 734172510832263184) (lf 98966516703378) (lf 98966516703378)) (node (lf 6936804533563976614036) (lf 7896125283639350624284) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309182611) (lf 6051171644292049518604) (lf 16309182611) (lf 16309182611)) (node (lf 1153054011731804336) (lf 7231952435987167510576) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1466531) (lf 864786796906020910) (lf 1466531) (lf 1466531)) (node (lf 499763) (lf 1008900880974118956) (lf 499763) (lf 499763)) (node (lf 778315) (lf 7969786151448175050766) (lf 778315) (lf 778315)) (node (lf 14093884496544902398014) (lf 1153030369411907652) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1204359) (lf 141303419248833) (lf 1153049061244076102) (lf 1204359)) (node (lf 100617059360903) (lf 918841539252813888) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559221) (lf 8265006131814288850990) (lf 12953559221) (lf 12953559221)) (node (lf 1810637) (lf 6789149498030877360148) (lf 1810637) (lf 1810637))) (node (node (lf 109960827576454) (lf 3408183) (lf 109960827576454) (lf 109960827576454)) (node (lf 8707709974640019669132) (lf 8264916043329066860560) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1630279) (lf 1144019866924777536) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 140747555340310) (lf 7986798663) (lf 7986798663))) (node (node (lf 1140973577) (lf 3342691) (lf 1140973577) (lf 1140973577)) (node (lf 132503030849681) (lf 6420241642551826022428) (lf 132503030849681) (lf 132503030849681)) (node (lf 59928551661581) (lf 6789149491433807593480) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503584177088541540398) (lf 8560262117887677497380) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 5972877321) (lf 79170474893328) (lf 5972877321) (lf 5972877321)) (node (lf 105015777091751) (lf 963865983540641832) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215052822) (lf 9076536751577721241612) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523800663) (lf 140749300170800) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 4630618117) (lf 3293449) (lf 9076861061328427384936) (lf 4630618117)) (node (lf 31339370061861) (lf 112155823800387) (lf 31339370061861) (lf 31339370061861)) (node (lf 8523341871) (lf 8855256909476329340980) (lf 8523341871) (lf 8523341871)) (node (lf 876645) (lf 882786896194338836) (lf 876645) (lf 876645))) (node (node (lf 81000833945388945089052676) (lf 3178821) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318524510351) (lf 7896017190651223769104) (lf 97318524510351) (lf 97318524510351)) (node (lf 40136939708425) (lf 1080987063388209236) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161865) (lf 8707610890496253411364) (lf 7584161865) (lf 7584161865))) (node (node (lf 79724190736521) (lf 3375473) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308936883) (lf 8264925057125391384604) (lf 16308936883) (lf 16308936883)) (node (lf 13624729743) (lf 828737103596027912) (lf 13624729743) (lf 13624729743)) (node (lf 1974385) (lf 792724799251415078) (lf 1974385) (lf 1974385))) (node (node (lf 121506572181645) (lf 900805692213452828) (lf 121506572181645) (lf 121506572181645)) (node (lf 9076653868811560468630) (lf 123151745450024) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108003719927611542) (lf 891789697402585100) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1112522164304265398) (lf 9002893914660080746552) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1006706695) (lf 3522845) (lf 1006706695) (lf 1006706695)) (node (lf 11611234443) (lf 702640709391581200) (lf 11611234443) (lf 11611234443)) (node (lf 141300197744825) (lf 7527136373262611120182) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925283) (lf 8707908119275567382548) (lf 1925283) (lf 1925283))) (node (node (lf 112710479093893) (lf 3391821) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781442908838841073806) (lf 8265006115321614434320) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 57730333745161) (lf 1108015258960576620) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 7231952429390097743908) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161207443) (lf 3506553) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025331) (lf 7379562406379015110684) (lf 134702591025331) (lf 134702591025331)) (node (lf 62127843385361) (lf 972852292208951304) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192107241) (lf 8560181054193896308774) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6510092317) (lf 117658683621416) (lf 6510092317) (lf 6510092317)) (node (lf 4362543145) (lf 7379562415175108132908) (lf 4362543145) (lf 4362543145)) (node (lf 729161) (lf 6789140487533087719438) (lf 729161) (lf 729161)) (node (lf 17248985325) (lf 1153040264211398712) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 13355835527) (lf 3440941) (lf 13355835527) (lf 13355835527)) (node (lf 95119232770189) (lf 864770297587630096) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663171) (lf 9371954895824997842998) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1153012774138593302) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731956875) (lf 3473751) (lf 9731956875) (lf 9731956875)) (node (lf 26941055115281) (lf 8265105194513416765456) (lf 26941055115281) (lf 26941055115281)) (node (lf 128107668906121) (lf 7231799291609604079624) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175177957) (lf 9076680879959936892964) (lf 16175177957) (lf 16175177957))) (node (node (lf 5838921751) (lf 89619861667856) (lf 5838921751) (lf 5838921751)) (node (lf 9002857884217955877012) (lf 1008892084881096732) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972254741) (lf 6493920523659648335884) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852679219) (lf 8707691961886615994416) (lf 7852679219) (lf 7852679219))) (node (node (lf 88255274378863047984037892) (lf 963865983540813870) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 417835) (lf 9371954890327439704108) (lf 417835) (lf 417835)) (node (lf 1007691) (lf 1153030365788028942) (lf 1007691) (lf 1007691)) (node (lf 141304358887615) (lf 1071964470836330564) (lf 141304358887615) (lf 141304358887615)))))) (node (node (node (node (node (lf 90119) (lf 140754603065534) (lf 8707908145663846449220) (lf 90119)) (node (lf 1026919682631049378) (lf 918833285130903604) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1564851) (lf 9371756733043346669614) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 9076770939857856561166) (lf 1728715) (lf 1728715))) (node (node (lf 2751537157) (lf 3457327) (lf 2751537157) (lf 2751537157)) (node (lf 130304007577765) (lf 1008885487810969616) (lf 130304007577765) (lf 130304007577765)) (node (lf 97926090784102505085681668) (lf 8265042170506912530496) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547845) (lf 7305793441184017317910) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745239183) (lf 3440987) (lf 11745239183) (lf 11745239183)) (node (lf 35737416572945) (lf 9372026932528314974224) (lf 35737416572945) (lf 35737416572945)) (node (lf 1044953874296242312) (lf 1153003977105915912) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507057627309) (lf 8781541981979301953572) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12282159239) (lf 819744752043212816) (lf 12282159239) (lf 12282159239)) (node (lf 30239992635415) (lf 8855446047466539712540) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974708232082422267924) (lf 6125057699778824273932) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577880275) (lf 882802289357127728) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1597579) (lf 3227907) (lf 1071975465952673872) (lf 1597579)) (node (lf 8486322024707295297670) (lf 1008911876090257472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12685058205) (lf 8855355985369596788782) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 1153018271562596372) (lf 8523604055) (lf 8523604055))) (node (node (lf 11476770955) (lf 3359035) (lf 11476770955) (lf 11476770955)) (node (lf 61026184060943) (lf 7379481334988652527632) (lf 61026184060943) (lf 61026184060943)) (node (lf 12027736550504384708614) (lf 9371954901322555981888) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257863) (lf 9076861016248450646038) (lf 15638257863) (lf 15638257863))) (node (node (lf 44533509398543) (lf 3342697) (lf 44533509398543) (lf 44533509398543)) (node (lf 864788446912544912) (lf 774704903452196892) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 100344827939107644646129676) (lf 8560036922513145774088) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175194343) (lf 1153040262869221412) (lf 16175194343) (lf 16175194343))) (node (node (lf 5972860937) (lf 1080953530431176720) (lf 5972860937) (lf 5972860937)) (node (lf 135802102669463) (lf 900819985864507432) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415303) (lf 792710505600253964) (lf 135804250415303) (lf 135804250415303)) (node (lf 113039213249465437307715638) (lf 1153049059767681072) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 10000343173) (lf 3326221) (lf 9076897092324469669996) (lf 10000343173)) (node (lf 57727112224777) (lf 1144026463994478659) (lf 57727112224777) (lf 57727112224777)) (node (lf 12819292335) (lf 8265006135112823734324) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 891794095449096212) (lf 1892581) (lf 1892581))) (node (node (lf 95117487743115) (lf 3162439) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015240155279) (lf 7379517363785671557136) (lf 105015240155279) (lf 105015240155279)) (node (lf 48933166964745) (lf 9372026976508780085344) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080992019110461640) (lf 6789194542823244169252) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 79724123619464) (lf 3506545) (lf 79724123619464) (lf 79724123619464)) (node (lf 1482805) (lf 7527082315773431414812) (lf 1482805) (lf 1482805)) (node (lf 15973564558) (lf 7305793433487435923464) (lf 15973564558) (lf 15973564558)) (node (lf 62129856913457) (lf 828753596270444582) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 990895282651824268) (lf 1008895937198424092) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 3825655861) (lf 7084333445201925619756) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 8560262104693537964044) (lf 5973401685) (lf 5973401685)) (node (lf 7986815065) (lf 8707755016679445807160) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 2617368583) (lf 3326245) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 7084252365015470014480) (lf 1417261) (lf 1417261)) (node (lf 869299194305118384) (lf 9371810780636921724982) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876069) (lf 6493992586751244533782) (lf 1876069) (lf 1876069))) (node (node (lf 7527046280383705464964) (lf 3211601) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189365801) (lf 8855337954478412857360) (lf 26941189365801) (lf 26941189365801)) (node (lf 99135754527527676485877768) (lf 7969633025762309292040) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129722712141) (lf 8707691955289546227748) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5704491029) (lf 3359103) (lf 5704491029) (lf 5704491029)) (node (lf 103916265447573) (lf 8855301932278463594524) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716473473078755344) (lf 140746615816200) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 141303419363505) (lf 8560262118987189125158) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 303139) (lf 783720897659125804) (lf 303139) (lf 303139)) (node (lf 105565532897460) (lf 7896107278036934131756) (lf 105565532897460) (lf 105565532897460)) (node (lf 14564376776) (lf 8560027918612425900046) (lf 14564376776) (lf 14564376776)) (node (lf 140753864851644) (lf 9076870042139403075640) (lf 140753864851644) (lf 140753864851644))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249067201) (lf 972886377069412422) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 900819985864613942) (lf 1368103) (lf 1368103)) (node (lf 1548349) (lf 8264961095818015064110) (lf 1548349) (lf 1548349)) (node (lf 6510321693) (lf 6125057704176870785044) (lf 6510321693) (lf 6510321693))) (node (node (lf 79791760605864921497911300) (lf 3309873) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915460010125) (lf 6641602564839673528336) (lf 103915460010125) (lf 103915460010125)) (node (lf 125907840344261) (lf 7896125303430559924288) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 1153029266813255702) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171591) (lf 3408225) (lf 1171591) (lf 1171591)) (node (lf 91882494582086001678942224) (lf 864776894657396764) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1925323) (lf 7305649318299359805448) (lf 1925323) (lf 1925323)) (node (lf 15906480301) (lf 972867685371740196) (lf 15906480301) (lf 15906480301))) (node (node (lf 188437) (lf 878307490117713936) (lf 188437) (lf 188437)) (node (lf 93696104730989123407855654) (lf 810742494416699432) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 7305649320498383061004) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 891809488611885104) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1089541) (lf 3482023) (lf 140753058463824) (lf 1089541)) (node (lf 57727112241189) (lf 1144019869408149568) (lf 57727112241189) (lf 57727112241189)) (node (lf 1548445) (lf 1144009971320127534) (lf 1548445) (lf 1548445)) (node (lf 141302345474265) (lf 7969822183543728963604) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 909820592747806859) (lf 3375425) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 61026049777679) (lf 8264925050528321617936) (lf 61026049777679) (lf 61026049777679)) (node (lf 15503909063) (lf 8855401035659521736776) (lf 15503909063) (lf 15503909063)) (node (lf 16040911015) (lf 6494001601647080685604) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288473613) (lf 3195245) (lf 3288473613) (lf 3288473613)) (node (lf 1080969475564880016) (lf 9371720694350722990108) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 130305886822541) (lf 792708306576998408) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194287) (lf 9076843009546522525732) (lf 16175194287) (lf 16175194287))) (node (node (lf 5973155849) (lf 89620666974236) (lf 5973155849) (lf 5973155849)) (node (lf 135802505322647) (lf 963875879145439272) (lf 135802505322647) (lf 135802505322647)) (node (lf 118211661586583) (lf 828739302619283468) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310323415) (lf 1153052358302613552) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 11074117765) (lf 3326223) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999369) (lf 131948912214083) (lf 57728185999369) (lf 57728185999369)) (node (lf 17114325167) (lf 918833285667848244) (lf 17114325167) (lf 17114325167)) (node (lf 1876131) (lf 972858889278717972) (lf 1876131) (lf 1876131))) (node (node (lf 86321394720901) (lf 3293511) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384971431) (lf 8264961079325340647440) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535120437257) (lf 828743699054944276) (lf 44535120437257) (lf 44535120437257)) (node (lf 131957033582792) (lf 7969786163542802956324) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 96766755176584) (lf 3277173) (lf 96766755176584) (lf 96766755176584)) (node (lf 64325255864341) (lf 7084369465202851627036) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843418185) (lf 8707745983091911983112) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722499121) (lf 1153022670817132582) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1556630) (lf 1144000075715338268) (lf 1556630) (lf 1556630)) (node (lf 3825655849) (lf 8855220876281263800364) (lf 3825655849) (lf 3825655849)) (node (lf 729175) (lf 1153051256375050252) (lf 729175) (lf 729175)) (node (lf 7852597305) (lf 1062950674377605176) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 4765048839) (lf 3260711) (lf 4765048839) (lf 4765048839)) (node (lf 59926403915789) (lf 7895909104260166680592) (lf 59926403915789) (lf 59926403915789)) (node (lf 1153027620096901296) (lf 8855337975369133785142) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047258149) (lf 738672807629848598) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 3391829) (lf 1171471) (lf 1171471)) (node (lf 35737416622121) (lf 8265060158517142978576) (lf 35737416622121) (lf 35737416622121)) (node (lf 110514274869385) (lf 7305577260705321746440) (lf 110514274869385) (lf 110514274869385)) (node (lf 110016382146554406048989228) (lf 7305793448880598712356) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516339626117) (lf 3473791) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702591025301) (lf 8855337961075482624028) (lf 134702591025301) (lf 134702591025301)) (node (lf 7718232147) (lf 1153049057083326472) (lf 7718232147) (lf 7718232147)) (node (lf 141303419314353) (lf 1153049059096592422) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1351843) (lf 963864884029186092) (lf 1351843) (lf 1351843)) (node (lf 12886417590) (lf 8265060173910305767468) (lf 12886417590) (lf 12886417590)) (node (lf 761939) (lf 9076536752677232869390) (lf 761939) (lf 761939)) (node (lf 2089087) (lf 8560181070686570725444) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335429) (lf 17248952545) (lf 140750776565830) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 1080963977066709046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4094074925) (lf 7527136368864564609070) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 738671708118220820) (lf 15101305037) (lf 15101305037))) (node (node (lf 900799099506311300) (lf 3506485) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488486564) (lf 7527046280379342618640) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8412634141899923931268) (lf 963875879145603136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986864231) (lf 972859988790345750) (lf 7986864231) (lf 7986864231))) (node (node (lf 9346855575561) (lf 3514795) (lf 9346855575561) (lf 9346855575561)) (node (lf 97318524526737) (lf 963856087935942684) (lf 97318524526737) (lf 97318524526737)) (node (lf 59928820162629) (lf 9076536749378697986056) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826572574767) (lf 1098968476817162276) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 466967) (lf 918823943845543952) (lf 466967) (lf 466967)) (node (lf 101717107957927) (lf 864786790262095912) (lf 101717107957927) (lf 101717107957927)) (node (lf 103366625961301253300994070) (lf 8707601870102859120652) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443547829) (lf 1044931877553176624) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630585349) (lf 3178761) (lf 8707908156658962727000) (lf 4630585349)) (node (lf 31338833174537) (lf 109956800512067) (lf 31338833174537) (lf 31338833174537)) (node (lf 8523358271) (lf 9372026949020989390894) (lf 8523358271) (lf 8523358271)) (node (lf 17181712604) (lf 9076626827968315326484) (lf 17181712604) (lf 17181712604))) (node (node (lf 42334217707533) (lf 3506497) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122169870) (lf 7379508356586416799760) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535120453701) (lf 9371954907919625748556) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 747687703466000420) (lf 1908841) (lf 1908841))) (node (node (lf 5435957257) (lf 3244399) (lf 5435957257) (lf 5435957257)) (node (lf 7717969971) (lf 7527055294175667142684) (lf 7717969971) (lf 7717969971)) (node (lf 1062970472097464460) (lf 1153018270757289992) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040911023) (lf 9076897052742051069988) (lf 16040911023) (lf 16040911023))) (node (node (lf 1946329101) (lf 864780749122306076) (lf 1946329101) (lf 1946329101)) (node (lf 9076653869361651925142) (lf 918844280247222312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 972895731106496662) (lf 882782498147827724) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1144050111280365782) (lf 7969876246530466807864) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 13221798021) (lf 3440925) (lf 13221798021) (lf 13221798021)) (node (lf 3154485291) (lf 1144031961552699459) (lf 3154485291) (lf 3154485291)) (node (lf 4362543153) (lf 9371954894725486215220) (lf 4362543153) (lf 4362543153)) (node (lf 1892515) (lf 8560262109091584475156) (lf 1892515) (lf 1892515))) (node (node (lf 112710479126669) (lf 3457353) (lf 112710479126669) (lf 112710479126669)) (node (lf 131403384938639) (lf 7527136352371890192400) (lf 131403384938639) (lf 131403384938639)) (node (lf 57730333810761) (lf 972885277557686299) (lf 57730333810761) (lf 57730333810761)) (node (lf 109412288176133265261412394) (lf 9002803831672416895012) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 12013707411) (lf 3408249) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593222676) (lf 8264961085922410414108) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62127843418129) (lf 8560181037701221892104) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510795824) (lf 8560172046994641551398) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 532509) (lf 105564055535656) (lf 532509) (lf 532509)) (node (lf 4362543157) (lf 7527091331768779194412) (lf 4362543157) (lf 4362543157)) (node (lf 5973385289) (lf 1153003977508569102) (lf 5973385289) (lf 5973385289)) (node (lf 1693418338057388088) (lf 8560262128882793775160) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 13355786375) (lf 3522857) (lf 13355786375) (lf 13355786375)) (node (lf 97318390292645) (lf 774698303698042896) (lf 97318390292645) (lf 97318390292645)) (node (lf 680003) (lf 8265105215404137693238) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 1153011674626949142) (lf 6778560549) (lf 6778560549))) (node (node (lf 1215997189231337482) (lf 3359063) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 62126769446959) (lf 1008885487811330064) (lf 62126769446959) (lf 62126769446959)) (node (lf 128107668906181) (lf 1153002877594271752) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726093) (lf 8707745998485074772004) (lf 15906726093) (lf 15906726093))) (node (node (lf 98966046916740) (lf 702640711203520528) (lf 98966046916740) (lf 98966046916740)) (node (lf 9002857885867424759972) (lf 8265060165114212745244) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1089988771729391762) (lf 7969633027961332547596) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153054011597586608) (lf 828759093828583472) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1351717) (lf 864786790463569966) (lf 1351717) (lf 1351717)) (node (lf 499755) (lf 1080958476085788716) (lf 499755) (lf 499755)) (node (lf 778267) (lf 828740402130911246) (lf 778267) (lf 778267)) (node (lf 14093884496544365527102) (lf 972885277557784644) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1335431) (lf 1157564758318907584) (lf 9076861042636729712710) (lf 1335431)) (node (lf 819750800901554310) (lf 105564055699520) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953559213) (lf 8855301942174068244526) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 7231871355800711905300) (lf 14832738461) (lf 14832738461))) (node (node (lf 109960827576452) (lf 3424567) (lf 109960827576452) (lf 109960827576452)) (node (lf 8707709976289488437388) (lf 8855211853688846254096) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12027736550504451858498) (lf 8265105220901695832128) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986798631) (lf 8560262110191096102934) (lf 7986798631) (lf 7986798631))) (node (node (lf 26939175854089) (lf 3178857) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751766673) (lf 6641602571436743295004) (lf 106114751766673) (lf 106114751766673)) (node (lf 100344827939109294114947140) (lf 7231871349203642138632) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203907735787) (lf 8707836070477622345764) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 172041) (lf 963849490866397200) (lf 172041) (lf 172041)) (node (lf 105015777091735) (lf 1008901980485435432) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038389123694614) (lf 1153011673955860492) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800631) (lf 8560262124484747264048) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 2483200005) (lf 3326217) (lf 1153051262549065832) (lf 2483200005)) (node (lf 26940786647049) (lf 963882476215304259) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575607) (lf 7379562419573154644020) (lf 12953575607) (lf 12953575607)) (node (lf 942181) (lf 7969876226739257507860) (lf 942181) (lf 942181))) (node (node (lf 81000834017446539126980612) (lf 3195205) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403519221931) (lf 8264952072126085890064) (lf 131403519221931) (lf 131403519221931)) (node (lf 48933703852103) (lf 1144037459110920276) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584161833) (lf 8781397866791225835556) (lf 7584161833) (lf 7584161833))) (node (node (lf 97316511015053) (lf 3408241) (lf 97316511015053) (lf 97316511015053)) (node (lf 12282388627) (lf 8855220867485170778140) (lf 12282388627) (lf 12282388627)) (node (lf 16040681615) (lf 7969822176946659196936) (lf 16040681615) (lf 16040681615)) (node (lf 62129856946281) (lf 7969786164642314584102) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 103364630315148) (lf 918820090991370268) (lf 103364630315148) (lf 103364630315148)) (node (lf 1515577) (lf 1008923970718318632) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 1153030365653811212) (lf 1777753) (lf 1777753)) (node (lf 1144050110474928310) (lf 9076680890955053170744) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1543577607) (lf 3178789) (lf 1543577607) (lf 1543577607)) (node (lf 15772000427) (lf 6346382602065745772560) (lf 15772000427) (lf 15772000427)) (node (lf 141300197744817) (lf 864791189650931766) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990851) (lf 1153049057888632852) (lf 1990851) (lf 1990851))) (node (node (lf 112711552835717) (lf 3440973) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781505959783715651726) (lf 8855301925681393827856) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 99135754527527676485877828) (lf 6493884492663606050824) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943787) (lf 7305739405685070168100) (lf 16040943787) (lf 16040943787))) (node (node (lf 945853788350218387) (lf 3539321) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 99517816152213) (lf 7527136358968959959068) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192721) (lf 1044909887320621064) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419363565) (lf 1153030367398641702) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 532497) (lf 123156241842216) (lf 532497) (lf 532497)) (node (lf 4362543145) (lf 7527136367765052981292) (lf 4362543145) (lf 4362543145)) (node (lf 123709622509769) (lf 7231862345302922264590) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248985309) (lf 8707908139066776682552) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 11208417415) (lf 3457325) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 900799095143464976) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728707) (lf 9372026953419035902006) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 1153018271696814102) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731956871) (lf 3490135) (lf 9731956871) (lf 9731956871)) (node (lf 62125695672361) (lf 8855401004873196158992) (lf 62125695672361) (lf 62125695672361)) (node (lf 1044953874296258756) (lf 7305586267904576503816) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507057823949) (lf 1153029267752779812) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10256777044238822162438) (lf 774708755769425936) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9002857885867424645268) (lf 1080949679992766492) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 7969660049559096819724) (lf 64327135043605) (lf 64327135043605)) (node (lf 111830139851395719213236274) (lf 8781478938181588418608) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 88255274414891845003001860) (lf 1080959575597277230) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 94905178124558540946620442) (lf 9372026947921477763116) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 614427) (lf 972855590743834638) (lf 614427) (lf 614427)) (node (lf 140204310388927) (lf 140750642348100) (lf 140204310388927) (lf 140204310388927)))))))
set_option maxRecDepth 524288 in
private def p31989 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3adc8e28f190d3a44228e7c1e90d4208628e4c0632382023c41f88ad11a247248e751d18d5243328e7c7fd1d6d473678a91cb8ff63c6a8e4c6a9238f07c411251c58d5207c41d88224a387023c8e0c02f006e3bc423c867d237f13dc24c51bda19a46ee0ce8e6ea3731d8c78d51b78546085a8dac1ab1e1d46ce467919f042d46c645688d10ff946be239869d0b1a12928d6c2c5218d45b68c4916ca35711440e7428987020fba13cc28904f210328d4d0bb1e2d469e10d9189a31221ca8d2c8ad11a1468e1b78176a343119478d519f921621c28cec4892337208c45e516d83d208648b6821707023c6415086ab0ff644c48ccc6590e75465e2d28608a32b43cc48f519380fe3adc0408f010d4201e46f18003000203c28c8c3a71e31463e14481bb22ad46361528216a31711c433a857b0915462645688d10945461e3e88f16a20711ec2779102a30b041c6f151838f021a1c33251818afa122a8bfc5eb095217928bec6872209418e23c9062a2db0e2c8b6517b8fa61f34770836f1e2d45e634e8593094945de485883ca2eb01cc04d43bb8d6201dc25943b98772101c1dd51738cf61b3201fc1e7007d45b60f4916c81e307a4151821701e221b48b8c9511099197e32f865322df16a4259516d8d2a01ac10c437f89fa027a1bdc37f08060dea8b5c4a90b69426604190988e73113c39c5169889620128b3c045012a006c073516583de013c10251638a1a15128b0c15502e1419e01180cd20cd457e30c88170c6d21fe4a2887ea2bb095c15b515b8d1608328acc6d90e75455e05280e2a2ab10040e85153821200b28a8c4470765453e323914d8c921cea82cc2b70fb241628a5d0e1039d45264568926a28f208c48f514582aa05da8a1c0a501cd1efe3c087988f771eec32987bea28307540f08b86a0ef41dc304422783e21acc113513f8c2e18ca89ec6050a8544ee23c8617093544e630d8632a26f0e4489ac96d113f256c44f51338f3a31f2898c6ab0ff61ee2897c4790d0e126a896c297053e097407250a7889a429a86dc1e121b544ae05280e4929b23244b1894ca25314fc304512783e60974016510980c644221c2c3850431449603180352211208e41188c709451ff635084a388e6128a249c47909250b2616487fd0e75253e49c894ea2470ce4206512180aa05ca88fc1f10d5e1992414c8711052233c253511da0be20da88dc15d0b4a15da88cc4c3220d445e35780750445445604d809f00e2052a889c963107122364a8888ca2231b0410b910fa0be247a886c9611111441e8809107011d442e87988e4a21311cc251808f118e441e4b0883691e3256c478510588f213e4881c04b0931440623981e910d2231c10c87a3094943fe27b86c6a1fb1a8c36450fb87a20f8462d50f9886a11624acc7d5105b20b44ac50f788e2122287ac473093d43ce4b088c6a1db43b4878c1e121df075459e50ed955e0764530482b905623120fec1e703f943ae0398096a1d304a409b81351b4d439e238866d099a1222431d09f10c543960d18e40a1c709ec20647838f06182201fc34b0cde00fc0ff50e182aa05ca076c451100d03a6074801301d91ece3d988048be31f643ce87f08a53111440a88050d56108c30c87eb0db205d2291c5230be214a286fc81521bb111440350db83aa077c5b250d98c3a1faa0bcc50f0e62201c20486e282eb1fa43f587810d021992005c175002a05e2002c00b000a146405e446f83de0124344836d041511b6237840108d9027e04f80110139435e039809ca1ab015424a50d3a0a22432429c95b10a5434633e8492a19f19bc0fe50cd83e20e8c11250cb8896200a864c5a70965431e0f886a9044543163588781074e1ef21a0c34108190ed619c83b4a18701540bb5029a0523f2c7e687c71fa540a681490230f9640b2814c7d30f9240a2860c155031914b6341852d093524ce48f8961126542fe3458057092d42f648588c290c3258c43050bb8f021ef2433c34707d50b06415886685770b0415d840ca1731a3c3488faca16f185c85ac50d0a6542ce11386af0d662022858c6b3044942be0f88226a15b186c42d50ab82260b7a854c11304b60b7a853c11303a11ce639c8806a14b07c435a8226a147108423550a19182427e4a88844a13b108c23548998c2e14ca419c8331131426e4b188bea1331ad411248f792d223da43dc96510f523fe48b88fea12f20b447d509591fe245c451509388420712848c8c312162192070c61f01c1423e44a895b10ad42363109088a11722fc4b18920a11310bc0e2494392861d5a843c82d113e0e424b3c6a50d8d1b4632387b88d9f1b3c32386d0906b259c35f8835127a1d62842c7591287259c4b4893c905f20bc4a1508388160b8a840c0dd038941fe0f981f5081941f612d829aa0f710b438787eca0f31afc3ac50658866419283bc15d039d224e4b28892a0eb11f423f8608a0e717142b68584a0e3037c100829ca0df0ce4836c25b084a1032835c5770c1141a60eb81df14d1419e0e281c1084e05da832c3350721418e3438498a0c3217c82fc96110d141764b9905b88b222e641988b89233208c48c8644a0b341543fb5057856e41564b78887928a221a441c9691105414e0aa802ca0a325a44b3504f883a119a826c96712d222ba070c0e110b710ac0e248319062216a825c50f0a85) (ReplayFast.packedGroup 6 0x1262917c045013548ae770922b245d48ce28e92318eba3c4a917c09b008e48b60d08e16a45713f40d68f0ea3d7473c1c2838123d63c62914c47310e622b446884a5244f162c2f3522580de050c0a08d911bc6028c15784a3244703d4910d1711195487e766921d8fa21f2c78d8f171e32486e3b792198cf6485e35286c8a41f1f1478b51f9884206fa8f2c6a523c92e9e36791f91d6e3b84766823108ae2e9c9078ba8a42b1b2433282630e460b7a909c143012947ce45f896300de47ca908c7c51e31443610b8311221a21a2907c43f0766100c23351b9a3723c528efc6a9051713ec8ef40879e220a2c043520d874e06328f3c6a70ef23bc433991e71e25482e1c18218a3df11e402891eea4130d9c1f842bd86ba0af4206520786de0fc21adc36706b61032902c50d0a8d0e160f48384a4071b5437752018eca3c52145c089051547fe27891b5a3f21b3a145c28b1e02065473791b522df1a9c23d84f122dd475616190c68517018c1458eb7026a3b340d48ee10ffa233c485887123aa473a8fdc53f232d47c6239838b22f2473c8cfd19f119d0a2e14590c7058604746f151ef8a5e125a8f5c5ab031947062bf8f16a19311ec35284f1219146f6770819b1cdd43fe78a863f8d32128a145c1351d99021e78880870516199c87f8eb704663b3431f86a70ef21b24778876b0ce63c4a31fd1bd051643fc75b8f01236a08cc76682371dc218fc3b586cf09ee3bc433a8f1712a71f7478d47a7857a09ec05582648c7f3c6403086670c7e18ec78986710ce63c5c77891fb0ca6470478791af0b1a233c485895323aa47e43d351d5870246823d3c7a70fde3c6c232881f23a7186431951c188f213dc367879921a21dbc21490d8a37b0a2c33386a523de1b3478986731de213dc8da50ff8cce1aa436486cd03523b848668e6f21fe3bc43399107a37a3c4a87fc4f723b1190e0d48ee08bc31de4778428b851647ac2f046418ed61b222f0cf01236a18ec8ea428b9e2619cc77887790c763c04031828b0d521a9475b8f19236a4704883428b9e2619cc77886670c8218ec8da806308f202148e084f721fe46fc047849921a2385c41f8051115a364446884a50b16178430b81c10c6e06dc3b7814f14d1021e7888643010e19e414586a723a50a2e04391ef1e02479c32886a91d6e46d41198ecd046e3b848d0876b0d9e13dc77891c103d23c6434e806308e619e41c091f10542111c10d886b10e6258c45688bf11a212248bc85131cde1c441cc828b21c547c678d846506520fc4145827b067210341cf91eca3df19e435286c90ed63b3412482331dc23adc1d291c6810f021c8da47798d4e13b48ef4087810e1a9c23d8f1309e212cc36686cf22e616a42d3864f0cfa3c5c7378f191de21dec02f84710ef2088c75b8233132347e476647798e7a0a843978f150daa1a5c38d89351276258c456891b109e191400689910ddb03d48c240879e02018c0d48ee123de3adc1198ecd23e2021c8d091b51e261a8c78a86d50d4a3c6432a86a103d211cc1c087fd1192233c4b1890b125e246c45f88710c8a086c15082af1bc647fc77884890a3a36443bc813f07ca0cbc193873d04ce1bb28ffc77b1e2e13dc367877921a21dbc1b490d8a3fb0dbc3cc51f1a3de3adc1198ecd23e246d28fdc6c923f31dbc78d51f1a3e246868d083eea3e347048f78eb700c647c48fc864d0c9e192433e867b1de247f478c8f170ef63adc35081e908e63c4c244848b0a3a15fc6c88e1723fe19148fd891aa3ff3c4c36a8f150eca3c6c02682c908ca0fc419c8367077a10340aa80a7005947f645f91fb92c647ca8fccf130d921d9478a86d523de3adc8f88f190d4207a4031847323e6258c48d86450ef61de478b91f786de47d60cf8e16a3e723243fe51f1874e47b28f7c6a9219a47b60ca8e6ea3b3067478746439e22190c8ec91eb8d4e479a8f4cf150a82378a8f3c67923a50e1634f8384a3cb1f2c78c51e18db21c428edc3a50449476678891d90c8546fe23c91bea3b33c048ec8eb723b647048da51dd8ed21b228edc6a12211476633c86a923a746f436451c98b5643028dec7691e35190e7888f132392474c78791bd1d6e01848ec8ee10c8647723dfd1db054a3c52321c83912c622fc32191e109da3bc42388037091612248c5857d0f7e147478b8e171e3236441b7838b009a451473751e18d4e47848f1cf190f8645cc78b51e18f7e3bc48efc67d0d991efe23887bea3bb11ec047802f006e3bc4276867d0931190e03081e9107220f44b1890b117e21c410c82150c861a7c34d8f191e2a476c2768ef10f7f00dc245918b0afa1efc78b836f1c2d476e2a08de305463b343b286cea37b3c4c8e98f0f0d4e476c8de8ee0a3b747647895113a22622fa3dfc03723163c5c33d87bea3b3474c0d78f0ea3a71a9c23d84f1096616a42d38e6f1e32017c8e1883f107a22b4485893b10e2474c75b91d783d21a7c1c58218a3a71a9c23d84f10966169c8e98f188ef31de43bd8f170cf61e628e9c1f104461b3c150873d0e5e3c5436a86970e35472678091b51e22018c8e0808f107a242c43891c90702473c75b86a9107e22b4468847323a639bc8bc8f1923ae1a6478a8f1b0ff61d8c364864b0942162c3db51d79e2247568e09108a37f01548df51d380c64704047883d121621c48e48381239e)) (q (ReplayFast.packedGroup 6 0x21cc45688d1126e1a945e94937869e016c780892f1a2201cc73780751d6e3b841c191071d9a08c404e8873115a24ec0388de305461a8449b51079e020d3c4978d1100ea3adc35081e900e2378c02d8087096a3c44367873d0eca1dac78a8f13055e1b548e1821a926f021c25a8f110d9e1b3433c8f1323721d0e36a87430e3524c63b18769248d24be1a780871e0212f47788f11096a19f40108011093120a6414821a870b1434304434f9e02021c25a834f070a3c3c26384b91a223bc4461c04b01350e1646183849093258442448c39e22021c25a91b49113254449b438588e6021c25a8f111d9a0e141bf86cf23fe026c39e8e17009601147788d910dde1a3435486a30d4a3adc78a8f1903d20a94037814b036e222410d886b12c624bc883826d0ce61474901488987020fb41f7841d0886040c0df88090f3e2d02377c087096a3c44367873d0d9a199c33c8f1304da147444488c3121624c437786d523710e160438f111a2212f477891bf23e90d3e7808f111dc20e14787921d1dc23c3c78891e5010e12d47888f0f09723bc433e86c70e7a3b841a78eb71d9a08c4350806f221a04bc6c891ef1e2646e4350806f03d20a948ec510d9dc23b3422b873d0462443415291b8a21b07a488643859e02021c25a8f11236a0e128ffc0470135476636a91c5842e470e38d8873115a24ea8dfc67d237d2e9e23c80510931222633e8ef10cce4704020848c870b3c441c2867b1e2e46f47708087096a470c9084385869e0e146888eb71dc23b3411886a100de07a404384b51112378c151821710da254442680f9022a046404b80451b2122261a783851a2246f475b8ee11d9a08c404384b51e2247140aa804723224764434896111122e9c36386550cae47ae07d802ca3b301bc8f551c5a45a3b828e1c5ab0bcd46f677081971cdd464e15180f897a73c642c984a6974f1cf41188115027a364422b831106260a9413692311e290e1675b8ee11d9a08c40378087096a3c4425e8ef10d9e11e433e873d0d9a1a8c3528f151e320a941c2886912c2222424c845700a20c440958d90907b088c083809e869f3c4404384b5236a3b84788883d069e3c4435481f10446089422381ca869f3c44770834f107b20f478c8ba70cf6483a5d3cf110d52021c25a86cc914f25a445383fe907b471478843679e3245cc907434f9d9a3c4435481f11dc2021c25a8ba70d9a088c8b98679059a3c5c7898367008e01141a74367810e12d404d434f9b220a6470b837b04da47041a78bd2810f3c44043836700fa378c03b8d11010239bc0418eb700b64764278883d236a3b3241ec4f103d21a9c119811f0546470c41e890b10e246dc10a869f0d360e0478c8f150b4e1eec3de872b0c961b1a5d3d1bd1a210d9e0438f111e022e9c8c9807300ea39bc75b8367248213f41bf86cf022a48021b3c0751d6e01c40398e6f00b649047668de31cde0a8c35081e909fa1b3c0c78e172452086c1c0838b07da0fbc78c83670d4a1b3432587b9234f1114409846aa343441477851939e22021c5d38d1123fe3adc78086a1248a464c766807900b6004400e819f1c2e46841c0839f0732469c1f28176a34f1a840f491a71bc60a841578f150eca0cbc1948279028d464e03c8de300b608cc08f91b710d2258441b9193011d491e78a86d51e2546de0f48233236d49168f68d10a4871e043db51c18cfa19ec8e08ef0a3ff47fc6885223a44618fa8ffc07f23d92e9e780864300ea3adc3508ee100e639bc239805b23fe01d403984fd1d6e3b845d38e6ea3ff3c3c2c784a5119e242c43891ff0139190e3218d10a45718ec25144a188e6128290fc2a101f146c622181ca908b15fc5d1409d8706473a043cf11010e34444228115013a13d404f5191808e025a04ec845022a021c6888f111e0211cc8d8837f013a025478784fb002a00bc02380451de2385c6c8857d243e47448c88eb700de1a8425288c912c622fc91584871e2e254e28e89531e25487e0438d111e22211408a8095008e385c1bf8f0f032639ba8d8c1151dc2027404a84fd23623c3a8ffc231243d46c60228d91025e487a8d2c06f2362473a422c0871a223c4442291a4a3d307c484c48458d4e11ec27a84b3108a45bc2d991e31e1d211635384f51cde45cc3bc86cf0d9a3c5c778873d0cce19e42388f13013600bc02380451c2e36442bf851d0916230c460890b12a224c442291e904da3b348ff923383263c3a8f4c6ef017e1b5405191e8974f0e0c5d3522b805e012c8c58ef0a44f011c04a51b1a36221ca8d2cf01010e3444788922b248639bc8e88eb7244e13f427d8f0f1de2469404a80470346385a8d2c6a100de11cc04981a31c2e05548c884a51192258c45f91a51b2200f48c591a31e2d46960378143027a3b346f182a32349489e9218e6f0136011c70b922703463c3a913d1d11d6e1b3c04f92011d9a026c0228d91008e385c0258ef1005e1a840378473036e489c25288c9119e258c485884310e2052c922838107da0fbc081841d037e2c449198b34a48b1a8403781e9239e48cc10d52018d4248949005233854a0b9c78a92330185490e91f84fd24830664787523f8136011c91ec18f1c2d46462c5858d2322063291dc67b0ec643f28d2d1a524730fbc91bc44303a1469635081e907020e9c10d8f1910e646948d7523588f2) (ReplayFast.packedGroup 6 0x419e02584f922e9344636c904a926b1034166854892630a840ce818d002a025408a81031bc618fc49b88ca92371a4c8a348fb828609e48b348ef83e20ec4858488fa32a1b02273c6070b7906760048d11033a093c77084e700c6223c78044e79a2200240ce824f1dc208ec75b84e710ee47b2273c0091a223c04264819d04763adc0f8824f1dc2139c7669245074601fc10f906b1196254442684e71d9a0024688819d04763adc03f81f1049e3b841d1821f0586378c150811d01f121d628685428e8707c41128223072e0aea321c61f20cd12660f88742833b3444004819d09aa3bc423c84dd1e1e132478084b50c86015486a84990c96191c3438f1711de169c43a48ef9236178a321cd110012067426e8f0f09923c0425a8643105316a42f346439a2223ec70b425192ca23ba0cec251033a190c7878d1100121f1c78c85b323751bb639f86c0874b11c4336918084a31bb40ce858b0c863c3c68880091e0211cc3498063094a23244b188bf0f9a3c5c0d38e1700121f1c78c877b1de219b401b85d90915067637686431e1e344400487c70f9a3c6478b8f1b0f020e9475b869500c2067473783a7217644c43588f151e0244346f1807921820942377c47312690e9635983a521751bb632189311e1d1a5e3c1860902ba15da321cd110c861bb441446438dde39bc3218d1100121a5c78c87c11e363c5c8fa815506de17940bb800b0c5e0134844469790521bbc73780810c8634441d38696a31b11c4245518783d208628b7c1e90d2a482a414cd111e02018c32180090d2611cc414858b094a233c485887109ce3b3492285ab1e321f0478b8f1b08ca45bc75b81e904320e048fb83ea8f4f1b6c3d35185885210328b7c3a307dd452623283eea21b07a431f82af2365441e3fd87b6a193045c04750998fde1eea835c2c521fd3c4600487cf23512e6e468800913231a4c25144e79a2206ac273497b92f60022498c931001121de0f8887692f71f1c78c410b821600b249ac58f094924c63e98ee0925f07a48c6491b8c2e12cc00e850d20d523ee0c88e6e89cf344427391f4911f018444781f11d6d236e0f883b121311a462ca860111f6256c48344e78d223c3c68884e70ddb16a48f644e79e1e1bb477086911a22002412681951cde02040aa818d07020e8c1d38eb71e3207a434a8061043221cc45689270bce002412684e6911f018402f8eb71cde21de1d190988dab1a548db46919e1e34447808063001213243498473049a1b5475b86ed1dc220a42c584a5119e231c485896110e220dc8e7838107da065473785ab1e321f0478b836f1c2e00cc34848299a2247d43778e6f0dda3b8400486b702aa179c281805502ee0dbc78b882910eb1f0478c4829874e0fbc0c684430f7f01e40e8477b8f021a1c8fe46d59e023444031800909921a4c239824d03e21bb477086d50b161294467890b111e1bbc737807f074608941f7821f0d5e114c15081351e2a1d1c18847438d66476a36ac6ed1dc2344437786d51cdd1bbe0ca8d108ddb06a468846d5874601fc34bc18d02aa47d2348c135011d139e00484eb1de219b425a86910d821f043a683679e363c5c1a7c7dd1e25094e41f91490d8102768a4883e810f1d3436040099e2202743538087096a45cc78b80091e1e094c737800d06cd094e04384b50d2e344404e807723fe385c91980098012021c25a834f0d2e344404e80771e2247fc70b87791de211c41df86a7093a16fc273809b11b2011448b8d9110ea1bbc12940099e22021c25a809d0d4e1a5c688807722e63c5c0048e6f001a45bc78c87c31e1d00267888087096a1b3c004806b13221b547888087096a027435386971a221b3403b91ff1c2e4704367873d001207a45cd872f1e363c54498869b23891b56004809d010e12d43df8f108d2f3c4404e80870ef23bc42698f0f032a39bc2f0c08122dd09460d38e16801b11ec04085b30965002604e8f110d4e021c25a8eb701060d3c0f88225074a12740068009077e094443b88bb11b6478c27343678f863c62006c009011a021a004c3671a220d3c788809d0d4e021c25a91731e2e020c0f88225074a3c643bd82230542477c36786cd23ce3bc439e872f0cf211c478a8f130d2e1b5438d89351276258c456891b109e1914004800d0f863c3c1bf81150dd90d9e04e80831e221a9c1a790cd1cde017c04384b522e63c5c0f88225074a3c643bd822305421de436786cd23ce3bc439e872f0cf211c478a8f130d2e1b5438d89351276258c456891b109e1914006808b01ea46144bd434f869e3c3c77085e1230d0d3e788809d06ce01dc1a743679a2202741b3808123d90d9e7708d111e22027404385e11e2e1f1478c90c906ce3c3a2f0c09d010e12d478886a722e50d9e26985e0869f3b843538087096a43241b3409d869e016c78084731e2224bc688807300ea01c47378eb71bc607a4350809d0d461a9478a8f19055e164c1c58828813b021c25a8f11125e344404e86cf1e020a2c77884b91e1e0dfc3a18ecd220e0c941444743925e344478880871e020a2c77884b91e1e0dfc08a84b50d9a19e478986cf069e01c46f180751d6e016c3a191b897a721b449bc951109a03e23a1c2a30d421d0c49d88ad109e03e204ecf01069e24bc68880751d6e1a840398e6f00b611cc7888ee10706441c7668231013a))) (q (q (ReplayFast.packedGroup 6 0x226e4b4889a918f2544474484392c6210a410c96110411dfe4a4877e8daf24a436b48bf925a1b5a455c92b0dad191648e86448c03241c30048a992061802439c9090c012146482860087ff22ac1ff482791520ffa007c827001d2086410800e8c7f01a431f465f8102197a426c06f239d20f60f7915a905707c488b47fd88fe446a3fdc06f0ff900fe122803e8f6711e486a452d88f214b23d3c47921a11c6603f90cc84cb07cc132422383e2088a110c1f1044108360f7820c841707bc105420783de081a104c1ef0411087e0f8821e892b11e424a449b88f2126a259c47b09650d160fa83448aef11fc2bb420583de081224bc479092d1bb603f88ee801b1ac4006449f80fe4742244c1f30f4d118e03d91d48777112c3d943b1810642921d0c479217d0afe30e907a843301a40378dd8833b00b432a8222810f07c4081821e80130e84780808700de3adc0f880691bc6067415f80730432002404a80fd020e088c10f8655030a00b2004c009076212d41d08f0108e61a4c10c858b093e021c0378eb7033a0afc03988ef1e321f0478b88c912c622fc000804b008a3bc46c8866d12a6122210cc3a11e02021c0348de3020a0e84780808700de3adc0ce82bf00e6025400a818d074608621d8c3a11e02021c0348de3033a0afc08290d68433086477043a5909222f21d0c2bf074a0e844148f0e874b06742798f0f07430afc00487d30f8e1f347708f191e2e0da62d990c4857f0afc8de429f80ea07c4161822285330a64202829e869f18142a342bf833a0d3c03a8e6f06d23c3c1d082bf010d0e860ce83691e1e0d3c03a81f11cde01b40328f011bc61ad4279883c86d306741a791a112f50d3e7378eb7069e49021b3c14101290d3e0ce806b010e01dc15fc4f3247e0672112c141013d05fe02083a482c713cc03b847b0d5a12cc2d0853b0c1218bc8bf415189e611ec2d383ba810f06740048f0102a2021c26284bb1e1e419c778408782a23c040ce800906ce3b840438f0f0f8e1f3478c8f171e3646841d387810e323ada043c3671dc205440048f010d2611cc0ce893b0dda385c0438ecd20ce3bc4020834f1e321f041128f1b1e2e3adc23283ef07e20e7c1cc8369081a058c08a8143028248946c88de31e2a06dc0518767057e0ca43ee82671e2602ec47d8847105612220b1c3671dc200240a880871d9a0d3c78c87c11e2e067478d846507e20da41f78399073e089475b81e90dda385c8338ef1008224ec0398f0108e602548dc817f008a1d9c6f18d911e2a18fc05188c912c6058a1a7c5ab074e1eec1f791cb08ca4372043c93b00123c0434983a11e321f0478d8f17044a3adc11a910112c2247c043834e844b05441b38ee1033a00243e08f171e3601cc0f883a307de0fb410f822508ba118c1ae86af12690e8649d83671dc205440048f010d2606748d085ab074e3adc3dd823520d647321b3c15100123c0434983e307a2086475b9189239d086600487d307623c3a0a8ce6f02a248f20bfc0091e021a4c239840d20fe1e9c78988fb23390546780819d0012011c0a88ecd04323c3c0bf84b509763bc423c917d1e2e12542f587cf0c2e3b8478d809f23fe46d40a1801d038a05ca10cc0090fa645ec77089271e3505fe0a88ecd033a011c73780091e021a4c0bf8eb704323b8487f8f191e3611948da83ef07e20ce41d0840d06ce04549128f150d561d9c3fd86df057e1cea1b3c19d012a46e403887670a9105fe0a88ecd033a011c03a88c7119602544a8811502860504426914682a306740238f010012054425a84c509763c3c778847922fa3c5c8d4849482a339bc780800902a23adc11a91f11e3205fc333866b12763c5c787878122f61e620bfcf01001208d43498473173622b443991cf02fa1294467890b124a45b478d4151833a011c7378f0100120d9c77091a112623c6446687c10b2624e478b885123460dbc0a883ed070205fa1b3c0091e021a4c3e98f0f118e465449d80090f9e3c441b348c79e02231c4988ee0904b18142a2448b8d0647ba0b1c041117e20942458163001d46e6197906d066141be223906ea22301d40f891170d5e0b3c16a9110a36b118c90451b3868e05da498c19d23423c6403a81f100123c043498473094a45e42c58e6f0746089410f86af12623c528d4c5e70bd6185c3e08f190b460e128d0c075093145b60048693046a41ac3608f150e7a45b28c0c8ad10e545be3fd87ba810f08d404350ff80121f048f88f1b1e2e08d41b78ecd124f11941f846ed833a011c004807302aa468c78b87c11e320e9c8e442199276002434984730f9e1f2411c8f171e323c6c3c087dd1e260864737916f10e622b44688927094a1b042c5873f21123c5210cc93b033a0024349807302aa16ac10c908912c23c5448f86ec9e23092c04348c780121f2478c87cf1e2e1e0478d869308e612942c5908921fd0ec63e48f190d6616ac1d88f1090d308e48b7421983d211cc43488c7043212941c0858b0319451e6f18d912263028c0795111844a0e5c20650999196254442680f29277067400486670cda468238cc00922623c5438c91491d991c660f4869308e608d43a382a520d6085c31e8873115a234449d84a521321c62883c1b7017942662c59098a163143429b48fb833a144c28e88fb1b2142263559106a0d707a415287472221) (ReplayFast.packedGroup 6 0x231c2b091318c5217926cdcebb23ee3ae26cacf050fa63b7a6c9c51721cd121e24381cc9af346242b24487890e435425a800900e624244b28d9300d244c46bc8ebb2336361a6bcd0d500d20024039890912ca12d43fd88c91196426c8b88d950cda0e94079800321ce463428b8d9712d235e42bf8d9f0fba366a898d1311d7213e4759513180d212740398909096a1fec465917123ea13e48988d8c9b27364c866ceb509e63ae26c9c97b00ce364c279921d1e09364e0338f1d074a364a4bdd0cd09e625ea866cf0309de3bca243c487039939ae54285c51505121e86a85bf23e239ac24084ff00ee12d40048487219a3aea243c0671212259424088eb090e1f4c3e383a5242636748838d9ea3e307348f88ebb0fa61f1c7588ec3220e3b128f8c00900e6242486a84b512d247c40d18d78a3ef1f4c7584e6ba1aa07340bd91f709de3bd43e987c70f9a39ac76e51f79e0a1f4c3e38edf1e163c34883c3a722913c563fd910b0ac538663b290fc8143049470c8011230603cc00180a09c33242404a8d93008e3c5470c40a19e4e1dbc883851723ee3c7c050828d01ea0a841955107a1ee19cc33a8f1f0fba3c8a78ac041024a028c28c910691d701cc4754d8f9b1e2422427cf15109d363e03981cc909f363c28c80671b1e028c08d884ea41348246ba522b88961032914c4650ece0cba86fc47100ce07a486f522588ca0cc290ec3a51b1d36560398909226236528cfc8c70ad5463e30c87e4a19b24246c3811b0c563acc6c390cd231d43461cc818c909f03cc4278562890f121c6ca43a581460e9477048eba1a20252423c563017a211c47544878a3200f4051811b090e467c2be88411c3602f402381b521c1121e08d80a30a32467c2435213822a050c3158d8b214a463a243c8bd090d45be3c3908892f713e477748fb80ca12d476588fb122a46944bd8ed5070245bc76d52119db63b4c907c7dd1dad25ee0338f0b12f63b62905ce651d721f1c3e68ec3218a3b02835c69520d63b3c77990b39e361d44859506b8d2a019c3e387cd1cd619b490586c11242247c84d905f02fe3c6c8c38e1120d6399a905c7450ea23b5476c8ed723ce3b6a735ce6b1dfa431477d488f89461d144475209a3e63b82901c91f240343cc3fd51fd8c2e14c28fbc5130a2e039c1468f1ea3eb3c0c75c8d9323e3019c051811b213342643fd51efa3de38640d68e12a3df06840d18ee2a1bf028c01e90dea3db442c2b24ee1807a3b828f3c7812111479633a918ca3c701a43fd91db814642628ecc2a3042d003e00780f4a3ab012c33e8496a3a31cbc2a451cf8d2a1a8478251cd824e2f4a8e5c0750135472635286cca38b1d3c07c8567109f213c47551c380ee026a8e0c421038546f6738858d1ce939b673280671cda39cc733823512f546ee19d815ea36f011404c51b58ec61b1a8d4c6a52485256e4ad8ee51d6208d476350dfa1be3b828cfc84901e5003e8b8800ea33700f477086932335467603a8948a32b14648c7c03d1dc2158c8c4c8c71181435686a81cca30744c46c9517b8d0642c278ac62b1e053c0602580771e29385e70b8f00a2f31dbc367516d8d4615228adc04b228f19f491a511b8892074a88cc7c91bb9445e28c90f6a21b01a46c38eb3219a028c079884b22e2426c4659101a45643da87fc0731261437e41088bca1ab01cc8ba90d1802a24c26e9cdd31dbd0e961d280f2a19f3c1475a82351d9543366c385191d6542fe8458f18a167443c78c50a59dba14646c54ecd9d9a3c142668eeea1033c6433680411242426c8c6507b9e0a378475a8ecb0d2a2f4a835c3812181419678887fa9e37019c1518695042d3c6633686c09e2f1ab42594f158966191c91a4f138d261d442518f11a21615a25e9c06705462f4c10b4f0f8ea21d247954f019dd61f1c7724ef1a33e2132770c51921cd3b3626084b71de93ade034897a92c7258c3fd4e6f8d06125a70bc7cb0fa63cba707c7510e9e3ca26f1c6070a89374e765824b1e093646062802c973708647088dd31c1e25ee3fd86a10546258a4b4c1551261070630d81c092cb04940988d7492c723448c0821692c31d8c367495b92b63b441188eba92b708e41258eae92a70d3c31949518a92252616289458d5e088a49dc7c91db124e676587511e0924d622881d09263063422481d0925b1ad4259492b824a04ec6ed49298d4e12ca48ec8250c65245e34f91188d2f41d434b408780fe021a48ac6992219242e0f890b292130114909436780e20d9a36ac05d0da9241e03091b68c8319e43204905827e463a481c479230523ee03791f091e711cc8bc42c98ece0b22477c1e7219d14a629490de8be3189c2f848e98c3e42020fdc1e703f507fe0f381fe837306cc0dc448588e21212243c471090d1236238848c91770f04832421b83d2086a10ac1e90429129623984a4842f07a410b47f38fb21fca3fcc7d90ff11fd63ec87f48fe31f643f844a788e6129a3fbc7d90fed05fe268817e914b22ec452485d91762172439c91710e5238e48b891491c3245c47948d9922e238a456c91711b1213e456884e908f22b4423483f915a20fa467c90b119d22fe4a288be91bb251447048d7928a235a46ac95b11a922564ad889491572594455485192ca2142413c965104d23364b288dc8eff25a43bf46d792d21b5a454c9691151)) (q (ReplayFast.packedGroup 6 0x435427c8ef50012049435b8069096a1a743e284a31e5a3cc446588c70fba383c79485170ac91c6e40886b68c7b259486a80a100ea1adc36984f90012049403484b50d26128c46588c70f921c6c31e8751049615947758edd1dda145c3e08ee70fba3ba23e4c0690d26128c4659171024a1acc90f82228e3724ec76346d38012049425a87c90e361b4a3e4c2e50e363b8c78e89390f9218fc79288cb0d661bb48b888da8e37385c376871b033239ca38dc7d3033239a231ec0690d261d4425188cb21e6222448f8f190d823bfc76e863d0cd61f2438d8efb1dfa479c77c46d380d2002424e81f1096a13fc7718f1d1d9e1f243e786930ea23c947918f2709461acc48191e711961b4c79088890e35212e789884a91e701a476c8e67173648844794d95a216128a38dc2a70e35363e24e89509b1b065c739497b9e563c3c788863e92cb1adc24e80a112a301d44a849399d9e252479048db844639c41508b9a902312742a446b78142435425a8009127220444bd89650cda236c35b91a11e161f047848f0d0e3b15243f091108d6f1d4435b82e51ba63b7c3e487cf1e163c2478686b30f02479c3db871d1e0d35d636f8933814e099246dc0090ea219b409380a100ea435425a84f30d6a236c7718877234239c41118f2505421f045cd8f231e4e212447285650a2e1f7478f48db84961f243e78f251e463c9c3c091e70f6e3c8438ec7ef0d1e0a9c38e89330d81204605088db12720024315821b1e0a1aa403a91c70446111c17281f11b1a35d43e887cb1e123c34785867b23521e043648813242a20445144d8d88ae35d676f849f0399236e05086b711b636543e391a11e15236e00489390ea2049c05090d5096a18ac2b488e5109201d435a822305421adc3e987c71736236c43b91a11ce9236e70b88db1cd12e6e03280f892cb259478284fd1e05259627984f51e3924e6050807504362544765484b8fa61f1c76391a11db11a7e77085191af1086e05080750d6a429c11140a180120284495821b1bb2002486a80a11096379434f8de1096a376c27e8de70ea213e46ef86a1046a480c78c48fb888611aa425c00921aa12d410d8dd90142376c34f8de1109618ac832484b8ea21d3c3a48de71bd223ac6f5469f9bb612d427984f509de37946f38ddf0d2a08d43a88f191246231c49588fa8437086c03480090142435425a81250d3e3abc4258ebb09fa13ec75c8eb30c5624e42b488e711ca426c87984a30c7e128431d8ebf0b8a23ac24285171d7924e6004874f0e923af44758ebe909701a425a86930ea2128c46588c70ad218a431585e51d711a7e00480a1024a086c03490d5096a1fec46591710d3e13f427d9193109523ee315856890971fec4659171024a3b3c764862b1e2a145c769806901f20abc4758ed48d3f435425a821b00121fec4659171024a01a48c990d5096a086c00487fb1196231c0508125093a3b4434f8ecf09f23b2447d8e6d00e6212a47dcecf096a23ec35f893890971fec46588c71192426c4258939a26215a2425c66d0e961afc7698edb234a212c1c090c11735212e020918d0afe483a34fc0a11da2435425a821b00121fec46588c7024a18ac2b4874b1da63b6c3ee87cd1dad121e151812700ce028c01e851901ea212c424909b1086239487b80bf0aca18ec17f80f08437028486a84b50012049410d8eaf1d6a433431584f309ea3aec3a8856911ca21246cd87c70f9a482c7618ec11d8a01948f380f9054e3afa10dc1cd21aa086c27e84f500e625a478181a31c29086e05090d5096a002410d897b090e3c148678ecb1272473c78c910f1e35121e2798486843707344b280090142049410d90cf20f5086e03980670012028409290d5096a13bc6ba862b1b1a3b44151923900120e041d38f2f0d3e1f0c10d8f2d1e6221b446385690fba383a6c6c2350f8e1f3476c90c51dad35d60bd85bf001241ac4b481a31c35259600480a1024a43544ad8e6b012207342df896923dd23ae35186790eba1b22243cecf1e3a1a5411a91cc843319e487e40a18142376486a84b50012121c6f284fd09e613e46f391cf1bc2377c10c9209121201cc6ea89650ff623ac4688ddd230221a2475c7fb11a2466c8c088ea92cb050c289851722ce0a346f448eb8d7e461c6f883812291213e3e487cf1bde37b48f38df0890f02846ec90d500120a246f081cd0c5612d403989091aea25942438de709f6377c28c8f14890f121c6ee87c71bde441c6f844878fa61f443e58de71bda37bc90d8df08513435427a8de70fa61f1c3e68ddd1bde37b435890bb074e0732050c00921aa121c27a80a11d6a13ec75984b5024a0a240a18d87007a4432144c00921aa121c27e80a11d7218ac09284f51d6a23ac777858f1cc9028603390d5090e13ec27e84b50012213c3fd88c91196426c421917105123bcc09280a10286460a144d0d5096a0024427848709f647c40a1862b022a1fec46891811196231c8b886a100ce3c542b485130e7a363c6c685190a2e365c33c90fd0d92366432882af0e22086c18f82889b1b019c6c680a30a3603d477b82af0cf243f477c4d8f9b3a429428c85171b1d47c647581cc9ddf247457e4d9d9dba049431587d10f9615a477d8efd0e7a48626c7cd970f9619e490b8d9c909f435424384fb09ea13f425a80091dde363c427519b9196) (q (ReplayFast.packedGroup 6 0xe46e680450286026427784f309ea402c81c903d206205fc45e88490fa63f941d18ea7024a2e6a01cc03f2062374c7b88075007218ac81c84f3125a16a40e6403981ea39840db803f1c1240c408d80390146211c28985192016012c27784949ba703d47308dd3034640e26f2c04b0929378603980949bbf11948244dd386ce03d47308dd309f213cc27e900b203e40c481e80410ff6232484d886121ce3b842898dcd028637548b34dd983fe3cca6eac267050a3ccc11788ee9ba70d9c07a8e61013e050c8188dcd1b3240f40c78ea722ea419c024900b0a6a3ccc28c822f176d3676024820486cf40c425a8367207a36668bc904886cf12d426084cd203e402c03b88c281eb011c07a903906ce407c03b891589e6026a1b3c0f5207200fc704806906ce04540a190311b9a24546cc8f71233a476c31f90449b3303d481c83672062245401f8e090286373408a91e2922b130425b903d10d346fc8054367808e21a47b88367013d21a603a809486cf03d481c84f9201613f481e9031007e38240348693096a128c464909b1dc237344689181008e489c0398ea710d23f941b3822f1e660a141b5820486cf01a434984a311a2460410b891505424114914904881eb011c1b38ea700e6025401f8e09008e0d9c7538d99203e01a40398115028640c46e6862b097e028c6ce8f71233a411431f88cb22e2231c07a856905421d14863903c9b3b028c25f8069213136660398095022a050c8188dcd0c56366404d4d9b90c207fa6ccd031096a13bc27a900b232a40f21b3c03f044b05ec0e6403f80e2050401f900b0096025201fc14100e202541b38f71044a12d401f802f0092011c7998e610cee08bc81e84fd09ea40e480f8d978afa36368f9918c86cf0d9c7f280710586087c1d1839d039d0d9e01f83671e6601c40a0804901290d9e122822b207a118c7b8429f899640c201fc14100e20a7c01f900b009613e404c403f853e05041b3809f096a13cc27e901f207a40c4349803e853f050403890391b2e398414f903d08c63dc46c6900b008215f41b380491e6619dc04f84b509ea46348f9901e9b1b012c27d8098853f40e40a0807112f637346c68fe51b363a9c14f900b009602642779031203e16ec098858f15090a7e6cb8e6112f6373401c829f028213442be866d02fe0d9c84088c500921cf416090491b323cca6cdcd971cc225ec6e68039053e050403890d7096a0254025804920163ccc2be866d02fe4204462873d058241246ccc1fd08ca099c1984d97828201c49134d8f8fa640f214fc68d0d2a0a7c7b84d8d8fa640e25dcc7cf208d2eae038809492f701c44b2c13d128b011404a49338d2a00fc499893b827a0252499c4811b9a14d428c84a10ea23ea40a08131150100fe0248047008a3ccc7308dcd1dc2128446287450ea20b0482290491f5200fc165814124523f92002d0312072402c4998e09000a024c0228dcd0a6a046c28c8a80800b40c48059039126638244848fa9000a24e63e98fe4926f010c8d981fe800b001470449098d2a42ca002d00b207240c448480951b9a14d408a862b21be14647708bb9118218e484f8465000a075c5d54933845e08e4479cf331fca11bc46dc7cd208d222685080be909f12d4275900b20621d1478c484b8d2a08ec10b4349907220dc430905f03fe07f410b9187082e0d2412b8439104e14e644e83908a6b14d4302853890571a8403782a512c50b5e16b87e18d5e42ba3e5c15523d51f1616b89448e3b11240e746ef830200b2250d0bf1dc10a2622483b6843715d43c4815e8143435425080a11bc213cc1448de48143086c0508009093a15248ce892a8b1b01b4377421b894216346ea821b0332379210dd0d50142128410d84fd1bce1f146ee91a11bde1f046f6871d1be11f2688885488f8b128486a821b0a9213f44278de68b1b128410d8de1014201d486a80090dda37bc2c68de509fa379c3e286af238e0e8c88c47c5843615222c6c6ed1bde12d42c68de7093e1f2c6ee458d8dda37bc2c6862b0d3a01d43e286af238e0e8c0d68ddc8f8b37ac3a28f1121e91c6e20682810db624ca369c56511ce239484d90f322011ade3a887451da918f619c837481f31acc11140f78c0e151a003c0f9000e03da250c0a10c7a468435b80690012435425a86d309fa127c38d88cb094612843d091bd0b1e3c9238dc0750d52088c1508125126d1b4e0048125014218f48d086b700d201d486a84b50da6259440886af1056471c15083a311e61c6c25184a10d261e84797471b824a01a44659171173639cc8988f128da7002409286b700d2028486a84b512ca1b4c78e8ecf0d26128c465917101f20a84153882b1e411b4e4b28009024a028431e91a10d6e01a486a84b50c56212c79786d30f86444479687e11e611b4e4bd8ed08c7b002435b80a100ea435425a81250c7a13f435484fb04460a846c786d30dda2044475871b1de63b3c7388f1f1736145c3a7884911ca159238dc12500d218ac0d68ec71dba3b9c28b91c48da7435425a80a10d6e18f427e84fb1b1e1aa4004812500d21c6c47586d31de63c947678f1f0d3a145c3a791ed09451b4e475862b0da63bac7638edd1dce46bc28b874f233e232a369c7d10f963cdc79c867b0ec61b2231ec6b7014201d486a86d312ca18f47728ed10f8a3cbc3768d8c8f8b) (ReplayFast.packedGroup 6 0x3ccc81e867f22da1b3214fc00506260a7c80f8077008a245214fc313008a001414f86930d4240f47b884fd23950a7e1898045000a00e47d4829f207a13f41bf8115027a026c704807517a63dc214fc0391f520a7c1c1807500e23dc47048f1b20be247c1a5903087070c4c022809b053e001401c8fa9096a13e4818900b06961804435891e86971d4426086c0862740c401c80050626012c27c9114862700e47d48dcd02660c4c753900b08e200f428c834b070638240518065077201dc03a901f1ee212dc24343b986263a9c6e680391f5247fc04d8e610092054c79981e704d2208442080be87070c4c753807123fe063c730434b800a00e47d484b509e613f480f903d00da1d4436943139b9a001401c8fa920ce402c18984b509fa40c481e81330a323b843a88d78862737340029067201600e47d4917500923ccc14c8af104d240c428c85351729058e1a58163000a13f41898039029601148ba81cc8697058c1bf8004862700140b184fd00e20c4c022884486273734038800502c613f401c8fa923fe398418981b71e660a6411e826906962c245c78427037d0c4e6e68e61036e058c1df800500723ea402488e50cfe163c10582091ee23a9c1dc842504620e0c0df8b0c82c740f40b1903081e3019c0784163800a1f3c823917d201600e47d4824b02c61d442668f19123e0c4c279901f0c0221ae9008f708c03133401c8fa90ea212846e680451e32247c8798075094601a449d8e08862700e47d4824b000a1f3c823917d2016058c2668751094237340228f19124622343008f330d1221ac7b880750132082408a826708ae0c4a435c0391f52092c00287cf208e45f48058163099a1d442508dcd008a24247048071108b04f404b460182c600e47d4824b000a1f3c823917d201613343a88f191242218414f804307b607fa0b1c0050c0240f43478693209241140b1901e8c031a3400280391f5213f48188601047a1b3433f8f328c03001401c8fa90c0221147b886a10d36407c82285e10a823a9c704806b07060a8c10a4845800a13f434683bf00ea477c472900b23fe45cc7998e6106f6411c1a588448c03001427e863b10d621b4430917112a23dc403a91df11ca402c8ff8f330c0239824a8c00500723ea4350869b203e41142f085411d4e38241518127173523ce01d826903f91806020834b03fd163e27e804922e90a7e002866d0cd6402c8be904681e3028c08c80f083ef23c430040f58d12082a002d03903ee3ccc02480f500ee2e4c81e80051ee247a414f86b5044641bc2c7429f972640f40fb8f33009240e414f820a800b03d46c784ef172640f44a8807711e600126c7c0f500ee07dc7998beb8092026a5c9c0f503ee3ccc54ac67f09ea1a9c366495183ee3ccc0249039096a254481e867f2062132c91a900a92a340e426b9030926701c404d40f583ee3ccc02480f5207206648ba8ea691cb012403a836691b719fc104458f84120a7e34488da81eb407c14f80f5012207dc7998049207213fc1b3867f1ee2082c54a829f201612d40fb8f33207211bc1b590471cc219d40208d96853f13ec81e81f71e6640e43e690470fa611bc7f241f781ea40e401c8fa903ee0a7c472813d2062373414c803b04d224cc80f84bf0b1e13ec81e82410cde1d44477869310c22484360458fa07203d44729031053e04f401c81f705323ea46e682691266407c25f858f1d4e2bc45c94933809600e42778541228e3ea481890450e9240f43b884d717d5239681880391f5208947538af11c120a7c81c862b2072239403380691ee2407c43b8fe523be363a472c0f5022a2544472915b2079239607a8115207200e47d484d70ea23c4c2b4901f11ca417c78d893297cf21dc7f2495180723ea425a84ef09f6407c789903c8b1f05ec81c901f0b76163c25f8be6927319f4881429f853e3a9c0cc9038853f402c07a903900723ea45788939053e373409e8e0912a22a560d68fe492a3402c81c9031099601cc4a88f7110ee127c27f809a92a300e47d489091d6e40f480f84f501350a7e01c8fa915e2010c33b826903fa219485e829f21ee1464818429f853e40e249cd039008e068c73040f5a07200e47d480f5152a407c6e98de71e6624e4017804b008e01148058e611b9a12e42be826912a137ae2be918c9bd3480c3604de7809224e26e9c0391f522bc479980491bc12bc61208229047a40f47b8849f1fc92a5681c80391f5224e4017804b0092011c022900b1e6639846e6857d04d2027c01c8fa9096a13d44a88241207924e66f080f492673dc443b8938851f0a3c10240f581ea089475340f581ea37340228baa91e712d403880391f5213bc27a900b207a40c411a8932908f1a8c8da40f5a07203d4704884711e5254633b81fd21224632479c071016200e47d48099009601248058f33053209a414f812f1529211e07a8e0900e202c401c8fa9108e23cc80f84ef09ea402c81e90310a6a1d4428c8af115021dc411a87c51ee123ce81c8ea7108e12742c785bb150a2544479903c92a302c427d900b206214d428c8aec91e700e47d4824b048223ca423c039025e3ea21b3c6a90cfe05fe8e38223041641bc104411b8d16082a07ac0ef039900e61b38038807f2e6c7534039807200fc6e989511ee100e66e98f7100ea03d4730803f1c121ad48f482230542))))) (q (q (q (ReplayFast.packedGroup 6 0x19b4465900b118e1594289849a807f1a3c4474007800a35c40b18fa9026a00146b8803f203e001c26384bd2072402c8df81af9cc200140cf8d70800f411401f901f02c63ea405d800710563dc2003c1af2016411401f901f0d3200146b88007017601ec18891251e650c4602b836685a7015483141afa08a00fc80f8699000a35c405d8037221100fe0028d71007e017c0308ea7108a3dc201fcb93206200146b881af007e00bc01a80371e66402c33f82cd89da48d20d7c0051ae213642678869207100fe0b18fa9208a001c818874900fa11ec05d80051ae2023c41c88371076426c82f888d118e06bc7b881f1059a3734052804d007e00b40aa8ea6859b0b3402980551e662e6c80542cd8aca144c28c900b0cfa125a01fc17b208a02ec0b18fa9035e3dc4003807d0d4e00fc11141bb8a7a18220d7c69b125d00fe02681631f52411400390310e9202ec150830f0622099c229803f08ae3f940d782d30da506be0dd804d014a01f423d907f005a055c0b6840d059a0ef41f5403f820e455a003c1631f5241140028d711c120a9c08f80071fca208482f8849035e3dc424f803e9043001c7f28bd3000a35c40b18fa9023e017405d88371042023a5e9c0051ae200bc01a80331e663984578c67f10830dac1054007800a35c400380370066402c73091bf108106be34d8906800f058c7d4904501760a9c0028d71023e01740d788371092001a0d7c0051ae2023c0d7819b034a40e47538e610bc246fc80f84bd201519d633b90f682c7366433a8f33206212d40028d7102c637340188af101764114096808f1072426c5cd8d8f20152e6e33b91168ceb00146b881631b9a208433a86a7173519d633a90309737407c09490450d3200146b881631b9a00c405d91088ceb2e6c80586750cfe00146b881631b9a02ec09685190a6a2a0419186c89737208433a867f02c6373405d9045000a35c45cd9031025a2f4c6c7c4ed203e363634c886c97a71b2c1918a7e973720840b18dcd017600146b8868d0d4e407c818886d806204b488446758cfe058c6e690450412004433a8f71104221b25cac339076d19d633f820900a6398402b900b040e00146b881631b9a00c45ca8fe510420db44729047203e19d42bf8d8c972b398400281a51ae12c3625a86ce95e300146b8806100ba3dc42318e088e8705540e746d39ee21a6c10b43e9835640e20b1c16306273f940fdc005035235c20b1cddf02c62c347b84163800a35c4818882102c60a14799803504ce02ec82280610d361b4c0028d7100c200d441c883710c2417c0fd9187068e0e041f4416382c6241418987431ee124160028d71005e00d41048f328e87411434d80051ae2018405d8af11c1204fc19382a1042e21c48bb86d3826e023a0b1c8210da602ec82280051ae2191c33f8f33006a058c80f87431ee22bc4704813f06621dbc824474381061d0a435c67d20151b4e0028d710da60a0c799803502c6407c482886b1ee124160b1901f017641140028d7115e238244828b9391ca3982578c69b00c20484157808f223a085a369c02f009a39840b188e5203d058e05d9045000a35c403186992212128c08a812111a20c9c70491810542118c10b8f70817741140028d710176058c81e882115e2373402786d2971f3f94586c49f16130a7c7534af182c640f40028d7115e23ea41198249047e3dc47f28f33093e014c01cc0391d4d2bc60b1903d002200146b8886d1ee208b4799805312a3067c73041a7834e40e249dc4f10d9923960028d710322069c75385e1207121b60028d7108c6431c70482a100ba028c08b9223203e21ae0028d710c7e21160028d71093e17847f28841835e40e20b1c011000a35c411d824f049a091c7b88fe51f523ccc02b8053009e402c7308dcd09aa058c80f806310823a9c1d1821f05420b0c70480a3022e488a420c005032235c20b1c0051ae2093c7f2823b1ee221dc0c88ea6817741140028d7102c6373405d88411e66208481e823b049e09342648f711fca3ea4300901e908300146b88247207a20861c1901f000a35c43bc87c9a016133c81840bb800a35c405d903d05761b4e799822d04863dc47f2849f0c7f065475342bb800a35c433f820b0412109415d8ea70da63dc411b82331fca3ea413b863e8da701fc1b3463f85763a9c1ac840d08b60e7c1f742bb800a35c40cd81911fca0dac73040bb800a35c404480310476093c12682471ee23f947d48f3305760074041807f00f6407c7538e090322028c31f8e6111920dac421820502e2099c0da80ba85770a0c3a18647041608241ac8277057610341ce821e8c03020c35a874305070a0c1b28204892f13b424b458f8d6a088a243c20b04120d941dcc27708190e0e0028d7106ff130c8184163800a35c40b18f33045a3dc411f8fa9048e40f41218fe50627127c23181cc853f00140ca8d7082c700146b883131fca058c7b8823b04660a7a189c0051ae20924127829f9f5240f414288da82c70a3c0b18fa8851f0a3c142820922ca191c32483590e860aec00d822104ca0e742064163800a35c4126903d0cfe127c1058ea706d600e60c88e60800b00e47d4800502c63f941898045053e0dfc27984fd207a090411a8f331ee201d404a813d0f920a3e1b2828e86ff0a7c189804500723ea404d807700ea01c47b88229046a) (ReplayFast.packedGroup 6 0x18ac7044033800a35c4704811d006502ee8f990f6806716fc05d903d06fe3ea40178f710d2a00146b8823b077e00cc0f48e0900ba001c3898cdd06ce023c41c88372136218482f884b230e0aa41c083b9203e40c41a48387074a402c27584970a2b199c337866b1e661b4c8234497a092119443380051ae200cc0ff84ed1e650e96238866d231a43dc2bf85790a2a1f544aa86d70efe24621a4ce09017640f41bf8fa9000a35c4019805d005e3dc411d8367011e20dc82f83bf0d2a461c1dc901f2062001c1c0883910c2426c66d8cdd1d4e02042d4818d1e2e0054275900b074a19b48c68dcd069215fc6ea8f33208e1a24104437f805e3dc40028d71047600cc704805d023e3c6c438917702c7058c04740bb800a35c4019802f1ee2382402e84971e6608b4472901f0d4202ec7d4811f23b221c48bb837f011d02ee0028d7111ca407c0178f71092e3ccc11680331c1201741c180bb011e048481840bb800e1d9458680070eca20dc8798839213600bc7b880bb090f1fec80f40bb817640e427886ce817700146b880330176199c33e8486892f001c33f84971c323ea2315c005023a35c224bc67f000e1a8c0028d71006600bc7b88e0900ba08cc08f88e5203e1a8448386cd10e212d48bb808e890f37ac80541fb80a62bc2017c02f207a07ec5c742d58f0a0d12167c68b00ae05fa01cc22320de471a017c0051ae2001c357802f1cc200e438c81a4807300146b88039005f0d9c0028d71005e3ea41268e09023e001c357805d161201fc0aa8223238e0b5416783a9081a0dc479980350cde121c047883910c224dc0ff900b068e430a1b8c05306e208142159160890f00146b8824d009a01546e6900b058a135443291771041115e028849487d313ac91a43b9806644221cec4eb09290b1633788f285071a2c02b849a84a71a4c26480350cde094a0cdc265081900be00386af1c1200146b882c5005e088c110801b0022066c3b2903d049e091c7f28f33073a0e5c141840d04ee0d3636f82648337001c16286af0446020c80f8221000a35c41a686490e76112c40283b9207a066c33f867d1e66402c12180351fca0e5c23292290652045413382792062373428c80a311122e6a1dcc007058a1abc1118011044200146b8824f048e3f94799839708ca0a0c1dc8328869b001c16286af0446004411080051ae202ec81e824f048e3f94799839d072e121a05dd0fd000d00be00382c50d5e3824017903d235a1d940418221203e066c05d883910c243f4147c0070eca00146b886670c9219fc33d873b1e66411c225803503fa07fc1a6880504ce3f942328328833700146b884b5097a21ac365402f9c1200146b8802f02c602ee0028d7100ba20846e680bb1e6600d424b40bb800e0b1435780051ae2013c111828f00fe3f940cd8ea6805f00146b88e0900ba00ba02dc6590c921e62017c0051ae220dc8798007058a1abc1118083203e13244c84007a08a02ec003903d08ae016c799802f0cde1a3c31586c0805f0a7c7538457005e37348228007207a1a3c05d80051ae224948bb88211c1201e41f480051ae202ec0178dcd08ae24948bb803110552086018805d219106960d28fe480b74114003903d00b618ae3a2903080b718ac81c805b22ee249422b802f1b9a4114003903d0d1e02ec0028d711e321b0480586672062015c4368821203d18ae315805b853e3a9c22b802f1b9a4114003903d0d1e02ec0028d71107a016c1f4c06100c63dc480f90310e8a128480583e90b5213ac496483d88ae00146b8802f1b9a00c405d882b8252023a410c84f24691b4e02b85648c571b4c315900a8da720e484d8457000a35c40178dcd0062001c81e866d1bd6462c73090470d37014c1b980f48c57001c81e868b00ae1f4c3e68fe5208e15961b6820a84a7094c04744ed8d16015c91a4457800e40f41b3c00502c635c2188c5a10c1100be003903d000a35c4017816389b640c2017c007207a0c44799866f005e411434780bb02c60d9c41c917710c224940ff86c1068e1d1c1ed8fa92092249c7f2416382c6407c0028d7100be01847538f7103522f9a1b3c02f017600146b88457011d0c460d7804f03de00bc0b1901f08f64114003903d0d1e02ec0028d7106223824052807d005a0554753805f08ae023c8bb892509da40c43a28f190d82402c3358367208d13b60028d71009e058c80f847b03de0c44704807d014a00b40aa8ea700be00bc05d8457011e20ec463815902c6407c003903d208a06ec81881bd0e8a1594289912a88af115c8184311809e00bc27683111f5113b60028d7100ba4114003903d0d1e02ec3a382a7023e023c41d9177111a24941878f190d82099c805866b107a0dcc8234311800a35c402e802f01760c4424bc11d011d0c460028d7100ba013c003903d208a20dc82f83111ee20abc425402f800a35c401a80371e66402c3459031005e115c24b82851209125e8228007207a40c43a280bb0ee22a2222bc005026e35c2017d031000e40f401780051ae200d47998037201600cc7308367208e19ac08a8163203e411434780bb0e8a1b0449188c70aca15a428983a109d618ac81c43678d160dcc24d80d90419058e0b1804d035d0c46003903d050a0824147868917723f920b1d031000a35c40319045000e40f434780bb0e8a00fc09b84a30cce)) (q (ReplayFast.packedGroup 6 0x3be636c911e9def35e487b4eefa1ee444c047488b90c2222a0cec1f103393bae23d854a9dd3217c411c4b510450b3e35a8083059d1bce37986ff0cc93b7e254811323a13b7644f88b29d831b743044ebda11a01346e64eb7830606240164eb38bd616ea170c37305c13a9e13082de9cf71bf437886649ceb1e543cb86649ce311240c581ce9cdb188c3128ca29cd7194c32387989cd34234310842f0386013424d912f0dfa1fb2730c449030e072a70dc68705a648d470cc0dd038d16e630385b889cf139c2a54e178886114440f4e159ff2357c25e90109c13040425885489be30c442a24def885e1fa2483c621120d37363108dcc912b0f5c44a42e18d12083216ec2e108120b726f6c7030a6137ae3c185769bb31cb46ec4de78fea0e9436ac3d70da9377e3ce88ee9bb3113c4034dd581ae42326e9c619101a18da6e6c42f0385366622c904d0fe92ee630c8bb89b2f1acc1104d8f8ae6057a6b8c4b122c533fe21187ea99f301ec10f4cdd85da095c37580b904e5336e30c863697cf1114407846897a71a141044bb990361faa5c9c65323312e3e3758caa961b1e1c2bb4b098c32206c31b4af18faa0e943fa495180fe087a49fc685040d24de10882b0925f186c31b49278e2e1fca418c881106206e2220c60b0ba218b21abc6890d0a1fb218dc441063611aa13ac27510fa0d5a2fdc3551122225c45388e10bf61612491c25705da09ca483c42f0fd523962868530912b1e4420988e5116211641fd83f904e60d5443ec89510f9239643d889311c924161fc835491e705842c148ef8ada17142cc48e584e60ff41aa488f8d024782427c511109d087610e91508deb1c0437a8664911b10dc415c6271055222621b87f490e7041c16c462b853e16622bcc62b0eae17d42bc893e90db189416b486b8642469a41bc42d106d2196068886490d30f4c184845890cf1c5c3fb4865818e00b2427c0fd015d212e341923490931afc3eb48378c3220da422c6af044120f630d81c2842b10ac10a4839845a3d0241bc8170c7520ae3ce87f4842b186c10a48218d0a082a3e4c445083e203c23587c5a11a188414687ea8f0b1f7414b437f883e0c541bf477f81aa423236ac7910fa91b4e25786648d9708441c7468f8e2e18aa345c887114118fe30d85148c771c143f5462b92861fda2bcc8cd0a49145640e8636855b113415644978f061e62243c37d07ff102c14b43e9816206e21dcc7d5074b20b44b6438790e625c21c1c4830b8640121bfc44108d50dc630d91c086cf1e943fa431382fa0e4216bc43b0f3e1fd215dc16b03710ab608181d08553040c16f429f91fe25c2147c689040d085606a81c4840b015473741fb887e0f9482741af8c36424a0d2c61b0389017e02f81a500de01b467c41a580be34840358cfe80bf017c03080631cf5058e03c905281e71a8410b40bb8f320ce48c2402f869a1032003c07b05ad001601780070a82001201ac2b7110e0ffa002c005203d00ce2ab80ba800b40c40798f33000e00bc05e8f710d42058c0028d71006a00cc09b910882c700bc00385410706407a08ec57f23c903ce0028d7102c600146b880f306d62542079c29f1d4e06bc07981ef005e014c0aa837104160814326802d224e029414d8ddf07e103ce0028d71005e01e431f4033805e001c0028d71017a3dc411680331e6502f603d87c48067001c0028d71047608cc81e8fa90cfe3862017c0051ae200bc7b88033017a08b415d80531e6502f618980f3000a35c4704805d017a402c01b811d011e20dc82f802f1ee206948ec91871f520e040fd903d0cda08546ef83ea842b0c4c07980051ae2382402e80bd201600dc08e808f10722184019834706d637620fdc02f1ee200146b88e0900ba03cc05e900b006e0474047883720be06948c38381062620e4430803303f63ccc1f68677068e07fa0d2c31301e600146b88e0900ba02f48058037023a023c41c8861006600bc7b8863b0d2a40f40fd8f3303fe0d1c1f680051ae202f4805803701e6382402e811d011e20e4430802f1ee21a5481e868d106e417c0038381042a0a841518fa90eca0a3c364416383523f92079c0051ae21f2405ec033005e3dc40028d711c12017466d8cdd00aa02f415d81a5207246fc81e80f31e6600d4154862b02c50aa633780350d2a017441c883710c2417c47781ff0daa212c8c38335082e0aa415682cd914e21e413940f3805e3dc401980550576069481c91bf207a1a540028d711c12017434583e9246a407c25a90310ff60484465910922e2000c07942bb806600bc7b880051ae208b411b823b1e663f94578903c834b00140d58d70817b069481e803300aa0aec83190470cd600bc7b880051ae208ec7048117014600c402e9235092a1a2c2898f33017a20e40b140bd800a35c4018884310c202f40ff81b5068e002a15dc02f1ee200146b881a5207a08ec70484b5104220dc87982bb207213ac24342bb834a40f425a87d31fca00bc7b880051ae2382402e81a5207a1a5411d8821106e417c4838fa9042e0a848bb892501621454360873d209211940a3832e834b38240028d71022e00c40198055005e3dc48df9039034a407c35084c7221208b415d8f32834b00cc33e8055059900ce0028d711cc200cc0d243498d16015c10441a7809e0822019c0051ae2398401981a6823b) (ReplayFast.packedGroup 6 0x1abc8e352678c3a1c0c8585231a46237ba1a6c0ab069932ee2ec8cbaa4cb1884483921b0db203b285ed0bd012d386630f84271c31498e286872b0a8d49862e78c9e86271e8c189525f853e16528b8c5730c11441e83a91708c87109c30f88e90c86441c83246d38a8e152428786d2a4bb326464f925b8c4e1e941b385c70ada05f431552598102063291ec50d0a8e1c8491e508186724202873d0e724b2307291cc50d2471495e30e9256a4b30bd41758be0a4af1c0c3f652559032482a1c4c43d11060e228b6c43920a2226c8b688a6a2a711148a9525384ae09c2928d0b10a62493e0289156a49b206423450578e2e10f482b8866a497145c33a5249887a1c5c15b52478d7a1d6a827c443209d49161228f40a48302b4287819aa47f347468482451a4d48f62a387270cca1bcc91cc6870a61454e4099152a46717cc1288584a3c31a8c8f0523186de37322bcc55705f210f438b8578a45b10946e6836f244548963108dcd06de1fb2907c167193120e69078ed1107234ca907d20f0476091c7574363884a37341b192238c42423414687eca443102c1b08296a43f109414c921d86e6071a90dcfa901da1aac0ba521987c20f8c5d852158f3e1f5285fd0bf17620bc460e49278872249a8f4c08923d1484e69b8f45045a3b6a907cd0b045e346a8cfc4250402467a8dec425040246f2905c44308d1482640388050e624242901c4250f2e1c2c3f35201a24a1cea8fbc01b043d47d606580aea3e71cbc16e51f1849209341198f4aa3df0e3c0e6510d8956152237ac6f5221a19928f6c79d18ed47ae25d8d52a17b01cc85e51e985e2084468d47bf8f7e073a8f2c42502de036c0df51e3812a251402381bea3c31a9440451df8952150a8cad1951a55477636490fd0d4a200a8edc6a50f71459e3899166a3b310f441551d59e9e34ac1218ec4a3a308441e68d1ca39f01cc0c651cd8d562e4c3dc51c5913e0e4a8dec045052946d610186c8a36700540c651ad80ea471a6d4c6a30e75045e6d48d31022e37d23f0c0750fc1469e3cd87130fe546963138866a0a70c6412d90aa8e031c0482950ab889a42aa8cfc0db0529466e0bd81ce89cf01fc27351998022087a8cacd19045e35ba8c9c17d0f4a0e4a8c5c1890399242e228890aa30b0cec0aa8374a307102c1be517b8bee1fd2855c72f215545ce20a8413165545c61c781d0924f1e7c493516d85561fca83dc42520f60dd2131c7ed1cea098c8865101a20216da8b3c79b101145862548500a2b71f7c83a8e7482eb41d40ba51538e56201a8a8c70321b145262548548a2631cbc0899204a21307d4884512b8a3a3ed2892c25f0819447646c852287130e24159409980e202621c7c10f22a50aae1fe82ab071d41b619d906c821704340854e1982de386288dcb3d04222c6288cc29d0eda0a5288bc07f044544560b6816f0059242e485807b03a1444617a830d1869443e205840506ed3bae23e8eea867b0cf43c642e384b6044c82286ed05c5443628786e2a2130cec01650918f624242883c16d005944063038542a1cf0bd41808bcc981f10d460750df80f6126286ac1c5038601348a14c0f8866303a868c33d0819433e32586470f79433619e837ca193103483f825f0cc93c0e23e8f02a133109484c50c5812a140a861c05109354306011818ca17f0c1c17a8b9ea17b01c41ca50bb80ea087a859c3fd056542960558264a1430c341808bfaa13f080414c5099852e0d661ac840ca127114440450918f561992840c449081941ee205829c86bf0d7c14e506b8e421c9c332428986720a22832c4270385414e21283190406096c14b491b895216ea391c7230e521992019c55d0065222e25b891a824f049c445403f898200fa1a5c6930695128626684a09213133448446438026190a70dc6871c35219e21e8866a07b143481e4a9f85ea2a7a786c0631e191f1621687c484a7091c1294b9b80762e6a3edc15b21a1019e03391d88daf1f6c36b48bf8fb622fa455c7db11550d9e21d8366a09b185c8584675808619d2079c06f01e52f9e2118be6823b010408e4f3786c63cda799c6871e652ee62118bb89bdf18846f7504989f64752496c0831259411e0e28ebd01cd0d9e31383669c37124c30f8e1aa08b113408981d2a07b45ec29950398316446a318c6170c610e2682887f70fe617dc1c488a6a06304140a3501f85ee43e2805c50d0c3a1c3c29b5005903242727f2c10503a13ea622888049ee31cac07643ff884a0ffc1bb422780f6089a79cc61f03891cb638790d887f3113c3968802872b11440e94393872a0fe41c94f3782ae0b52799c05509353cb603990c09e47426c791496380de258a795c13d0a893ca6021867703f9258e35089629e4f05a40b38a629e4b1a0c028852f09353c8e33690f69e2b013c78a4f218cf24772344c0570d113c7e3b692249e371a0c2494f158d0a0a4c10446418d521902789c0490d112f4e3b586790e211a261438bd28acb1a242b24f0d897a128a785c6b10965163e041858e90ff21fc45a488b89823c4a187c2c511160c3a6c6c4c31b193c2634a80f09e0f146401e82690cee07f425b909121ed3c0e23d85429dfb13f4366486390c62a7c54982ed15bd2a7e17482f7153d218e5468ab106062a9205fc863017d3bee35486c885c3014c170425380c6094a162c2410589))) (q (q (ReplayFast.packedGroup 6 0x8dc68a4a818ab615345404d139a36344c11782471a49344e689823b1d71346e78e8d69045a3d9a5c8c62903c6436c0ec8a6694ef29dc79d8f41049e346a53bca771a6608e46964a77847608dc7bd47c58b92174464b46a3a25a0a6414b804d23050f0e6d3851d1f0d0a9e35182a7078629dc5c842a7978e2e5c17e8aa485470a9c1518f688d471f143514ee3855e3e8206bc0d71e71398e11a80f2976f3d247eb822f04763b8c0248d3e971b15545db4a7785ce0bac53e48218c0e152a1eec3dd079229ea351c6a3151a0bec53c47c586020bd41838b8c8e73176c3eb46cb87a22b1200dc01b21811a8e17482ef14ed0f0e17882e715250eee2a7924686ff10dc82e882a85ff11247f242b5820a24d2159c2ff0e7234bc5fd8275150e2c0c55782f3157e1114402879b21ba1c4c1bf8acf07860cd421c82110d96228444382b3056a095412b80ef153a107c15b81d286ff0eec13a8a87157e2c0c35f8afd14e205942e789430016179472b42ff84ea0bfc6978abe85ff09d417f8d2f16090bfe351842104ea398c17f87c510420dfc5678335150e0f0c21d8aaf0e2e0bcc108844325851f1669787c4911f37bc44789068f8b4ab435142ff887e1a8c210846b05fe1f1435142ff9cc61a8c697842104ea2a1c54e92bb051e0bfa731c2751a5e2c0a410c0d5063e06fc8518409052a0a6c02988208d4734bc35142ff83f20bfc76d46a384ea2a1c55f83d91cc6429c13a8b03160a2abc38b8a8705e61afc7d78fa721fa1a8c8a64e6384ea2c1473190a704ea2afc567833508760b942218a8716062abc38b82112585398e853827508862c0c55f8b0506562abc20f87171ce21efc0e784690fb6438c7314d2f88863f9243ec78f0fd10d4e43e835299c718840ba42b787321032017c023067e00ba13ac2b718ae09d2670c74b1f39315e228842f18ad0eae1d383ea87330eac1cc4c57a0fe49925fdcfa90842482c22881cf074e0fb215bc2b721b51a2e8748ce3025e34ba094c129026204dc67041299b5e04a469e42b784ea0adc20f844508d20dfc23582e5077e3ea40768935039e1e6c38980ef02f60e9c96092bd21de084415a868b07252f1694091ce856f436c13a81150846111415b846a9287111421191dd0cf619e43f3439982b61e241a242b78e720caa13ac2b7073209d40ef92b9194d09d61cc82b7198e2ff4182908d016237340b089070dca37bc3c7842f03be329c90583bf24622f1413a8c5687330adc0ea8b88856f077c15b90b3120e423414080cb0dca37346f78399194a1cb46488557085a28945148bfb18c63cdc206844d12852fee75e844924d2073a15dc41905750ade1cc8ca517c242cc2178bfb2142318c15b90a7183942861cc90a1022a39c493085e51f4a429c19650d983f22ec215dc613057542ce1cc90da97f71b9437590d9192124fe10883cf21661b2a15bc25705f21c5c21d82b687334b3c95c92cf06fe24fc5fd90ef087a0be49628423088611ac49f92cf06fe43bc38b8bfb07ca4afc731827b081a0e640e74e6387ca110c1bf84230fce073c00592951cd60e649008e6284eb07e413a52cfa14e108c221846b022a0caa15bc92712de221c41782b7024a1d5a5fdc423241524fe211844303aa11a42358b87077e48c41728def120e1f146e6908d18aa1e3c3728bfb02c202c449f8275882e09d2966d05d06cd4b2e2e791a50f3a1afc96352c9924e4b1e1d287d6a58b110c1df92bd21de4b0438b821125860ff4159888712de249a961c1cf03a205ec077838d0d160ad282ad05505694b060ea8b18a57f07545a552bd83aa2d5a956d2ad2577429c19552b98f8a4ab295bc443039d4ad625785baa56708bc6af526b887649aa94ac165252924fe5e181f917f50a3e147893f0fcd4a46058908c86ab10441aa517b831641128b6c28d06593a9e82887d922f645b22fbc42f0c4211348468ebd208e450c75342d7a0a24a442fb82d6a56305a483952af84ae105c41352ad884223ea955c7c506594aa61e28354a223004c01181769287329460e91110e2e250c49352a79b9a3af40bb52a5a0fe187c474850d20ee441a396c42d0e594a8e216840ca5430574304529f8d0e1e6290dc45120fe486c3f5529d878a0e4290dc6f924351e2e3c5857306894a6e216870f01ea0afa61dd29b1876311a94dc3d7078e318a3c6c5750f1944de21d926b0f4a05f489b51ed8f3e47b294cc34308194a5e01180e4a4d7189c9355291866a4a4294ac16916f9444688882f91949423e0b5908ea5270114072528582fa4a12948c7d90f3e45b2947c433086e31f2946c7810f714a2e3c88354a4a31874381850d24a14a264058f7098770f2c61d52878f0239ac3dc434d85960cb2168c2d106994a1621d87a5226e0d9a941c297009e0fee33f820a8573091c7bd42b585720fec15a4171808e05c208dc0570235423e8478354a503005400e809481eb0a6c14b804f01e949fe027804d06e949f63cf87a3198549ee4078738a36749d48d980e6a4f300440b9527786f2014c1bb5275803600440735273809614d233ac4b50ce932b62ee85d9195949c62f78598a3e7044c8f950a1a1422f841828ca4a3b7196432887bc843b476c41c4187830e0872937c2fd17610b6e0f981f105b549b67be8ec704de3692935c7a50ff11cce39987370cc949a60c386eea38f) (ReplayFast.packedGroup 6 0x1d9c163875f0e4e1c8428385050a760db42128f9911b6456c30e805686db10947cc90e306d91bd669c84bb1a750b767dc84bd1f89097e332825f0de90a961528df2855f18a416e85eb000e48dc0038549000e481416e8b5507420b1c3828deb171a0c642a38ba90c0a42ac5c88eeb04722a042ed9027204637fc6ae8f611fee0abc26a8b989dd71094142921c971b001c1638deb05ba2d5477590a717522e32775c2c70e0a10947cc80071dd61884855921f0196073404083629bd71c14212876f0d4e151c7cc86050a1e236a672c40903a12d56003915685bb001c90282c70c5244342a385490c0a143c21287052156236c8c187971f32126c3b78dea823f191c25941198232047c67242c7800e18a41638f370bd60b74163876d209e0b743148007058e3cdc3af92050eda1da45aa42dd800e48dc163875f0a8e144428785490eda10a486682dd10ee4112866c26521020fba79bc75f240a3bac3b4910d1e6e141c3af917f0a913cde3ee84291e6e0a0c00b8055219a39ea006c00d03990b1e00382c7246e43be8538326a15710a43f6505d8a2215125d4c3b1207224b25aac3a1214e0a9c2ed8f9f1ef234c47c4824f09aa29fc0f28ba891b710a489542c7a232413c16387210e4e1cbc3b19119000e236c31088250b1e2e3246dc42920ea1fb43cb879522b6447c13c90ee858f446400385470a921dc4302850f209e1a9c88c8007085241748c187ed11b61e5c8ad86cd03e612a427890ab058e0a9c5aa811712f9477621487210e4e143430e9257218648e48c19234a2af0744896c44907dd44660039237223144ae8ad87eca2332e442139224a183008c00a80e6a0bb48142a385490a1e1444353918301cd001e40c8006961f05640b9405785060ffa003c0570ece41743b18007017a09e43af84251f321c84393853f21c62c3a7ccc1ef1f3142660f081e3131d417600380570ebe10949128b908d471094351436d884a11e482e925706da3e6473a505d88f210941418297225a102402a909888ff18843f643c384f22a02003c3c300ae1d9c82783c300ae1d9c397876308520b4429f9081000e09e482e84291e9243046e68ebd254a11fc0ac81c923de43be4eb81e512f9438e860862108fe44aa1e1c8190785428e0f0897c8787015c16887670a821cbc3b1875f085248949289081000e428c141850321c60f0a851c2a710722c3a82eccf9171b09e45874a7783b225e24cdc4d51fed14b64cd854d13290d8e88a81c280af206402b4279a1de29da02bc52d084a015c38282790a1a187492b90c30a6e1e5c5d342798a5a41743b786291016015c2f58f03021e04245c88425245a0d8c9118dcd211a09e43ca911506e611240f8865704721ee45c6505d8a5a1c14084810f172210943108dcd0fda41d488a83731f3307cc14b4b559ef234c41218ece878703a409890a316aa15341e18f9896ab29ac0ee8ad68a5b2d5440c852c971b40a4540ca81171a29fa1d0c3a109261ecc343837a96ab2d5440c8b9096ab015c82e8e190a1a187c5aa87030ee141762138f498c424352740c67b0cfe0dda345c68b09292d563b491470a6122de1b792568d8b2da464a80b515c117467408fdb07163d222e4c8e1116d098e3cf8b5481cb20b43eb40578b92109402b8263227a1c143f6879701ca174428140e5884a1c1489e87ed0f2a1e5c3b786c314921b142e8905d014a2394072505d884a0a6c204907520b91b16212913d0fda29243ca879720ca0dcc14b84090d89292621292208d8b3c0c82e45d190ea126a2e4c263227a015c2e491570ba2140c2148f370fda42c43cb849a8ba3015c2e4915704c644f43b486c52162126c2808b91083a18a42f291df1e061444089810f0886442492045c9884e015c131913d038a21d48a142c78b92174452442bd93a20c044eb405784c618a402b842504024774281850500a2015488c840b06ea179415e84651ce20fba15ec7050ee1015e13191dd0a06015402b8819057a0dec3ee852d0ee10af6214913d23e21db419387ed058e0af28f8c4290ee21f741be833907dd477613187690d8644f48259183802e00648a6c429225739d43f642639032098a874c409039d098e1318b909bd745fc283452d82260c9a131c4270a5a1db425484ab0a7a11ec40c86211bd61fb40148e7504c61b8c12f83268d17109c0b78051037d04c634590e9026204ec66f50efa3e243bc11a824b1a3943be8f88d2704623502871c113054d4326307860b14d9430e30e8530a133005c100909904be39d4243452d903214b45c84f378dfa1c0c24d452f8a2e19cc77b452d8c5245fc79b842721861dc4283852d0d06126c29781c4a18712a429e8769084e37ac310816d20c93cde314917f1c3205bc21390c30ee2141c79b81bea187005421384a90a7a1da46f5d0c10c4237ac3f650c18c421822859d27f01d5034e069802ca147428c56a81db16b9428e0f281dd14d12c3e8518a7d03b62c3a851c1e503ba2972850c37b06f21094104505d884a43227d7c10524093e868958fce9ed3026c7a0c04502953ce6807902309923572243c425090d3cde34190c29b4f0cec1be4365808e0df21acc36506b1346e19c922a8473346c11c8da7045e091c91f42399a36093c11c923e9b4f343411d8eb09a37346c6d3822b048648fa6d3cf4b045a350268dcee51d76)) (q (ReplayFast.packedGroup 6 0x1a1c3f64007800e058a1b1c00706c504ae003812a84bf001c12f4f11800e4532781c00722293be600392689d6f001c8f74733800e1cca758c0072479190e00386428da7001c3694e7b800e41aa73ac00724110e3e003838e8217001c0854dc9800e42426c8c0071df11c8e00387229a8f001c75b4d27800e39ea379c0070de52efe0038e7490cb001c43247cb800e1f2a377c0070ddd2ef600391268a53001c2944665800e1992016c0070059253e146894e977713047888f1891171a8403780331116422a5d4d06915aa07545ae4861a0c2248443082c4974339c42f343b781f20edc10f4b9b814a0742437cb9b222621ba5c6c04721d52d5632387b69617056483b8a778802070a51ac61b2272465c0e74a29800e3af475b4a1d881610141ba430f848209a418740d39d9a0022064c0070192034a4e0c007019e36424ddc3db07c22e824c7cba3161525e6792929f0fd9174e2e98bbd0b962eea2e9c5d30b8e2efa3e2c7c524c1256e00386851df123ce479895b1b82145c6dc495b8a3614747fb48f3a04a372428c900290d31044434472f8f3a2d52347c7110fd9198e4798dcc8cb723c446f42a9889a0aa232ac2f9087a1a3a326c3e5076917a6312886688fb37b4436447b901e437223cd19508d708b41238f6e86b71f6c206402192b6008411e824104523d2a010c02104564912105c3050eb5001e0038f028033130426d8d46800f001c33191df0031067611f82290482349a015c443223100668ee80070cc6006440e8cda803300644dd915b247d00668ad8018804f3ac476382331a19008679d822f1ef500660ef81d712f1001e8ad909922b611f48ee8019004e110c397835b01ce0c8488c8763000e456c23586290c9a11ec0158021003211e40138095033a082c32a8a290a0639c42ed85e91751001e0108019012a001a1adc98f0cb64774397844322b600ac00c802723f205dc4e09119171a09941ad49c18886073c6f08006931f456c53b472f8e5e47722adc3250a5b110c802446ba2b611ac8ee847d0a5a156c4c78443138240122adc1dd20ea25e2235c47d0aaa11ac0f28a1c88d711f48ee852d08f6006423c855b0842110c0e789c108d61d8c6f085029383477423d8021003211e43b290c48ab7155423e81db138114b629685550ab628d2514d1dd08f611e451487631ffe405c25e8d6694233f347da84bb1f8527ee76d89d99e6208d4762499585fa07e46c4465580421954857847b003211e404a8a290a0627644ca8a1123d227ea23ec47d23b94276407909ca3bb41d491591dd247148fe0ea898ea47348e40ec8662a0f30bcc83c523992f20784331522b856a196c32a90a70e75488e38790c2a44318742994a7783c229da514c47b08f228a470a84bb241713246a44a2988f611e47f588272021272e3818906934b0f942344663a41628a44d289cb0cc600ac00c86210886441a8f5c0d70efe47aa90fc0d50295482e83a920aa43b37bc3b687eca417075c4e546f58c4210bc48391510de9480621687050fcd18ee216863a88fb187423e46f58e0a411a16ec6f505ba350267fc70519fd269669789a4a3d71c4448349a583aa26920e3c42f038d3ece20e91ea8deb1bd426484d51f6547c640f8274a0eb188483a51eb86720f941bc50d386720f9421f83b29bdb434c316447d88fa11e46f651df8c3641d28eec61920e9475640d8638a30709041148f6690d7107c43544a78d3a129a8bfc44d03a1209e26a91ea83d707ac0f68826a2b711ec23e81050a89455e20e846aa257191c3288710974705a40b28b1496172e8c0b38b0a80eb01d48ff508b8cde1b02830c66f04820d2a827c04323193b8e30c8ee2982708ec34a81390ea2304a78cc0691321364e6c9908b0d261d2c78c41f78ada07dc839484180a62102794d0db17222b740eb8a7097d701dc5f5411d89760472609c6c1013a413a4a7c13f228521be018812d011d19c6606879d182515ee4a7886e890b19c42bd85170909019e350822900ce41847944ee388463b8a253c06d0b26129a88fc6170c6d446620f832108d5442603991fea1c7475411b822b1a3143361158f44a1670a141a4504f80c208cc0474faf80ea088a79bc01d24f13bae21187e69dc7206c3f44df3866a4a126f5c423103611aa6f3c30308b135de211881922a1344e1e084589007113c4014ce78f3a16725d4cd1313b12e66216922285c71134171412780d2049a484c23512112e36210920a8f1b0d0c3c647cb80f21f2a377c0790ddd245e037891696ab10dc6f3412b884e4454884837c822f001c17f812b07de045a540c43b18110abe12082291ec5045e00381170646080a08bc1170ece0aba390c5a90231045e00382af064a1db43b7831d020a15240a3847b0b1e1c846e680c5022e08e40e68081222a078c4eb47219f5e1c8246dc2c701d51c867f28547080e100428890b28d4704142a443739a9613346b4436d9d021b32151c2a31dc63cfa163c02302e5092e1258249047a3452157c007040704140a6412b9a5e001a08cc0810965045e3108dcd06e642aa02bc1170232339c0958d76801b091c1168f62800f0abc1638629000e00343b384250ebe3e64390872711b645fc412400d80ae0abc3b382c7084a1d7c7cc87210e4e001c8ee88db22b6180c31088250d4611ec101906b001a0cf202bc2af0ec6) (q (ReplayFast.packedGroup 6 0x27444eb84350826116c457845905fe482222dc025063a274c19189d104ae0c944eb841308b60b9482884791ee2278c33089d507121c4c2a3912d12eb078c4ef466185fe009223cc025063a274c22d9289102e278c4ef91d910da277481c89d488b7041401243df9ee63d946d1826f84de146c4f543d38012367c28d8f3483eb07c40f7876d0ed607ce23c91951d8a08ec79841dd9f7a3f842668fd0804b07cc236897d002e07bc01289a7138e262c0fa842d085210bc4bf80e3130a25d41e981f91b16077405c89a1132e205c95d41f5a0fe11b44e3898b03e625f42269279089226044c38211130e26ac32b81f10cc20f7c3dc879f1e9907ce0f981f519fe108c22d840c99ff269c8af846d131633fc7b6897499ff269c0128cff1b9a481c6944f4b889a4a8a013c1f103de009c7a592409af318743f643ad8f3a20ac2e792c680cb0eb41d4840c801f0194051800e867f0cfc6c745858a2e492c3a08d7882d7184c0b5858488ff10bc23f514d802a00440c64fe78092472a1cbc3a3072e057a673c62719cd3d2e1728fe68b8317047a5512d8c0a18da299c61f0a65209e2668826890b132c2424df3878a37ca371c80b0dc537860238de0a09f47bc827464d887e19325acca1716b124fe21c893e87131f641c45099803646ca1b1c42706c5097e73d825e86270f4418942ab88720aaa848c42d243539d62258e749f5b108c2228ebf901e453423d4a2590164542227c80d213102fe17280bf135e113a4f2d2b9144a262a4d7c42d1d7d113e0f981f513c24a8a15ec9d7135e07744ef41fd889e103205fc2e5138e27a44e882bd05de25fc43989e4807700ec05f81fc93c344b44d3845110e627823ccc6210fda193c330879893c342444e9865d0cae1cec32b866113c2278c38b84490f7227543cf8faca25b269c4e3909113ae278417b887313a543e636489fb83e227ec7b78f45045e3e9a7b7c22904823dba3ccd2250f31424693489c722593f9e0f881ef004e08a411f8d1c9f33269c32e864f23d53db60ee89a0934f11b44e389a7247d28ae1e5837e934f271c236898b211a10bc8f789a70cba195c330844d089211444c089870e7626ac17b87170f720f2c3cf8fad1fce45b4515446d938e3db42368a2583c228927b6c46d022a4ae2753d0f9115e1e7c75343c187820cd41aa4ebf8e0a3e6267fc8191aee108c3108cff208d34a6217862124392f4e5e9876f120d0af615e830705fa27a248dc5df123528be254909088db077c2364a2ba44a0faa505c5df0c6511b6236881b101a28bc40b8a2b1d7e47bc08a865d0cae1984224844d14161ee44fa873b1eda1e7c1e882f91fce3eb41f5922d065911b675f842f022a11b4694908c88db3afc23689c723de045422692aaa3470dbc1f5446d9d7e37bc00b802924620dc48d1846ca4633afc2178115258234a48f7802925864a9c91890cd13ad4b0e51582f9089a27d2960d08d1d7d4aee30c864f0cc21c0c3cc87e4a47b10a48405209879627527b6ca2b13ea1c5c5174ebf938e48f2694c81724110b2632e86570592117c20081f303de0c5c960829d0286195c32781f103de112422892bb13ea275c5158a0b145e084438b8ebf1a52091c3648f6ca577195c32781f10cc207bc36487b907de08e44f089d313c627541e5879f25753486690822f1aad4b06224828d020a197432b82c9257f073400f8029028e15240c68017003e12a404d52bd87be0dfa4a9c10512a54aee38b8fe6a573077c0f189a0a55b173c3d187d490e707c40f9844d10e54a7e3ec82570e2e0e2294ec80d1bdd49e6228907e838f18840e350cd83e207bc76d90cd1f051d763ae8ed4a4d307bc0f8802124cb195c32786c89a3334641198ec4a4c308d468a4eb99d7208d478e49fb83e207bc4fd52479dce3df41348db0a48b009c920cd2d045a3cea4e3c443084641fa4dbc9c703c607644db49c7938e075c512523f9316075c4ba523d83be07544db5239889a0cb2915c7a5100d33be677922b1c8e133c71d522b897a130c71e4cef99de33b425b8cf0a413005c012883722a2039a8f7c42f20fd47a640f87ea900f0cd494e46e38de2201c20084090fd6181437150cb9b92432a400c7af1001477e582879f159d477603c808110490b7e16f82db0215449e25491629bd7110c3df92b7246e108c5dc881b1bd611a4244835a942f285c63d912703c631928c8c105039945ae22681030395456e2288935071e143483b4c11889a437250bd12718ca285c0ef8ad0942f285c6e98c7e97b70ba487c4a17a11a031475e912718ca0f8410a8bdb0826285c15681051822456c174837f18f1456e6a381cca29b05d44025127942e41f48938c7aa0fb108430d81a520fa070a893c1e11a5e2b4288ac7910b09444e3d787a90cc941f695b908b246d256e22192a4852b096c16c907d12b60a5240ac815088a201286ec1d1000e073a862c4290fd1426630c880502ea201a398c7350e621992437c4cf10dd0a4613f8291081942466f1916a932313042b0910b13213bbe01b84cf00c23bba845c0a5009a001a83ac1d108020712835c071027a4642827c619085e070c0d28ebd03a2073c052800682eb1aac3f586d902e915f633b857d209d1ab636c86ad0cc941a622890768a67124406e85329e9715b431185969a371ef468d87b69e330144792849b02c7) (ReplayFast.packedGroup 6 0x138c2c482f710a218cc06291910412179a428cebd1b9a4234217847108e60cb493a90c10f96411c29489690a2218242d78f191f09162623889f913ce153c2c444e3a09e11342898387042a1a2c27181df1305138e84680cb042a413c22484511d7a373430c838709c51a2e2a785571325138e38b82f708e211cc3458a0f13121af4045875909c622b44a3468b88e211cc428816d06c61a2c294818901021eec3cf8ff290a31c5c17b83cb124e25bc4b9882f11721d6480f86bd082228122e4c6eb0826248c88e88808b3f0e2443c45898dd60c0c29183bb11b2251a1c3c9d310a2167c1c389d5055a172452b89fd14961c5c17b86190c66075c4d089c50c220854827858913de1124476841304ae0e2450945c98b3e0ab41c3885113a611c423b85cf135e2804528843507c2075c4e782151baa37344f98a4702c2254c30885c90b05275630c8a0a90a321444e9c2b50b3d24762ef84a91239214630c859f055a18cc505915f13fe16fc52a8a5b087a21424e8c61b085642b439181c28b3f167c8e949af886e21422cfc38703ae177c2df859f133e25dc827843108a226b4428c47708e61e74415862724bd167e0ef838793560e1a2cac85111f2165a1c3c3871372186c5058a231ba6165451843878b3e263451082ad13ee11dc23a81b30c2618646e9915f141628c45168a230fb2189c1c391a48b3f167c01689af0b3e271e228904e938323e41288582936f207488c45958f3a189c23b8473227216fc853859513ee425c4b691d8935f07544dc459f961228c48af8a2d135e26e48279139089211342ef8a0d13ee288c0be89270c4e0a7c2cf49af8366186451086130fb211dc23a90a7141627dc51191d90c4e0e1a4d5c81b0c3218d42ef8dea934f10bc22749a1947e37544e2459f88ee11cc3d2859e932f286c4c68dd513710dc62388ee30f1e161c0b08371137e35dc4e645ef8896113a2c4c5bf08e211dc2c1816102ce37344e245878b0e17bc2c4498ba3063ae24c3c10b03a5069e19c81a706f92616382880b120d0ac621c821105e20ac2428c47508ee21424c0c6190fd925fe03b84f523fd25f602584fb228d25d6026929702e5256e2be81ce92a7104c6f349038a1a187c164887396161822432c42112b51f2e2178f488e571cac19187050ee5005e22284230c3a005a11bcd37046e3d123ccc233047e3b0a3b5c40721051cce399816502d22daa399cb4502ce31320ffc24103fd005e00b8ebe8e63005c7d64723802e422a379c01721951ab600b86ac8ddf005c39846d3802e444a366c01722b505d600b81748ccb005c6084661802e4372227c017089d197600b907c8caf005c514464f802e2702064c0170191001e00b800686c7005c1b1412b802e04aa12fc01704bd190e00b8f108b1b005c7814585802e338a2bec0171df114a600b8eb688f3005c399446d802e3ac222dc0170c850f7e00b86d2871f005c73d431d802e441a16dc0171ce90b2600b838e8217005c08542bd802e3722145c0170e45082600b8d4683eb005c69341f1802e1bca0f7c017177d079600b8864817f005c3e54095802e1bba035c017120500b600b85288053005c3324027802e00b2012c2910411007e03591d6802f07bc00f801703e200940f28029138e02fc01380951072499440b89e4804f0bfc01340bf938e0af2013c027138e0fba013c02503e207940f780210052195c32786c9004e1d8c22682da804f079405f83e3004d02fe4e380be804f005c00f81e5004a009c04a811503e207bc01086570c9e1b3427d84b500521b243b187691d8e3df47bb8f7f0b0a3dd205fc31d13ea079417380be805300a40f280250cae193c87c4029804a26bc4e3802908da262c4f481e505160b9c0fa428b805200944e382c91f4a176450f402983ca00944e3801700520c74866828b07e20dbc6f78172859300940f282c913f6195c3278efc863b079417d80be859300940f281f103de484c0f281f1059208a411f8d2a859307940f881ef1a310af60f28025017e0bec17e82e703ea262a145c0251c4e07940f8802503de484c86689fb1e8a3b6c32b864f003e00a4366828b096a13f427a8f8d1f4a3e4c2be806f0d4222f4879858d094a46bc73f858b241a3ec2137c43d20b107d643989f483cb0794012846d12fa457c4f08fe483cb277c0fa826f13ae0794082897c84df277c69790a283eb25d491b89d683e71dbc3b589068283109c06b40a384ae492201dc0a30075009601281f503e605047f284011f310506164814103ea009432e8657056a3f94226873b04de0af2164cd2f004907ce0128d2f03e509be082831c8283271c0a081f383ea00948538fe505920ca20a0c1f5004a195c32781f103de05040a181f282830094137831703ea197432b83df02820ad417f873b257d0f4e8718f4f1dda08b46a2426f83ea009432b864f08b605040a186c907a611e432e864f0e2209ba23cd1630c9e187488190b487a7193c00b81ef0142499479883d30a1a449c91a922087a707bc004865d0c9e1c4479a83d30e96290a22dc1f507bf195c32781f103de07ce36481f284df0f7c117902f1b9609bc81f43df83e20f7a18ed191003e00a42a489530b5224c20fad15f063a00941928fe5080226dc01283230cba07c40f7908d01ae050c5e981f50f3208e218ec025064a0c8c18e82e513a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x138e226898689bf03fc730420b83c2137a095c12b041607840f18a211a5e2672239c79d0a29082e0958111149904ae088812b04162724239811108e2188421784e1038642340b08f251af21e3c2c388ed20a20d9c50a84492549138621786211e32071c02a8f3309361a0c23f44738222082c4e4812b0b1611c4239851f0a6213847f68d4b00ee138c3088a41085e035c8f144e38c4e1f64238847709ca138c476852289c3162c2704531822211c42398cd719aa332427985e28a3f044410589c90256147c3088a41022237544d181df10ca289a28fc62708e211dc2398195033e27042cb420b8256162c088847108e6082c28f8cd719aa178c27985311991147e095820b0b160444239851f0bc6336478085311999147e095820b08e6147c298c60b08e211dc2398195033e27042e0451f8a3e336427c8cca8a3f13ac2778ccc8417182c10544e182221792095c11109c204ac52c81e103c614c2095c1110256315c4e481e3137104ae8d5817b08e611dc7d4879b0b3623e4128858b022211c428f81e10c16160c2c08161033e1e3c2e185e50255170e15a8976825724d48d5807917f647e422d812a8a3f044462b89c889c3044428f8a59101e044451381df09c1147e0f081e30a3e14c64d68d2f1461148e0c785828a3f182c0f1862303c2162c238847708e646ac49a817b0b8223e484b82511222160c2c0862d02c2067c0b4878f0a46147c0888471102647e48e085e50c3e04ac5048553140d04ae05280791f664534095828312ca352a291c80f1371138615a89a2870f08441c94371a35642346e68723126906be0b489a8822306bc1c385e70c72206c08881af144613844dc81b306e2184c0b38471070e28642e184770b0623b42728a3103aa147e15a898c89cb11dc23a87d90c4e22a2270c371035e044451183871432170c2388477036a147c27288f911fa094446b85830c22265c2e484e089cb06bc0888a23138e28c43138371070e28642e1847708e6165c0bd817d09c9147e30d8371022205840b49065140514561ed87d489cb1c745064371822228840d78dea84171f6423b847308ea189c3ce8690835f14c469791d3035e26741058167036a14c42388473256e39c42d485ab0306262440a89ad0f3e3fcc8908e4a841714c469781af0a6219744bb41af8a62474c2df8471041614542ea81af147a1384469825106e2186477189bf23821e3c0b08586835f175428a853123a616fc238851f09c2234c466863f138606bc05884e50a4518fe2388475016a1854290451f8a2a147a2eac51504160e1c5198a370a3f184429891d30b7e11c423b847517723b8c372878f0a3d14561058115070e14542ea8a330d1628e22eac5510aba291228ac3870a6214540ea863f1379145610585310aa2075431f89be8417082c29881d50cba270a105c1d504150dc630991d30b7e11c423b81670b05082e2ea85130a62474c2df8387137a145427088d311aa09444a0881b17720dc439686e50d7a082c4d84515870e17544de86170a62157428a89cc8bab1974298c6190a6218da2e4c111070e28642a8855d14361f9451645318b9204441c38a19102e28b42a7855d1436263408285308b9304448e98e71141a17242d485ab0baa28c47d48935212618bc8fd45d588e61e7c80a45c9a3a616fc0888a21070e286423881cd039e46440878109080226340ea84e11372234c30d81c304a20d8c0b085870f22280a2cac8ad12b913963728bb889bf25dc69789b88223137c08888d889c711dc239859489bf044444084df227e0e1c2f344df927a137c30c83870e7a0444239913f0a1a075c73885310c120c444da81050b461e7c4bb855d2029137e0888dd303ae273a088c4e30222251c49e8dcd02c2139410a89990aba0c3451e86bd08e211cc2ea84df11a6235412889410b0e17243ad44e589c604446e98a47128e24f421b86bd0c3611c423989ed0c6616fc1f08953116a235c272808d13b504461c38947127a1af430d80e1227e14343048dd5211a373475e8159019a009c2f3873d08a637c41888111065a264c1868862932711c42398f91237e3e124a3c993130637544a349a98f22161a4c9c4e3148a260e40b892e9103138c440493d870e138c519893d03be37544c9488183ae26fa3f2c50d0c2e1c0c40b926721861f9402890628e6f08240e645318a1a185c3048119240a458c25785af072a1cec32486d9209a2e9c29841198a1a185c8228113240a458c39b81190b5e1822332c42b215a032c0e180db0cc918d630c863489c7138c440913889c7138c46c493d83ae26f231ac8170c69220644084e31ba6457c52d44e188e211cc04584e0910316fc2718881127a457c527493d89c6144c46c893d128e114c23883e11ce2205c6e68e691bde468c7e0494783be26a249ec4e311b2184421b847108ee08548af89f107c237342098161055a160c4ff88f505d2416a46cd15f03ae2732440c5bf09c626bc8af8a54823f12542498011023d21e634387e490a3012c32dc077012d1726372878f08fd147e28f865b0b01138e0eb838709c626f42a78dd3139e429c4d982f70e2e1af43ac893d20a2249c8d289b51ce227122c4d085124d138e1c38471209e4234228844d0162138c51d8a010a9e17244f9821503be26b2271d08d0162413c2268ebd0c321cf42898453070e) (ReplayFast.packedGroup 6 0x272e1778ab293930e3c2578874938f1a9494649c5890214d24e1c2091b1d0bd617a8b3e9383187432149bf9886059c5a149bd84b63d2a4dcce71169d26d60258e6e8a7714ec18849b38f22298a4d8cf2714da059455d41fd84b607f2365c3e10d9514ce30f8532935f0a6c14c8053177926b66f185bc86870d0c6c7463f84a218fa4d4c05b08fd26861f089a0934739c41f549a187a20f6c61c455f8abe1554649470d87a22e921afc40b06bd0ef619c83bc8df71c3437d802886c30d84951499f9c2a209c9058fea933b10dc21e8a809333032c06d8208815f18140574997808e071a0bbc1bb0b79004e0098177038d2626065898890b710ac301857310b6070c06d817692b337bc23f8705103d24fe22681d1039e060c08549198f3e24fa1c6c211071923f68e68f7e8eab21b43cf83c70771178e22685838b06074228ac5e30b0e07842f181e30a2a0dc457045158eaa39c456285150bb60f443cf886d156a25b456c879112b11d560e881cd08121d5432b483588ea479429482c9031208245de87548a2b11d428a45e3a14e2e447389237088603bc67c81cf02f6178c0f081d914c2297453282110bb6203c7d485ab1ed5178e20f81e10bc60c8423383bf03b22984410ca5d14ca29d43cf886d042223b22f1c1d914c229745328a7514e60844179871720aa17a20edd0a7095a206c095865d0bc6206440781db12322e145c18b3b162e1c5c2f4855f10691e1650e878506f50fe615e83f88fcb064471c419b8e2620820abc02302ae066a32ec621095a110c8e08ebd0cb91d0e2ed8cba8cbb1d0c18e44ad825612b43f2865d211a116c3e590c124ea24c40e6465d82561974256c1df095919763f2842d025637341b8872d03be1eec41b898d11fa03846508c8f1946306c63085570e2e1e7c493896f105e1d5c372847f0cba468c7e94993a49e2392445c0430cee222a22dc50d0c3244e46e68ebd10e6116c0bb498d889a413a4bcc01d096511b6286878308d90b7e381847f139610bc30e90b10a1a23943c18687071e25e416f88749313036c0134987a14e306a3f2c7e5025518fe2ec863e92ef057492c49658f0e05742bb46f98e161be4014495d8bb617947d247e583c21f921aac79102d20d524a3cca30f3e318249eccc50f3e31e248cc919173a0c2c618491985f20bc45e048fd91fa306c1868c3091fb0bd417c8ca091db47144b648df84222eba46cc3cb203d1d6621b87588d9b187c366426384c62e1246bcc330f3e19c246ac09f0471199630d866482230af47d4400f8222003a322c1110c89234e0888918844b03bc11248ad88561cb2454d04d109642da440c5d902d520561f791d0895b07545b1445b9c32116c2f38903095a458a32ec65d07a20f6c6308c451027109c39647e583be327a3acc43518651c0621c880686331424040854a85bf440c08b428b8632096c215844d0e0243448cf828b20da0b7a3aac51123e91cc6836906f0319178e0ea8b808a5b434468d452183c204ae0958b011ba62bf40958b0103b2078c537851f15b504ae2968deb15b6178c21687ef0256075c5378dcd211a03845cc872d051a2bb42908acd0f76468c1e4879f000b00147df85171fa5178e2968deb15b604ac0eb8a6f22be48e4827452d95fa14b42f1842d15fa04ac172844306420c5457f8a85155a1afc38b85e912de20bc3ac87550aa61b945768d790c3a143434b81ce8bc72bf40f18adb03b2178c537469199f2087c03f91b082571a4456d8731157a104409581d707aa29bc827843108a211242268b01159a2ab419a915f15fe0bdc7534731825610a43488adb03ae0f84537904f0e5a11442268acd16021eec556879f22be2bfc17b83ef1f011cb630d81a503860134371c4491736256a348cdeb02572bf4095852c8d173734391908c825704ac220c445213904ae0958afd088214b60f18ada88832bf4580852d15fe17a44b888e303b229bc312868b15360384576855308822bd2345cafd16020764537908d016214b457f85e912d621ec12b82ed0d162af420b827103f22a12345cb0115fa07ec56687bb0bca176c3cf8fa28cc710b4227463f82d24452305c44d21510ea61d4847182b611c22f1c44310ca1f2c0e845d59016315a238c07f03190afe38282bf0c3a499c28690c30f061a1c06f838f04be48d425588748257429c556411182560764095811108e2075c5134471822211c409545c981f607422e1c71f0dc511c669781d5134504ae23881110256176452645338a1a449c30485330ae60b222cbc20903a5037625880dc85a710bc1698e1b0b2e071a06ec0cd01ba009a2e0c67b0cf211fa290c051225d11c62ed812a841703ec0e6852120e904ae09585c30b82082c0f0899e841704ac10585c10b8626842e48471149517262aa899f1a5e078c51145c38416161c2e081e30b850b4e02a82d3109611fa2e1c5c10416170c50d85c908e228822e4c5550a6226322e1c5130b8207844cb45c1841604ac0888a530222161c51381df0a62268a2cbcf2508fd161e91b84430b0742346e68723039d14c63108105039a41d4291cebd0a430314104451f8c421cc228ad1e5059111de191921e88eb15cc0c1816d237511c6306847108ea11dc948852088ef11c423b88df11e2198a105c20b0222078c4e4420b8222082c4e444e5839a03ee07f80fb004d)) (q (ReplayFast.packedGroup 6 0x73c0e889eb08d205ec3ed8109077e103442882650912163c25586591dd61edc410864d00b5137e2e586250c1a18b448690a720a247644f5447788ee137c2a9855503b229ca26fc4770632172c312860d0c5a243482881d903c229cc2f489eb062a18942e5860d0c5a243482885f10e26182a23bc4430642401218cc1170a410b86306811705c211dc26f8d2f1cda328c65485cb0aa618b44878913119a20bc08290a7232230843bf8be50dd6183c389908d1b9a02c44b483190a49137e23b82e10c1a045c3128d2f05fe20442a987c50b9618b448690510bd20d9c26f47c5930e154c312860d0c5217a44b888e30f8a18b2408ca1719420d9c3d2817d12da425c4778c9a88ef11dc69781d916d111de23b85cb0c460b843068d2f03b22d9c2a9862d121a41441b389f489bf429c6044477822e34bc0ec8b6285c3045c69789a909be041417f919108ee37344b48f2d11be020403f8d290a922ed41f782e10eca08e20abd08d1d7a055c062857d22d5137e08b8d2f1352137c2e58e6d0c52041417f90a723221eec4ce817b11be1e743fa896d212e27a42ce8767102127a62f2903a91bf05347968dcc89bf429c6518c1b05fe464463084df128e05ec1e8896d113e237c1c949a9822e34bc73681d916d2045c0ec8b630e7a26a48538b329353172c306843d23b225b44b8889f212e20b4471862d0a9a0bfc8c88b4f02f60f44369919319ce0eb43358211042637a2436c17d1d41137e43689f286c73af44f44157a11a03146e6842f0c42112426f864f06c6055c37889a8937704044dd49f585fe2d3a4f9cd2f18c127760ec81e114d5275e1e88417066a05a49454117a14e045a4ddc09102991a1e34186871dd51ca68b892a6888f111c89146c38e521b0a402c3e31375147e389810722910cce0a5814d008a03aa08bc9dd022e275c28f833313d51ebe22281cf246e108c407844108f6201416887af081a0e64182832a866748dc0778445039e05ec738851503b207845328a5f08720f44211880f088211ec40282e50e260b443cd915d081a2214199908693e307642c38b7a93bb277408b89d713df161c4f549dd822e161c4ee811703b2078491b80ef1a5e14545398a5f14ea1c5c12b82ed0c4a09ba4eec11713ba161c2ad89eb83b2078453049dd822e108c40c84430b0e156c0e78e7108d205ec1df882183b2078441047f18c4a37b43f849d79a5e045a440c3cd070d2146168904b21491dd63579116854b0f0c04b42a385460a946fa46c38d861dd21aac3e106a917063c88880804b1a1401242eb85d604542e046ad97261ab2337c41913ad0d7e212835e81470bb405141af8bb206ba0ffc66f03fd1cae405872a8deb10ec37a47cb89de214237ac17d24551b4e1e892ac8caf136c6094585896e364a2afc42f0b090cfe21687050fd9045e0f18116860b202c2e184290fd207bc30187e70dfa07d4369833c822f045c0f081d90cad045e738855f060a15342aa833f0a2a2e4456a81170dea1f2c254905c867f041429891911fca10044f784a9067e45244f585450fd614443b089dc93df07645ae49eba322041425491490a8a1d9c28889dd829a024c10447e9885207bc3f4455f860a157c0ec89dd0caf195c56b49dd8aa62b7c2988b668cb7196c5c849c78ebe11fa4d2c4290f2e1f9a4cbc1671885183e375860e8eaf07bc3f3430583c60c1223ec41317b506fe23a81bf019e031407d8736837f11d40df84e5041203ec05743059ce20c1423e81d90a62196e15a8b68837f109c0b781be8c1f0bb43ab430588fa0c14307860d0caf14c45af430583b214c45a785db060911f608b8b9103c22b1456b85db0c1a0c1462b8ae0860b189423e42eb85d6307c1828bc685d70be41758be2815f074420480af20e917061868a9f06022f3a113c3c30cb508362c681c6822f045c28a87cb1721045e08b84a90a2a20944ee8544809f0834029804f038d045e4f58657044e045c0e6810f012e2e441e1c045132d089e32b89eb13e2089c3b4880b1722188423f85c1092e181c29e89c70b79089e4f88657134a145431489ef0786089c75949f18cae07324f7c51507620f0a32bc657031227ac4f78117012e2e3402281c7172127be4d289eb0312145439383c30ec6151c1a789dd8a222e4421790468e4f0ec485787270a910f0e1f589dd013e0f0a4f5c6291c2e073c31489eb0caf042432b8b9093d724d440f49dd93420fac1538f768d5b453c35649a58a2a0c9a124c79f154508de67c89dc846308c47c18f4f04663512118c237049208c221fc43f13490abe157800893bb40e48fb89ea93b71aac4ee47e58e9a40ca3dcc7e51d091eb6248850287371eb43da839a8b771ee42dd42af855e3cf41178f9687370e6c4ed49ed8816057c5de46d18c961b424f5d0392332165a4f4d1451b991ee62b887b8867f12a44124185830a0cfa4f3c1cf03060b224c5c98b1d9e3cfc1178f9e93cb4a0c14d49e39e8a3e9c1178eda845700244f1824504563d8a4f1cfcd045e3d1a4f0d14f108d211604489e089cf0ec467c8845043e365c27349e1907206749308d0893bf16a441249dd9d821cea118c2311a551e2e3c5840c93b7449401449d7866a0594954480189ba13446a447358e6a20021a2c18306891ea60768fa90f521bba4e9cc5f18ba120c62d49cf884a41c24e6d1710215) (ReplayFast.packedGroup 6 0x34bc01a457b8af61e4a2cfc8fd1f010b361f283391d021b2477d86a50c9900d685380d7183a00d462382ff18c60ad4653810523220b3464f81bf0306167c648861d0e11167e5f08b6508361c5c12b82ed0b3e243a166d19102f6329c60e87170c4e1e94935896d212e23bc64c4035a14e035c17f8c63066a0f145f08417056a329c21d87d9183a0bb412b8717226e327c1668c910c3a37545b281b3006a03bc43c42cd97c2095c17687d90dd614c45f08b65110206cc166490f88363372029c053008e08e45d848db87c6225635f83ac8897173c44a43578b9e1d0a06bc0d706ae32d46ea88da81af112c06b88ba88970ab417f80d722e6303c48781d716ae244c1e4844a9247244448cc1050d5b4814356916292270c0c5c48b3d253e2d5a487c9130c3a0bfc48781050ddd243e228890e9227035c1ab81d716ed244621491e890f3143443c490f8a1a04140e5860912ee378a43cd1710e1348148b186ad09622432377c61d0a1a48148b191710962032481e86ef0ae2182237bc87911c90af637b87090579243606490b081af0d5c217890d01ae2fba486c42f01ae0dc4181841306ae32dc21b82ff18e60f244a988af055a4a7c61248df8e1227021ddc2ad16790d5e22982ff24320d5c63d83bb103e331c3cf851f11b50eee46f835788a60bfc90c835717b20eec40f8bfd0f3e22ec28fcdef0a6237343dd91a31fd10eee1ab837111750d5e22982ff2432104c3758303056a4a3c22c88b5105e0d5c0eb83bb251e1164457905116ae2e245b6879f124e1dd43f98b3d0a3e2e021abc2b508a6207c28982ff120e37bc895928d1bde114c90c85311b9a17948d18fe91fba173c1ab48df86e2236e0eb8b869043104c41048bb83ae2caa1abd27d18ed013e217862106ae013a44ac79d077247623d8cb810e730dfc17d8b18827f04fc49a430590161cd418245c38b86202c8b487b10e71202608080268eeb10dc966444b915e112a0a2c1e502890aee20c82bb0f22423a225c95308b20bdc5e643b588960ed45ca8775101121464498850910b0c0c44a484f86120bdc5cf471584ba213a36bc37b0fba41ea12cc50b0e2a1b9c12c86d691032f8405c8b6490ff478433d86c88fe31c5c3f8486d8e2e120c7fe4863895244f45054825a32204148ee834f1e2e2092067c2ef25790316497861b1fca464408282ff080241d40e180cf018a05541049259239e15243b3820287ef153c35e8862844b0f2c4938973117225bc443896d113e1e7c80f83f707ea4924112839090d7153c35e854910c7278481645798aae15e2410c82112452146458847c904321fc23e48118852113a171c7af05c51fc64b7888712da227c48c464f86e247c2130c40504c2411a0e2c42720ca05b432781c48fdb0b5c45747e98f3a189c31191d88cab0ce41be45798caa17b42bc47c9820a052a3e2c5df22c11ef6141829c8cf710b4385867b0fd91bce7fc902309a6357a223c3f1088e0fba1fccfc11b6a14647ea4013920e1bf44c286210b8610bc22586f307f2004a3d5c885113e2202017cfa9005e1ef220fc41f06e2196a3c4cedd11751bce40585c30fd2191c37947398f560af40fa89a48e3f1c7c398cb4702d22dca38fc16502ce313a380c6bf16251bce39286f28cb7029c290865b03c6325232dc0a713e2148605381170c4a196c29081e3191e31742e584770ada3232290c0a70cb6078c0ec852116bd196e05385871a5e277223bc36702fa11da315c77f02ad188e4b6909711dd107e0f180a703b227746978b5e84cb013446d402f81da1c7c6ec8fa908a21e043c49201081a0994852841e80271bcc392802f03ea0d046ba801304c9183e17392528c1b05f43d288ee8c17425447745f1820a0d3a2a9c17d0f46201a296c4831c7d0e4e1e4839285d70bac43143f98b86202c1fc86fd0fd511ee17b8b2c814f078c0534445884a420220fc01b07290d6e18c8c9a83fb05f43d18700814f0784053862903fa0d6c1c6c371056a3ca21adc0a7022e0b8e22887bf235624d4211847b17ce0b441ad41fd83fa029c1b881d90fde196a0fec0a7022e14b43e481fd10d61114697812b0bb6188c8d587bf0e620b8a0fec7c910d6107c22281d90c1a34bc0958a6314ca29cc31185cb02fa0cd42a991ab0f7e18b40c6890d02b6226c0fe89eb071a2972296c0a70a5a15561f28be685c7076430689eb14e629742a982e30c5914b605387c9014e21ac0ec860d022e34bc0958a6314e6188c2e585530c5a243c128831914d90e3621c838c89bf11442128fa901da476c86786ab005214b43c08277221d0b8e1f182e286331e4495842e3922220b4489882f0d7e41e48b3873885c3098422340a783c60b8418c80a703c22b82053c1e109be0b8418c8555156a0c641708427022e12b417185cb0c5217943ce8621211a411c05390810f762b1484c886c8aab0b8418c8117095a153426f42e383c2137c306811705c20c6425685cb1cda18a43ce8555103e2b7c2a987f10e261c5c55282e313d115563ce854d156a0a2c5528ad923b225b484b88ef02f605f40e78449158915366f98ac50a4311242c144df85c22e4418cc2e10632161c26f438d879a0e3226fc1e103b229d218cc587063111de3d2862a877f04242be431985c2045c221831908ee108c0ec81e109be15342a98a6914e6429c40c90050f7e))) (q (q (ReplayFast.packedGroup 6 0x446692819f1c45014e01a877f01ae10b490c805302221c14191872b240218ec524860302e604fc1f7815703a606bc204829b018e08240af84e4835f4a8c0d7825d0411074e3dd85e506ae07bc63b91331fb506be0af80fb03a5055e34d90e121d20a5a09fc1732102097409f815682e7034484f415784ba1124301857d13da03fc0e9413f88921a6c14c80d10afa0cf2088c053243200d43bf82bb02220fbc09f838f06c207bc7a783b11b2e087c85d807f0b7a00446a28b0f0f7104fe06b803524061ea426f85e506ae3de2088c0d700a600d4901877f085a0ce42249125022204fc738878f243206bc2f2835702ae3f740b3836f1cb5055e64c8157197d04fe029803501ae480c19c842d0892420412e82bb24321dfc3f3827b04fe3e0c1be8173027e0e8c384413f8892278c9099217008e04fa0b9c9771761014e01a80d700a61c140b987950f2e097a0f7c7bb24fa17941ab8fda82e700d43bf921901ae014c40581f703de0e3c1f783230e0a10b41ff820102e60de4203840b06760a6c07d80c703a6165c1af847105463cec177897682e7035c01a80530efe48640fb81ef07de1c1419183ff04020e3c216817321c2007410f81cf08120a6c1af8e79032a073409e8d1c83df035c01a842d06721124840912504ba0dec0f7839b040215942be8b950d660eca1cdc0d7089200d42168339224a0dec0f787970f2a420412e880b06461c143bf829901a215f419e83b70c7a0ef41cd908923521dc21dbc6a90d5e1dc219ec33906de05cc5ca833d07650dee216908104ba112419c83230e0a1dfc19f860306f608042be81d301fe27b41b583b707650dee14c848701a2452a029d219006a1dfc15d881f00a60bfc1f7890b1e760d860fb838f06bf084488d81d7176104fe2be83bc80a7207c09f82ff12160fbc8d58e17006a1dfc06b835f0fbe21fc029827706c1014e36b90e100a6011c1dd435f903e46ac70b80d7006a0d7c100827725460cec07d893486bf207c70b80350efe035c216918506ee0dec0b9804701a20d7c3f1887f00a60eee11c8976877343848c841f783ee30721c7c99d18c50e0e3558028867b007407c42bb8576213c61a82ef17850aee60e8ca505e62ec206bcd2f01ad06be5c38b3d17122c649658b8081af429c17f82bb067a035c01a8323020a06bc0a5434f9e361ef219ec2bb188e0bfc06b8b6502ca318c1e283eb056a207c0058e3885770aec06b891284bf0c8c082825f071e1dc4182c6a70a910aee01a82ff05761dfc0fb83eb07aa104400592951c72202c0eb899d16fa2e2419a835505ae224215dc0d705fe0f541f5800b252a38e440f890b1c3a075c88d899c83ef075c59e41b3924e0bcc3f841af81622d946318c9918760aec62340f781b2402a06bc77f006b00d407b8d7701ae2f840eb8dd51655035e01a81af085203dc92b878f0c3a1c0c6bb80d7036648640fb8c9918c6176421d879f242a25544ab905104a21fd42f685f30b02120447241f7835e03dc01a8d770366486406b842924ae1e3c6ea81d716ae2df42ec921512be22e423e83ba8367035c3ec8035035e10a407b92570f1e1c0c30e8d77060a32646ea8e7116ca327c0d9841b02ce184c313907303ee23d4284885d07d214da182c0d7006a06bc21480f724ae1e3c6ea8e7102af075c21b8b810f3a173c41583e10771035e01a80f71aee06bc2148a25194e375406b40f7806a156c07b8be1035e00d40178bfd02ae2f640eb8b2b037e2fe492d8bf482af03dc5f0803502ae22ea17dc6270c1903de01a855b01ee00d40d7802f194e324417f8c63243210ec3cf82a3037e2d9420d82fb241e23f217dc1af037e2d9430a888110aa216442b905111ba20b43fa87f30bea1c4c08291490a8e0d3c2a48c870a1e12bc2ee86430fae1b9429284cd0a4d0a8e653925d18c500be40585c3005d03de17d9219054606bc07b841308520c140eb899d055a2df43cf8b3d0bb2095c174847d115e22cc1c4882d0e2604143ea834f10f90c1690c87ef0a6247b428f42fb867a0a8e0d780f7006a0bec15180d7005f10a407683050e4a00ba151c1b506e20a8a17dc1af006a055c2e180d681ef00d440581d705460cf490c841305f626741c182ad167a095c174847d115e03dc1c44383806a202c0eb82a308261ec217dd219006a202c20981af037e1eec8f685e507060bec1f785d31fb50e0e2f2837f0e860fbc7ed433d83ae104c01a81571ce22e041f08738854706bc01a8cb71712188431581bf1b9a071463e87bb198649f465f85e509c205b42e7817d07063a8465891cf0102140207bc2a10e2606bc01a8105229238242a380f70a920d3c5b687270a1e12bc32185dd03ea07bc3b6833d0b4e0a8a2c6c58d1b99225e469894b0f250aee19a82ba8deb45c406441af806a156c4c381af11762f820d7c987035e244c62341af8dea0bfc4c38b6518c60cd41e280351932275c15d8897016222044708c91035e1c0c4e246f5930e0bfc453460b8c4e1bd43d2817d0c15229e4ce921907d6229a3f6c4170fda11f2453c3350866105c00581d7252a2df46678cd106aa22444538257077526760eb8b56930f373475e9145232125de0eb8b189227075c5a548fd96ca220430a81b88e1304140e540d783ae2e22009c80b002500d606b80351a5e3292326c6a51e41167e3cf859e806b) (ReplayFast.packedGroup 6 0x31522e5c0071539170e0038bee8b77001c5f045b9800e2ec22ccc0071655165e0038b648b03001c5c4457d800e2db22b3c00716ed15960038b4a8ac3001c538455b800e2c622acc007150d153600385668a8f001c2b04539800e2cf2293c007183914860038cb48a3f001c5c34515800e32f2284c007194d14060038b0489bf001c6584497800e2b92243c00717d11206368896688f70204039850288ef38f472884bb1c8d11ce00581850bcd11c6052813d252511b63cf86bd259110fe8c8810513be18da210c8250c65107e2ef913e87bb21cc6f8840111d20b22179c3dd079a2b12136c2f305de2b7a135c2e5248e09ac1368d8a881714f418843ff806e19b432b43e98c3641921ebc413187a301462c82e914550eee06c904c876f001c8af803486fb0df4594439b971e2fb2081c5b9092d0246048810307361bcc26790008737136c4cd433b800e311c3c88c98862b001c5f090d9188d0b7e16f800721cd0bb60038be124de2b7216fc00715ba2a741748aae85b31da44f242d78f120cea112c2f704490aee17487748567001c57b41f7800e32620f7c00718a1078e0e681cf080243520f0c3c705ad0766003864e81bb1e7406e4117800e0aca051c007106e2614653400783c607640f080a3022e0f5c051800714ce07dc2ed8b63057639c45a18b4f05da1d52003c007022f35dc20f40079b9a05842178ebd0736189416f8007127e197432d85cb01c2495c15d8a930f1e2ad43ce83db082e031e239895512ae414444989050fe9001e217839b000e031c09581171ce2495c0f78ac4818f0e6c2a6800681470f5c1db80a31a5e429c5398a61000e17a438b896f110e031c5328df30256145491b80ef05b1031e5398a610bd225ac1288007018e432473883150255028e1eb83b716ce299c20f82bb16860bfc5a78df316c60ab459985e912de221c1dd8b23014603bc05343b78b0e0e6c15d8ab507d204ac73883b687d30e6c15d854d15690f5e0f083e905be29d41eb8ae087d30b7c1cd8d2f16d10c5653689b32561096e12d831525350ede16f8629158a207c6f781ef8bb607ba066c3b701990afe1ed844a819b0afc928915501990f5e432865a814f0edc05342df856a0dc416f8b90879f0f3c57c830117ed0f3e186830315310eee07b841e85bf005c20f426385be098a1dbc61d24ce040628681010de90ed67338e65046a39ca1d9c2e3132d0e8e3ce87a318cd0b8e0b2816916c107de20f82e303ee34bc0ec81e3083e37545b48df313e907de0fb841e87370aec4c3438f81862022168c7a505a10df62e2872e84df173c137421f8fde087a1a7c457069d0dee1eb87ec86f3189c23b433b88220cea0a0c43902810dce3138dde820716fc08143658bb632b2080c1011ae1031e1a380068187031c38a40c1885a1e12001c0c3000603021b0cd7710321a1c249435f9f6e3f642bf8e2e867b1bac442433b8866344a176c79116c10396072894085c744c400342df8f3a1e8c5ad42d994e6297c5308a6505da10e48ae41ef8f1e1d5202bc1ef00ad0b464768366859b1e7c3eb42bb868e429c00342b78c8e192446f42a98a1a2732151c9e313b23dbc4f1429b8986406214bc97b24e50a56024836484bf102c202927684bb16ec2db4179883a10fa0a0c25705ce24da013c0a5004d044621481790ead03f607e8544814f1874377887880af2c741818b3e800f078c0038057014e34bc60040a7822234bc05341119a5e044202bc057000e27ba053c0a7182d04460a081d91665015e00381e303c22a92003c007056a015a003c0571a5e001c0f1865b00ae37540ec8b4281f346043224057800e015c07c800703c6078455a841f084223a436640f9800e015c00381e301f2078456188650a4103e60f08ab480af07640f08a62800f015c15a805704ba097c49a810908a21efc8d585152512107431481e10bb6076414a8a5d07c6001c1f28095076a0b342f280f9176d001e52e91ab126a242c8a68bc514ca001c10885e502210a5622892a5083d09ee1e7884884df05f43d1859884bf015c171825d80ae0dc45c8421f8f3a251a06ec7a315a5015e02b8d2f0cb618a410f405783b2078c02b825f01ba097212fc057083e18746bb84430c4a09bc0f08a730bb617a44b78971110e238c12f855914d214340e8907701de0b2405184912446297a137c05701bb219420f40578c52107c1378ae116d20b7c40f80dd065a0bac02b895c84df2e44314841f0bb609bc2f2862905be038440f832d05d63e92137c629083e187428a827b05be09bc488427f87a2485213dc515083e0b7c175805684df0bac3128adf15261c5c12b826f01de1ab212fc62d03c2432212ec1e114e9087e30e8429020a033449141f7820a498a0f7c2e908f5037630e870f1221033630e846d24ad015e16f832d1c3218a423a853301ba0b242ed85eb1c2e207c2cb90bd019a015a06ec1170c520b2489385eb0bb63e9419692050ec2187c28682c9216203742a2417388a203b47d4893502e646aa0e9c33508724abc29c41af8892256a048c103012105ce16882b68207040c40086f28207132c26b84d91a99035e6af8f39098a354a048c3731ab9014e0498091004d00d601a842d01ae014c12d83170552040c22690d1052a0b6483680d103ca01fc27140539a5e014a0abc2fb053e49aa09fcf2d2321)) (q (ReplayFast.packedGroup 6 0x120608282b523220bfc0a3917520ce13cc2a491cd0362394c6c085191c85055e6468c5d192a055c647443596f62dd45b9815716a510868e98034878f267c1e384cf096e355a1e3cd4d09863fba1d1c84b092a418c6bc406580ca2542174cb6701022e0a156c2ad19260ba41568c930b0e0dce0ea8b7885d334bc06742ad855a077c06742ad855a0ad465c42ad86e60ab417f8c74855b0f2429082ad184e08545f882e908261dd42988cb286e7075c5bc42bb86e620aa040c11503ae020214fc3d702d22dfa040c0cf05fe02020e2c29f19cd020606781c501022d645bf83c9019e0ad41568215185a33045fb84130575074e66981d2838b1454040c03505fe0ab41d1858b16b20f2415a8b8b186e186c10a8dd517fe138442889d707ae071407f81cd01020f1c2a2854908f6143c6d443a38b8e1e74244822302f61c745ac40cf8c8a2be416e856d07462c1c0678a73085e1cb456885c506f1033e16e83a3160e189c322858b1bd62b7c21b8af9082a1e74415896d212e23bc0bd81cf089a2ac40678a88874719144068c5714e60b742c58deb07450b7632282dd16122b7a16ec12b1ce22b44322861915f2114c2ec81d714e6263475e8371211a2c1c3cf82dd0412266405482eb065a465c30485b11f450b763228619025639c40eb8a731b9a42341b88ebd07c2114c0e6890314160b242708ae720d621cc0b685730a7a0fac2de848105b90e8e0eb8ade873739c4095433d8c32431210fcfab19c23e9a0d8c21f0746328a042c2b5067a06c417f8035014e021421a919102f60e6c635882b0f3a189c4b6909711de31a21cdc035010a06c431180a6867b00d430c91910306082c04281b105fe0cf4053420b9d7a082a19ec623067906c60428035036208541cd41b1810a06c41cdc1d716e106c66ea8bed05fe31c40428035014e0e6c2108b71211a02c40d8442199560bfc6388085006a029c05c81b187962082042c2ff006a34bc0538c8b0e2e10f48c8817b055a1cf421081830312021430b89191219021601a8d2f232205ec64580a7087a1c5c2108c830a622d740b381890306041462d892719022d744b5896d10f6214c4878bdd0c32079431981470b7e43ec04281b08843316c642842102ae49ac2df896d212e20b46f9837919ce15bc87d86d3075a0b4433587fb06cf25343c9433d83ae2d42139c3d108d9029e6978057855a015c05382b5185e3064615827305fe302a139c43707920d9c4b988b903ae254c1398b38814f015c15680a7183109ce10a8bc8814f015c156853103ae2ce202bc057067a0ad41398599014d0fde21f8638814f46440828e71055a1cf430c8cdb014e282c31981d70b5616a45a08b31166e2cd42a4879f07ed166602b833d056a14c4139c2ad0eb2075c59d861b042a2f2c18184130b32254c45788b105fe04148c88dd5113621ec606907502f6308c05886eb04e60ff446b83908b330f241ea8c0d1026300a19ec2b500ae0cf42c582ad0e7a3f9408291910802166461486170a1a1ab434b8d78867b162c02b82ad0e7a16641e381d716820cf410a8329137516662e3856d06f2162c15682ff232219c40bd8488878f18641bec5e70c650cf61568b410c32373410a908d038a05845e880b1067a301a02bc2ff23220ab460486190bb2336c4068c210446306c319919700ae143460b4057855a1764610822318361e7c0828056844715b41bc40578e7a177c2d585a910d63052016c59906fa00b48ea8b22805b1c0c31a8b2d04460f54208802d165e10dc1568b1d00ae08941bf83c68c6b0df431a85988c4710ec112437d8c4616641be8704878f2c847388b2886fb088c59386230b7e00b4597859906fa39c42ef8b21164a0f1c2368715163a2c8c156870286fb2c9c0168b2f1652189c111859906fa37ac5914223a14e2c74311802d165e0d745918437163e16642148817165a089459084491ce2420411190a503a11c1640b8b2c8c47166430c86370b311226313862311110d762cc8b1f06ba00b45978b290c4e4adc0bd879d0e0a2c840bc881d165a12240168b2f10ce1c22382cb1f06ba00b45978b290f3a189c95b817b06ce12264b6909711de2c9a1aecb270e0a2c942cc8e711642107422192370e2a455c2348ee317720d74244840c8e2b175c0168b2f0b32207459683d108da1c268538b1c8e0b26ac2cc402d8b3200b459182b50e07077c52f4373853e0dca37ac1d50de7161c2ad46e1a14e1b8220dc41b106209ca370cd2f0b0e43b220bc617132641321a9c61711c90b9e35e896284e3105c12b82e703f20d4c13846db845a21ba328cebb046634522e9c6c921fa4432297c4cf0a5d0ef623f842f0e364232111c429210211242f786190cb2194436d86e10f6e42ac30486970aee0ef400e822287af174c1eb8b0918910f5e3798c530ba6075c0ef8b4d1582263421783710efe1cb41eb8bd48de7075c0ef8b4d0a622b02003c007252900d600380348ddf001c4c846cd800e477a34dc00717751a1e00391f084eb001c13a465b800e42fa32bc0072431049e00381268c9f001c5674649800e2aba2b1c0070ac519160038b028c7b001c56e463b800e2bba2b5c0070ad515a600385688c5b001c5ab462b800e31b2314c00718c518960038b808c3b001c64f460d800e321a301c007194917a60038abe8bb7001c62345d3800e) (q (ReplayFast.packedGroup 6 0x40e44d69149250e271c0ba405b86ca17ac00b81bd09c2188421781110b0e1a1c32b80af00b6040c23f833f1a521bc43af876903e20fac224917b2072062c8529101068212bc0fa41f19fb23de428a833b0602121a081c3650bd6005c2c38657022204540578e6b020639c49438fdb03e20624113808b054a34fa113c4df0f3e18aa0f8c0170b0e195c0888115208a097411383b11a7e1744045862a820702bc00b85871345016e1b285eb002e188408885870d0e195c0578def1fba241c735805b07d61bf42af818b020506f600b8533002e161c30f8111070a15c41b8850d0d0e05ac16990c282d71bfc4e481f0819b17643c883db08761e7c13f8af112ae17b431f4017822206f40b58567019a02bc2b281151e52429c7388017056107be0b381ee816b02d405b802c82d705ac1068e710556044c1aa90db02210d560888275101e0ac622181d5043a43c410081cf0a3e10e43cf817b124e44d440342ab82d6044491b89350d0d0a3e38b859e82d70444057816b03aa1592106c0af0aca06f60ea811082d704440ea816b0b2e108c40c81bd064223ea0dece71022200b405b8513022a03a4057862d0dc2206415084230de6139c0cdc28f042207e46c3416b83be04420a0c1052322148c0a54111815e00d42f481110ac205ac0a0880f1032140406782b30bb21e440cd897312be23d413f85c10c9e17cc8bd88670c9105ae01a81111e51050605781171ee200d408885611aee18ec30a85010fb202bc2f483db02ca106400582b30bb21e440a08edf0c9210f40cd897311ea05ac2f98e710c9e1b3419a866f0ff217ec448889b0555066e419866f1ce2193a0a0c035056617646bb863b092e17ac1b0852c822300d42c3863d06e2140421b80af0bd20f54088817b0316193c36683350722227444983550565044601a85870c7a0dc428080af0bd210441ea90450c9239c4298864f12b207843c7889112aa48540d183c0815f02bc1c68035022202bc93d87ae822302bc9448141015e06f4084810f056204440cd8475131208320cdc48903ae1582088c80f03361cd408842b1815e12044078274837b24d4057419b901e1c2c3d44141856a02be01a8347015e110c2c3819b246e429c73881cf01de05ec100821d21e206f437a81d506ba1e7c0a041bd815e161c0cd90a721e239c410e81bd0de908760ea862c837b066c0578e71214e110c273923713ce073c0bd80ef0b0e080422181bc840307542c041bd87c60844178841d0f3e06cc1c388a1110e0ac412a90d1037a0c848a041bd84023d0c8de821c833702bc2218501246e429c73881cf01de1924327817b0d9a0e242e581bd200a066a1c4c55902831eac0a041bd8642066e2ac81b3019d02be85386570a7a166428086490c7a3ca4738847502de20d432785290592082416f85cb0a2202bc209825708fa06f44578609071216bc0cd45998a7a436c23a816f0a520b241048511015e06f430485af1bc515b62ec82b28a7b14f46e690da8a7b18f40eb8dcd0ac114c631e86490c9e14042e5837b0bd1148632d863d0c920bbc2ac45158a2a3ed47db84d71f71145628a8fcb099a3f5a28ac4d109963f32263cad515ae2b845528ad90a9e21b2244c489006a18f2244c37121b5120641a90da828b030c08280d51fca46442048183031208248de8144886b03543e4442580160fc4718422d884a3d741168f04884b091c11d8eb488431b7429b43f787ce13046b443d380ba36541e9400d801200349598d2287cf035c14d84d7097e355a14dc4db09b20a6a06bc0d71e721374263901087a7130c2b143c787c21c321bac4250ca90c8e7188ceb1c5638cc709873f04a50c7e5059234862f13dc3674019878e267c4138018853b169c2758f0a8457179c04d84b11c12378c4ed89ac828f33b467884cd19e5050e1f381b081b33eec7e785191b61035618f83170646108406a8035042a051c8c882ff229a0364115828502863f94200840712a2041415a90e107de0dd429e8481053a0f4a115c2b505fe14c4389843503ae055a0a3c035042a0354082919105fe1084061831f0b5206240c1820907ee458c0f283ef0a42051c28a804700921b5c0eb873081b3041406c9163240a051c03b84f31e2d035606a8fe50802101c18b82ff2322254408282b50842030c191831f07de00d410a83e10456050c068828504121eec0eb82631fd20a761f7862f053a08e424043f98f760fe2240c7bb07c20fbc8708375131e0fe61f38e36853b45e433d85d284570c7c19182b5006a0bfc06a83e1042a0fbc7f284090802101c18b919112a2041421080c3028e419c1fc84810b5208244ea8515008e0124367829d06ea1f744c7873304560774766854f06a20f5a240c7bb09120f9e0eb826281ab3f94200840705fe464415a80c3063e120406a814301a20a14870820906ea0f9c29ec7bb036226846a1819f1c6d0dd61f78374890314842404531820a46440a3854909e645d2290c10523220bfc21080c3063e082401a82150bbe0fdc28a83ef028e442417180490dae26fa28ac421232216ac06182091fca102420082ff020a0c8c18f85df07ee1b3c1f781472212012414e86d70fba268471b8e350f8238c2240c105056a464417f842106460c5c18f914d028e45d483384f30a9247340d883ef09123cb40d0848089133f4c6d985191f7d) (ReplayFast.packedGroup 6 0x77c563405b8c3220d4138872910b606ec29f805a85ab239406f83a285631d4481f407f80fe471c376880312a10aae2c3811682ff05fc09a81371f3505fe69a813b1ac905ce211924c817302e428041179e5202ce059811708464952059c117088640142b0817f0bd2106408b86e10642119423085cb02e6156428081f9017225ac43d860f1aee02ca144c73d005505fe20e844302fe11a440c81168173476405c4251802e1eea0bfc1170e7a0f9401541178ac205fc08b880f1f520acc0b382511e6e2f9c407829b06d612642ac8943244e1afc798846b1add0946407829b0ab2250c35f8e5e822f05fc407811682ff0acc155864f0a02074c14d817f12d6219c370417f8ac2059c309825102fe17a418c839a82ff1584309817f0f1e41cc05c417f87ca0ce42118fb324ee0ddc79b90e121a60a24359801704d605fa155c0b90536140421d83d1112a1562152c61b0382070c8db807122a9095e31682110a71066e108819a841b156c1788538821b18b43cf858081470454106404f9e5e093468b402b853600ac02780351e5200d431e864f08660f2431085d50a02074c05186cd021a22243c78973067e22e42e5841308b1028e01a863d01461e3c2ea80350c9e10cc1e486cd006a1754280810d03a7189c05c410d806a15b457840a385ca00d421786211bde11fc19f92570ebe17dc16f404f80560a6c12b82ab009e077c31482a50146188419f878f0cae00d4293844b053d013e14d81df0c521754284804f0bb607dc2ec8dcd1d7a1e7c0b6801705921eec2f28e06809f0d1c0278629078a17542dd842f006a0fac0e98527062a16e46ee8089021a478c68641d38c5214243cf834707d60f143ec8017095a1eec0be81d2855700ac86d42a583be07dc2ec8ebd006a175449f8509044612b212bc02b21b6095c14d8d290baa373432b91a303be07dc28486290f3e176400b87bb0bca3f6a138c3630399095e0778935002e00d425681df0246142431487a50f760d5c2f28fa2841b02d405985c283370bec84a919281ff03fc8c5402b85362064015829a8173005c09540b78b0e00b2017c5870ac900ae6bb8423006a0c6c015802f016e193c32485cb0b0e17a40598561066a0f140b282710ab102de017802b08460c6c6bb803503aa161c10e85650a7200b40748567016e1bcc348819a805f00ac05c81d5068e108c18d8d77006a161c017821d0a7200b407485810ace02dc3cf86f30d22084410687bb1b4102e6211831b1aee00d4327863b0c920acc2c38443005618442b080e922ae11a42e5816701720b94348855904ae106c10886e51af60dbc775429b806a0a6a14fc01709590a6e06781d503be147c2c3860284ef37cc31440d781ae0f9c14d83f71aa909ce0ca8cf484d7192c5aa42378d6e3b42083c1070295089e30c803483eb09ac93641bd8c2e0e12059c0b30c7602e42b040b3816e02cc2b340cd807a1464267812d1ded025e2a4805b80b611242288443089a100400b858b020a07244318097019a44f42a181c30c0e16f45d4913d038616fc08281f522be06f20fac8750da2124c0fa915f05b907d636584c703ae299453a846d14c107ce0cf81951c19078667b818f1a0d04265a7879f16d1033602d81c92201025e00b805b0802025c02681a500aa011c43181c9020a112422884430a86181c0f985bc812f016c20380cd012e0422066c54b0a221cda04bc05b08921144221844d0862005c43a8105021e072416488630ae6025c2db85bd0b7e1ecc3cd86d103ea11d44d080cd0032457c4b340cd819a077c55b8ae315d22a9c56384110daa07844aa40cd9906322c62d8c3f019a1e442f98af083eb016c0e482c90ae616f42288449002e043c43188750f66041404b844303e71b445d491c90031062656c818383ae29b2084c10913860b22081c3b305c62d0a02dc05b002e21d47388fe5214e10142018b09085210bc951915f05d60cb4081416387ae059414f405b839e06240c1818b00b6005c43a8549227a412c0828109022642940f9886303ea089c04f823704e609dc00c8f1b02c6124a13bc2a504ee235458881d514fd0a962338ba884e7005c40d83ee844f45e443a87a70a92041408481f30226429404f86cf136e1da41f78227175233bc0d0819f1a7234f425b8d3a837b077c0ea81bd16ce2da41398b4e84bb0be41868c18844f25d44d741f58c6e005a0f9c61b13a2411a0bac7c11ac5016e853801722be218c7f2805b2102413c2278b090b162ea40ba86cb07c20f440f8c1d5169d05d60ba82dd03aa077c5b341758bba05d40ef81bd03aa2da42368b4e837b0754599417582ea2a940eb8a6082eb17740ba8ae108da2b120bac5dd015e11b4088c1d714c902be0eb8a7480b7103443a80af00b5040e074800b13420fac7128da5136202d438f405b802e186473881cf22be060c02d82d50c96196434740af815e005c8278b0910ea20dc0e7818b0732016c4d083eb0f16192c2da85df069e1b1c7f28ba90016284408189b1019e38c43a28e32820715742a88372815f194c0e7805b83160d1200bc05b06e2005a02dc0170b0e02bc08183f100b5040e00b80af06c5016e08880170b0e1a1c02d8edf095206f42708657022a040c28181f30a423ddc09b8d2c8207040c0888017022a0f0c5d541038222005c2c3868700b612a4310842f015e))))) (q (q (q (ReplayFast.packedGroup 6 0x88e266869e843b00dc297421b886e0aea0f7c2f104d9015e02b803483cb16c44b241dd867a045a0ddc811022d06e6117888a8337132c04041859eee3df43a58f7a81ab0ca406a832e82ef175c040416385ea2d9a0afc3cd0335022e045808082af44ec18f41458d4e03de20584b281eb0c1c18582f1183d034600a801d0135030e35a86a9003103068ea8034812302442838080800b035400280d10f91029e2a78080800b001421a40538a363e82002c10501aa00d421680a71302001467280f4800b03540a68035044e18cc060842d014e1fac406898104c220dc3ca8797000a282c1ef847922ea08aa002c035085a260406a8a4901ee053411386330fd6203458480c3042a20dc2f3805309e6378c2a4815f0e26479c0bd82ff03a20fbc0d98431000a075c0a28b1b162a0aec58b4005836200140ab414583ae0ba413183091f01030613880c1044e00d40538261042a0e3c391813d02b245c40dd81770a1e002c00c86a50c85030601a821501aa089c01a81450299029e01a8215044e029c0608271028b282c79b91fe81a71b3c00c40c181aa080a053c035044e18dc14980c104c205140dc8105014e1f7401a82930e162c2410a8837044e061404081630c66179c239827f07d6268429d81dd03de0d440694185814e00743ee8035101a0a041498b09042a089c06a842d141618cc0a6821b09fa0fc440286f9030a0b8c7128e2d0ea238c20dcc0d5071e07940a6807309c9058e42383050d8d029e01a80f716121c2c40687dd02c60a041498215044e0354216801d014e086c37c837d030b00d440680f71612085411380d50c660bfc1f589a107f2080c23884fd221a471c010898e814f06141f589a114160204053871f0a9e3f447da81d70afe2d22053ce2505ee029a0b1c2151882312c0818c430bb2058c62281b9030a0fac4d08e2906be120c2ef80808373030c0f2821d1c1212c4040884703dd058e2e7822305fe30e20a2c035044e18dc07b8145006a20dc156829301622c2410a827701820f5c0b181b881831f7401a8b0901aa0dd41f780c084ef00d4406827703ca0e3c0a280d505020a4c38582611612030c10a8837044e10b410e8e0909620204423801903de01cc0b186330456111c060427781ee051401a8837055a0a4c0588b0901860854113842d04ee1f746d383d702c60aac50581b985d2185420c81b910ae23c40eb835b1941086e3c6929904360ebc3dd42ab85560df20a3c081028e24a467742ab820a1cda13fc3df0a92197c1a1427799b600d20a2c14504e3035409fc2ff027e080a0a2c035042a0514005426181ee0984385849a84c310b401a80f7225e260210ec0530f89045e01a811684031a0c88240018a8e1bbc47380011e45072e40c9201000e002c2f28e6b2486396206ec0dd025506ce1f183c6811b023404040d78a0a035c04041878b0218b4168862482f3176c30e82770a1105ce06c8dad0a2e36ba00cc5030032020208bc013022e00ac39e817303b2436a0b9c02b0e7a09d42c3880f043a080485390f103661bd208bc3390852045c15082e102e6061c2c686e11e5105ce08b906f0852420400983e521b618846e681d9116e098208bc4490672004c08b83e521b637341b783bc822f10a484082550892004c7388117002a004475e8f2921e215540fd817902e6080417281db0536189c82b80ef1262072a08bc44903a20efc0e740b989060202009c117055618f413f8501086e195c009878f04e2005c32e40138172045c00984272102112413f82ab067225646f7881f24ae188413083bc83a716742f9859a8173193c015827f05561cf431e83c90a02074c21d81170f3e207c6f782b30f1e176457840138026045c1b1871d0055004e155863d0bd209fc2808437002621a42ac401384fe14040e982ab0c7a10dc00988af20a21fdc05c87130c92005c8228113137a0ea43b5427f86e2045a138c6270f3a173c5784013a14e172c3248013022e0aac31e85e907aa11f44579051053602e41b885008173074c43340138e7a0aac31e85e9022e0f54324847d115e414401580130171031e1ed85cf0f3a189c0634225887609fa040c271010208945d4408184e20204306811522be0c02138cb09044a0b7c0ea8d2f092d08962c380810c1a0cec040822504e2161c8af8c8884e30204138422581020894138c5870c190896112892f0e7a0204406842f1036322c64081a501622634180857918290896497881b010232043758bdd042a1b9423f878f101a322c4c6904f0892305487d844b00b612b2105c70f085a0b548584085865e19941984081810a020422983711751021615a80818102075c16f4081867e263419f861b044a3f948c88085018a29dc0aa8081041632ba112c22506362ba2112c33f086e10bc8af872d04e20bec2c581df154e089416e42fb867e10bc3968271086e114c256882b12da425c0ef82fb15c50cfe01a81df092d09fe1e8879f04fe2bc44ab85ed24650cee89c861b067614341ee845a8677143451a845a8637077c2c38c8a863310bc39643019912021456a4147828e0c0471e84db1c810c0626a84cf1ca107be1808476800f001c0f7856486030c0472484b71c810c0626084cd1c750b7e2be82df16122ea216fc57d010a457c5b7427184e218ac042915f18dd09c6563827118b6161c0ea8b5084e3) (ReplayFast.packedGroup 6 0x34f2047c1231bed01ae6db8dc306023702030c02d05fa156a02ecb6705f22cca01fc7a30f3a31fa010c03f1a1600840d58ece806300c4194403f80423b3c030806b00ba00fc27d8ed100423b3c3e687c71dae1dec76c406b80423b3c0d68ec6807f0084767805d007e13d476887cd1dae1f1c76c87d31d8e0da473381931c2201dc90380c1244d00fe764803f001201740108ecf1d9613fc047831f1192426c0358ed70f86121476c8edb0c9a3b4a035cecb0042017427f808f007e00240358ed5063e232c4638ec9013a1d0476d87dd1da50276004805d06360d0428c8361125501ae765802100ba13fc0478ec9007e002476788eb1da601ac76b87d10f8612147638ed9117a46848798eaf00de0cba035c02100ba01ac27f408f80423b3c34e86990d423b6476a8eaf23423b1c3e88ed700d748ec76d40618346384202ec0211d9e017476582ab0011017600480211d9e066c1308ec912723b4201fc0210b9e3b3a018d10b068100860628ed100421afc0a48d0b02a20314768800900421d2c769803f00323c946c480311d96018c3498324807f00240a48d0b024a031401081f302a2177c2758541033e06547088e6708f625a2010c1491a1600840a88009018a3b4401f8ddb0242017434d8ecb09d63b24336803700d6342c0a880c51da23abc41c8695011e02741a3403f807e0184765403f818a3b440a4803f107202f401090df2172342c0a8800900c60ca41a488ca80c30524062803f1072342c0358020807f0524685802100c23abc01f8ecb00d721dc0ca8e66807f04b46c480611d5e05246858009018a3b4424e806300323c947698669007e01aa096c0611d5e0524685800902a20314768812d04463b242758ecb1b1a01ae05e8ed480c30524685800902a20314768869500c2089c6c4812d006212840478ec9107645dc27588c7124a3b2c1a183471b1a146c33589171daa3b4c76b8ed90db201aa113c1491a1601840628ed10d2a054400482271d9613ac764866d006e0d1c49291770641089e0a480c51a160184768869502a2127400c8f251da619a41a38823123d05260628ed102a213cc7658693024a177c05084f91d9200244bd8d890a323b8445e90f306be02f4113402182a204942ef8009018a3b440a484f909e602847648ecb06ae00844bd80bd1b121adc28c800086af03147688151029213cc76584f91d9204942ef80a11d8e00244bd8d89007a16143e7921082933b1c0d48d0a824b0494765815109e6342c0ca8e670b521792092c1491d920024062849d00320494050835706c325ec6c44357818a3b4428c8357017a0d7e35b800086af03147688ee1117a43cc3498151044f3abc0378328824b0524062849d00323b2400482271bb600d40928012844f05442c580c51da21a4c4bd8d891dc222f4879831e8293054427c8d0b029206a4763414982a213e468584eb1d96018c0628ed10d2617942c5832f11a246041138149018a02f47578839109a0e0408b83ec8293342c0048ddb0242004c34d81490e963c94769422782a213e468584eb1d96018c0628ed10d26162c19788cb118e002435b829b0ee20d04792812d1b1105460628ed102a2342c131800882a30314768800905c20acc7648ecb22fa054476b87c11db103161138d0b09fa0314765800904e225f47644227844e0022192c32911a220fc190c137011d089e1138d89025a031476582bb09ee3b2428c8321064a1b243468f0d068b442c1a24325818a3b2c15d82271b1204b427b8ec90a3200dc333833d064a23021a4c8c701120d02113c0c51d960aec19084f71d9204dc0ca81a9033e399c7638e11093e1c8c7578ddb0d42089c28b8ed30cf2174a192c8c706890c860628ecb057613dc76481370e7a08741908ed30d321d72190c73d05760d048858f0c818b13c40628d0b06420022062c0c500ee13c419281450c5e3b6a192c07709e23da404f432185c61de476440c589e217aa02bc05703be2a5a05bc6b90f421f5a02bc5c300ae0ab4062816480af059402b80b717e60c844579051124e0bfc5eb432187c2170c80f840f034a3af4371862317ad015e229805682cb075c01640b79ba6170a003c325000e457c00940b5869247f478a8898800f35dc003402f82ca02da015c1d5005d001e584832106be161c05a832501d21cf408b802b000e002c73883570bca35fa1afd15f0b0e07542b3435d8dd60d6e05382370eb50d567788328842f085c43888cf06510d463c0838280d71aac035434f9ba6004a157d1ab01da3ea449a81e5225107be11b80ce81eb0abc07a8a7d03de2a9207ac0f505f22e5a157cbb301ea033a114c98b055e09840cd8f571f1608a477a408f896a023a1a3c4b50d810d1625a8562868712d42b54341896a15a219fc4b523190cf625a90f6865f12d42524329896a128a18fc4b521e90c6e25a8546810313a4040430789a60202182c4d501010c06268808085f7154404042f58bba0202178c55d01010b8e267808085c3133404042df89b2020216ec5cd01010b66264808085ab131404042bb89860202159c4c101010aae25f8080852712f4040427f8976020213bc4b9010109c625b808084db1374040426389b60202130c4d7010108de35e808084571dbc16c4001898200020f9cf0f046d07860f981e0844f130c1e941d98b0e07620dcc4c10371)) (q (ReplayFast.packedGroup 6 0x7545b0414f95b207545b0898303ed051622881f703aa413c5b04125814e095c06741238f6a4ad208bc1f3028903d68538aa280cb004c0328b0915ad01960328ab901ea11242268ac902462aa207ac013209e03d2032c01303ae29ac1f4816115d6204c564811715e6263455481490c460192091c11715e6004c311837b019e20dc54b411788a2004c4d380f583ae29aa044c051029d00b607a8013005a2034550402d81122a4c07a80d50256004c0eb802d1ce22a4440b898d019e188c54640f599b6004a06ac0d501122a4a06ac0d5151e03d454880131026059207ac0d5151e0384550925b1531038622881ba81ab004c0b280d501ba0c6454840dd8866154a06ac165113e25b44468371154102265848012810b01bc1aa407380e6066c1808f9680e73e1c1308f8a8057045c015801303be176a015c02b0892160c794402b811200ac0fb85090c52182c14f4071833a0ed2015c28922a6175401540658f1e033c40b81dc802f019419d806501aa0fa407080f5010a01c406a83e902de204c21381a50c36161c00b80dd0196039c84c80730152465a07ac0d5102609aa042c0d5084e06941f4816d0b0e05bc40980850246005c19340e181b206fc09f40858b0e021206ec2a7228645fa06ac98701a9036e106822681ab005c03280cb0d16005c032861b22aa070c88890468197186c0f1408fa2720192039c0731ef206ac6964073835206b4698407180e201cc6f08945038101c60e681cf00e210048f1408d81b2080a032c03500ca02260ef801280cb00d484681170b0e005c176831522ca43bc01040178b0e019401a8013024a077c06d80cb022e0dc400b81af02f1019606a821508561cb407a858701c20224179808f215a032c06d861b03861984228840904b619941f78187050a019404687b31a8a1dbc0fd40658e5a161c1f7913904220bcc30d8a0b04e624bc06e81950ede3a0c0328238830f34b40468a0b030d035610a842b0e5a03d42c3808905e6023c85680cb01b6186c0e1866108a2096c33280d507de34b40d5808d1ef2177c0c3c7bb01ba3e02044c0f5011e077c04490ad0196036c215861b0386198422882150b0e096c332872d01c20fbc0d98d2d050a44e41088d43036208242ef81cd19f61ecc67c8d39030e3472108c7bb1b2e1b442ef91c9047103d604790ad0196036c215861b0386198422880f503be10ac3968587174a2ed43328b97106e03545d983ef03660a3a07ac21508561cb453d90ad0196036c30d81c30cc21144545821100b604aa047c42b0b0e19943968215011e03d453e8a7905ee20dc0674211a4b62a0a07ac42b0e5a161c04790ad0196036c30d81c30cc211443328215042203d456282ef154508464e58ae081eb0854215872d0b0e023c179866501ea19740be82d1042209d207ac21508561cb42c3808f05e60b94856861b0386096c06580db0cca08240e68cf9044203d411983ef04f21e7c3528d428443023c1798aa50466205207ac21508561cb42c3808f05e6199407a822105ca42b406580db0c36070c33084510812101c12d82ef15462acc119827307de09e4118836d045509d692d8aaa84e7186c2c38a0b07de1eec06e8d428467186c0ca808d0466282c168865c81eb10ac39682210b0e085406a81b304e6023c07a8309019d09ce10a90ad0856186c0e1825b01b61cb41358279248a46d41fd426b8b0e0fba12dc97b1bc2073212bc2f105f60ab20a2c1451ffd0946021848c844f3fec80982931ac1089674d81951ac10876406918e80af015c5ef420d841a09c415d8d4e841b3fc41718d58840f403428d8ffe83f7081c0fd82e305c23502103cfb51a7a0c147e641fb9a72098c7dc41f99d320b8c745410d87c204341bf41f383e609c415d8d5083e7356c1718ff4839740ac1718d6c83270b841828d60830f0e2c4e9417385c60b7c801403f807e24f20b8c3cb0f3e3662075c01b229a03aa06cc3b702e1014e06c805302e505c669790a701a905460a8819f031e34120a8c2731c15043620a8413005902ce22b8de5029d018611b82dd0fad00ae17f8f28800f00d47948061000e34bc0098275005611945f340a381de415a015d0a7014600ac316855b04ae0f3400b8186814701840038d2f002609d422f919a80c31104015810d1a5e004c853855b0d22083412b82511e8500ae697855b02a2004c0fd817100c200ac00b8625016616043ce85cf03960a6c46d9237087a044c29c402b8026028c074802a80c3156c185820d00c2414c14d41718026156c0b8830b041a44c414d41718ab6004c04480170c4a05440fd8565016616043ce8171005a07e401082071b3a09ac69a41719aee156c0a881fb0aca0f6400b86250166160414d86bf075a096c21e8538816734bc8a980b282a334bc00381510167203c0594151800e1b8473886250536156c2c0843d11b505262ec8224828b359c1499016827701f40a240c98c2e05340a780790192143495040b38b0e09d4059402fa14e041401781cc826b203430b9169057a1bdc16d412d8e9e0ac2017d205037a44fc5c987fc8057004c015808919be4a040b88d9d1afa26540174125a11a3ca2091c28b09c624fc84c410b82721d3c10e409d8d321d24018408f83660fbc097813b013a36bc4bd808e818b042c0de88750aea11e2060cb6101722d7a04ec1350276) (ReplayFast.packedGroup 6 0x6d40a0803a806b38141708dfa801f00d4007403b80220a6c0214035806a03dc5f58100801f003c10780f701b208a401a810100ee00ec077922f01e1010e47982ac806b03bc01a403b81de03640a680f700d600ec0d1804280d7011c07b91c3020100ee07b803b008e09840cd81ad033206a48708e8a807709840cd80f721c9003e077800f007601ac03a819b04c20aac7ab8f5112fe068c70f407580d63d4c18082771ec63d6c0d1897f1c4101ae0358f53060e348a035c19b05be347a01dc03b0069010e71e83011ca100ee06c8f412395003e07780d9028e00ec7b0814d01a61b3c7fb8fe70012010c0f386b5010624b408a80b900ea21dc727809b1f5e3a5c02282a102a6003c03540b9853e065c74b85b3205100ee0a380ef022a041c170803501ee3d9c0398fe7011e3c7402181791fae08f401d8dc7008a02e40cb90e11d3d05e67f38f1d03ce1ad403b807510ee395c04d8faf1d3e01141508153001e371a01dc67704d200ea083c14701de03647aa814d0d6a020c06c8f89022a041c80087511fce3bcc04d8faf008a0a841878db8820f03648e590c7008a041a0a3c10101ef034c36740f181b2045416a82bd01ee01cc13480f101ee0b8433b82da80e7036403982e11f1103de16e8f1c81e303c480040d381a606d43b182f881a706b40da8091020201dc06c818700221dc42a08f6881730a940d08e5705c238fa033c5a502ba43fa02cce8f04e23a72015c02b0929004607b82fb00b20a4c0088e6f04ae05e439091750031016607b82571052004407b90eb05f639bc069401183760bec07b825700ce00440bc82930e4202e2008c06705f603dc12b8011040a20a4069401180ce004417d80f704ae0ba46e680591e3600640fd85a90342051a02cc0150502016400880150506006439085a924b244ac3ed84490521016678d80588503122c0748281003216a492c844507e10ba617d86ce80cf0bec36782fb01ee095c033872102f2027a033c067025f036404f406785f603dc12b81ab00cd00be01781d705d1019e0228049136a179c8cb87c9012e39c485381250a7e1f8409780091b86019c1348f9685f71d7c18a809705f503ee07d90fe83033cb402384490302172218ac257105203da185cf871f160acc7c242ef85de394217ec2b31d150bee2f3825681ef070c07b427f9a0233f41708d0280fb0734257807c81ef3c6c8c880f683df3e3c13f8f8681ef03dc367809f003104be0f7827f1f1e04bc6de41ef9b6e3e1c097c12f03dd019e7fc90111f2e3d8c0338e0081ef095c07b84af0bcd03de12b81ab039a01f603e80f685f317c40d642f38d8a075c0ef8a7485df391c13f8e3c85db20e43cc819d1a2d0b761708ef281e303c47aa42dba0023c74702803b8a3200ea078c2e10d2a03c46fd42d580d6408c7ca8dff1e123d8215ecdb905c2371a149c7690d9d04061498100856316440ed429b8ea21d3c81b429385360984149429b85360aac0cd8fee85370a6c7fc429f853e3ed2152cfb705c23f5a14fcfcd06023f2a14dc27720210a4e08082d506023faa147c343231219d2039c0731f3d04060808ff71fda0acc80041018202403c13f9022820309c41709018800f0404003428b86a6001a10ec21d000d032e06580068513247400340b5816a001a062c0c5000d04d609a8006819303240034285915a001a13ac41f000d016e02d8006837b06f40034273854a001a135c417000d055e0ab800684bb44b4003425b8776001a12bd1d3000d08ce21f800684631f14003422b9612001a113c663000d08863968006843f22a4003421593aa001a108c5ef000d046608c8006841b282c00342099236001a101d29d000d07f688f800683ef18c400341f39772001a0f1d15f000d077685b800683b3177c00341c3902e001a0e0c80d000d06fe40e80068377206c00341b58c72001a0d6c633000d06ae31780068353186c00341a58c32001a0c3c617000d05e6002912a825b087c09687e5205d00a600386af0c2e3644210802882ef0b7c81b415f800e143408080070c2e282c44c85370056212a0a0d13f000d04fe27c84f301fb001c30b90b5027a458a075d163059621d2017c2b5005d02e60158018805f326c65480d9040646443e4804502be00bc0a0820916ce144407e85a9017100be0038ca91936057c06c87c91fca00bc8c882ff027e209453b800501d5057e00382ff18ca04148538c1f123a2ecc0af8ca08173001c64d8167036a05dc06c913f055a02e410187c9016601141dc8e3e82df41340034155800e0134391815521fe282c30d90e082db20f400341658c6e001a0a7c92f000d05167448e9104fe3a62092c257024a0192044d0ad000d00d606c814c802742ec36191ac800f001c01a8012805703640258088800f00ac0ea80068057161c0a28115005505160ea81d9000d048e1a283288203185c08040bb83ee186405d8c9d101a424205dc7ef000a05140fb8837085a1864853814f0892059425485df0316025c0918b93229e456439d89810dbe02ea0b2c1f7106e429c60c843d1936325c46d8bac829f306421e8c9b03ee317c493879f07a225b444f9097105a282c64b85cf089607f40be80b7250a0eb48c981d30efa19ac0378367065105160a2814f1935051656c90a7046e0bc40fb8c1904ba05844568c5f028a327438b858882c3))) (q (q (ReplayFast.packedGroup 6 0x1ffc0b74031809e3a3c683803109e23a9401b873d0e961d443a28ea91cfe3aac06c85411bae048403285191b0a0a3444780e8806f19b468380cd1b0a00e40f040319a0e013c74a8019006600dc73f80d90062375c2a481210eca033a01bc0191a0e3a540318e8f021604e404e8ea911d63aaa018c03300c6118c73e86a1026e00c2019c73d00aa39fc06c812500be3aa40da804f09e213f47478e951a0e145c339803700ca00cc0908e7d08c6375a02fc1b50cf20364092804f09e213f43208e8f1a22341c02f8e7d0e220a341438d850db639da02ac73d0e9e1d2475482191d55013e27c84f71d4a13ac74a8e9d1a0e04dc0f0805503fa0a0c24d8e770d06094c3a58ea8807306d46838e9d04c613ac0278e7d0186020c0fe81650352002c01c8264809f3a7413184eb1d1e01340278e9d07fe39fc06c866d026e3bbc289814f12e9013e123824f0476093473b8e851cfa180473f404b829e06a4025809905a600644b08096809716a403e40438db2057a01dc30b017200ea01ac04b01f900860d983ef008500361cf844307dd001e003800d030e008427581ac8043001c2868187035a0c442f3400d800e061c85a800d00ee011404d84f30359003601a802102b2003406c8dd5107203240de819d00e205440c7819519d1003601a802102b208e41458187216a07f40278839001a05e40df870723e60a9a027c28d1e3d00d60c3828b000e1a9c33c893b0359001e43a8007051623ac0c5400790ea458c0fe80210282064404a80071e4a40c401a80eb0d1248a411c4035a2c605040c881fd000e3c9481888750ebe0254010850d0262033c006900b016900360068839033a1d44328400783fa21d40a0809522c60644010850d030e144c8588035022a0364003825b029a032405a81bd00be0034094883922de048c0ce869d009d02563b18316806b061c858805122c605040c88021006a48d404a8185216608e204ac87503fa06f40a081872162014401a815722de076c8b180c5014a0644010850d2452025408d80b504fa0d6422e86e307dd0256006812910720bb40ce8e0f0b2605e403881bf012a0fba01ad1630282064443a81fd0042061c24780350bce08e40068129055248a408f82b3028a20e20c8c18712f60804858418ba2c6061c85a897b00310616010818721620a2c4bd84f704f105e642280ce82ef0774275821e804305e401086b50b1e1c64822402182f200843bc802102f21ad4145867912760502010c177030a00840c381790106062c85a8045122a05020c5c4ef118505de0bc82cf02b100860bb824b0042090c1228d32830b05e42c7808312920b0c902417782ee3434010824d1dc905e68b180bd10e905de0bb8d41048234b20bbc23f057105ce12e854482df0874113871082bf1a041a8415985163c540ee4153a2de07f2038c2e500e105460ac8b0f224201340ee409984e6011c5c68099039905362f3800e80a70a6402941478d9e43f433e823080a707d40294145833a3452094c22d1a42343a08fc2bb045903f607e91b703b904060cb81fa81b73a741708ea480eb051406d80751d0d03de12e8f2a80b3016474a40db85c209c4749407585fa0512021c0db00863f0c1318fc480870b6415d8fcc802300440c585e6802303dc833814d0b52004408080f7028e06ac0a685a90202047c07b9067232e010c11583ee8087005c02a8075045606cc0218129136101d602a84ed0742287429589cf045601d40d980db025200b40fa8151033e0c8a0a8c76706620cac1659236829b040407b914d028f1254425816e8203040407b411f81ee419c818810180a248d432587fd037a115a07bc0f7020203648ba80450f91041e5d083ee80d701ac1774101a1ae03de414801881e309fc0fc830504c63a22008c0f7002203c415d8d6e81ef40bc80b82d91acd03c6159801081b734f469d82b31a81034e06c814d0296015e03b922e80a7014c02b40b984e20b847c840b382be179a017c0d90166023427e802f03e60fc440281850e9a1d3c7e6402f811a13f406c802f03861dda017c1d903e6005c01740b3811a036408a84f309fa13e40f9800507e220146ce8fcf1f8e3eec7be8fdf1dce1d44093828f1bf204f4029409180de00c203ac09100ea02cc06d409180ea02446ac8d61056635b2048c09104c60aec80d4091a0560b648094075812201d40c981ca812301d404880b91ac2066c6b581ab1ae502e603a8091060e0b8c81281ab206502460d6813b0bc2073203ac09101a601d40b7828b00a202e48a380f0817302e4145407581ee034c7fd81730122401c2f0807481ef047c0698091095e03dc39087b30f4e39740c88ea281ef1e9c078c1772055034e0488d4f1ada02ce33e84930cfa2e9c0b740918122353c0598d6b04c23582059c0b30b5203c405cc0b90165024604880d301ee02ce059811e81ef098c2d4822481e31ecc0a840d384c609b481240b98b4206f2059c16f037a014491a864b0c8e25e42bb409184c63fea03ace8d032a353a039c04b073901ae03582b305c238ea035ce4904e23902021c3f1100a109471682b31c5500ee0f78f96806b13b433f8018802340741318d5a801f003c06c81410165003e06986cf05ea0404048800f01a6036401a8f951bfe408c09e8541036a050481380110e8e010a01ac091001e034c0398035027a) (ReplayFast.packedGroup 6 0x22fc07c401b916a1bac002c82f000a0d6a005c0010bb2002c016801b00531144113401b8002005c00d80af004f000422481cf1ce205ec10d812a8037429c0f18001019e075c53a8a650c462982005c00b001b078c000800f04ce032c0d48065019e1bac18183e108a60dc4217908d0bc6088482380b1065a42640548821001a182455985b104923e8a005c1e30002033c007806503ae0c0c13383e108a6002c53a8437021a254c25688af116a4144441882f06ba0764254801b012e03bc089871322ba2982005c0010382038400589b1004d003e0078140801b0004006402783c600040768fa91c4e38e41a683ab0729003e000802708a6005c0c4800103c614340138453030e00a42f3804b0232465c1888df110ea1b3c105834d05d609ac01d8201001d00a6000801703b204ac013802902f605f438e81108053000400b81d90256143401381870052075c10d8a7508a241a418e40298002429c00b80270922077414580b101be1b9406a81e30002033c1f081d710422982013c0010456001c53e4023869e2b82010c3a5124d007e17a81e300022b1406786cb046e0b3200ec43b02e1006600081e3237100560e2888c801f4adc0ec8e710041000e0a081bd000607946b2850d030e465c3fe86970bce358c00785e10f82357a007c15d0a1a151443a807903fa063485382c90f5a1d8c09a8b9280070004680800f003235940018d530b2608ac25640039a02003c00c8d65003a179c27581dd0a1a430c2788d5f095606f40c380030aee1e0c0ba40038002008c00a8003003d007600081f70562357200cc141000206f400780190d622c3400e801500461e1c286829d02ee430c00fc6fb002e038a00cc15310e9003e0de850d001e16b42d1854301ae07dc3b18146801f14340c3800f06220502007c2091aca06f42b8850d030e45c468080070a8615146a984a711a2460400f8d2300f60064007903d0051006628690c3003205ac3674025800206240ef8160803745248d38a2e802700045708aa50fd22b62008c3390892074400b90e1035e02b430486970ffa192c850400f80a2009a006c1d9009500160ec808e800715d40de40018002000c0a0813f0119000e69780050c0a005c000808d23220bfc0828fe505120ad42a28181001a1eec00184f3001e050c0d18fda800b005c00080d9041a464417f810500360014199400f8f76050c71b40098d4201bc10b4003a46e06ca000c00f00221b3c0098001037e1da42f380091ce203fc08381b30136012402280028027004c00886cf001200943b18116804b1a8c009c00f00221b3c06c86a701a624ec2a086790ee606ac09d4011801e004c00081ab0022179c0048025005601d2012c00f000206ac2f380250057102c0694025831e003c0688011001201ac02384e48027003c00892b70012003c00880f1020e0402004c02b0166003a001c0d90a6a014a000c1b501b200e404984fd03b213e4009800100063e748178fff0d260024701813d017e03ec6e281c71caa06840db8fd5004a3d9411a806f162a15fc81a846f009d0026000803901b203bc0a58155007213e40018fff1caa010407784fd205e19b406c8f9d002607640d08fd50012217c45e811d067e40d40b4846f03fe0282004c0690d26208a001c03909e603dc01c80d90002004c27c81d909fa024c12e814b01f6488405f8033038e000c8048dcb1cbe14640d081b716e62c4c7f1857f004a410c23782a2800703640a580bf038e056c12e9221022a1a4c00480031f1a39143a881a11f8200940488f58804b05741cb80868007036408a80030a32088c71381b70e01002606c814b017e071c6dd8dab1b0619b402080091b3e07240124009a0c209044908ba31b350006009803909f213f406c8115000201b4021813d04ba48840048033007a1a4c01f8dbb1b5619b404e818f032e37440178db5017a01346d182a30696247c82f90f3006e461a01fc03d04ba488401980d9007e3e340c78197005e3f0402688611dfd00fe349806d022a1464091403d84ba4884019806d01b204548048fa71b9602740c781972082397c7f180bd009a0a8c7838f308067036408a8777025a0ab401e85190066402201ecdbb0a2e373a017ce451cbe000c6c1400980da03647ce902f1ffe371401f866d031e00f472a8055067a231416082c500120dac026802e80ab1a4c28e9033009a013e0048ee9058901363428840808700e42798172807f065c7ea4013807213cc27c84fd01b2405c7c98ff5203a000c6df813d039a00e427984fd203a03647c984f91fea405c0018dbf027a37f44848f5f0ea20764049815500ce03ec3768e4d204206847e4839700fe004c01f40398466179a01bc17d065d00ce29a82ad040e088c28e90328003000474e4031809a0b1c071400183fa0002001c7510266088a000c1b50002000c683826305c63a943d38e8e80070004018807700e63a3c06d8033025e2a5473f8e77013e0454001922f1b09000e33b851904d21534473909b10860944001816723fe3832018ce9500b20acc8248ea4800307640278e8f006213f42798ea51d2a00dc00085170a323aa46c28045007239fc093897b1bad00e606c828d129e417407340379d2a1a4c39e874b0ea21d147548e7f1d56344478980d9233a39dc73e822f0372021409583810f463ab43dd8043219e)) (q (ReplayFast.packedGroup 5 0x496c5b44009801200aa00ec029003a00b2014d163021e00d44994009801200a2016c05703b900160f8800480030004018402b83c60174002402983c6058c002402785e20012011c08b000900860bf8004803f0004256401d80021f2a00dc131000900562ab800480270004073400f83aa0012006c1df0009002e0f18b6680130c34002c22b0002002c25681a5041a078c0008005001612b400480cf1ce2429c562801f00422a92005c001000a00243f78ad924b62b1438e90a702f6004a004c22b0002008c002c00103c6005400d800f07c2033c229806500162bec21b8009005a1bac0eb800d12a629b42568005116900260058453004a00040058009050a2b2a00ac1e30002033c1848303005a00a400e81d70036002401380148053078c00080cf05ee002407a401d80022a0a00dc0010012002c5658211085e060a00ac00115a60a1453a400d8002173c1f0841303ae0dfc0068a748013078c000800b08a600242568433001e0f840678065002a00b41e781d712a6006c53640158002002c2298009095a075c02d8a6c8013005400081e30866033c00482f700161e8c007817d05ae173c1f0806506260e4c1fa81ed066e084c46c88af1166096441686d30fae1aec44b401583c60004067800b002a226c4aa81d7003900260be87a300120b5c00081e3001600240be87a30b9e10cc1f080cf0052116445788b3113623dc41683130726074c369827b0fae0cdc07986bb0af500a60f180010016033c00a843307ea1054189889b12aa0076369878f000229b41018afa8013115400081e30f46003c2e7843307c2033c03280090bea17e42fe85ff0a1609bc47c890111ee22944aa80dd06261b4c3eb80b7066e1aec00581eb112d002600081e3019e003c0148303005a00540be87a30b9e0f84229806500121d1c3a487d712aa255c47b88cd003900a600081e3019e0c24007817d0f46173c21983e100ca1ba4373874d0fae255444d88f706260e4c0e981ed066e1a8407c80f2801300040f180cf001e0c0c016801502fa1e8c2e783e108a601940048393113a228c44d88cd11fe25543eb8751003b007429285ed24e10076000800f0162022401482f2801300040f180cf061205f43d185cf08660f8400e83131146226c47f895503a60024030401d8002078c0f4817d0f46173c1f080cf07fa0cdc19a801d03a623e447b88ab12aa1b4c3eb80b70d76234c4a5800b0f25007600081e30f46173c1f080cf003a0b9c0728752803b00040f1800f00ca033c00480a6802b05f42e7843307c20de494283ad0c4e20ac00a82d10bf215bc1fe83f503da1ae435d801d12de0bdc3a3874d1cc6) (q (ReplayFast.packedGroup 3 0x7c3dd800d017606c4741817d1872319c6048791057d000e0d2800303820aba001c00d001e2d845b48b43020617640014001801e07f40e080170002001417a800d16c22da45a181030007000c3c8801f029226e2002c2750282007c2df800d0007003c5b08b691686040c313879d07b61e4406383f315e10006000801d002e008c007800d0016009c0014001802e07f40e0800f04ea007c00284490e3a48f419c81d1003202ac00883a7035e000414b8021000e1e7458d400186720adc214870f0fba0a5400d8001034d004619c923d0e3a050413a8429034a0044248927f04be1f7429a4005803e003c0068025000a) (ReplayFast.packedGroup 2 0x8ac00b8003001e00340058b6101c22da4000801f0c4e496c5a78449247a095485381d10012028c5994001801a000400180e1001e2d7c005801516c217647388215169e042401180c1046e0f4404085950fad000e0008003085e0dc42f1822102da423475e836307d62684888801300b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31989 : (runProg 6 (evenMask 217) (s31989,get4 s31989 0) p31989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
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
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h60 h64 h76 h79 h80 h84 h103 h104 h106 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s31989 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3258 u111 111) u125 125),Z7748,(R u1 Z3 1)⟩,⟨Z926,Z4419,Z926,Z926⟩,⟨(R u93 Z1484 93),Z5510,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2312 45),(R Z7146 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z129 65),Z3533,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1131,(R Z4790 u84 84),Z1131,Z1131⟩,⟨Z1712,Z5708,Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z7346,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3724,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1215,Z4893,Z1215,Z1215⟩,⟨(R Z1866 u104 104),(R Z6771 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2773,(R Z7531 u104 104),Z2773,Z2773⟩⟩,⟨⟨(R u79 Z550 79),Z3994,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1360,Z5178,Z1360,Z1360⟩,⟨Z2157,Z6915,Z2157,Z2157⟩,⟨(R u113 Z2921 113),Z7641,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3317,(R Z7796 u64 64),(R u65 Z27 65)⟩,⟨(R Z984 u84 84),(R Z4527 u106 106),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1529 93),Z5541,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z7219 u104 104),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z194,Z3577,Z194,Z194⟩,⟨Z1148,Z4812,Z1148,Z1148⟩,⟨(R Z1787 u39 39),Z5739,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2591 49),Z7381,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z360,Z3794,Z360,Z360⟩,⟨Z1242,Z5090,Z1242,Z1242⟩,⟨Z1946,Z6809,Z1946,Z1946⟩,⟨(R u103 Z2816 103),Z7548,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4030,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨Z1393,(R Z5341 u84 84),Z1393,Z1393⟩,⟨Z2217,Z6969,Z2217,Z2217⟩,⟨(R u60 Z3007 60),Z7669,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3372,(R Z7839 u64 64),(R u1 Z44 1)⟩,⟨Z1002,Z4603,Z1002,Z1002⟩,⟨(R u93 Z1581 93),Z5599,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2493 49),Z7251,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z271,Z3635,Z271,Z271⟩,⟨Z1179,Z4834,Z1179,Z1179⟩,⟨Z1824,(R Z5849 u106 106),Z1824,Z1824⟩,⟨Z2651,Z7498,Z2651,Z2651⟩⟩,⟨⟨Z385,Z3828,Z385,Z385⟩,⟨(R u93 Z1293 93),Z5114,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2022 103),Z6833,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2843,Z7572,Z2843,Z2843⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4156,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1414,(R Z5404 u84 84),Z1414,Z1414⟩,⟨Z2243,(R Z7009 u104 104),Z2243,Z2243⟩,⟨(R u60 Z3054 60),(R Z7696 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),Z4754,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1643,Z5657,Z1643,Z1643⟩,⟨(R u113 Z2519 113),Z7285,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z293,Z3675,Z293,Z293⟩,⟨Z1199,Z4858,Z1199,Z1199⟩,⟨Z1840,Z6720,Z1840,Z1840⟩,⟨(R u113 Z2726 113),(R Z7514 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,⟨Z1342,(R Z5141 u106 106),Z1342,Z1342⟩,⟨(R Z2051 u39 39),(R Z6858 u104 104),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2870,(R Z7605 u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),(R Z4298 u84 84),(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5459,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R (R Z2289 u106 106) u124 124),Z7086,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u126 Z3197 126),Z7720,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3263 u111 111) u125 125),(R Z7758 u64 64),(R u1 Z10 1)⟩,⟨(R Z932 u84 84),Z4455,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1490 93),Z5521,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z7165,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125)⟩⟩,⟨⟨(R u12 Z158 12),Z3545,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1135,(R Z4795 u84 84),Z1135,Z1135⟩,⟨Z1735,Z5713,Z1735,Z1735⟩,⟨(R u113 Z2557 113),(R Z7354 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z3739,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1219,(R Z5073 u84 84),Z1219,Z1219⟩,⟨Z1871,Z6793,Z1871,Z1871⟩,⟨(R u126 Z2777 126),Z7536,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u79 Z556 79),Z4003,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1375,Z5186,Z1375,Z1375⟩,⟨Z2162,Z6947,Z2162,Z2162⟩,⟨(R u113 Z2934 113),Z7645,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3326,(R Z7801 u104 104),(R u65 Z31 65)⟩,⟨Z990,Z4536,Z990,Z990⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5558,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2435,Z7238,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z227 65),Z3591,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1160,Z4817,Z1160,Z1160⟩,⟨(R u103 Z1796 103),Z5749,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2605 113),(R Z7391 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3801,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1249 u84 84),Z5096,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z1950,Z6814,Z1950,Z1950⟩,⟨Z2820,Z7552,Z2820,Z2820⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z4035,(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨Z1400,(R Z5363 u84 84),Z1400,Z1400⟩,⟨Z2224,Z6975,Z2224,Z2224⟩,⟨Z3037,Z7680,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3382,(R Z7848 u64 64),(R u65 Z64 65)⟩,⟨Z1006,(R Z4650 u106 106),Z1006,Z1006⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5604,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2507 113),Z7259,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z277,Z3644,Z277,Z277⟩,⟨Z1183,Z4840,Z1183,Z1183⟩,⟨Z1828,Z5989,Z1828,Z1828⟩,⟨(R (R Z2676 u84 84) u124 124),Z7502,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z402 u104 104),Z3833,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1315,(R Z5120 u106 106),Z1315,Z1315⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),(R Z6840 u104 104),(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨Z2850,Z7581,Z2850,Z2850⟩⟩,⟨⟨(R u79 Z767 79),Z4171,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u12 Z1419 12),(R Z5424 u106 106),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u60 Z2248 60),Z7017,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3061 60),(R Z7704 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3498,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1107,Z4758,Z1107,Z1107⟩,⟨(R Z1655 u80 80),(R Z5665 u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2523 49),Z7309,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z297,Z3691,Z297,Z297⟩,⟨Z1203,Z4867,Z1203,Z1203⟩,⟨Z1844,Z6750,Z1844,Z1844⟩,⟨Z2746,Z7519,Z2746,Z2746⟩⟩,⟨⟨(R u12 Z475 12),Z3881,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1346,Z5147,Z1346,Z1346⟩,⟨(R Z2055 u39 39),Z6863,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2877,Z7614,Z2877,Z2877⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4326,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5468,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R (R Z2293 u76 76) u124 124),Z7090,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u126 (R Z3207 u125 125) 126),(R Z7732 u64 64),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3298,(R Z7770 u104 104),(R u65 Z19 65)⟩,⟨Z941,Z4476,Z941,Z941⟩,⟨(R u29 Z1501 29),Z5528,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2334 45),Z7203,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z174,Z3563,Z174,Z174⟩,⟨Z1139,Z4801,Z1139,Z1139⟩,⟨Z1751,Z5720,Z1751,Z1751⟩,⟨(R u49 Z2577 49),(R Z7362 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3760,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1226,(R Z5078 u84 84),Z1226,Z1226⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6798 u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2783,(R Z7540 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R u12 Z567 12),Z4009,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1383,(R Z5316 u84 84),Z1383,Z1383⟩,⟨Z2199,(R Z6951 u104 104),Z2199,Z2199⟩,⟨(R u60 Z2962 60),Z7654,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3337,(R Z7810 u104 104),(R u1 Z36 1)⟩,⟨Z994,Z4551,Z994,Z994⟩,⟨Z1553,Z5573,Z1553,Z1553⟩,⟨(R (R Z2482 u104 104) u111 111),Z7242,(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩⟩,⟨⟨Z247,Z3615,Z247,Z247⟩,⟨Z1169,Z4822,Z1169,Z1169⟩,⟨(R u103 Z1809 103),Z5782,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2615 113),Z7490,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3816,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R Z1253 u84 84),Z5103,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R Z1971 u104 104),Z6822,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u103 Z2827 103),(R Z7556 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u12 Z589 12),Z4131,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1406,(R Z5368 u84 84),Z1406,Z1406⟩,⟨Z2231,Z6987,Z2231,Z2231⟩,⟨Z3043,(R Z7687 u64 64),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3427,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1013,(R Z4671 u106 106),Z1013,Z1013⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5633 u106 106),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2511 113),(R Z7266 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z285,Z3651,Z285,Z285⟩,⟨Z1190,Z4845,Z1190,Z1190⟩,⟨Z1832,Z6191,Z1832,Z1832⟩,⟨(R (R Z2680 u84 84) u124 124),Z7506,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z406,Z3854,Z406,Z406⟩,⟨Z1327,Z5128,Z1327,Z1327⟩,⟨Z2043,(R Z6847 u64 64),Z2043,Z2043⟩,⟨Z2859,Z7588,Z2859,Z2859⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R Z4254 u84 84),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5430,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u60 Z2254 60),(R Z7033 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3068 60),(R Z7709 u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3505,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1116,Z4763,Z1116,Z1116⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5671,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),Z7313,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z321 u15 15),Z3710,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1207,Z4872,Z1207,Z1207⟩,⟨Z1852,(R Z6756 u104 104),Z1852,Z1852⟩,⟨(R u126 Z2762 126),(R Z7523 u104 104),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R Z506 u76 76),Z3885,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1350,Z5156,Z1350,Z1350⟩,⟨(R u109 Z2121 109),Z6876,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2889 u104 104),Z7625,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4355,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z5477,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2299 45),(R Z7094 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3232 u64 64),Z7736,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 Z3305 126),Z7776,(R u65 Z23 65)⟩,⟨Z960,Z4515,Z960,Z960⟩,⟨(R u29 Z1506 29),(R Z5535 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7208,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R Z190 u84 84),Z3570,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1144,(R Z4806 u106 106),Z1144,Z1144⟩,⟨(R Z1762 u106 106),(R Z5733 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2587 49),(R Z7371 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z356,Z3765,Z356,Z356⟩,⟨Z1231,(R Z5083 u84 84),Z1231,Z1231⟩,⟨Z1937,(R Z6805 u64 64),Z1937,Z1937⟩,⟨Z2809,(R Z7544 u104 104),Z2809,Z2809⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z4015,(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨Z1389,(R Z5330 u84 84),Z1389,Z1389⟩,⟨Z2212,Z6955,Z2212,Z2212⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7662 u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3352,Z7825,(R u1 Z40 1)⟩,⟨Z998,Z4575,Z998,Z998⟩,⟨(R u29 Z1564 29),Z5587,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),(R Z7247 u64 64),(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩⟩,⟨⟨Z267,Z3619,Z267,Z267⟩,⟨Z1173,Z4829,Z1173,Z1173⟩,⟨Z1820,Z5813,Z1820,Z1820⟩,⟨(R u60 Z2633 60),Z7494,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z372,Z3823,Z372,Z372⟩,⟨(R u93 Z1281 93),(R Z5108 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1976 u104 104),Z6829,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2833 103),(R Z7566 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z696,Z4147,Z696,Z696⟩,⟨Z1410,(R Z5385 u84 84),Z1410,Z1410⟩,⟨(R Z2238 u111 111),Z6994,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3047 u124 124),Z7691,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3455,Z87,Z87⟩,⟨(R u29 Z1057 29),Z4707,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1628 u64 64),Z5649,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2515 113),Z7276,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z289,Z3658,Z289,Z289⟩,⟨Z1195,(R Z4852 u106 106),Z1195,Z1195⟩,⟨Z1836,Z6573,Z1836,Z1836⟩,⟨(R u113 Z2708 113),Z7510,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3860,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1335,Z5134,Z1335,Z1335⟩,⟨Z2047,Z6851,Z2047,Z2047⟩,⟨(R Z2865 u64 64),(R Z7596 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),(R Z4276 u84 84),(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u12 Z1427 12),Z5449,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z7082,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7715,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3527,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1124,(R Z4785 u84 84),Z1124,Z1124⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5694,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),Z7321,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3718,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1211,(R Z4885 u106 106),Z1211,Z1211⟩,⟨Z1859,Z6766,Z1859,Z1859⟩,⟨(R u126 Z2769 126),Z7527,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3980,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1356,Z5161,Z1356,Z1356⟩,⟨Z2145,Z6903,Z2145,Z2145⟩,⟨Z2893,Z7636,Z2893,Z2893⟩⟩,⟨⟨Z894,Z4383,Z894,Z894⟩,⟨(R u29 Z1473 29),Z5494,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2306 45),Z7123,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3237,(R Z7742 u104 104),Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3259 u125 125),Z7749,(R u1 Z4 1)⟩,⟨Z927,Z4427,Z927,Z927⟩,⟨(R u93 Z1485 93),Z5515,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),(R (R Z7151 u64 64) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3536,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1132,(R (R Z4792 u84 84) u106 106),Z1132,Z1132⟩,⟨Z1723,(R Z5710 u106 106),Z1723,Z1723⟩,⟨(R u113 Z2554 113),Z7351,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3733,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1216,Z4894,Z1216,Z1216⟩,⟨(R Z1867 u104 104),Z6773,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u126 Z2774 126),Z7532,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u79 Z551 79),Z3995,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1368,Z5179,Z1368,Z1368⟩,⟨Z2158,(R Z6916 u64 64),Z2158,Z2158⟩,⟨(R u113 Z2927 113),(R Z7642 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3318,(R Z7797 u104 104),(R u65 Z28 65)⟩,⟨(R Z985 u84 84),Z4531,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5553,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2383 45),Z7220,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3578,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1154,Z4814,Z1154,Z1154⟩,⟨(R Z1788 u39 39),Z5742,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2602 113),Z7383,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3795,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1243,Z5091,Z1243,Z1243⟩,⟨Z1947,(R Z6810 u104 104),Z1947,Z1947⟩,⟨Z2817,Z7549,Z2817,Z2817⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z4031,(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨Z1394,(R (R Z5345 u84 84) u106 106),Z1394,Z1394⟩,⟨Z2218,(R Z6970 u64 64),Z2218,Z2218⟩,⟨(R u60 Z3009 60),Z7671,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3373,(R Z7841 u64 64),(R u1 Z45 1)⟩,⟨Z1003,Z4606,Z1003,Z1003⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5601 u106 106),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u49 Z2497 49),Z7255,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z273,Z3639,Z273,Z273⟩,⟨Z1180,Z4837,Z1180,Z1180⟩,⟨Z1825,Z5856,Z1825,Z1825⟩,⟨Z2660,Z7499,Z2660,Z2660⟩⟩,⟨⟨Z391,Z3829,Z391,Z391⟩,⟨(R u93 Z1299 93),Z5116,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z6837,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨Z2844,Z7576,Z2844,Z2844⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z4163 u106 106),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1415,(R Z5408 u84 84),Z1415,Z1415⟩,⟨Z2244,(R Z7010 u104 104),Z2244,Z2244⟩,⟨(R u60 Z3055 60),(R Z7697 u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),Z4755,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1645,Z5658,Z1645,Z1645⟩,⟨(R u113 Z2520 113),(R Z7289 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z294,Z3677,Z294,Z294⟩,⟨Z1200,(R Z4861 u106 106),Z1200,Z1200⟩,⟨Z1841,(R Z6723 u104 104),Z1841,Z1841⟩,⟨(R Z2731 u125 125),Z7515,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u12 Z463 12),Z3868,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1343,Z5142,Z1343,Z1343⟩,⟨(R Z2052 u39 39),(R Z6860 u104 104),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2871,(R Z7606 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R Z4310 u84 84),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5460,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z7087 u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u126 Z3198 126),(R Z7722 u64 64),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u126 Z3292 126),Z7761,(R u1 Z12 1)⟩,⟨(R Z933 u84 84),Z4470,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1493 93),(R Z5525 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),Z7183,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u12 Z159 12),Z3546,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1136,(R Z4798 u84 84),Z1136,Z1136⟩,⟨Z1736,Z5716,Z1736,Z1736⟩,⟨(R u113 Z2558 113),Z7356,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3756,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1220,(R Z5075 u84 84),Z1220,Z1220⟩,⟨(R u45 Z1879 45),Z6794,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u126 Z2778 126),Z7537,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u79 Z557 79),Z4006,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1380,Z5189,Z1380,Z1380⟩,⟨Z2189,Z6948,Z2189,Z2189⟩,⟨(R u113 Z2939 113),Z7646,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3328,(R Z7803 u104 104),(R u65 Z32 65)⟩,⟨Z991,Z4538,Z991,Z991⟩,⟨(R u93 Z1534 93),(R Z5566 u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u16 Z2453 16),Z7239,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u65 Z232 65),Z3594,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1161,(R Z4819 u106 106),Z1161,Z1161⟩,⟨(R u103 Z1797 103),Z5760,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2612 113),(R Z7394 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z365,Z3803,Z365,Z365⟩,⟨(R Z1250 u84 84),Z5097,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z1956,(R Z6817 u64 64),Z1956,Z1956⟩,⟨(R u103 Z2821 103),Z7553,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),Z4046,(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,⟨Z1402,(R Z5364 u84 84),Z1402,Z1402⟩,⟨Z2225,(R Z6981 u64 64),Z2225,Z2225⟩,⟨Z3038,(R Z7681 u64 64),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3384,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1007,(R Z4651 u106 106),Z1007,Z1007⟩,⟨(R u93 Z1592 93),Z5607,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2508 113),Z7263,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z281,Z3645,Z281,Z281⟩,⟨Z1184,(R Z4842 u106 106),Z1184,Z1184⟩,⟨Z1829,Z5993,Z1829,Z1829⟩,⟨(R Z2677 u84 84),Z7503,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3842,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1321,Z5122,Z1321,Z1321⟩,⟨(R (R u103 Z2029 103) u111 111),Z6841,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2852,Z7582,Z2852,Z2852⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4172,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u60 Z1420 60),Z5425,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u12 Z2249 12),(R Z7026 u64 64),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u60 Z3062 60),(R Z7705 u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3500,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1108,Z4759,Z1108,Z1108⟩,⟨(R Z1656 u80 80),Z5666,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2524 49),Z7310,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z298,Z3696,Z298,Z298⟩,⟨Z1204,(R Z4869 u106 106),Z1204,Z1204⟩,⟨Z1846,Z6753,Z1846,Z1846⟩,⟨Z2750,Z7520,Z2750,Z2750⟩⟩,⟨⟨Z478,Z3882,Z478,Z478⟩,⟨Z1347,(R Z5150 u106 106),Z1347,Z1347⟩,⟨Z2056,Z6864,Z2056,Z2056⟩,⟨Z2879,(R Z7617 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4334,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5469,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z7091,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u126 (R Z3208 u125 125) 126),(R Z7733 u104 104),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3299,(R Z7771 u104 104),(R u65 Z20 65)⟩,⟨Z954,Z4491,Z954,Z954⟩,⟨(R u29 Z1502 29),Z5531,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2336 45),Z7204,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z180,Z3564,Z180,Z180⟩,⟨Z1140,Z4802,Z1140,Z1140⟩,⟨(R Z1759 u106 106),Z5721,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2578 49),Z7364,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z3761,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1227,(R Z5079 u84 84),Z1227,Z1227⟩,⟨Z1924,Z6799,Z1924,Z1924⟩,⟨Z2787,(R Z7541 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u12 Z569 12),Z4011,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1384,(R Z5317 u84 84),Z1384,Z1384⟩,⟨Z2209,Z6952,Z2209,Z2209⟩,⟨(R Z2971 u62 62),(R Z7659 u64 64),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3339,(R (R Z7811 u64 64) u104 104),(R u1 Z37 1)⟩,⟨Z995,Z4555,Z995,Z995⟩,⟨(R u29 Z1554 29),Z5576,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),Z7244,(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩⟩,⟨⟨Z261,Z3616,Z261,Z261⟩,⟨Z1170,Z4825,Z1170,Z1170⟩,⟨Z1815,Z5803,Z1815,Z1815⟩,⟨(R u113 Z2616 113),Z7491,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z369,Z3818,Z369,Z369⟩,⟨Z1254,Z5104,Z1254,Z1254⟩,⟨(R Z1972 u104 104),Z6823,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2829 103),Z7559,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4135,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1407,(R Z5369 u84 84),Z1407,Z1407⟩,⟨Z2235,Z6990,Z2235,Z2235⟩,⟨Z3044,Z7688,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3434,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1015,Z4675,Z1015,Z1015⟩,⟨Z1606,Z5639,Z1606,Z1606⟩,⟨(R u113 Z2512 113),(R Z7270 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z286,Z3653,Z286,Z286⟩,⟨Z1191,Z4848,Z1191,Z1191⟩,⟨Z1833,Z6525,Z1833,Z1833⟩,⟨Z2681,Z7507,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z408 1),Z3856,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1328,Z5129,Z1328,Z1328⟩,⟨Z2044,(R Z6848 u104 104),Z2044,Z2044⟩,⟨(R Z2861 u64 64),(R Z7589 u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z4258 u84 84),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1424,(R Z5436 u106 106),Z1424,Z1424⟩,⟨(R u12 Z2255 12),Z7039,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u60 Z3072 60),(R Z7710 u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3506,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1119,Z4764,Z1119,Z1119⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5675,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),Z7314,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3713,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1208,Z4875,Z1208,Z1208⟩,⟨Z1853,Z6758,Z1853,Z1853⟩,⟨Z2763,Z7524,Z2763,Z2763⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3886,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1353,(R Z5158 u106 106),Z1353,Z1353⟩,⟨(R u109 Z2122 109),(R Z6877 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2890 u104 104),(R Z7626 u64 64),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4367,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1468 29),Z5480,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2302 45),Z7100,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3233 u64 64),Z7739,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u126 Z3306 126),Z7782,(R u65 Z24 65)⟩,⟨Z962,Z4519,Z962,Z962⟩,⟨(R u29 Z1508 29),Z5536,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2359 109),Z7209,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3572,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1145,Z4807,Z1145,Z1145⟩,⟨(R Z1763 u106 106),(R Z5734 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2588 49),(R Z7372 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z357,Z3767,Z357,Z357⟩,⟨Z1236,(R Z5087 u84 84),Z1236,Z1236⟩,⟨Z1940,Z6806,Z1940,Z1940⟩,⟨(R Z2810 u39 39),(R (R Z7545 u64 64) u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u12 Z573 12),Z4016,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1390,(R (R Z5333 u84 84) u106 106),Z1390,Z1390⟩,⟨Z2213,Z6956,Z2213,Z2213⟩,⟨Z2999,(R Z7665 u104 104),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3353,(R Z7832 u64 64),(R u1 Z41 1)⟩,⟨Z999,Z4587,Z999,Z999⟩,⟨(R u29 Z1566 29),Z5593,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2490 49),Z7248,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z268,Z3620,Z268,Z268⟩,⟨Z1175,(R Z4831 u106 106),Z1175,Z1175⟩,⟨Z1821,(R Z5838 u106 106),Z1821,Z1821⟩,⟨(R u60 Z2639 60),Z7495,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u16 Z373 16),Z3825,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u93 Z1286 93),Z5109,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2015 103),Z6830,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2835,Z7567,Z2835,Z2835⟩⟩,⟨⟨Z714,Z4148,Z714,Z714⟩,⟨Z1411,(R (R Z5397 u84 84) u106 106),Z1411,Z1411⟩,⟨(R Z2240 u111 111),(R Z7000 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3048 u124 124),Z7692,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3456,Z88,Z88⟩,⟨(R u93 Z1070 93),Z4719,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1637,Z5653,Z1637,Z1637⟩,⟨(R u113 Z2516 113),(R Z7277 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z290,Z3660,Z290,Z290⟩,⟨Z1196,Z4853,Z1196,Z1196⟩,⟨Z1837,Z6681,Z1837,Z1837⟩,⟨(R u113 Z2714 113),(R Z7511 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3861,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1336,Z5137,Z1336,Z1336⟩,⟨Z2048,(R Z6855 u64 64),Z2048,Z2048⟩,⟨(R Z2866 u64 64),(R Z7597 u104 104),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u16 Z792 16),(R Z4279 u84 84),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5450,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z7083,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7716,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3528,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1125,(R Z4787 u84 84),Z1125,Z1125⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5698,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),Z7323,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3719,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1212,(R Z4888 u106 106),Z1212,Z1212⟩,⟨Z1860,Z6768,Z1860,Z1860⟩,⟨Z2770,Z7528,Z2770,Z2770⟩⟩,⟨⟨Z512,(R Z3985 u84 84),Z512,Z512⟩,⟨Z1357,Z5164,Z1357,Z1357⟩,⟨Z2150,Z6904,Z2150,Z2150⟩,⟨(R u49 Z2895 49),Z7637,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z904,Z4384,Z904,Z904⟩,⟨(R u29 Z1474 29),Z5499,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2308 45),Z7130,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3242,(R Z7743 u104 104),Z3242,Z3242⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3260 u111 111) u125 125),Z7752,(R u1 Z5 1)⟩,⟨(R Z930 u84 84),Z4431,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1486 93),Z5517,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),Z7152,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z141,Z3539,Z141,Z141⟩,⟨Z1133,(R Z4793 u84 84),Z1133,Z1133⟩,⟨Z1733,Z5711,Z1733,Z1733⟩,⟨(R u113 Z2555 113),(R Z7352 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z3735,(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨Z1217,Z4897,Z1217,Z1217⟩,⟨(R Z1869 u104 104),Z6774,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u126 Z2775 126),Z7533,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z554,Z3998,Z554,Z554⟩,⟨Z1369,Z5182,Z1369,Z1369⟩,⟨Z2159,(R Z6931 u64 64),Z2159,Z2159⟩,⟨(R u113 Z2928 113),Z7643,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3319,(R Z7798 u104 104),(R u65 Z29 65)⟩,⟨(R Z986 u84 84),Z4534,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1531 93),Z5554,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2385 45),Z7227,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3579,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1155,Z4815,Z1155,Z1155⟩,⟨Z1789,Z5743,Z1789,Z1789⟩,⟨(R u113 Z2603 113),(R Z7387 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3799,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1247,Z5092,Z1247,Z1247⟩,⟨Z1948,Z6811,Z1948,Z1948⟩,⟨Z2818,Z7550,Z2818,Z2818⟩⟩,⟨⟨(R u12 Z579 12),Z4032,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1395,(R Z5352 u84 84),Z1395,Z1395⟩,⟨Z2219,Z6971,Z2219,Z2219⟩,⟨Z3018,(R Z7672 u64 64),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3375,Z7844,(R u65 Z62 65)⟩,⟨Z1004,Z4607,Z1004,Z1004⟩,⟨(R u93 Z1583 93),Z5602,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2505 49),(R Z7256 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z275,Z3641,Z275,Z275⟩,⟨Z1181,Z4838,Z1181,Z1181⟩,⟨Z1826,Z5859,Z1826,Z1826⟩,⟨Z2666,(R Z7500 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R Z400 u80 80),Z3830,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1304,Z5117,Z1304,Z1304⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R Z6838 u64 64),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨Z2846,(R Z7577 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4167,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u12 Z1416 12),(R Z5411 u84 84),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u60 Z2245 60),(R (R Z7015 u64 64) u104 104),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3056 60),Z7699,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3495,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1091,Z4756,Z1091,Z1091⟩,⟨Z1650,Z5659,Z1650,Z1650⟩,⟨(R u113 Z2521 113),Z7307,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z295,Z3689,Z295,Z295⟩,⟨Z1201,Z4863,Z1201,Z1201⟩,⟨Z1842,Z6724,Z1842,Z1842⟩,⟨Z2734,Z7516,Z2734,Z2734⟩⟩,⟨⟨(R u12 Z471 12),Z3875,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1344,Z5143,Z1344,Z1344⟩,⟨(R Z2053 u39 39),(R Z6861 u104 104),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2873,(R (R Z7611 u64 64) u104 104),Z2873,Z2873⟩⟩,⟨⟨(R u16 Z797 16),Z4314,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1440,Z5463,Z1440,Z1440⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z7088,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u126 (R Z3205 u125 125) 126),Z7725,(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u126 Z3293 126),(R Z7762 u64 64),(R u1 Z13 1)⟩,⟨Z934,Z4471,Z934,Z934⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5526,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u45 Z2331 45),(R Z7187 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u12 Z161 12),Z3547,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1137,Z4799,Z1137,Z1137⟩,⟨Z1737,(R Z5718 u106 106),Z1737,Z1737⟩,⟨Z2575,Z7357,Z2575,Z2575⟩⟩,⟨⟨(R u79 Z343 79),Z3758,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1221,(R Z5076 u84 84),Z1221,Z1221⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6795,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2779,(R Z7538 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R Z562 u76 76),Z4007,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1381,(R Z5313 u84 84),Z1381,Z1381⟩,⟨Z2197,Z6949,Z2197,Z2197⟩,⟨(R Z2942 u125 125),(R Z7651 u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3333,(R Z7806 u104 104),(R u65 Z34 65)⟩,⟨Z992,Z4539,Z992,Z992⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5568 u106 106),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2456 u64 64),(R Z7240 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3613,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1165,Z4820,Z1165,Z1165⟩,⟨(R u103 Z1798 103),(R Z5769 u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2613 113),(R Z7397 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z366,Z3806,Z366,Z366⟩,⟨Z1251,Z5098,Z1251,Z1251⟩,⟨Z1967,Z6818,Z1967,Z1967⟩,⟨Z2822,Z7554,Z2822,Z2822⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z4047,(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨Z1403,(R (R Z5366 u84 84) u106 106),Z1403,Z1403⟩,⟨Z2229,Z6982,Z2229,Z2229⟩,⟨Z3041,Z7683,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3385,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1008,(R Z4655 u106 106),Z1008,Z1008⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5610 u106 106),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2509 113),(R Z7264 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z282,Z3647,Z282,Z282⟩,⟨Z1186,Z4843,Z1186,Z1186⟩,⟨Z1830,Z6001,Z1830,Z1830⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7504 u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3843,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1322,Z5123,Z1322,Z1322⟩,⟨Z2041,Z6842,Z2041,Z2041⟩,⟨Z2853,Z7586,Z2853,Z2853⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4175,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u12 Z1421 12),Z5426,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u60 Z2250 60),Z7029,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3066 60),(R Z7706 u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3501,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1111,(R Z4761 u106 106),Z1111,Z1111⟩,⟨(R Z1657 u80 80),Z5667,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2525 49),Z7311,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z299,Z3707,Z299,Z299⟩,⟨Z1205,Z4870,Z1205,Z1205⟩,⟨Z1847,Z6754,Z1847,Z1847⟩,⟨(R Z2756 u62 62),(R Z7521 u64 64),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z491,Z3883,Z491,Z491⟩,⟨Z1348,Z5152,Z1348,Z1348⟩,⟨(R u45 Z2084 45),Z6869,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2881,Z7619,Z2881,Z2881⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4335,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5472,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2297 45),Z7092,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u126 (R Z3209 u125 125) 126),Z7734,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3300,(R Z7774 u104 104),(R u65 Z21 65)⟩,⟨Z957,Z4495,Z957,Z957⟩,⟨(R u29 Z1503 29),Z5532,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2338 45),Z7206,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3566,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1142,Z4803,Z1142,Z1142⟩,⟨(R Z1760 u106 106),Z5724,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2579 49),(R Z7369 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z353,Z3762,Z353,Z353⟩,⟨Z1229,(R (R Z5081 u84 84) u106 106),Z1229,Z1229⟩,⟨Z1925,Z6800,Z1925,Z1925⟩,⟨Z2791,(R Z7542 u104 104),Z2791,Z2791⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4012,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨Z1385,(R Z5318 u84 84),Z1385,Z1385⟩,⟨Z2210,Z6953,Z2210,Z2210⟩,⟨(R u126 Z2979 126),(R Z7660 u104 104),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3341,(R (R Z7816 u64 64) u104 104),(R u1 Z38 1)⟩,⟨Z996,Z4556,Z996,Z996⟩,⟨(R u29 Z1555 29),Z5577,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2484 u80 80) u111 111),Z7245,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z262,Z3617,Z262,Z262⟩,⟨Z1171,Z4827,Z1171,Z1171⟩,⟨Z1818,Z5807,Z1818,Z1818⟩,⟨(R u113 Z2617 113),Z7492,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3820,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u29 Z1255 29),Z5105,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1973 u104 104),Z6827,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u103 Z2830 103),(R Z7560 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z671,Z4143,Z671,Z671⟩,⟨Z1408,(R Z5372 u84 84),Z1408,Z1408⟩,⟨(R Z2236 u111 111),(R Z6991 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3045,(R Z7689 u104 104),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3451,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1042,Z4679,Z1042,Z1042⟩,⟨(R u16 Z1620 16),Z5643,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2513 113),(R (R Z7271 u64 64) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z287,Z3654,Z287,Z287⟩,⟨Z1192,Z4849,Z1192,Z1192⟩,⟨Z1834,Z6533,Z1834,Z1834⟩,⟨(R u49 Z2682 49),Z7508,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3858,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1330,Z5132,Z1330,Z1330⟩,⟨Z2045,Z6849,Z2045,Z2045⟩,⟨(R Z2862 u64 64),Z7590,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),(R Z4266 u84 84),(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨(R u12 Z1425 12),Z5439,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u60 Z2256 60),Z7054,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7711 u64 64) u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3514,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1121,Z4767,Z1121,Z1121⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5676,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),Z7318,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3715,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1209,(R Z4883 u106 106),Z1209,Z1209⟩,⟨Z1854,Z6759,Z1854,Z1854⟩,⟨Z2764,Z7525,Z2764,Z2764⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3978,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1354,Z5159,Z1354,Z1354⟩,⟨(R u109 Z2128 109),Z6887,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2891 u104 104),Z7633,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4378,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1469 29),(R Z5489 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2303 45),Z7111,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3234 u64 64),(R Z7740 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3310,(R Z7786 u64 64),(R u65 Z25 65)⟩,⟨Z979,Z4520,Z979,Z979⟩,⟨(R u93 Z1527 93),Z5537,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7216,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3574,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1146,Z4808,Z1146,Z1146⟩,⟨Z1765,(R Z5737 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R (R Z7376 u64 64) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3774,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1237,Z5088,Z1237,Z1237⟩,⟨Z1943,Z6807,Z1943,Z1943⟩,⟨(R Z2812 u39 39),Z7546,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4023 u106 106),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1391,(R Z5334 u84 84),Z1391,Z1391⟩,⟨Z2214,Z6957,Z2214,Z2214⟩,⟨(R u60 Z3005 60),(R (R Z7666 u64 64) u104 104),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3357,Z7835,(R u1 Z42 1)⟩,⟨Z1000,(R Z4595 u106 106),Z1000,Z1000⟩,⟨(R u29 Z1568 29),Z5594,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2491 49),(R Z7249 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z269,Z3632,Z269,Z269⟩,⟨Z1177,Z4832,Z1177,Z1177⟩,⟨Z1822,(R Z5843 u106 106),Z1822,Z1822⟩,⟨(R u60 Z2645 60),Z7496,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z380,Z3826,Z380,Z380⟩,⟨(R u93 Z1287 93),Z5110,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2016 103),(R Z6831 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2840,(R Z7570 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z715,Z4151,Z715,Z715⟩,⟨Z1412,(R (R Z5398 u84 84) u106 106),Z1412,Z1412⟩,⟨(R Z2241 u111 111),(R Z7001 u104 104),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3049 u124 124),Z7694,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3458,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),(R Z4752 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1639,Z5654,Z1639,Z1639⟩,⟨(R u113 Z2517 113),Z7278,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z291,Z3672,Z291,Z291⟩,⟨Z1197,Z4854,Z1197,Z1197⟩,⟨Z1838,Z6683,Z1838,Z1838⟩,⟨(R u113 Z2719 113),Z7512,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3863,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1337,Z5138,Z1337,Z1337⟩,⟨Z2049,(R Z6856 u104 104),Z2049,Z2049⟩,⟨Z2867,Z7599,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z793 16),(R Z4290 u84 84),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u12 Z1430 12),Z5454,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z7084,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u126 Z3195 126),(R Z7717 u64 64),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3530,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1127,(R Z4788 u84 84),Z1127,Z1127⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5701,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),(R Z7331 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3721,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1213,Z4889,Z1213,Z1213⟩,⟨Z1864,Z6769,Z1864,Z1864⟩,⟨(R u126 Z2771 126),Z7529,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u12 Z522 12),(R Z3986 u84 84),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1358,(R Z5173 u106 106),Z1358,Z1358⟩,⟨Z2151,Z6905,Z2151,Z2151⟩,⟨(R u49 Z2902 49),Z7638,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z906,Z4399,Z906,Z906⟩,⟨(R u29 Z1477 29),Z5502,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2309 45),(R Z7144 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3246,(R Z7744 u104 104),Z3246,Z3246⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3261 u111 111) u125 125),Z7754,(R u1 Z8 1)⟩,⟨(R Z931 u84 84),Z4435,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1489 93),Z5520,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),Z7156,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u12 Z155 12),Z3540,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1134,(R Z4794 u84 84),Z1134,Z1134⟩,⟨Z1734,Z5712,Z1734,Z1734⟩,⟨(R u113 Z2556 113),Z7353,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3737,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1218,Z4900,Z1218,Z1218⟩,⟨(R Z1870 u104 104),(R Z6778 u64 64),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2776,Z7535,Z2776,Z2776⟩⟩,⟨⟨(R u79 Z555 79),Z4002,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1374,Z5183,Z1374,Z1374⟩,⟨Z2160,Z6946,Z2160,Z2160⟩,⟨(R u113 Z2933 113),(R Z7644 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3321,(R Z7799 u104 104),(R u65 Z30 65)⟩,⟨Z988,Z4535,Z988,Z988⟩,⟨(R u93 Z1532 93),Z5555,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2394 45),(R Z7237 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3589,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1158,Z4816,Z1158,Z1158⟩,⟨(R Z1791 u39 39),Z5746,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2604 113),Z7390,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z363,Z3800,Z363,Z363⟩,⟨(R Z1248 u84 84),(R Z5095 u106 106),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1949,Z6812,Z1949,Z1949⟩,⟨(R u103 Z2819 103),(R Z7551 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u12 Z580 12),Z4034,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1396,(R Z5353 u84 84),Z1396,Z1396⟩,⟨Z2223,(R Z6974 u104 104),Z2223,Z2223⟩,⟨Z3025,(R Z7677 u64 64),Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3380,Z7846,(R u65 Z63 65)⟩,⟨Z1005,Z4619,Z1005,Z1005⟩,⟨(R u93 Z1590 93),Z5603,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),(R Z7257 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z276,Z3642,Z276,Z276⟩,⟨Z1182,Z4839,Z1182,Z1182⟩,⟨Z1827,Z5865,Z1827,Z1827⟩,⟨(R Z2675 u124 124),Z7501,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3831,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1307,Z5118,Z1307,Z1307⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z6839,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨Z2847,(R Z7580 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R Z722 u77 77),Z4170,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u60 Z1417 60),Z5420,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u12 Z2246 12),Z7016,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u60 Z3060 60),Z7700,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3496,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,Z4757,Z1095,Z1095⟩,⟨(R Z1653 u80 80),Z5662,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2522,Z7308,Z2522,Z2522⟩⟩,⟨⟨Z296,Z3690,Z296,Z296⟩,⟨Z1202,Z4864,Z1202,Z1202⟩,⟨Z1843,Z6741,Z1843,Z1843⟩,⟨Z2737,Z7517,Z2737,Z2737⟩⟩,⟨⟨(R u12 Z472 12),Z3880,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1345,Z5144,Z1345,Z1345⟩,⟨(R Z2054 u39 39),(R (R Z6862 u64 64) u104 104),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2875,Z7612,Z2875,Z2875⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4315,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5467,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z7089,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u126 (R Z3206 u125 125) 126),Z7728,(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 Z3294 126),(R Z7769 u104 104),(R u1 Z18 1)⟩,⟨Z936,Z4475,Z936,Z936⟩,⟨Z1500,Z5527,Z1500,Z1500⟩,⟨(R u45 Z2333 45),Z7202,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z164,Z3550,Z164,Z164⟩,⟨Z1138,Z4800,Z1138,Z1138⟩,⟨Z1750,Z5719,Z1750,Z1750⟩,⟨(R u49 Z2576 49),(R Z7361 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z3759,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1224,(R Z5077 u84 84),Z1224,Z1224⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6797,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u126 Z2780 126),(R Z7539 u104 104),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4008,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨Z1382,(R Z5314 u84 84),Z1382,Z1382⟩,⟨Z2198,Z6950,Z2198,Z2198⟩,⟨Z2946,(R Z7652 u104 104),Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z35,Z3335,(R (R Z7807 u64 64) u104 104),Z35⟩,⟨Z993,Z4550,Z993,Z993⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5571 u106 106),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2473,Z7241,Z2473,Z2473⟩⟩,⟨⟨(R Z244 u77 77),Z3614,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1167,Z4821,Z1167,Z1167⟩,⟨(R u103 Z1808 103),Z5775,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2614 113),Z7489,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3811,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1252 u84 84),Z5101,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z1969,(R Z6821 u104 104),Z1969,Z1969⟩,⟨(R u103 Z2823 103),Z7555,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4126 u84 84),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1405,(R Z5367 u84 84),Z1405,Z1405⟩,⟨Z2230,(R Z6984 u104 104),Z2230,Z2230⟩,⟨Z3042,(R Z7684 u64 64),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3390,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1009,(R Z4659 u106 106),Z1009,Z1009⟩,⟨(R u93 Z1594 93),(R Z5618 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2510 113),(R Z7265 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z284,Z3649,Z284,Z284⟩,⟨Z1187,Z4844,Z1187,Z1187⟩,⟨Z1831,Z6189,Z1831,Z1831⟩,⟨(R (R Z2679 u84 84) u124 124),Z7505,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3847,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1323,Z5127,Z1323,Z1323⟩,⟨Z2042,Z6843,Z2042,Z2042⟩,⟨Z2856,(R Z7587 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4187,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u60 Z1422 60),Z5427,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z7030 u64 64),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u60 Z3067 60),(R Z7707 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3503,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1114,Z4762,Z1114,Z1114⟩,⟨(R Z1658 u80 80),Z5668,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2526 49),(R Z7312 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z300,Z3708,Z300,Z300⟩,⟨Z1206,Z4871,Z1206,Z1206⟩,⟨Z1848,Z6755,Z1848,Z1848⟩,⟨Z2757,Z7522,Z2757,Z2757⟩⟩,⟨⟨Z502,Z3884,Z502,Z502⟩,⟨Z1349,Z5153,Z1349,Z1349⟩,⟨(R u45 Z2095 45),(R Z6873 u64 64),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2884,(R Z7622 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4347,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5476,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2298 45),Z7093,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3211,Z7735,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 Z3304 126),(R (R Z7775 u64 64) u104 104),(R u65 Z22 65)⟩,⟨Z959,Z4498,Z959,Z959⟩,⟨(R u29 Z1505 29),Z5533,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),(R Z7207 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z189 u76 76),Z3569,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1143,Z4804,Z1143,Z1143⟩,⟨Z1761,(R Z5732 u106 106),Z1761,Z1761⟩,⟨(R u49 Z2586 49),(R Z7370 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z354,Z3763,Z354,Z354⟩,⟨Z1230,(R Z5082 u84 84),Z1230,Z1230⟩,⟨Z1936,Z6804,Z1936,Z1936⟩,⟨Z2796,(R Z7543 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z4014,(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨Z1388,(R Z5329 u84 84),Z1388,Z1388⟩,⟨Z2211,Z6954,Z2211,Z2211⟩,⟨(R u126 Z2990 126),(R Z7661 u104 104),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3351,Z7818,(R u1 Z39 1)⟩,⟨Z997,(R Z4563 u106 106),Z997,Z997⟩,⟨(R u29 Z1557 29),Z5583,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),Z7246,(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩⟩,⟨⟨Z263,Z3618,Z263,Z263⟩,⟨Z1172,Z4828,Z1172,Z1172⟩,⟨Z1819,Z5810,Z1819,Z1819⟩,⟨Z2628,(R Z7493 u104 104),Z2628,Z2628⟩⟩,⟨⟨(R u16 Z371 16),Z3821,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u29 Z1267 29),Z5106,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z1974 u104 104),(R Z6828 u64 64),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2832 103),Z7564,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 Z682 16),Z4146,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1409,(R Z5373 u84 84),Z1409,Z1409⟩,⟨(R Z2237 u111 111),(R Z6993 u104 104),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3046 u124 124),Z7690,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3454,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),Z4691,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u16 Z1623 16),Z5646,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2514 113),Z7272,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z288,Z3656,Z288,Z288⟩,⟨Z1193,Z4850,Z1193,Z1193⟩,⟨Z1835,Z6541,Z1835,Z1835⟩,⟨Z2705,Z7509,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z440 65),Z3859,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1333,Z5133,Z1333,Z1333⟩,⟨Z2046,Z6850,Z2046,Z2046⟩,⟨(R Z2864 u64 64),Z7591,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),(R Z4270 u84 84),(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R u60 Z1426 60),Z5445,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u12 Z2257 12),(R Z7067 u64 64),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7712,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3515,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1122,(R Z4784 u84 84),Z1122,Z1122⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5693,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),(R Z7319 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z3716,(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨Z1210,(R Z4884 u106 106),Z1210,Z1210⟩,⟨Z1858,(R Z6763 u64 64),Z1858,Z1858⟩,⟨(R u126 Z2768 126),Z7526,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3979,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1355,Z5160,Z1355,Z1355⟩,⟨(R Z2133 u106 106),Z6894,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2892 u104 104),(R Z7635 u104 104),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z883,Z4379,Z883,Z883⟩,⟨(R u29 Z1470 29),(R Z5490 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2305 45),(R Z7120 u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3235 u64 64),(R Z7741 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3315 u124 124),Z7789,(R u65 Z26 65)⟩,⟨(R Z983 u84 84),(R Z4526 u106 106),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1528 93),Z5538,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2364 109),Z7217,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3575,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1147,Z4809,Z1147,Z1147⟩,⟨(R Z1786 u39 39),Z5738,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2590 49),Z7377,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z359,Z3793,Z359,Z359⟩,⟨Z1241,Z5089,Z1241,Z1241⟩,⟨Z1945,Z6808,Z1945,Z1945⟩,⟨Z2815,Z7547,Z2815,Z2815⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4027,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨Z1392,(R Z5335 u84 84),Z1392,Z1392⟩,⟨Z2215,(R Z6958 u64 64),Z2215,Z2215⟩,⟨(R u60 Z3006 60),Z7667,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3359,(R Z7836 u64 64),(R u1 Z43 1)⟩,⟨Z1001,Z4599,Z1001,Z1001⟩,⟨(R u93 Z1580 93),Z5598,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2492 49),Z7250,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z270,Z3633,Z270,Z270⟩,⟨Z1178,Z4833,Z1178,Z1178⟩,⟨Z1823,(R Z5846 u106 106),Z1823,Z1823⟩,⟨(R u60 Z2646 60),Z7497,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z382,Z3827,Z382,Z382⟩,⟨(R u93 Z1292 93),Z5111,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2019 103),Z6832,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2841,Z7571,Z2841,Z2841⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4155,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1413,(R Z5403 u84 84),Z1413,Z1413⟩,⟨Z2242,(R Z7008 u64 64),Z2242,Z2242⟩,⟨(R Z3050 u124 124),Z7695,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3488,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),Z4753,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1641,(R Z5656 u106 106),Z1641,Z1641⟩,⟨(R u113 Z2518 113),(R Z7282 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z292,Z3674,Z292,Z292⟩,⟨Z1198,Z4855,Z1198,Z1198⟩,⟨Z1839,Z6719,Z1839,Z1839⟩,⟨(R u113 Z2720 113),Z7513,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z455 u77 77),Z3864,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1341,Z5139,Z1341,Z1341⟩,⟨Z2050,(R Z6857 u104 104),Z2050,Z2050⟩,⟨Z2868,(R Z7604 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),(R Z4294 u84 84),(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u60 Z1431 60),Z5455,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2273,Z7085,Z2273,Z2273⟩,⟨(R u126 Z3196 126),Z7718,(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3531,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,(R Z4789 u84 84),Z1128,Z1128⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5704,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7342 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3722,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1214,Z4890,Z1214,Z1214⟩,⟨(R Z1865 u104 104),Z6770,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2772,(R Z7530 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R Z538 u15 15),Z3990,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1359,(R Z5174 u106 106),Z1359,Z1359⟩,⟨Z2156,Z6910,Z2156,Z2156⟩,⟨Z2916,Z7639,Z2916,Z2916⟩⟩,⟨⟨Z907,Z4407,Z907,Z907⟩,⟨(R u29 Z1483 29),Z5505,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2310 45),(R Z7145 u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3255,(R (R Z7747 u64 64) u104 104),Z3255,Z3255⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31989 ok31989)
