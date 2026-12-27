import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s27034 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 57349) (lf 57349)) (node (lf 15637717129) (lf 9150503880653881835548) (lf 15637717129) (lf 15637717129)) (node (lf 1044949476249747652) (lf 16846323828) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943819) (lf 114361557975096) (lf 16040943819) (lf 16040943819))) (node (node (lf 40133315338245) (lf 3416479) (lf 40133315338245) (lf 40133315338245)) (node (lf 131403384938639) (lf 7527172396562072010796) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223377) (lf 6124985643284297842702) (lf 6510223377) (lf 6510223377)) (lf 139104933028083)) (node (node (lf 1543675923) (lf 13423370312) (lf 1543675923) (lf 1543675923)) (node (lf 171527639580724) (lf 13690847308) (lf 171527639580724) (lf 171527639580724)) (node (lf 2056413) (lf 6124994653782087483412) (lf 2056413) (lf 2056413)) (lf 136905775456441)) (node (node (lf 14832345237) (lf 1116987273641295888) (lf 14832345237) (lf 14832345237)) (node (lf 17114325167) (lf 96767426281486) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 107763145932836) (lf 1990891) (lf 1990891)) (lf 3326217))) (node (node (node (lf 1204363) (lf 3408207) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 9150368773764572102686) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 82472499068936) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 114362497499206) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7453250302387237781643) (lf 1597456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 116559910174766) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 792723703900438542) (lf 1744981) (lf 1744981)) (lf 9298276040563618513108)) (node (node (lf 10537312403) (lf 15033983072) (lf 10537312403) (lf 10537312403)) (node (lf 516147) (lf 139652204838996) (lf 516147) (lf 516147)) (node (lf 6241820749) (lf 135249863294996) (lf 6241820749) (lf 6241820749)) (lf 8389566573)) (node (node (lf 1843359) (lf 1116992771199516688) (lf 1843359) (lf 1843359)) (node (lf 117111747322053) (lf 1130534358420930582) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 107763280150566) (lf 15906709733) (lf 15906709733)) (lf 3391773))) (node (node (node (lf 9463472261) (lf 3539291) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511141) (lf 136350046027806) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306960662733) (lf 130851011411976) (lf 130306960662733) (lf 130306960662733)) (node (lf 139654017663206) (lf 134155988795496) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 112711552966797) (lf 1144021518205829148) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702322458773) (lf 12080234548) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653250196) (lf 882802293517877262) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 136905775538391)) (node (node (lf 10671546515) (lf 112163272900684) (lf 10671546515) (lf 10671546515)) (node (lf 2056383) (lf 9371954907919625748556) (lf 2056383) (lf 2056383)) (node (lf 9298167940976408625308) (lf 936845489583292438) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 1148555360443547838)) (node (node (lf 15369347237) (lf 139646433083408) (lf 15369347237) (lf 15369347237)) (node (lf 98531217785703672605851654) (lf 138001864065092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927751) (lf 891813893100847160) (lf 7449927751) (lf 7449927751)) (lf 3326245))) (node (node (node (lf 4764852231) (lf 3244397) (lf 4764852231) (lf 4764852231)) (node (lf 61026049810471) (lf 9298275992726942973982) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929432590) (lf 828759097855115276) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7986913395)) (node (node (lf 81605370723245044522893318) (lf 11677491246) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 93696104703966975552176150) (lf 123157516910646) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108007568553951382) (lf 108861181181966) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9372063017957968363702)) (node (node (lf 1515657) (lf 1144052856904466556) (lf 1515657) (lf 1515657)) (node (lf 16980091061) (lf 698136016963354636) (lf 16980091061) (lf 16980091061)) (node (lf 17114587295) (lf 8781541974282720559126) (lf 17114587295) (lf 17114587295)) (lf 3187075)) (node (node (lf 15503646887) (lf 9150368772665060474908) (lf 15503646887) (lf 15503646887)) (node (lf 57729259986953) (lf 13153894427) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 1044943977013116998) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522869)))) (node (node (node (node (lf 286727) (lf 3293509) (lf 286727) (lf 286727)) (node (lf 828759099600830600) (lf 9298122869240100470812) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1044949476249731208) (lf 1130534364192292972) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8389501035) (lf 135252279214136) (lf 8389501035) (lf 8389501035))) (node (node (lf 1188989885118226436) (lf 3359103) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 8781505959783715651726) (lf 1116987273641574444) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15034097868) (lf 81373390077966) (lf 15034097868) (lf 15034097868)) (lf 139104664576181)) (node (node (lf 12013723795) (lf 13691805772) (lf 12013723795) (lf 12013723795)) (node (lf 12416639157) (lf 136353133035596) (lf 12416639157) (lf 12416639157)) (node (lf 2056415) (lf 7305658332095684329492) (lf 2056415) (lf 2056415)) (lf 136905708437688)) (node (node (lf 1302559) (lf 954858784151683088) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 1071941932995690510) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 129753378816036) (lf 1990819) (lf 1990819)) (lf 3375377))) (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (node (lf 15772016811) (lf 7822230222052832739358) (lf 15772016811) (lf 15772016811)) (node (lf 100344237589254090412032012) (lf 91268592222216) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413930598572) (lf 129755660517446) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 15944059559941) (lf 116553870237712) (lf 15944059559941) (lf 15944059559941)) (node (lf 29140480991253) (lf 138550143057966) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308438262509879316) (lf 8560027918612425900046) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 9298262528114529304756)) (node (node (lf 12147990677) (lf 16912769148) (lf 12147990677) (lf 12147990677)) (node (lf 417835) (lf 139652339056726) (lf 417835) (lf 417835)) (node (lf 6241755165) (lf 8781388851895389683734) (lf 6241755165) (lf 6241755165)) (lf 1139548161054703836)) (node (node (lf 319523) (lf 14227767312) (lf 319523) (lf 319523)) (node (lf 117111478853765) (lf 138000521805862) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 7674737338654227218470) (lf 16443613413) (lf 16443613413)) (lf 3522845))) (node (node (node (lf 11074117765) (lf 3473761) (lf 11074117765) (lf 11074117765)) (node (lf 130304812916909) (lf 9150503881753393463326) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854109071898132676) (lf 792711609138135052) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139654017630382) (lf 135256305746036) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 918828892453707914) (lf 900827138461597726) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9002839869819446395028) (lf 136351522422836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12617996332616565440534) (lf 1044931880103510030) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 140204444672183)) (node (node (lf 12282224791) (lf 1144026468625399884) (lf 12282224791) (lf 12282224791)) (node (lf 1400987) (lf 1144050653250650190) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 1107982275423682582) (lf 6510338079) (lf 6510338079)) (lf 8523849849)) (node (node (lf 125906229502117) (lf 6346391615862070296604) (lf 125906229502117) (lf 125906229502117)) (node (lf 118210990497927) (lf 1441947) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 1062950678941237304) (lf 6912794663) (lf 6912794663)) (lf 3309863))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594852366) (lf 7379508371979579588652) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535523155985) (lf 8707691942095406694412) (lf 44535523155985) (lf 44535523155985)) (lf 16443662515)) (node (node (lf 86871016292486) (lf 12080930868) (lf 86871016292486) (lf 86871016292486)) (node (lf 135801968418983) (lf 918834384776822838) (lf 135801968418983) (lf 135801968418983)) (node (lf 778333) (lf 9002902898769591320590) (lf 778333) (lf 778333)) (lf 9372058511608756486326)) (node (node (lf 221203) (lf 10469212176) (lf 221203) (lf 221203)) (node (lf 1135011022027194524) (lf 936833944040112140) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 15101305041) (lf 8781587010278994346006) (lf 15101305041) (lf 15101305041)) (lf 3285391)) (node (node (lf 11879637157) (lf 109961632350236) (lf 11879637157) (lf 11879637157)) (node (lf 57729796874249) (lf 1130533261996294212) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 13960085584) (lf 136904835915977) (lf 136904835915977)) (lf 3178809)))) (node (node (node (node (lf 1138821) (lf 3424585) (lf 1138821) (lf 1138821)) (node (lf 1044936280432230536) (lf 6715389548831227346974) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 7181295691) (lf 76974940848136) (lf 7181295691) (lf 7181295691)) (node (lf 8389500973) (lf 8707800059272789360708) (lf 8389500973) (lf 8389500973))) (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 11879694508) (lf 100067235512366) (lf 11879694508) (lf 11879694508)) (node (lf 5839167571) (lf 6789077437138304417806) (lf 5839167571) (lf 5839167571)) (lf 139104933028021)) (node (node (lf 1220629) (lf 1597518) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 14362001486) (lf 16711622839) (lf 16711622839)) (node (lf 1728667) (lf 11812372500) (lf 1728667) (lf 1728667)) (lf 1024123)) (node (node (lf 10551960982613777399822) (lf 12080021520) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1663171) (lf 16845537300) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 891809494383247398) (lf 7852597349) (lf 7852597349)) (lf 3522833))) (node (node (node (lf 1409359877) (lf 3359063) (lf 1409359877) (lf 1409359877)) (node (lf 11068316684945203691532) (lf 100066161770526) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912724082885) (lf 7674728314962298044424) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413527748780) (lf 127557308317776) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 42334217707533) (lf 138546787147792) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987297813) (lf 1008901980485697582) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319253) (lf 7231871352502177021966) (lf 134704470319253) (lf 134704470319253)) (lf 69827109511223)) (node (node (lf 14295670933) (lf 17046683715) (lf 14295670933) (lf 14295670933)) (node (lf 1564861) (lf 138555109113976) (lf 1564861) (lf 1564861)) (node (lf 16980386013) (lf 7674593214670058078230) (lf 16980386013) (lf 16980386013)) (lf 9335178535360133824700)) (node (node (lf 1466531) (lf 16912449552) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 11141341222) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 8781541983078813581350) (lf 16443547813) (lf 16443547813)) (lf 3473695))) (node (node (node (lf 13221798021) (lf 3195235) (lf 13221798021) (lf 13221798021)) (node (lf 6936768500368374268044) (lf 1008893184392675358) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 9002650696090946486284) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449976913)) (node (node (lf 25839664226315) (lf 1134993975838007326) (lf 25839664226315) (lf 25839664226315)) (node (lf 34638441930791) (lf 9298113875234985246772) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804116164807) (lf 7305739393590442262542) (lf 135804116164807) (lf 135804116164807)) (lf 140204310421719)) (node (node (lf 14429905047) (lf 138551552344142) (lf 14429905047) (lf 14429905047)) (node (lf 4094074925) (lf 1130494775062216712) (lf 4094074925) (lf 4094074925)) (node (lf 8523604047) (lf 7305793441184017317910) (lf 8523604047) (lf 8523604047)) (lf 8523817057)) (node (node (lf 56628540203047) (lf 9150296715071022415900) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466154191170060422) (lf 138004682637422) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 936856486444400708) (lf 15638257863) (lf 15638257863)) (lf 3457325))) (node (node (node (lf 11208351879) (lf 3162487) (lf 11208351879) (lf 11208351879)) (node (lf 105015240155303) (lf 112161729380396) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750412305) (lf 108861046964236) (lf 53331750412305) (lf 53331750412305)) (lf 9224480056519836713138)) (node (node (lf 9346855575561) (lf 12214362166) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010591510958326464662) (lf 112163608428616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778323) (lf 9002947934765865107470) (lf 778323) (lf 778323)) (lf 8121147449)) (node (node (lf 1269899) (lf 10603446288) (lf 1269899) (lf 1269899)) (node (lf 8523341879) (lf 1044920335097200652) (lf 8523341879) (lf 8523341879)) (node (lf 1925349) (lf 792724804888477732) (lf 1925349) (lf 1925349)) (lf 3449251)) (node (node (lf 12416589991) (lf 117658213859356) (lf 12416589991) (lf 12416589991)) (node (lf 110514274869385) (lf 1130531063107223622) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016101) (lf 15570698344) (lf 16712016101) (lf 16712016101)) (lf 3309881)))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 1138823) (lf 1138823)) (node (lf 3020251147) (lf 95668115193886) (lf 3020251147) (lf 3020251147)) (node (lf 1053954476615417994) (lf 9002650693891923230728) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639757) (lf 134153572876356) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9597722763) (lf 3244417) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 9371765740242601426990) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 82472901722126) (lf 14295916691) (lf 14295916691)) (lf 139104664461525)) (node (node (lf 46732801187861) (lf 14362001475) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622837) (lf 17046683726) (lf 16711622837) (lf 16711622837)) (node (lf 6510321749) (lf 108861583835156) (lf 6510321749) (lf 6510321749)) (lf 2089211)) (node (node (lf 14966579343) (lf 1116991671687872528) (lf 14966579343) (lf 14966579343)) (node (lf 55531042086981) (lf 1130511268676403222) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693605) (lf 1107982276497424422) (lf 7315693605) (lf 7315693605)) (lf 3227925))) (node (node (node (lf 2483134469) (lf 3359067) (lf 2483134469) (lf 2483134469)) (node (lf 11068532865973856010252) (lf 10603839518) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130305886871693) (lf 114358336749576) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449731119) (lf 135253889826896) (lf 7449731119) (lf 7449731119))) (node (node (lf 95118293049483) (lf 918820090991370268) (lf 95118293049483) (lf 95118293049483)) (node (lf 99517816152213) (lf 8265096203806836424750) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653364932) (lf 8560036925811680657422) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 69826975031351)) (node (node (lf 47830836371475) (lf 963880284506996808) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056381) (lf 1008916274136858696) (lf 2056381) (lf 2056381)) (node (lf 14832803997) (lf 8781397859094644441110) (lf 14832803997) (lf 14832803997)) (lf 140204310388959)) (node (node (lf 10773348923200854310916) (lf 1117004865827602448) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630279) (lf 1130534359494672422) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 129753513033766) (lf 7449944167) (lf 7449944167)) (lf 3195173))) (node (node (node (lf 1543577607) (lf 3178857) (lf 1543577607) (lf 1543577607)) (node (lf 8707709974640019669132) (lf 9150539910550412492830) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465414) (lf 8707601870102859120652) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 893033)) (node (node (lf 25840603766799) (lf 94563235029036) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424767508503) (lf 109963377180726) (lf 65424767508503) (lf 65424767508503)) (node (lf 122609976533143) (lf 7305793436785970806798) (lf 122609976533143) (lf 122609976533143)) (lf 140204310323383)) (node (node (lf 1237129) (lf 1008923970718318659) (lf 1237129) (lf 1237129)) (node (lf 8389107757) (lf 16845438984) (lf 8389107757) (lf 8389107757)) (node (lf 17114603743) (lf 7674737329858134196246) (lf 17114603743) (lf 17114603743)) (lf 1024097)) (node (node (lf 88859811120685952352403462) (lf 774704903049543708) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 16845832248) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 1071964475265761348) (lf 16040911015) (lf 16040911015)) (lf 3457327))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (node (lf 131403519221903) (lf 123156845821996) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436448785) (lf 129751768203276) (lf 5436448785) (lf 5436448785)) (lf 68727597867061)) (node (node (lf 10035389073414974177288) (lf 1144021519950659638) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653869361651826838) (lf 123158724870216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608356753915930) (lf 130851414065166) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 66528306077753)) (node (node (lf 10478164998020038606868) (lf 1144001175226662928) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819292335) (lf 1130538755796418572) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 891809494249029668) (lf 1925351) (lf 1925351)) (lf 3383707)) (node (node (lf 15637733513) (lf 139648446742556) (lf 15637733513) (lf 15637733513)) (node (lf 128107132035269) (lf 15838961772) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 16510222454) (lf 1925227) (lf 1925227)) (lf 3506491))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 155653) (lf 155653)) (node (lf 15637881009) (lf 9371864809538799108124) (lf 15637881009) (lf 15637881009)) (node (lf 936859236700815496) (lf 16846340214) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943787) (lf 127555697705016) (lf 16040943787) (lf 16040943787))) (node (node (lf 1188959098322862084) (lf 3473789) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7010555477762724118670) (lf 9371846803936382615596) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085556937) (lf 792714907807285262) (lf 123709085556937) (lf 123709085556937)) (lf 136905641320661)) (node (node (lf 82814444134824463330082835) (lf 13690830883) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1405189058262908980) (lf 116561923440716) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1810587) (lf 792716007721582612) (lf 1810587) (lf 1810587)) (lf 136905641238713)) (node (node (lf 14832345229) (lf 810743593928343568) (lf 14832345229) (lf 14832345229)) (node (lf 17114325151) (lf 138000521609230) (lf 17114325151) (lf 17114325151)) (node (lf 1925315) (lf 108862657576996) (lf 1925315) (lf 1925315)) (lf 3195149))) (node (node (node (lf 1335435) (lf 3440975) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 9297942726354516951070) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 8707538817509052563464) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 8707800060372300988486) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1155085) (lf 109964249595920) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 117659421818926) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 6789140487533087719438) (lf 64327135043605) (lf 64327135043605)) (lf 9298276040563618513076)) (node (node (lf 12147925139) (lf 16644333688) (lf 12147925139) (lf 12147925139)) (node (lf 516139) (lf 123159664394326) (lf 516139) (lf 516139)) (node (lf 8389369941) (lf 792723704437309462) (lf 8389369941) (lf 8389369941)) (lf 114852565098911132447113276)) (node (node (lf 1843357) (lf 13422362640) (lf 1843357) (lf 1843357)) (node (lf 125907840344261) (lf 1130538756467507222) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 8560172046994641551398) (lf 16443580645) (lf 16443580645)) (lf 3440925))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (node (lf 97318390243469) (lf 138549069316126) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 134149546344456) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144045712696983726) (lf 135255500439656) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 774704907278172292) (lf 10940039198) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 6936804533563976614036) (lf 116560312827956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 891809492772634638) (lf 1761367) (lf 1761367)) (lf 136905775538359)) (node (node (lf 12282159251) (lf 1008918473160097859) (lf 12282159251) (lf 12282159251)) (node (lf 1466539) (lf 1117009263874179150) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 11812388886) (lf 1826911) (lf 1826911)) (lf 1148555359906676926)) (node (node (lf 12148056197) (lf 1117009263874179088) (lf 12148056197) (lf 12148056197)) (node (lf 98531217821732469624815622) (lf 108863463579718) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 936849889374634040) (lf 7449927719) (lf 7449927719)) (lf 3162407))) (node (node (node (lf 2617434119) (lf 3285391) (lf 2617434119) (lf 2617434119)) (node (lf 61026049777679) (lf 95669054717996) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 936845488912203788) (lf 1712209) (lf 1712209)) (lf 111830139851395719213236274)) (node (node (lf 96217938911371) (lf 13087653934) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730988573316399126) (lf 136351656640566) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108003719927611542) (lf 8560181040999756775438) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9372063017957968232630)) (node (node (lf 101165137297544) (lf 711654505045000208) (lf 101165137297544) (lf 101165137297544)) (node (lf 12684992669) (lf 1130484879725854732) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 9076689879462610255894) (lf 1843297) (lf 1843297)) (lf 3195139)) (node (node (lf 100617059360903) (lf 98966515908636) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874309) (lf 13154607172) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 1062958375522631750) (lf 1908841) (lf 1908841)) (lf 3359031)))) (node (node (node (node (lf 548871) (lf 3162439) (lf 548871) (lf 548871)) (node (lf 1044936280432230564) (lf 9298167905236374257692) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1663051) (lf 1130537662727225452) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 9003056044246666379320) (lf 8389501029) (lf 8389501029))) (node (node (lf 1122439) (lf 3383707) (lf 1122439) (lf 1122439)) (node (lf 8781505959783715618958) (lf 9298167914032467279916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15034097864) (lf 6051207674188580175886) (lf 15034097864) (lf 15034097864)) (lf 134706483601589)) (node (node (lf 14161207443) (lf 639011) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 138552156323916) (lf 12416639157) (lf 12416639157)) (node (lf 1826971) (lf 828759098391986196) (lf 1826971) (lf 1826971)) (lf 1121531563521933496)) (node (node (lf 10551816850382935736334) (lf 1116988373152940048) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 680003) (lf 1130534357884059662) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 135250937036836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408145))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 8264952079822667284510) (lf 1417261) (lf 1417261)) (node (lf 100344827885064449117683724) (lf 936845488643768328) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1067481769849749676) (lf 130855172161606) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 24740152582149) (lf 123156241842192) (lf 24740152582149) (lf 24740152582149)) (node (lf 31339638464533) (lf 139649654702126) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 9076536752677232869390) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 9298276040562678857908)) (node (node (lf 14295474325) (lf 16912449603) (lf 14295474325) (lf 14295474325)) (node (lf 417819) (lf 136354475212896) (lf 417819) (lf 417819)) (node (lf 8389369885) (lf 792724803948953622) (lf 8389369885) (lf 8389369885)) (lf 1139548161054703804)) (node (node (lf 1351843) (lf 14362001424) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 1130511269750145062) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 108862791794726) (lf 15906676933) (lf 15906676933)) (lf 3359007))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577741) (lf 9371864810638310735902) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 6789041407241773760524) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1144045712696983726)) (node (node (lf 918828892453707908) (lf 954849988058832926) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9002857884217955877012) (lf 138550545711156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248672278) (lf 1071953477867782158) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 136905775440087)) (node (node (lf 14429708439) (lf 117653516173379) (lf 14429708439) (lf 14429708439)) (node (lf 2056363) (lf 9372062998708729348180) (lf 2056363) (lf 2056363)) (node (lf 6376054863) (lf 7305739397988488773654) (lf 6376054863) (lf 6376054863)) (lf 1040509)) (node (node (lf 8412526040113556504708) (lf 6420178592157042720796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575462789314) (lf 2056368) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 108203214782563847118569510) (lf 1098979475960266808) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3326247))) (node (node (node (lf 11208302727) (lf 3391859) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594819598) (lf 7527082324569524437036) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5436465225) (lf 8781478918390379118604) (lf 5436465225) (lf 5436465225)) (lf 16577880275)) (node (node (lf 95667109314694) (lf 12080144436) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968418967) (lf 1135007169977630774) (lf 135801968418967) (lf 135801968418967)) (node (lf 761939) (lf 9076689875064563744782) (lf 761939) (lf 761939)) (lf 2039929)) (node (node (lf 1286299) (lf 900805692213133328) (lf 1286299) (lf 1286299)) (node (lf 1564735) (lf 936825696562053132) (lf 1564735) (lf 1564735)) (node (lf 123709958095056) (lf 127553416003606) (lf 123709958095056) (lf 123709958095056)) (lf 3293443)) (node (node (lf 12416508069) (lf 112160655638556) (lf 12416508069) (lf 12416508069)) (node (lf 12101532530700077023300) (lf 1130538759554515012) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16712016103) (lf 1071971072335528016) (lf 16712016103) (lf 16712016103)) (lf 3211577)))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 1204357) (lf 1204357)) (node (lf 1044936280432214152) (lf 94568603549726) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 99740291179273090748661770) (lf 5534662808028219293704) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315497005) (lf 127556503011396) (lf 7315497005) (lf 7315497005))) (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 7896026214343152943150) (lf 1466419) (lf 1466419)) (node (lf 5839151123) (lf 7231799294908138962958) (lf 5839151123) (lf 5839151123)) (lf 136905641205973)) (node (node (lf 29139004465171) (lf 14228414548) (lf 29139004465171) (lf 29139004465171)) (node (lf 16711622839) (lf 15033172046) (lf 16711622839) (lf 16711622839)) (node (lf 1663131) (lf 1098975076034707476) (lf 1663131) (lf 1663131)) (lf 1040507)) (node (node (lf 86441664369572064459407374) (lf 918833285130780688) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1728707) (lf 1130538756333289492) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 936845490657034278) (lf 7047258181) (lf 7047258181)) (lf 3358995))) (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (node (lf 11068532865973856059428) (lf 9297978755151535980574) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130306155323595) (lf 107761266884616) (lf 130306155323595) (lf 130306155323595)) (node (lf 1957999) (lf 129756331606096) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 10940022812) (lf 42334217805837) (lf 42334217805837)) (node (lf 93089501971846011145191444) (lf 1116988373153202222) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134705007206597) (lf 7305658328797149446158) (lf 134705007206597) (lf 134705007206597)) (lf 66528440148023)) (node (node (lf 7822230220957683957892) (lf 17047249022) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548467) (lf 139654620758136) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 91269531746326) (lf 15101304989) (lf 15101304989)) (lf 2089087)) (node (node (lf 1351717) (lf 17046683664) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 16845684774) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 114360350015526) (lf 15369543845) (lf 15369543845)) (lf 3490079))) (node (node (node (lf 7231862348606289805445) (lf 3309923) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709976289488486564) (lf 1116979577060179998) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898083468) (lf 6051207673089068548108) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 909417)) (node (node (lf 43431850270731) (lf 1135014319085289502) (lf 43431850270731) (lf 43431850270731)) (node (lf 65425170178103) (lf 9371900851529957670964) (lf 65425170178103) (lf 65425170178103)) (node (lf 118211661586583) (lf 7674674275065304383502) (lf 118211661586583) (lf 118211661586583)) (lf 140204310421687)) (node (node (lf 7896026205551422750854) (lf 139651063988302) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074909) (lf 138000521560072) (lf 4094074909) (lf 4094074909)) (node (lf 6375989279) (lf 107762206408726) (lf 6375989279) (lf 6375989279)) (lf 1040481)) (node (node (lf 10846928735012479320070) (lf 6715389547731715719196) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035945575395639430) (lf 138005085290612) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 13154779204) (lf 15638257831) (lf 15638257831)) (lf 3506477))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 97318524477583) (lf 11543363628) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465169) (lf 114358605185036) (lf 5436465169) (lf 5436465169)) (lf 2007157)) (node (node (lf 44531361898509) (lf 900827140072210486) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925158) (lf 13422411848) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778315) (lf 9076734911060837531662) (lf 778315) (lf 778315)) (lf 66528440295481)) (node (node (lf 1286173) (lf 954849988058529808) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 1130533258238197772) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 7305658340891777351716) (lf 1990885) (lf 1990885)) (lf 3482023)) (node (node (lf 11879637129) (lf 123155772080156) (lf 11879637129) (lf 11879637129)) (node (lf 128107132035271) (lf 1130538759688732742) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241481) (lf 15839133804) (lf 15638241481) (lf 15638241481)) (lf 3359035)))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 1204359) (lf 1204359)) (node (lf 7181017131) (lf 7822203200455068467230) (lf 7181017131) (lf 7181017131)) (node (lf 1679437) (lf 6051207670890045292552) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 135253084520516) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624254603) (lf 85766403489808) (lf 13624254603) (lf 13624254603)) (node (lf 16308936883) (lf 109962840309806) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 8559964868217642598414) (lf 16309215443) (lf 16309215443)) (lf 139104664461493)) (node (node (lf 10182836931262867980292) (lf 15033172003) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 2039993) (lf 123159530176596) (lf 2039993) (lf 2039993)) (node (lf 6510321741) (lf 114359142055956) (lf 6510321741) (lf 6510321741)) (lf 2056435)) (node (node (lf 8191210140077751713934) (lf 1135006070465789968) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926090784102505085681668) (lf 1130512368188047382) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 7305739406784581795878) (lf 7852564549) (lf 7852564549)) (lf 3277077))) (node (node (node (lf 2483200005) (lf 3391835) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292621) (lf 116558836432926) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 8707800026287440527368) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826438094895) (lf 9003083079038570184784) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112711552835723) (lf 85767142006812) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702322573477) (lf 9298167915131978907694) (lf 134702322573477) (lf 134702322573477)) (node (lf 990909030104334484) (lf 8707610878401625505806) (lf 990909030104334484) (lf 990909030104334484)) (lf 113038991888536552793096246)) (node (node (lf 30238650327047) (lf 1135017070347386952) (lf 30238650327047) (lf 30238650327047)) (node (lf 1564851) (lf 9372081006510169096264) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 828759098526203926) (lf 16980353229) (lf 16980353229)) (lf 140204310388927)) (node (node (lf 10773348927598900822020) (lf 116553870327824) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 47834058006599) (lf 1130538757541249062) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986815079) (lf 134151559610406) (lf 7986815079) (lf 7986815079)) (lf 3227941))) (node (node (node (lf 2617319431) (lf 3211625) (lf 2617319431) (lf 2617319431)) (node (lf 8707709976289488437388) (lf 9298113863140357341214) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100948774286038799349235726) (lf 792724803277864972) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 893009)) (node (node (lf 43432789811215) (lf 1008900880973979692) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424633159703) (lf 112162400469046) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 107761669537806) (lf 135804116066455) (lf 135804116066455)) (lf 140204310192311)) (node (node (lf 1515671) (lf 1135030259721961539) (lf 1515671) (lf 1515671)) (node (lf 8389107741) (lf 1130531058946473992) (lf 8389107741) (lf 8389107741)) (node (lf 15101321375) (lf 108861718052886) (lf 15101321375) (lf 15101321375)) (lf 991329)) (node (node (lf 12282355879) (lf 9150359765465805717532) (lf 12282355879) (lf 12282355879)) (node (lf 40136939708425) (lf 1130531062167699512) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 1107993272284790852) (lf 16577781959) (lf 16577781959)) (lf 3506479))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 136350985551916) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223433) (lf 134149814779916) (lf 6510223433) (lf 6510223433)) (lf 66528305913909)) (node (node (lf 1225023080250851340) (lf 13422362659) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9076653868811560468630) (lf 136352864600136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 134149948997646) (lf 1827037) (lf 1827037)) (lf 8121032761)) (node (node (lf 10478164998020038606860) (lf 810742494416699408) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292319) (lf 698140415144149006) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 11812503588) (lf 1990887) (lf 1990887)) (lf 3178761)) (node (node (lf 12416589989) (lf 7527172387765978988572) (lf 12416589989) (lf 12416589989)) (node (lf 114912455598217) (lf 16846258284) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 107764488110136) (lf 16040960235) (lf 16040960235)) (lf 3522875))))) (node (node (node (node (node (lf 90119) (lf 3227973) (lf 90119) (lf 90119)) (node (lf 15637815433) (lf 1116978477548552220) (lf 15637815433) (lf 15637815433)) (node (lf 1044945627757707400) (lf 1130533264412213352) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9224444023324234301610) (lf 129754720993336) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1188989884648439812) (lf 3506557) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8781505959783715651750) (lf 918828887218683948) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123159329734856) (lf 7305577264003856629774) (lf 123159329734856) (lf 123159329734856)) (lf 136905641320629)) (node (node (lf 12013707411) (lf 13691543628) (lf 12013707411) (lf 12013707411)) (node (lf 171531867463734) (lf 117661435084876) (lf 171531867463734) (lf 171531867463734)) (node (lf 1827027) (lf 792723704303091732) (lf 1827027) (lf 1827027)) (lf 136905708437736)) (node (node (lf 103914386137229) (lf 11677319184) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 891797947900542990) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 114360215797796) (lf 1925283) (lf 1925283)) (lf 3244301))) (node (node (node (lf 1597579) (lf 3457359) (lf 1597579) (lf 1597579)) (node (lf 15772000427) (lf 9371729702649489375262) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 792724803009429512) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 9002947965552190685254) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 15944059559947) (lf 112155286855696) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339638579237) (lf 123156980039726) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308438262509879364) (lf 7305649321597894688782) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 9298276040563618382004)) (node (node (lf 14295408787) (lf 16643981379) (lf 14295408787) (lf 14295408787)) (node (lf 516123) (lf 136353804124246) (lf 516123) (lf 516123)) (node (lf 6241820701) (lf 7305649325995941199894) (lf 6241820701) (lf 6241820701)) (lf 139104664527069)) (node (node (lf 15033680028) (lf 13690830864) (lf 15033680028) (lf 15033680028)) (node (lf 112713432342661) (lf 16845668388) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 8707745999584586399782) (lf 15638241477) (lf 15638241477)) (lf 3473693))) (node (node (node (lf 13221568645) (lf 3375457) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577765) (lf 139648580960286) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629957) (lf 135249057988616) (lf 130306960629957) (lf 130306960629957)) (node (lf 131407344877742) (lf 134156257230956) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 918820095354028164) (lf 10603749406) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9002857885867424759972) (lf 117659824472116) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 936845489046421518) (lf 65426780905495) (lf 65426780905495)) (lf 140204444672231)) (node (node (lf 14429642899) (lf 1135019264605519939) (lf 14429642899) (lf 14429642899)) (node (lf 1466523) (lf 1008923970718318670) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 1044931880640380950) (lf 6510338135) (lf 6510338135)) (lf 1148553160883421374)) (node (node (lf 15369412773) (lf 1135023662652096528) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821735768159698950) (lf 138001998282822) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986798663) (lf 12349472824) (lf 7986798663) (lf 7986798663)) (lf 3211559))) (node (node (node (lf 4764917767) (lf 3375473) (lf 4764917767) (lf 4764917767)) (node (lf 11142112669538808283150) (lf 8264925065921484406828) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 53331750412365) (lf 11812306956) (lf 53331750412365) (lf 53331750412365)) (lf 16577896691)) (node (node (lf 96217938911367) (lf 1008901980485435427) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802102669479) (lf 138550679928886) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553853078) (lf 8707754993589701623822) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 9150697582724241866934)) (node (node (lf 237595) (lf 783712100156669968) (lf 237595) (lf 237595)) (node (lf 16980091053) (lf 96766419492876) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348688) (lf 114359276273686) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3219847)) (node (node (lf 127005875364007) (lf 7527082315773431414812) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 13154345028) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032777) (lf 1071965574777389126) (lf 8121032777) (lf 8121032777)) (lf 3408183)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044931881714614408) (lf 9298275991627431346204) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5302231115) (lf 1130538762775740532) (lf 5302231115) (lf 5302231115)) (node (lf 7315693613) (lf 108864805060676) (lf 7315693613) (lf 7315693613))) (node (node (lf 1122437) (lf 3408255) (lf 1122437) (lf 1122437)) (node (lf 8781505959233624260750) (lf 9371954890327439704108) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123159329734856) (lf 6124994650483552600078) (lf 123159329734856) (lf 123159329734856)) (lf 139104933028069)) (node (node (lf 14161436819) (lf 1335374) (lf 14161436819) (lf 14161436819)) (node (lf 136901614297269) (lf 139651667968076) (lf 136901614297269) (lf 136901614297269)) (node (lf 1728715) (lf 891809493175287828) (lf 1728715) (lf 1728715)) (lf 136905708339384)) (node (node (lf 10551960965571011592206) (lf 1135002771930857488) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1614019) (lf 1130538755930636302) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 828759099599945766) (lf 1876069) (lf 1876069)) (lf 3457297))) (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (node (lf 59926403964941) (lf 9150395795362336374814) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947084) (lf 11812274184) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930401964) (lf 134153707094086) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 24740957921293) (lf 123151745310736) (lf 24740957921293) (lf 24740957921293)) (node (lf 64325255864357) (lf 8265060175009817395246) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319301) (lf 792724803412082702) (lf 134704470319301) (lf 134704470319301)) (lf 2023543)) (node (node (lf 12147925125) (lf 16913031292) (lf 12147925125) (lf 12147925125)) (node (lf 352283) (lf 138553498501216) (lf 352283) (lf 352283)) (node (lf 15101305045) (lf 7231871356900223533078) (lf 15101305045) (lf 15101305045)) (lf 1139548161054572732)) (node (node (lf 1368227) (lf 15033171984) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 891803996086911014) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 8560181054193896308774) (lf 15906676901) (lf 15906676901)) (lf 3408159))) (node (node (node (lf 11074183301) (lf 3539297) (lf 11074183301) (lf 11074183301)) (node (lf 103915460010125) (lf 954849988058923038) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 7674485122781442850828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7449976937)) (node (node (lf 1171471) (lf 963857187447791646) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424645268) (lf 139650057355316) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104419007622332438) (lf 1107982274886811662) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 136905775440055)) (node (node (lf 12282159239) (lf 123151745400899) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150015983770) (lf 9372081019704308629600) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523604055) (lf 7674674279463350894614) (lf 8523604055) (lf 8523604055)) (lf 8523849825)) (node (node (lf 1368103) (lf 86871887822876) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 138004279984232) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040927463) (lf 1107986675215024184) (lf 16040927463) (lf 16040927463)) (lf 3375405))) (node (node (node (lf 13355786375) (lf 3424627) (lf 13355786375) (lf 13355786375)) (node (lf 97318524510375) (lf 100067101294636) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535523123217) (lf 107761535320076) (lf 44535523123217) (lf 44535523123217)) (lf 16577880243)) (node (node (lf 95668115988618) (lf 1008905279020490804) (lf 95668115988618) (lf 95668115988618)) (node (lf 135802505322663) (lf 9371909859828724056118) (lf 135802505322663) (lf 135802505322663)) (node (lf 761931) (lf 114358739402766) (lf 761931) (lf 761931)) (lf 66528440393833)) (node (node (lf 1302683) (lf 85767141687312) (lf 1302683) (lf 1302683)) (node (lf 4228309039) (lf 10403020812) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 129752439291926) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935)) (node (node (lf 11208532105) (lf 10469621788) (lf 11208532105) (lf 11208532105)) (node (lf 114912455614661) (lf 13288824902) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257865) (lf 1098992670099800144) (lf 15638257865) (lf 15638257865)) (lf 3227961)))) (node (node (node (node (lf 1335429) (lf 3375437) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 8264916051025648255006) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 792711608869699592) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 129755526299716) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5033271307) (lf 3539327) (lf 5033271307) (lf 5033271307)) (node (lf 3691421747) (lf 8264961095818015064110) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 7305586271203111387150) (lf 14430150867) (lf 14430150867)) (lf 136905641205941)) (node (node (lf 46731190509587) (lf 14227767363) (lf 46731190509587) (lf 46731190509587)) (node (lf 1515701) (lf 16643981390) (lf 1515701) (lf 1515701)) (node (lf 9224371956932425629850) (lf 101165002326036) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1007731)) (node (node (lf 10671546511) (lf 98961281417232) (lf 10671546511) (lf 10671546511)) (node (lf 1613893) (lf 1130494776001740822) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 11812519974) (lf 7047258149) (lf 7047258149)) (lf 3391763))) (node (node (node (lf 4630585349) (lf 3473751) (lf 4630585349) (lf 4630585349)) (node (lf 11068532857727317475340) (lf 109961766567966) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912724082829) (lf 8707745983091911983112) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735119) (lf 130855843250256) (lf 8523735119) (lf 8523735119))) (node (node (lf 81000834017446539126980612) (lf 10469531676) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93091568025198314593337364) (lf 1135002771931119662) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 7674593210272011567118) (lf 121510330671253) (lf 121510330671253)) (lf 69826975260727)) (node (node (lf 1237015) (lf 918844288233209928) (lf 1237015) (lf 1237015)) (node (lf 1548459) (lf 139654889193596) (lf 1548459) (lf 1548459)) (node (lf 14832804045) (lf 8560036930209727168534) (lf 14832804045) (lf 14832804045)) (lf 8523800687)) (node (node (lf 29140078338053) (lf 918844280247222288) (lf 29140078338053) (lf 29140078338053)) (node (lf 8412670170696942895236) (lf 1130531060959739942) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 8707800042780114944038) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3522847))) (node (node (node (lf 1105927) (lf 3342691) (lf 1105927) (lf 1105927)) (node (lf 8707655931444491223180) (lf 1134993975838097438) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 43435743043599) (lf 8781325796003048243212) (lf 43435743043599) (lf 43435743043599)) (lf 7449944145)) (node (node (lf 17043571204103) (lf 1144021518340046878) (lf 17043571204103) (lf 17043571204103)) (node (lf 31339772698647) (lf 9298167918430513791028) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164759) (lf 101164599672846) (lf 135804116164759) (lf 135804116164759)) (lf 135805995245751)) (node (node (lf 1237141) (lf 1008922871206674499) (lf 1237141) (lf 1237141)) (node (lf 8389107765) (lf 1130511267736879112) (lf 8389107765) (lf 8389107765)) (node (lf 8523603999) (lf 8707745990788493377558) (lf 8523603999) (lf 8523603999)) (lf 1024121)) (node (node (lf 10847144907794593103878) (lf 94568469331996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 138005219508342) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 1044942877501489220) (lf 16577847527) (lf 16577847527)) (lf 3359023))) (node (node (node (lf 11208417415) (lf 3342711) (lf 11208417415) (lf 11208417415)) (node (lf 131403519221927) (lf 116559775957036) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510223437) (lf 8707800028486463782924) (lf 6510223437) (lf 6510223437)) (lf 68727329415221)) (node (node (lf 44531361898505) (lf 963877534855512118) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653869361651925142) (lf 116561655005256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680011) (lf 127552879132686) (lf 680011) (lf 680011)) (lf 8121131113)) (node (node (lf 10478020865789331144716) (lf 1116979577059786768) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8523341871) (lf 1071941932861472780) (lf 8523341871) (lf 8523341871)) (node (lf 1876163) (lf 91270471270436) (lf 1876163) (lf 1876163)) (lf 3514795)) (node (node (lf 15637815463) (lf 136349911810076) (lf 15637815463) (lf 15637815463)) (node (lf 114912455614601) (lf 15570526312) (lf 114912455614601) (lf 114912455614601)) (node (lf 16712016073) (lf 15973351534) (lf 16712016073) (lf 16712016073)) (lf 3391803)))) (node (node (node (node (lf 1335431) (lf 3539277) (lf 1335431) (lf 1335431)) (node (lf 3154468875) (lf 7895990176750040891422) (lf 3154468875) (lf 3154468875)) (node (lf 42336231399437) (lf 6124994647185017716744) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900154029) (lf 8707908145663846449220) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11476787339) (lf 1335312) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 112161863598126) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 8781325797102559870990) (lf 14430134419) (lf 14430134419)) (lf 139104664330421)) (node (node (lf 10182981046450943836164) (lf 15033720928) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 516157) (lf 136353669906516) (lf 516157) (lf 516157)) (node (lf 8389402717) (lf 127553281785876) (lf 8389402717) (lf 8389402717)) (lf 2056427)) (node (node (lf 1302685) (lf 12214255632) (lf 1302685) (lf 1302685)) (node (lf 97926681079912863791333380) (lf 16845553686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 101166210285606) (lf 7852564517) (lf 7852564517)) (lf 3277079))) (node (node (node (lf 4630683653) (lf 3440987) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577771) (lf 117658348077086) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323589) (lf 127552476479496) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773485231) (lf 129757942218856) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95118293049477) (lf 107212853329948) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322573461) (lf 109963242962996) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269653364884) (lf 8781397854696597929998) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 113039213253971785714155574)) (node (node (lf 47832447049751) (lf 1144024269602144328) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564843) (lf 1008918473160114252) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 882802294054748182) (lf 14832738461) (lf 14832738461)) (lf 1148555360443678942)) (node (node (lf 12148121765) (lf 136347495546896) (lf 12148121765) (lf 12148121765)) (node (lf 47833655336967) (lf 101166881923128) (lf 47833655336967) (lf 47833655336967)) (node (lf 7047274567) (lf 135251071254566) (lf 7047274567) (lf 7047274567)) (lf 3260709))) (node (node (node (lf 4764803079) (lf 3309929) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 9298167906335885885470) (lf 1433647) (lf 1433647)) (node (lf 100949364581849158054887438) (lf 91268860657676) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 860241)) (node (node (lf 43433863553039) (lf 1135001672419401772) (lf 43433863553039) (lf 43433863553039)) (node (lf 93694038668630720082395158) (lf 12214452278) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951430) (lf 9076680867865308987406) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 135805189939383)) (node (node (lf 1220745) (lf 1135043458626453624) (lf 1220745) (lf 1220745)) (node (lf 12685058221) (lf 1130533257969762312) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 8560181045397803286550) (lf 17114587351) (lf 17114587351)) (lf 1729451534465302624)) (node (node (lf 11745419399) (lf 9371720694350722990108) (lf 11745419399) (lf 11745419399)) (node (lf 57729796874311) (lf 1130533261190987832) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 936857585956028486) (lf 16577781927) (lf 16577781927)) (lf 3522863))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 138550008840236) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750363153) (lf 9076842996352382992396) (lf 53331750363153) (lf 53331750363153)) (lf 68727329300533)) (node (node (lf 1225023080250851336) (lf 13423108168) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1515577) (lf 138551887888456) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 135249460641806) (lf 1810643) (lf 1810643)) (lf 136905775554793)) (node (node (lf 85837127663780156267462668) (lf 11543085072) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114325175) (lf 747682759824424974) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 1071953479344177188) (lf 1892547) (lf 1892547)) (lf 3211529)) (node (node (lf 11879620745) (lf 918820091125661724) (lf 11879620745) (lf 11879620745)) (node (lf 128106595131529) (lf 16846274670) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 8707746009480191049784) (lf 15906726091) (lf 15906726091)) (lf 3350935))))) (node (node (node (node (node (lf 155655) (lf 3260741) (lf 155655) (lf 155655)) (node (lf 15637880969) (lf 8265096193911231774748) (lf 15637880969) (lf 15637880969)) (node (lf 1044949476249747592) (lf 1130538761970434152) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1941613) (lf 134152767569976) (lf 1941613) (lf 1941613))) (node (node (lf 1188989885118226438) (lf 3539325) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 8781442908838841073806) (lf 9150503889449974857772) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027423944) (lf 7674512145478718750734) (lf 14027423944) (lf 14027423944)) (lf 139104664576213)) (node (node (lf 14161191059) (lf 13690830915) (lf 14161191059) (lf 14161191059)) (node (lf 171531867463732) (lf 123158993305676) (lf 171531867463732) (lf 171531867463732)) (node (lf 1827019) (lf 8781388850795878055956) (lf 1827019) (lf 1827019)) (lf 1121531563521933496)) (node (node (lf 8117414155484147122316) (lf 95662746484752) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581699) (lf 10403037198) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 127554355527716) (lf 1990851) (lf 1990851)) (lf 3162383))) (node (node (node (lf 1335443) (lf 3539279) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 98966650126366) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 7305658325498614562824) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930598604) (lf 127556637229126) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 24740152582155) (lf 5235040272) (lf 24740152582155) (lf 24740152582155)) (node (lf 31339638579221) (lf 136351119769646) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544200348022960848916) (lf 90169483231246) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 9150688575524852891828)) (node (node (lf 10537312389) (lf 16644595832) (lf 10537312389) (lf 10537312389)) (node (lf 1007679) (lf 138552827412566) (lf 1007679) (lf 1007679)) (node (lf 8389369933) (lf 7674584207470803320854) (lf 8389369933) (lf 8389369933)) (lf 139104664527037)) (node (node (lf 303139) (lf 638992) (lf 303139) (lf 303139)) (node (lf 125908377215173) (lf 96768164585510) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 8781532975879558823974) (lf 15638241445) (lf 15638241445)) (lf 3490077))) (node (node (node (lf 10000375941) (lf 3408225) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511117) (lf 7896125284738862252062) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886822541) (lf 8707908112678497615880) (lf 130305886822541) (lf 130305886822541)) (node (lf 139654017663150) (lf 135255768875116) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 918828891447050372) (lf 13087522846) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424759956) (lf 123157382692916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672326) (lf 11812323342) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 140204444672215)) (node (node (lf 10671546503) (lf 1135019269370642508) (lf 10671546503) (lf 10671546503)) (node (lf 2056371) (lf 1135043453861691470) (lf 2056371) (lf 2056371)) (node (lf 6510338127) (lf 1071953478404653078) (lf 6510338127) (lf 6510338127)) (lf 9408965512754617893054)) (node (node (lf 99517413499013) (lf 1135043453861691408) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023060679) (lf 138002669371472) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798631) (lf 1044936280431722552) (lf 7986798631) (lf 7986798631)) (lf 3260711))) (node (node (node (lf 4765048839) (lf 3457393) (lf 4765048839) (lf 4765048839)) (node (lf 11142328842320922066958) (lf 98967589650476) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5436465229) (lf 101164465455116) (lf 5436465229) (lf 5436465229)) (lf 16443662547)) (node (node (lf 783713206178758790) (lf 1008901980485607470) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 100617327796375) (lf 139650191573046) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 8781541969884674048014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9372063017957162926262)) (node (node (lf 253979) (lf 810733698323546128) (lf 253979) (lf 253979)) (node (lf 16980091037) (lf 891797947766325260) (lf 16980091037) (lf 16980091037)) (node (lf 15101321425) (lf 8560226081394077073430) (lf 15101321425) (lf 15101321425)) (lf 3252619)) (node (node (lf 8486322024707295297670) (lf 100066027552796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 16845930564) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757368004680) (lf 1098987172541661254) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3424567)))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 1106053) (lf 1106053)) (node (lf 1044936279761125512) (lf 9372062967922403770396) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5167996939) (lf 792710509358055432) (lf 5167996939) (lf 5167996939)) (node (lf 8389501005) (lf 114362363281476) (lf 8389501005) (lf 8389501005))) (node (node (lf 1646729) (lf 3441023) (lf 1646729) (lf 1646729)) (node (lf 11879702701) (lf 98967723868206) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 792716007318929422) (lf 1728595) (lf 1728595)) (lf 139104933028053)) (node (node (lf 7748434236364146507923) (lf 639043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515703) (lf 14227767374) (lf 1515703) (lf 1515703)) (node (lf 2056403) (lf 936845489449074708) (lf 2056403) (lf 2056403)) (lf 136905574121656)) (node (node (lf 10551960982613777399830) (lf 1144009971319816208) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630403) (lf 96766956363796) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 882802295128490022) (lf 7315726437) (lf 7315726437)) (lf 3490065))) (node (node (node (lf 872488965) (lf 3539285) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 9297969747952281223198) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114897932) (lf 101164197019656) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298226494919463764140) (lf 135253218738246) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 42333143965709) (lf 123158389325840) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325255864341) (lf 963865983540903982) (lf 64325255864341) (lf 64325255864341)) (node (lf 117112149942421) (lf 6789149494732342476814) (lf 117112149942421) (lf 117112149942421)) (lf 69827109511255)) (node (node (lf 14295408773) (lf 17046986878) (lf 14295408773) (lf 14295408773)) (node (lf 94905178124558540946620442) (lf 139653010145376) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305037) (lf 7305658333195195957270) (lf 15101305037) (lf 15101305037)) (lf 1139548160517701820)) (node (node (lf 1400995) (lf 16643981328) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 1130512369261789222) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 8707755006783841157158) (lf 16443547845) (lf 16443547845)) (lf 3440927))) (node (node (node (lf 13221666949) (lf 3162467) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 963857187447881758) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 78074720927756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 909421)) (node (node (lf 17043571204107) (lf 1008893184392585246) (lf 17043571204107) (lf 17043571204107)) (node (lf 1499191) (lf 1116991671688085556) (lf 1499191) (lf 1499191)) (node (lf 103367511432038389123694614) (lf 7231952417295469838350) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 136905775308983)) (node (node (lf 14429642887) (lf 138546787237955) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 698136016694919176) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 101165136543766) (lf 6376054815) (lf 6376054815)) (lf 1040505)) (node (node (lf 30239724199943) (lf 711654508266242076) (lf 30239724199943) (lf 30239724199943)) (node (lf 1035937878814244998) (lf 138004548419692) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577798375) (lf 891820490170613828) (lf 16577798375) (lf 16577798375)) (lf 3391789))) (node (node (node (lf 10134610055) (lf 3539315) (lf 10134610055) (lf 10134610055)) (node (lf 131403519221931) (lf 109962706092076) (lf 131403519221931) (lf 131403519221931)) (node (lf 6510223439) (lf 7674737324360576057356) (lf 6510223439) (lf 6510223439)) (lf 16309182643)) (node (node (lf 95668115988614) (lf 12215148598) (lf 95668115988614) (lf 95668115988614)) (node (lf 135801968320663) (lf 9298276005921082507318) (lf 135801968320663) (lf 135801968320663)) (node (lf 1007709) (lf 8781587005880947834894) (lf 1007709) (lf 1007709)) (lf 66528440393785)) (node (node (lf 1269907) (lf 1116978477548142608) (lf 1269907) (lf 1269907)) (node (lf 4228309023) (lf 16845471756) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 134150485868566) (lf 1892581) (lf 1892581)) (lf 3416479)) (node (node (lf 15637733541) (lf 116558702215196) (lf 15637733541) (lf 15637733541)) (node (lf 128106595147973) (lf 16845946950) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 1107999869354557520) (lf 136904835899593) (lf 136904835899593)) (lf 3277113)))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 1597573) (lf 1597573)) (node (lf 3154485291) (lf 9150359766565317345310) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 78074452492296) (lf 13758980235) (lf 13758980235)) (node (lf 110016824868412175078228012) (lf 130855037943876) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5033287691) (lf 3211649) (lf 5033287691) (lf 5033287691)) (node (lf 12282405043) (lf 9150404811357684154414) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 7674521152677973508110) (lf 16309199059) (lf 16309199059)) (lf 136905641074869)) (node (node (lf 29139004465157) (lf 14362632278) (lf 29139004465157) (lf 29139004465157)) (node (lf 16711622837) (lf 16912449614) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 107762072190996) (lf 1810525) (lf 1810525)) (lf 2072827)) (node (node (lf 12819095695) (lf 954862082686615568) (lf 12819095695) (lf 12819095695)) (node (lf 46734412161093) (lf 138000521674774) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 1098975077242667046) (lf 7315693637) (lf 7315693637)) (lf 3195157))) (node (node (node (lf 1409392645) (lf 3539287) (lf 1409392645) (lf 1409392645)) (node (lf 11068532865973856059404) (lf 112160789856286) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130305886871749) (lf 108860778528776) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523735087) (lf 134154378182736) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000834017453136196747268) (lf 13087506460) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 93091568025196665124454420) (lf 1144009971320078382) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704470204565) (lf 91268994875406) (lf 134704470204565) (lf 134704470204565)) (lf 69826975162423)) (node (node (lf 30238650327059) (lf 109964249645128) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548443) (lf 963880277192065096) (lf 1548443) (lf 1548443)) (node (lf 16980353237) (lf 8707610882799672016918) (lf 16980353237) (lf 16980353237)) (lf 115457101795695841518534718)) (node (node (lf 55528894341157) (lf 112155421147152) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172895966150788) (lf 1130533259983028262) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 127554489745446) (lf 1892455) (lf 1892455)) (lf 3178789))) (node (node (node (lf 1006706695) (lf 3424615) (lf 1006706695) (lf 1006706695)) (node (lf 8707709976289488486540) (lf 1144001175227056158) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 61028197523471) (lf 9002686724887965515788) (lf 61028197523471) (lf 61028197523471)) (lf 909393)) (node (node (lf 43431850270727) (lf 11544059948) (lf 43431850270727) (lf 43431850270727)) (node (lf 65424767508519) (lf 9372062981116543303732) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804653068487) (lf 9076626824669780443150) (lf 135804653068487) (lf 135804653068487)) (lf 140204310323415)) (node (node (lf 10134659209) (lf 1135023662652096579) (lf 10134659209) (lf 10134659209)) (node (lf 4094009373) (lf 10402988040) (lf 4094009373) (lf 4094009373)) (node (lf 15101321431) (lf 8781532967083465801750) (lf 15101321431) (lf 15101321431)) (lf 8389599329)) (node (node (lf 10847144912192639614982) (lf 7379472334386467536924) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453701) (lf 12349300792) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 1062957276011003972) (lf 16040911047) (lf 16040911047)) (lf 3408175))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (node (lf 105015240155279) (lf 117659287601196) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750395921) (lf 127552744914956) (lf 53331750395921) (lf 53331750395921)) (lf 68727597867093)) (node (node (lf 44531361882121) (lf 1116999922186387510) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076626847213796245654) (lf 117661166649416) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 614427) (lf 129751902421006) (lf 614427) (lf 614427)) (lf 8121131065)) (node (node (lf 10478164980977407000588) (lf 1134993975837704208) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8523341855) (lf 1130537656284774412) (lf 8523341855) (lf 8523341855)) (node (lf 1876131) (lf 828759099465728036) (lf 1876131) (lf 1876131)) (lf 3547567)) (node (node (lf 15637880999) (lf 138548935098396) (lf 15637880999) (lf 15637880999)) (node (lf 128106595147913) (lf 16846225512) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020816129425608) (lf 16376004724) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3473723)))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1597575) (lf 1597575)) (node (lf 7181033515) (lf 8264925058224903012382) (lf 7181033515) (lf 7181033515)) (node (lf 59928820162629) (lf 7305586267904576503816) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590605) (lf 9003074065242245660740) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13624270987) (lf 548880) (lf 13624270987) (lf 13624270987)) (node (lf 16308953267) (lf 11677581358) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 9076473702282449567758) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 134705544077493)) (node (node (lf 10182981059645083369476) (lf 15033172035) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 499755) (lf 138552693194836) (lf 499755) (lf 499755)) (node (lf 6510321693) (lf 129752305074196) (lf 6510321693) (lf 6510321693)) (lf 2072701)) (node (node (lf 15100797085) (lf 100060793061392) (lf 15100797085) (lf 15100797085)) (node (lf 97926681115941660810297348) (lf 1130531059885998102) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 7305793449980110340134) (lf 6778560549) (lf 6778560549)) (lf 3375389))) (node (node (node (lf 4630814725) (lf 3473755) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125901) (lf 123155906297886) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724033677) (lf 129751499767816) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773452463) (lf 130857453863016) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112711552835717) (lf 1135014318951071772) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025301) (lf 112162266251316) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098995421161226388) (lf 9076545759876487626766) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140204444672243)) (node (node (lf 10256777044238822162438) (lf 112155421147203) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564827) (lf 8265096220299510841420) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 891809493309505558) (lf 16980353181) (lf 16980353181)) (lf 1148555360443678910)) (node (node (lf 11611185285) (lf 138546787237904) (lf 11611185285) (lf 11611185285)) (node (lf 56630687948871) (lf 138001058758712) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274535) (lf 882806693846089784) (lf 7047274535) (lf 7047274535)) (lf 3309861))) (node (node (node (lf 2617368583) (lf 3342697) (lf 2617368583) (lf 2617368583)) (node (lf 25841409253391) (lf 9371954882630858309662) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465358) (lf 8781397853597086302220) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1657385143260479568)) (node (node (lf 43433863667727) (lf 11678277678) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407855638) (lf 117659958689846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 999917328870719638) (lf 7674737325460087685134) (lf 999917328870719638) (lf 999917328870719638)) (lf 9372063017957968363734)) (node (node (lf 1515669) (lf 1144050657881211000) (lf 1515669) (lf 1515669)) (node (lf 12685058205) (lf 1130538755527983112) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 8707754997987748134934) (lf 14967038111) (lf 14967038111)) (lf 3162371)) (node (node (lf 15503581351) (lf 95667980976156) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453641) (lf 1130538758749208632) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 13288996934) (lf 15503777959) (lf 15503777959)) (lf 3424565))) (node (node (node (lf 40133315338247) (lf 3391869) (lf 40133315338247) (lf 40133315338247)) (node (lf 131403384971407) (lf 139649520484396) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436416017) (lf 6051198666989325418510) (lf 5436416017) (lf 5436416017)) (lf 68727329169461)) (node (node (lf 1225023080250834952) (lf 13422362691) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 66524279136309) (lf 139651399532616) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810635) (lf 8781695092272004923406) (lf 1810635) (lf 1810635)) (lf 136905775554745)) (node (node (lf 10537312397) (lf 900814488306286608) (lf 10537312397) (lf 10537312397)) (node (lf 12819226783) (lf 1130494775464869902) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 101166076067876) (lf 1892515) (lf 1892515)) (lf 3293449)) (node (node (lf 15637815461) (lf 7896125283639350624284) (lf 15637815461) (lf 15637815461)) (node (lf 128107132035209) (lf 16375832692) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 108863999754296) (lf 15906726059) (lf 15906726059)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p27034 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb843198461103e1de43cf886510fa05e418381a1146d0c1e1ca852f08a2181c18345cb86e2172c2cd475d9a86065466345cb8e320dbc1b6836b147e248457c8a79154a158414782210e821d0c1708e690baa2b1c17f8b2b0bea1b1c1e98404860f002c000865f1d561c8c2c982af073a0c1c401887b0fd5166e5978aff161a0c862978483089508ce17f880882370adc418841d09e60dbc1b8836b01ee01fc02c805b00ba015c00580050002046c3f08719160e15643a182e10c66118440f877910ca08cc05b87850ece20141ce85930b2e197a08dc2b71062107427984ed08160e541b7837106d60c9c18e80f700fe028c02e8057001600140008ead0e32046c05b87850ece20141ce85970b361c8c43e8779103e11843198eae8237028c03f8371072a102c4188ead0e320adc279836b01ee016402d805d00ae0c842ac852f0e860b8422886330c0e1184751811a8643028c03f837106de0e5420588311d5a1c6415b84f306d603dc02c805b00ba015c74d874305c218cc230881f0ef208ce308811b90fa1f34276832706460c7408d8233055a1c8a15bc831083a0c7407b807f0146017402b83211cee104427984ed08160e541b8805900ba015c2e58e9d0ef221943cc87190eba0dc41b5805900b6017402b8b070ab21d0c17086331d560ada3aec00b0002280a15bc75d112e22643b2876710061fb415b479980ae017402d805906d60dc41ca840b0b963a743bc88650e3213cc276879910661564297874305c2114431986071d5520ce74e877910ca1c64279840b06de0db41b588330e860b8431982ff1d56181c74c844d15762b547358a8a906713ec2b0845114ba189450a479986e20e542e5805900b6017402b875d112e22643cc87650ece156440187ed05c20ade15b83068f330e541b7836d00b2016c02e8057112e22643b2876710061fb415b830705c213ec2b0844b143e28ac7358a148b972c342e58b4d151a1dc63128e988b9714bc228844b09062cec3128a82856f002c000839d0736166c2cf8119056d0c8603f841d014603dc20584f31062172c190411b90521f3420e84f509da0c8c18e800b000e00140008809046602dc3c287670f32201408d839d0736166c25445cb872a0dbc1b8836b00ba015c4328779103e3ac4230432180b213d4279805d00ae03dc759846110461dc441984c910ae20843b7886b1062104420e840b072a0dbc1b8836b00fe028c02d8e91141a1c641698a09160e15643a089ff0d8e282c7558597064e0c8402d805d0dee196433185ca941728040cf8a4893ff27fc0cf8a469413015c02e805b00b2028c07b84f300fe0dc41b78395081610744188e9109ea3acc23088230ee220cc2648a0d14123aac3038e9908a214bc5054eab8df6197a504c0a300fe0dc41b78395081610744188e910e320dac755860708a2282427d87409d6720c420e840b072a0dbc1b8836b00fe028c758c6331d221c64757c7430ab23a6e2b08a3e9d233ab43f048318eb220c2439c8730f0920c6279805701ee01742768565108a1de440f8461106210740518e909d2b16e47464e918c660c7402e80571d5e39dc205837100b2017474d8b0d072a0dc474a83711d213abe02c805d06de0dc474d8e929d5b2cbc297844b09062bfa751c88b103d2d06431879a90c321cc4304a4b8cca1a82505c53d1415280e2cb8ea30c2d1f865a08a4b033e280a3bbc7770fc13aae20e836f06e20c8c18e80f700fe016402e8057001600140008e931d3a1de43e6875d112e1d943c18803016e0e742cf82329d3b13cc74e4ea98a620d84753c7170e5d3a9643d88029d470e74430887310093a864228e9f911620c274ec81f10623a6c3198460941b0dbc170855d0ac228f2412c78f108d1dce3b988248f9f22043e748018ee220ca2e5c5cb100128262288e990a7a28343638a0885c31c641b583210e821d0c356863305c211843f3887710453a6e27a84f306de0dac38c873f0e861ab42ae8561099e28f2749ce931489202600580090002167c1ce81bb1012210c3df4e998a76114274bc5f508110ade1928321063a0adc0bc884f8fbe21dc3d1480180160024000839d0ada213c4004e9588a214ec59a4e93833a27e2748cb350c4a29fa747c5f50e191cfe38c873e9d1b002c0008593073a179c401887b10b53a2e0b6817101d139de0568e4b01f613a427687911cee116a744c22105093a1e2e785f69d0b088431181c104a53a0e2bd85810c813a062b785710c8122163d3888490cf1dcc4334e7f86860a3273ec1af03620d3273dc357015a392c07d8e7989da1e4422f8e778eee209a73ac22104ad39ce066828c9ce3105c28a4e6f8e2e0d9431287309cdb01bc07447a18ee61e3407d478f91021e823bac7750f1d39ae1ae8221051e06f4734844304a539a60de835d04a1399e1c883930a29399624884a89cc702fc0e382589cc3184411b4e5f852e3976110835d0699396e0b2852b02f139362748e4c9cb30a5416f4e578b5e0ed272ac7b70c9321e43e146478c8e15e432440ed81da006407747dd8eee1f723ecc8690fb11f5644587d49ca7125425e487f910221fa728c88b0f55393e44987b390961eca444c88b11113936276845e909f21e442747a78eea1e9a725c165015a05ec543c0fb13731e84440878a930326e454380af130126e605680b31371) (q (ReplayFast.packedGroup 6 0x1411580ad0466068c29783210896105c0748cec8643120c4f44233872a01fc02d805d00ae01540d2853d06421d74225841701d2337c65a85df04660e723aec48b034a0b3c02c805b046634cc29e816b08360e5403f805b00ba01f40aa815b030e0ce41af875d1a1210146cd886b13fd1d7603e8055071e0fcc10781ab0eba0f4c0a9856f0026072a3aec53d02d6016c02b805509b2134c28a841701d232da119c41b072a01fc02c805700fa01540d6827504e607c40fa81e903be1d7464d8c9d191632441198e948ebb14f40b58155030e014c2028339071e0f4c0a284d909a639c401543219bd20c84245439d871e0f3a190c1a500b2350c29e816b02aa056c0c3833908360e5402d805d00ae01f43ae81df118e14f40b58055071e0f4c26c84d30a2a105c0748cc6800b03dc05180050a5e0e5403f805b00ba015c03e805506420e742258391082e03a466f8cb50bbe0f3c0fa8408873b120c1478a6e86430e5402d805d00ae0154190839d1bba225c6c9439d80aa017402d805900ae0e54190878510ae14bc2b38a6f0ece0884219839d1ce91e1669f838f11311d9e02d805d00aa377c1c783cf079a177c2698ba90a290e7602e805506620ce47338ddf079e002e2eb85df0509001620d80f700fe028c0058005000206940b980b70f0a1d9c402839d0b26167c4e44897871e225a4e4c05b00ba015c02a89d91bd2272424549d9834a14f41ca8a030896105c07489d91969280e24589d91b6e27fe1f981ff1ae5276613981e903ea32a24e4c76907e637c2471cc8f07e60a046a286531a8d231e6e084051a1a07bc6bc886b8556202242bce8b170120ce0df802a903f00840a947ab90661eaa403c9c913b2059c2aa818b0ef3116c3b7c7730f611da602e8dde86430c8424187688ebb364c10883f31b210b4e38c8742856f17ec320411b81ee01fc02c805b00ba015c03e805502360dbc1b6837106d60b3c05182b7146a231c50c875d142608841478e6905a61de451381550ede27340d280af146e120c1d08d0f023228ea3b7c16b06c609440c381c100a214f429c83b68ebb0db41b78a19118628d4051822b015a02c44e68a3702d614f43ae83a3074a1dbc3bc815502b6061c1af81cb04260fe41f78ddc8edf273429e816b023a28fc46388c30ede061c1b3879b8eb2290a3b7c3a502d60554090802b044e105c43580a08ebb0dbc4e68a370a7a05ac08e8a3f06da2864169875914860d9c0c381551a5a0e6e1398c92856f028c1cd875d15562a6c46f88e314c615840ce89df015e2a7415b83a50ede207c3ccc71903ce17642ee87468edf05b40ca81410056088c42b42b78f3234b415b8d508ebb1e6c3b7875d071a201c44ccd3f1a56225e2ef83ce900f06540a583cd19850e6e05688970eba201c1cd4897833a27a2403c0ad100e3a4a435c273103f34c41f68d2e8f3306540a58cd90f3232c23f6c1ad03cd0b4e6e78d3d071e056c169475d8ede1de40ca875c8ef335041f68d3e8edf33040ca8d3c8ebb33141f68cc285a7373c6c78d3d1b7e177c16983d309b6376a08dc36f06da03dc03f805700aa0e5408d875d0146047405781a1146a28645098a3709060a3c1908769998a105c074475d815a04760d081a31399046e08d836f023a28e22cdc2210eb904761b6811b153e0dbc08d811d0b351d7614782888b3729cc14782e180b2015c3ae411d815a166a08dc11d02360dbc07b80a300ba015c1708a3f034a284c3f6816b06c628ec29c812b030d0b8608d839506da0c9c192831d01ee017402b82e1154a151c3f6819d08b62a844ef881f104202bc28f87790ede2a743cf883b0a6a21aa170c11d02360dc41b580f700b2016c02e805700fa01543b480af0f36225c17089211132323c6618cad02961e6244cc5610e32065469582810e850b862b0871906d60c9418e85470a3e116c40f87410e860b843bc85d505fa1e7c0bc811102c606540a5841d1985225e1ca8327064a0c745978b0d0a8e1fb428f845b1642207c41085350ef21dbc3cf883b10d705e427c8111091e12ea3cdc8070f35219640f883391162112403c5610e3205b43a087430baa09e413a819b1966052c20e479b851e29fa3b4c11d00b2015c0ce89d5051e1d7208ec11b06de0db41b880f700fe028c05680b100ae01743b4811d1d251da61ca8327064a28fc51b89cd0a8e1fb429e816b08b628ec410812b0ede061c25d883b06ce123c521851d09f1047608e839b833a277a08ec83300b2017402b80550016001c000819d13e622dc45987ed13de0e6c40387690f3604744328c8f02aa320a432c19501c620c468148338ac220ca42bc417014120ce0b6836b00b2016c02e805700aa002c0038001033a27cc45b88b30fda27bc1cd88070ed21e6c08e88330336052c0aa8c850f323202419c19501c609cc6808831824a04bc01547ed8a8e146422d881f0ef221142b247718a6a12ea2e5c5db083b0e3c1e9411b872a01fc051840b083a046c2e58b0106422bca2e5c11b1626107408d80a30b96102c1ca8b0114e61d643b88b168fc30e3c3ccc5df07a5172e056811b06de166e51c819d13d90c1e0d682b78bbe079a08dc41d09e613b4205839506e20c7407b807f0146016402d805d00ae01f402a8831056e046c73b859b0b96156438c836f06d60c9c192831d00b2016c02e80570e86) (ReplayFast.packedGroup 6 0x65435e827301dd1af6002876889b3159c245411b804203a2002c00501ee016c08d8db2890b0a7c1a642718a6a113a08dc00500b6015c65b8055032a03a40118011023609c413b826d02b600141c7805b00fa083c147848509b205441e9856f0bb6072c345c29705e5136602a819501d2008474582e102a613643ae44858ad2122429e81a48237001402d8d94800b00142ef811a88771db43f540058876001407b805700aa0c1c1398cec8877001407b8de8864308ac148411b871e01540a883d2800b046c2ef800506422262002c5df071e015400283d28737260450080b113b5001608d832100aa00140a88306800b001403f805702a20e6a1e6c7190e8d0e6e14781f102aa21ac20d80af016212240d189d2864309cc138411b80ae331c2ef838f00ae01540ca827105c2215c1ce83d305020fb426c84d3023637645e085150ad209b41908dd484f7218c3f7411b80aa177c1c783d304e20a0426d84c300aa09b4002807f02b637c46fa85930b7237146fc86f30bce21643b088710e6a1af2002c2cf01ee01fc02c805b00ba015c02a80090002001408d827b1ab232546a88d3f1a5e09cc0d681e70ade15e42db85dd0ba607a40f88d631aba34946a585950de6179c42d87650f7206e4115822f0d16357a13dc2cf00b2016c02b805504f635046988767060d09ee167805900b6015413d8d2d07da0e742eb8d39139234dc02d805900aa09b43268d3484f7016402b80550bbe0c1c403839b1a79046e07b805d0236388408d805b00ba015c13d8cb304e2016c02e811b04f636440028d9f00b6017402b8cb304f236c41e6856711c636bc3268dad07f2122a1e6c2cf00aa016c02e805719660654074802102a6004417082791b620e345d78bad090a36b41e684950c9a10ec6d74485871a0fe42d28485076a1e1624a851484f7046c00282cf00fe017402b8055001200040d6827b03ce15bc2bc85b70bba174c1388cd9198633ac67181e903e2329466885950de6179c42d87650f7206e4115822f19ca1a2e21e862a84f7046c3a28273050209ec02e811b02b637040aa8d0d000a373c1c68de5178a06540d682cf00fe028c02a80e905c2004401081530f0a0fe42d285d3090a0ecc1da843d092a12f40f78de30c0a35e412a858b055608bc3458a688f0b01745e28bc31bc21e141e685670c9a378c471c43d09110f361e685148f0b0e3424a864d1bc610ee2d5843d076d0f362b4843b0911046e00282cf01ee016c02b805502360c1c1e6827119690f36167830704e232c45bf8b7d07da0e3c1ce83cd0ade15e426c84d3090a1454218841900220eca242c5690876121208dc785000a03dc02d8db300b6015c02a88e3023632c41f6805b00ae0154136839d1972175c65e864d1976272621e848682370e3c1678055032a09e407482e104da3a2c008802102a61364269811b07da0e742b783b3087a10ec28a8bb9176a19345db411b9b4e2eac6d185150c9a15a408d8da491c70e3c6c78ba7195a2ea41f6819501d20b841ce83cd002215bc26c84d307660ed429a85148f0b03dc02b878519da09cc6f4479790f61e5a3c2c5df000a1e14139889980ae2262463cb8b1712145244cc055073a0fb466d478580aa177c02b87851982201e1f6839c8f8316cc02883b28f0b01542ef838f00ae0654140885704da0b841ce83d307da13642698bc11bb2375428a8569064319346eb811b88821222002c005059e01fc02c805b00ba015419087851a7e34bc0d681e70bba17642e981e903e2358c6b08d5d1a4a046c6a54785859e0014190805900b601541838d3286430c8413887448edb21ec3dc411b8de6046a3a2c05d00ae3382190c055060e016c02b8cb704e30654076426d87e608ce2e8839c823716e42c9800900023a542f380b110be06e43b687c0814305c40504005800a08cc08d81a1091108ce07b805b00ba015c6f4823304da337c1398da884db01541ce85df1b6508ce1ca80f700b601f420481f51b65046e00282330236121c02b805d00b6016413683f304e2323464d82750ca63272138c05900b609e41398d390ca634d2136cc9504e634ba08dc233000a05540ad8489034615a42b38487072a016c02e805700fa046c202826d03ea32ca136c05b00ba09cc6d5411b872a0b3c02d805700fa01541c787850236054c19083d3004205bc0858b7f0af2106428a411b80aa016c1678785071e015c0a284db196e0e5408d80f700fe028c02c805d00ae01f402a81ad04e209d41368745051e07a4029802b02e20284205886b015e02c440389dc90d707a466a8c8910d6329a3c2ce8b04e603a4170802102a61d762698bb30a2908ce002805900b6017402b8055046612143c285690ace377c02a838f0eba0f32119c05700b2016c02e82331a7e238c6954233859e017411985690ace377c02d805700aa0e3c3ae815307a600842ef80e919591d76269805510ae2f2c28a8cc705c3027c0744233891200161ca80f700b2016c02e805700fa015400282e104661d9c0ca814b0eba337c402c38f07991d9e64b82731a611d760ca814b064232d2119c2331a810b860d0848b072a016402d807d00aa0b843ae8d3306fe05b4139819b0abe0c823aec39500b6015c03e8055032a052c65b832183be07d420e8404846706540a58cc30fc232b2002c39501ee01fc051805700aa))) (q (q (ReplayFast.packedGroup 6 0xebe1c683ae9a53176c69447b986fa1ee2065c71901950c1e03c83068f830e343e04d638a7639ba6b0c43f0765357e1a1833d05e5238e24a84dc84b7050401541d78b7e06a447181d684ab095419a825a9abb176c1ce4d5980da0e726abc021018535460368d4d8bae0e726a5c5fb0c4d33462d58cd08ffb0de472f47cb8ffa1f2a6a3c417089d35162ae809c9a830e343328bad0c7a1ba269fc6f30112238e47185e69a7b15044064d39908e20ae440882a9a6f00d40424d3583120692698c1ad041d192e43585150216127a083c1070a2912d632586de895f12d4257439f870a0e7a696c1a903ad338e0d485bf19c50bbe1b0834c83cf01d40d682ef03cd3276039841c90bf129c64e882a8deb164437a8b808fc317f428a478180f21f8226bc85f0f01134626b84d09a530e3c03b84db07a1218e03188629a4f0b5c3e180888f0f21e43c347f391161fcc1974d2584de0d32687c6650dbd115e2e08457078134362c0864490eb0b5465243cf871e17441fb83ce8d771aec43a87ca89831b3c17b44bf897e13f42604d098d9e138a1dac38d0769340e2b886449a03143428384dc99d70cd4141481f903e039a671c2d503ad33461c6804b19a102260d4808899bf130c371413f820204fa66cc19501d1334622383b289a3134428a4199833203a2661c6bf0b153306334834c90eb1ff443a485190f621442b64a01813203aa044c5c71401021e2fd862a8003021c0008088997b0e1401a839e997717ec3224cb98b9a1912640cc810c4d32ce3c787ac939308a41a648039392200a658c185026532a60d485c705b6075a652c1a90b92075a64ec881108e159264bc04f02c508ee123823b0699324e28384489913111c0634c858b1e179a325c5810c95320e40588589903160435044e58dc218f42c544e389c61414272489780f2225a5e1c49509c12eb633285af0b152ea61c68e568007016409f8003010917162e284c507852e9e5c0805d10ba02143bfc8430efd0be62ed806d07a10bde17b833b05f1216e0d3885a971706a40ea89c501090f2e1c783ca90c706a408082d503ae04fc3e3879d90c61e72166c073079d0b26166833305911aae1fc85a50bed140628084fb06fa1d02352c6c900fd18c635585730d4918b631885710c591d0e19c83310e85220e44187d190d21f425c4c6790cf62c7a5c0c5bd0bcd2dfe10b826896fb16cc0e544af895e14525a6c09901852cf633286a2967719942d786a295ab0de41784a6994d238c2546c47315192aee37d8cf4951b037431c8cee951711cc240847916792a0e71a8e310c9a38ca42fc7fd10bd06e60d38039045e06e2534ce370df23802373c6650d4d1b8e371857b0dcd29760d681e78bba079a44ac8950ff70cbc3ff87fa8fcf21dc3f34a4784a6096c11180c4942b02640624a0d82e205ac0624a0b892e19c2504c09901d107c60f88df0940706bc111802a94030b5c0eb49ff803a162a4eec5c907830e1c1e049db9c921be470449d9852e0d32377c6ef1c05274e0d685d90b152716324877a93370cdc28a4997938a266c33b8996938b19e433d89c4939321ec3be48e38c92216244cc01b023520b643b882c901721e44054873834e06e2435c71b10d521c643987ba90d7199c28a485b8556165401d81ba8f870c0c3e188790fd1215e34e872c8297052c2af819a819715841c187428193032400880ca901311dc07d47ef8a6a0e8422547b98e32157436d87408ed3059c1b980df032110be34c86870b1510ae21584ed085d1d9e38b85370d1e1cc23b2c4cb0ec720043d74761965e1d2c596472f8a761cba3aec7170e5a1cbc33285a90b151d1e02783b08e8b1df42a0c00d0eca1d8a1e9c4d50a290ba603b82e886431c6435f87410a0a19c2174c38f09b6176c1e941f19b8a1bcc6fc409d87020f32004c5a5075d00160028059013a017402d8d2f1a7e015c64a827303ea35740048d610bb219142fd86591abd00260028059013a017402d8d2f1a7e07d46ae800903e21bec6a54009800a016404e805d00b634bc69f81f51aba16e400440ef86261c3203fc37d0e7d00260028059013a017402d8d2f1a7e015c64a827303ea357403f8009000207a43a28d24813b001407b807f00b2016c02b807d00aa0e3c04e8d41192e34c43b385df060e07d46b381e903e2349c6a686fb05d203bc07583d30022008464b8199032e35a43ae816285d3359c2dc859500120004190409d800a027402c805b1a650276002805900ae32643a380050a82015402b80590ed203ac04f809d004200440778199032e177c1ce83ed071e0f4c74581f103d20c1c03f807d033a058c3b086db0c8e2e8469482e91aad1da6139827519391d760ce87610db6191a2a0c00500b21d1c0fa81f10a8235ac37d8d4e8a831d1c3ae81e903ea001403f805900ae002400085411936322c2dc87448a8301543ae80ef0bbe0e741f6874703ea001402c87691ad50ba6010801100aa177c1c783d303e206740d0876105d213441a685150a8214d424445418042004409982a306c2202420d85408ed3001403f80590342354c2dc8e8d083612223b0c2f509c20a5c24a81328ebb1d1c002805900ae09cc64c4747800a01646a144b3895a12cc28a46bd8ac60692002c00500b6017435e8daa8e8b1654190c5e710b61d943dc832103711af6002874500aa) (ReplayFast.packedGroup 6 0xaa4b5c9b512d602cc4bf4f4b862a08227a4c6810ce13cc6340872c90e321c405a404d809a3cc27a3cbe307b62fb2043c5ab087a021a7a2c02f1ced3d0e02e83c29c1317ec4e94a81835606b410549d78b561efe21e83b28c5f1a3c39643f18af218ba1f7c97f13ae02bc540413f9c121efa02cc059027d08361f883ef041920f629b836110793d06059817a9e7f076c18782109e7b0e4c1c784de9e77119428d80b302f63ae47964f398b5616a425c4f378e3a3cd630085149e6706bc0d682829e630b0478e4f2f871a0e442244f2d8a363be2795c6890d36162a794c57b0ade1a9a793c4090806174420e4f258a3e3c8a426c791109908e6286850709c108d611c831f04693c8e1ab80ad02f53c8629c868f1e3f0d9c3964efb8a7e3bea78ec5b103953c6e1c0828b8d8e15743a0428785160cf41434f1989221fda78bc1db05ed3c2636d8f089e2b04ac25d4f1383b6357c1424f118ab23c3e1c082d29e1b19fc15a4f0b89fa1382784c15105e93aee1348ebb08bd3c1e335849e9d5f19b47574f059e0209a2781c6c90e813c063d987da9dff085c11b4efd8c2a149c3914efb86ce3a9a77cc40d08593bde348872c9deb16a40434ef383c62b52778c76b10713b7e29883650ab20df4753874105a6186c76f4eef837a0b0a2e9c5d30bed3bb63478eea905f16ac1da47778eee20ba775c3651dd314c43964ee7881a109a772c1310979064e1b7854f027a1acc0c982df1dc71f9c3d74ee18b5e0eca76fc5d50eb93b7624c810e9db71ea44174ed98aa6037c0c94ed782520b1a76ac1bd05893b4e24a84de9da3103422f4ecf8ede117a6c8c5d51b21225638986b9052a2252766c5d50dbd3b2e2ed83ca9d93154c09e83bb0ef2064a763c49509713b16279842c9d8720b42524895912a1cda760c3510a4202cc75fc11902f93af675c817c9d771f744134eb990321e9275bc5db1ab13ad640c842c90f312f425c804f10f13ace2d486a30b02189a697c1db0505309e3b9845a983f01dc4024809816203640c88809183b1e343d8487590ea307c03380651839307e43a8c2700c6307a43ac05900b6017469743f787ee21d2181c605055a0c0a756c0711d593ac62e481d485df1a9c350829705dd3abe08282a08bb301c42ec481f832a01bc40f4ead850203aa73bce7701093aae13c82908f2b09a43ec87949d3b0e0c2b087409d3715643a04e9980e6353274ac45f0ee61fe23e6c7f30f9a08da686c57b1a1939be2d98e6e9d2719a41504cb1808e32c2748c04b07613a362d98051076d3a162c085710d4d39de00280009cdf01441da4e61886214523dec7bd037533660378cd89cbf16941fc8842974f013c5d348438096210a72bc4911c9710b440c87f89bb716946ed4605855a1812704c77f0105379603b82329bc317446f046058b3a06ea21dc4150c090c0e21d83028f7b1ef408f4de3832a01bc5044de187e60b326edc3ef0765376601e82ab0375375e14b837905e9375627d84e0968315bc1ce4a018262394a1e7c06d079d1ef65a087bc88a709e4500444d889a13fc22945d9850217643f64dcf8d02162a6e0c7d10f2936fe3fa88469b5f0a5c1614dad8452162a6d4c6970d2a0eda6d3c4b7076d368e2bc86269b3f14bc2b54d9b86fa0d326c8ce830dd1363e29887289af3175c20e4ce380c6338a6b9c7f70f3d35a629684ba9acf14bc2244d618b221be42f342fb86620bea6a0c5a5076534fe282856a994b173c37e8d0e975b1ed427c4ba7896e2ea25c5c06d100921d60368874911715840cd48818ab215aa43dc417014121e62d583b290ef173415b43d18bbe0f4243ac5d107a1192e733864a89cb1754272486f8baa3502436c05b171521a61f08ba690af0d5c72548558b7e34fa25ac5d50969214e02d8d268f3306b43cc484b86b23982421c38d1ac121061c68bac8b8b0e1c2e2483f80ce21d2377c6ed0ddd20f638b885682f305940bc418b82ce062a0c8c16703211c8e38887228377069c0dd417b82ca05ea0bec16502f905d60b2817482ef05940bb419382ce064a0c7c167031d06360b3818c83b306a40ec41d38352074a1e1c387078507560d481d48e6f1c4c39b47ff851e3a121e2c38707891ed63ff87b48f531ffc3d447918ffe1e4240dc84b1035104e42184128ed7210c3b5480f9086203a40cc86910311e36434878c907721dc41d481190ee20423efc8770fbd1fd644087f48f2722043c9475f91021d7a40bc881102d1fde44587f68207222c08147e391161f8a3c1c87b0f05003643c800c8cc721bc331483b90da198a2b6c8550ad920e6429856c89f3210427c4813907a13e23fcc83f09f11fde41c84f88feb20ec27c44139026104a197c7f9065d1e563fb832e8f271fd419741038f26040a3afc795020500363af800c8ed71dac00644578bae0f2a030c06108ad2df60338ca485f30e3c17c42cd871e0b32505c1ab16f9166638d8a0a837316640dc49dd80ce27723a1c5590e85052e0b6814a8e5f1c5c39747698aa61da23a3c38d0e8d00261c68008821f05bc08746718e3619c239ec7190e791d0638c874088330e4420c418782d6061a0e5c1ab03950ec61c683b0876f0e341db46058e3a1812396c7170e591cae38b872a8e531c5c39443d1871e0f42150c1b10541127e1c9849e833705b40cd47318e2e1cc21d9c38d0765)) (q (ReplayFast.packedGroup 6 0x2a9410b8f770fae3eb431982691fbf03745894fad8c222a9410b8f770f5a400c06586c7147e3eb45914f7786b21e3c3e78f95046e18544f980a3160e0d7c0948fcc83bb1c647fc8a3f03ba0e8c7ef87fc87470a5c77e8b230a9e0df455280d906e606443d887d920061b2417981cd04d618e458941dd9ff228fc570836f20160e040ee86330c7e18f47f28b130aa6036c23981910f621dcc23083b9123a2484772875500fa2cac1d185ef1fce162a1d1c70b07463dda7f2c63d123a24847f2900283bb402c7fc81dc8b3705bc14c8e5c83bb08841c0859b051e3a2473481dd1411402e5708ff9147e2a94803d00716254026132832905c5401e06c836f06ba11cc2a986390ed23b947ea87b100fa08543c687d910ce03ec13580a3039a06f412c820f2003181c2f1865e9ff30d74800829716de3fe27f2cfe51115400680080cb0c7e2474490816d07061c6472e829b0c7a162c7f290029fd703947f55005838e04b41645001870615840658075200617d480050038eaa2caa800c08f037a083a7ffc187016214f45834ffd8f5a1f3c3c98231052606cc1614ffb81b20dcc7d24ff986fa1c640b6837b02920d34127822300e203aa7fbc7d10f493fd6066824e9fe703ac1274ff190323c7a681c02501d11e660f3879900e2093a2ecc56f1a0501d62ec879900ea066a7f7c21506993fb61a18335069236b21d1c4050746101a7f5c0e300553f1e14b82f303ca3fac7f48fc70bde1c2a7f5c6950d0a3f1e7e38dac9fd30a6c3384fe785361a141904d458d8e35127f2c6951f4d3f8e14c802a9fc315840a3819a9fbf05ac0d24fd98ac23f627eec6950e0d3f6e1ae8e5d1cfa0a6c2c54fd982aa066a7ebcfbb158d3f563b483731e093f4e40c8fd19e3e2c4a7e7c8170f153f3629e81869f5f1b647d74fcb844e00aa7e4cfb9001e011420e84069f8f0d7c0d24dad9cfa36b41a64fc582b6093a7e1c29b06992cfe06c8190956304f40c54a07940e3de459f4a518ae615bc37242cb9e760b2a50fca511562036c50f4a5181b203745284fc180960eda7dfc66b0b153ef622184889f771d5418c8b2a9f731024200806d08390e8e1d184889f6f036c2a981909f6b3a744c980ca9f6715841c183cc9f6318fc2c54faf8da6162a78fc4691df1185630a8f1e9f5b03647d24fab816203ea7d4c22508753e9e38787090bde222a7d2c54f03213e8e1b180c104ad3e8631e888a9f3f18f421d4f9d827a3e6e2a7818e9f3314342244f97826212fa7cac52b1e453e4e1d084be9f23162c79681e505e53cee1a1825885730ae412c4f2d8d861b342c54f1f816208da78ac12906be061a764c36f1d9120261b98808933714ec4cd4f0986ae3cea77ec37d1e113b5e24a8f149dab1194796483b86be3b5a0b4c35d1da9040e0b481028e2b1c5441d46638e2a198a209c38908253ac61478f9093b70d5c7a0480d86c2203205bc35b016d019e0338eb08ddb0d6477e45c580ca171215ec9db0dda1bcc70340498b5a0122082c2bd0209369e2d78da687a314fc78f407980f20f42505c0511415266e38b843d0862266c7534f91870218fc0ef8e889e8314a47a04f8f8f8233441284f8d86c204c434e82c695ab076c56a4f7d8ab20df43a04f7b8a4a3c8a7bcc5291ef52dbe14b814906160dec127828101952db65b78b6d0a291d963b2818e9dcb064460e80fc9a5f0de469744f9881a148427c4e7789f6141434b8ee486f705241bd82f0901b1a44395475f86860ccc0de8252816f14ac0bd409587060e0454d8a3513463de457c8af30ed21eb43c780950a2e14cc29785311ef902564d18f7915f20e0c1c080ed15e628d454d87690f621dcc3ec878d0f5a154c2ac80d906fa2b641b5833f06620cec38c84730c7203ec07e845f08c209ac1348005081613b427a8095081a074418f8329042e14547c6873b14de0ee4017878f146a059c47d88ff1cee130c24a84e307862bd409a880d0f06150405b81150ebd39de56c8a3515ee04f464c802f11f623fc0d1815b02aa39dc4f4877d02f215040898eef15793e3631c8cf89f1711e407d4f898a5202bc7c2c0fb0f121e2c72888171d8a06427c0c04f095e20ba7bccf85070628d41b583811536268c06c85490322394442287b10f1a158c1988af31ef211c47c085649f0f14e478a4f8587061af27c1c6250e5d3e0628b8519030e04ac57a4f7f8256061a7becafd13d22bc41ad8f7b815e05ea7bcc0a315f2268c579847101f53dde342858a9eeb154c3a0873d06d618cc767819099870c6c386488b8d8a330a127c38311150126024824f0395111621b84450a293dce0cb838101d93dc62a9877903191656019859510d104160828e929b4f013c6d34f6f8bf63db62eb8640990316a46404f6b801e0e727b4c2d503ad3d9e21e86269ecb01bc0a94f6382b213827b0c03f0b3e21ca7afc071141127fe00f89fe93af0fe44eb4dd98b3e37627aec3ed13ad2b4e2eb864495a32b4c3a58ad09eb7092c22180c89eb319041464f578b4218aa4c9c5d50c891ef62ce82b10f7925ee4bd80b313253d56025843f14193d4e1028bc89ea301040624f4f84f203b25f1c55503212606285833f05a525be4c0896e949f17244314a1d943a037452747bf97c62fd41ec8bec87f716ac02283fb0f7d3d3605780db16c126d62fd8cb892ff05bc0b8838d008a) (ReplayFast.packedGroup 6 0x1edc3c3800d01c204dc0814fd186ae02b410b8fd1202b3fdc11b46ed8dda27ca778c12d2029073e0e881cf1de13a5e1ab82c5058e06cc0888e9702e9412636482f4a08317c4387502d93e61bb44418aa50d3a2c6c2928fdf2072215a441c0d114f11bb606882a3165a2a9453c852b03ba2be47ef885708da2c4a30ac3590dda220c30a50078c723f527e8c3571ef6281a265c6b3092204f42654eb18f4e224a3a2c7450109212e10b80ad1f2a1e943e8884a9d2f3fdc1184c498e6e1ab43864a5f8f5231223b2c37306ea297a072c7a50fa208d2068c0e501a20f44072835d037a1d941cb861b0d361a243488921123a2cac2c58eb12091358e3c683c09a7b17348254a4788d21f8e06e80fa8ecb03440de835d062a06740948aa5147e0b0c14b900681a306f4072831513e603446b182c9160e044429480af1cd21e9440c87650c0e3f423b2c0e501a2414a3afc6b30e4b1244266c54f0ec90e5e110828f04a50346072902d034a05b40728397165624741ae872513e62c1c057831501ca11e40d2869d163614941cb8b2b037a0d7406882c3022204b47348a470f4a0a3c3c68aa507833f7c07d40d1815e11e4072869d163619cc149833b052e1d7c570828f154a0db40688f79063e2c4c06e863901f6410413440d186da149448f891b0f3e1e943d187e31d3e1e34416874f01fe03ec5978057019a034406e824f029604d459186b30922133417184a5095217241ed83c1007a045469e439793e60c540de80e50d22358c1648b07022204c423c8529015e2c6c73487a5103227cc583852902ba2c4c244840d08520e541cb8e9715f126e64dc80fea0ab033407d505386ba1caa828c36f1dc9413e8248b2a80d701a403582829de7053477947258c361c9482490198e2e3a7406585610baa4062824c74f165d3f660ae82089faf15f42c186409f130d7434d86210e553d9623c8f889cd302bc0bb44f186b63de2072c0e509e20e043b04e5b81b62c4a278c2a3165a3f5c072833b06ba06f40b482c30ce604440728761154a0e0c51f80d906d62cb40988e5b16361e7c3d185231ca220b40c884f10951396e088812913e632be1ad8e5a8ffb32bc16c8c8c8747126c36086851fd1039659682a31fae41541d187610e321ff459683a301ca41543b08f65147e2b841b78e690c662c4c06d855308e63edc3d8877308be103458381c9034939a659683a301ca41543b08f6504420a240388a091cd13d9638c892102da397414d875f0eaa032c59582811c123f647b24fbb8aba3c3a072cfbb12420e8c11090551d120a0c31980cd01ca28fc3b08719209e2c4c037855308e64134570836f20a61ec43b9845f081a2c1c0e4905117923f6a0e4c35d02523e9a072c3a3044241541418e89123a24841ae816d01ca038c3b087191fb6166c0e48feb04a6094402385a92091415614783a2a0a73edc5895051801e00641ae81c904a6094431180c4a09f08841ae871901d23a2c504802504a207247ed504d852e0bc262dc3971c1d31264438722981f305462480f7198903ce60a8c0f01e630aa612cc25195a03c462d504b8b9e0f32824c35d05920b1c0e38fe287470e8c7ddcfbb1659411e24f8514a08b193c39150438d5a1c22820c7750fb50e8e5968aa5208207348218a3f06e63eb459783a3200d410e8208b2d0eaa1d8474e8b2b0d9201d2820caa5165a1d543b08b2b207e28fc8209007a00e2b82820c2970d920bca81fcb2d0eaa2cac3b082a31d3a077457c847f15f21b1c59186c51626122c1e583bb1c4140f62fa820ea077127c79b503988e62c4a81bc6ad0e6d3eb606c825b0c6e3eb43d847fd97921ff281acc65185a03c46634fdb87023f6a819c6c91d3940ae088902aa063036c2a98ee480eb15841c18074a05f032c7ec8633019a09a2782c6371e0940b61b08f82a057028c0ba50298d2e04c41644f3b86ba3cec161502780fa058a812c28f1cd13f6e31f863d1fb5408e31986a4a0431a441e8501f8d2a0714164501d88e63edc06d87a09f0b11e42908f84a03732cc7bc50199cce1d7280bc63f0c7a1d72272c0cb1d3a158473384e4a02b070c1644799870218fc14285dd1f6501d63cc80751f65404e23980faa0230cf412c500f83b60dea806c12d0585402e2fa870e9ff3225c27143c9829e0f242714fe589fa14342284fcd86fe052a7e3c159049e069259fc71d044a0d3212dc555167d051e0a3825a9f5b1f641354fa781823f327b2c1c90d2a0b223d0c7a10f612dbe3ba87d284cb09941dd84f5099d2d167fd87691689099623683bb08b507764908fd7158e1d840ee8a790c22099414b837d1eca2a945b7863d0eaa2cac3648fe705e61c342f789d296df2b1c3b08fd704ca077453c86111eca2a945b7837d12421c6480186c9013a14142858fc69ecb0a5c77e8b23042e3ddc3d687d71ff628fc065837b029218cc0e6824f019a099a6a2c3730321099648e892115c209941c08d450c7e18f43aa8b2b1fce3e9c34a858a9a8b2b8413283810e7e2b84132838103ba29e430887190d5a032c51f836f20063514591854f027a063c3d687af0f1e3ddc3f38f95042a0ca44f982e302d60d7c09481cd069a0a3414c808f1eca058a132c1dd14f218445528291042e0db47bb87ad0fae3eb41328e9d147d09961b680d90316099416d82d51b993eb60ee8a790c22)))) (q (q (q (ReplayFast.packedGroup 6 0xa323bac3111242076c48e814906f63c5c19986cd8d9a13ba397c5291e3d08c611881a48cb7187c346872889df14ec397872d0c32187c6e742b586e61e1a154c1190cf60ad2153c5d10b1508c61188a78854b1a3c38742698d1e1ca2118c9f3012e2b1c55282a504623f14066826906da1e9a134c217015a09a43c5903901f509a6056878f110e13bc7914231854a0a4411880d684cf003c0754231842e02b41ab816d019618cc118836d123a2b841538f79160e1854199814906f6093c0e680cd04ce1f5c3ed87cf0eea09a2153c23106da2b8410b80ad06ae1e943c687d104d308dc32d81491fea03ea118ce9d0d5a032c3198217015a0d5c0b282311e4605d427788870fae1f9413480cd049e04d40a482a71cb22b82118c21707061e7c3d287d50fa240bc1188b8f05560aa45de87f2854b025c56380d7054a0c6c82747a7861e2b82152c9f3154a02b40b28291042e1f4c7fb853b0f4e37046ab8b65054a31826e0c7d3042e02b47bd8f2309d213bc443888d20062c6a153c2ab054e370411850038fa62cbc82786370e6e1a3c8214d57815a05941a880970f4a1f4411b86070e52413c3478cb1171e046458d4b8f9a162e3c1524cb1808e355c6584ff78fa6085c056816506a203245b28c61054a3de458342a586a20a923e9c375165d1e9e10b80ad06a214ec397872d0c0e08dc3e987a71ef62c6c347904e9fe73bfc7fb8f409e1b14dc353488786ae05943c787cf0f2605d4154823081af035c0d2484f8bea0842425c285061e0d0c56a40d781ae2cb23efc6730e1d1e8e105821100861c3a0a0c29d15a9035e4f9900306363b8c443809706d205b43b0838301963a7435f81410f4629e406b884e8f471c6473e884b154a2b8453c829506b602b47ca8c610f463ffc3ef80d10be23c3458d8f9d0e1d05060a082909097212c53c42a58f3e1e943f987d10549010e0218f1c854b0ca41528230909f184408a82ad109d0b9e17382829f971a0c2cc4fb18e321b24352874104de142c1a6829f01a21c242d1870c84d71b24352828105e5099e135832304cd3c3608c8f0c9f3b1a4c34180d09de3168c3544ee3812e2b1a74bc6930e1d297e1a98525023205e2473c36f1f3920ee2b786a282830dfc41d80cb1d3a09e4336824f02820a82427c0ad1f2a1c8407242b38f461f7c15942df827a153c16f8ee3031d20b62d186a286b3213c15a42ef8212070e010801b1fe506ce349858a822b14ac1ad8a5f016d038601180150189035e53c80ad13e5034631e8fb0812f0c54068819d147e2474490835911ce05ac1b08717012e20f41e886910d121a6c06b8ae1052e0de456a82ef038605340a18fca81af028c69240d395c2028c6928a3e81a3025c0d28e9701a22b8418a8a7913e602b4490837f06b20d8438b816d1cfa20f458d8f7b0f4a1f44069872d1de21cac07084fb0c0e0a6411a8feb0366066c0aa82c881a7034453c8359107a2c6c7bd87a3105a1e943c6879f1d3e1494056891f1236025c1bf86730d222cac589847310ae03fc06680d301ae052c591854b0d66124426384a509520eec01e81150e893a5e18a8e96a01b33b463980f11871401e29288569fff009400b80c28387070c8064ffd8aaa0ddc0c74be386ee2f8a726ce4d01f52ce6239847f1671349675d8b1286b32cb481f8358910f40cc3b0483b82da1c6469280ca86b3025c1ac8379052e0694185883b02d60d7c490891d13923c148014359952a2cb40688a7906b22474490809706323ff40ce89f31f2a14ac3d488870c221c8c3b086731d3a032c8208fa09ffb2b840688a79034a28fc1af812916263aec0518ffe9fdf154c06d847320a13f462c085790dc939363c488571d4639323b8c3a10ee13f0e1dd8ddc9f573c3c39f855d0bba1b927c8c1af035a0a127afc2891ebe0a12799c0e91e653e160348a089eef16b43144f158d721cda782c2970d2a1a147c849c98e3a2722781c535074212e275dc0db08e61e846074e97852e403a607c36f1f6d2ae638d8fc2955b0d8477b4a95a0062cb23c2c5350f09299673e8a6481e703cc60780f101ea318a532c53f02d63bec80c85fb0195185629d872f0c32406204bc315012d062e0588f84812f025c1af816b0c2a1c640c5853f1df629941c180cb1cfa17ec80c4a6581a22a9453c8a3f042e03648038b1291cf14fc78a41dd86fa3c0a0c5c097033a2a9404b8a3f06e603640688a79165a184410b82a3025207747bb8af90f161eb423f818b01fa04d48134615965e185404b83d10d221d963a78b2a8c2b18540ce80968c770dd406e863b0aa211a42068eba8c2b034404b8aa50eca29e430a8a3f02ce085c41d8b2d165e0a4c38883590dda096a30ac673012e0d7c0688129165a2a9453c8b2f0e220d6410b83750c2a2c1c29e819d030e28fc05181671ffa096a472c217200d220e3788cd4903711a47d5478781b21e1a3e6c5270c1e1c8a3c3cf0504b51bb63d9832e89ef224c39b4097812e27ca1ccc2370f9a1f4c27b881b0859025e04b86ed06c240b441e872b0e5a181c29d8fd11105040e06c8f8481c33fbc74b409781a22994056835711ce23943768361205a0a8c41e872b0e5a2ae430385170a763dec556879f0f4a11e43c687d11032215c21680ff085608dc11a8f1f09ea025c02b803307320ca40d982c9058a044414b8a950376) (ReplayFast.packedGroup 6 0x247449083d106ce14fc27781df0bd60c6c36680d381a6061a366c15d009a083a0c5c31b06ce157c58d83d10d0228fc48e89211df616a429f81db06f21b340c5861b04420a3c28b858b1e5a34bc2e68f1700de2824108879982ba061a0c5cb070c0e29e4315818b0bf608a473946cd86360d9c27786cd0f2b17ac38642b586360ddc48e8921154a036415a825b1f5a085c3d881cd14f21e3430d8c550b1617ac3ca423796de08da3cac211048a083a38fc19d01ad09360fa82f6849319a406840d781ae0692123d01b1f6d08c61b28f30842b008c00e8f3281ff0a3c1c0822103b634bc28b86c90622045417b81b100de340c14783810442076c6978311022a0bdc199829f00de034450480e38382094206bc09701ae038c07f8215046109061b2834c84633a740b6828f0702088438c8921123a2cb41b2834d0f3240cc62f8886842b035c07180ff01963a74490891d0e3e18f41478a95111607042f8831b0416084c1408159049d03fe07f89f2822b0c4417940ff834a3b8c06b80e3042a04540b28365069e2a94596871104821e54583807515c23de414a836d0f3e1fcc1a78f790f4a1e340578365165a2a9423c8f8b152a03fc066825f00fa08c4612424186ca2ef403a8365066215841698741152a0d9459685d5012e08c465d831b0d7e2cb448e892104aa07044458b13082a11cc5c78b1b0d5219fc805848b1bd908c618d80a3049a02dc10487a50f1a08c208ac097158e085406b82490482091c1b28c6f165a2c1c057860f152a045462c831b055a31a2637c21501ae092412380e306620d9404b8a95165a1584169874105161afc18d8b231626264c2398571082a2e3c58d86a90cfe402c57c8ecb09160eec7124b8f8a6a11445c7844e878316bc353421593e6085404b8ac706a62c1c7bc87a50f1a02bc1e08aa498d709442fd85ad0c4d1e5604b8ac706a62c1c7bc879f1d462a947ef80cb0f7218cc5918b130a96139210ac1a501c6035c7c1821485df0d4c6354215954a3f7c63780cb0c662cb43888aa515c20db404b8ac7052a0d4c0b28795042a0bbc54a4c6f9f062ef2635c35914bd3186011801d01cd317e30d86211f5d2d961c1871902da39f45b28ea681d7008400d80ea98ab01f40478b3901f90bbe74e86bf07061c640b6834d05de0a825ded03315292e3e1d0848a8f3300a4110879901963a7431e866d0b160a843ff81c10042004c062825096cb186c80c4b3b967612f25a6c5d50cca1914503c5710d451b6e36d8bc281c7038c59747e58cde127415040e381c606923c3cac716560bfc5704707853e0bca28bc28f03b60de474440e381ae038c1b28760837f0dfc2bf85850c823e42071d04f0f0e035c4f980e306fe05b41478221012e1d8438b855f1f060d3473e80290a2e39d41288ac715c21f943cf8889037d145e3b08f830abe038c04b8ac70fca1e9440c85168053161c01482a0837f06fc310861b06e20dfc14782210e0e3a2414186331ede19047f587db0baa04242718b228e0f077c0f781eb0b161a04383451782da0dfc1108717069a3e0c0518a070c0e145c15080210026031228bc6810e5a145c5898f1f160d281e7c183970e5606fc749802101891c1e336870681c70dfc0b6828f0442076c1888d2f1d12038c3b087171f060d3473e829d140e06fc7eb8fea940f09447a88208912b125c25e4887872e1cac75381c10cd23c323f2c35314be281a3edc54d1e290f0623c83c08faf0d947c14787954a035c3b083651f06025c4f98ac7160e0d4c0578f7908f2358c3d247658d9e1c32317c1fd02c5157e29b862e89cb1034234845e86b304641ac42f5853a0bd206bc0d714f111162398458846301f40478b3901fd06563098ff10f49035e4f980d7015a0d5c5838f410a52184c7e987a481af06940ca80d70eca08c4222904f019618cc0568097158e24745708b13165611cc17f84e51f8a033472644e58ac205b429d87171b8631842458443086a1ca46e485150cce196427285f31b8d111632d837f124224742228b2f01963e8474e4445962611cc0b684450abe052c3ed80cd200e2c6a222c31b162611cc59187870d1e1c24805848b1d963f0c57c4195832a0692139ca3f1a4a2b820cac23106fe05b406b853b0eca02b438b8195209e15840658e9d04f218fc7f0814b049e1b9420e81590cca19ac39484450a2a10e42198403167231ca0cac16d0462035c29d87650e2e196c3eb81950ac2032c74e8e670c7a24744454195965e09cc0ca47db8a761c5c34784950e52111425c419586360dfc0568ae1162611cc31a819502961e1c591868f0e12402c2458ecb15f20eec637419584f2065462f8c6b05aa31523ebc0d70cb608c47ff87d701963a7435f80d100460054061465b8a76196a3ebc23101ae1d94597809706ae2b1c139831b06fe05945708b1306e2154431a87d702961e1c591868f054a225438485eb042a1ba4741828c8faf2d340ca80470082058a139c31b06fe09cc0fa814b054a2cbc3c3cae116462c4c58d83710d72153431a8f7b1d621cda3bac7870e6d1d963b280c9015a2a2c2448c728ecb08c406b81a50a761dd43b2830f02da076c38b8b2f06f615840658e9d03620ccc73390168087082c02182108fab407442b80fb064613b43c4878b1d461f3c22f864f046d1f4e72d8a3e8f4f1a3c38447878c66)) (q (ReplayFast.packedGroup 6 0x146458f47d393f22c3405789b28f470d84795873085330a641a3829b208d1e660d58d308e3f06ac38f478791ce245a1f8c56f07e11ce657288e7164d1c7e0d682088cd3388471883e1187118be2d583ae8c2b16ac7e045c98f56063a2e1c719052e366a280ca511495124e2d786a0889302bc4ea430791ce2672177c51d0a362c2a13ec35f02d639f47f1834c84e701bc034816284d706f47a5426998ca08bc6bd42659b2a0b546a142618b86218a124c545098d08f666a8c2f01e2319a10aca5f1966239a00dc01b001e04ca0d9c6830365078e1c18614831714dc13440e58166184c07289da830702cc3098ff2829b05b40c1819a81af0f4477a8efa81a716a431540ab8a6e10bc39640a78cf60bba024c14d03c60bda014c0970316035c0b5871f01560124135836707a23bec2d480a701a61c6411e825d0702085439f8029069a088413e87d304ca333465683d5011e171c60a805b03aa1f243bf8085005a00cc78e8ca0847b287c66340d38e3203b41c08215047a1cfa053c0d704d60f4477d85a90a7e0d9c05380490e3e1994353812b01a5012604b80d7014e2a541e88efb0b52062c38c837d02d60d9c73e853f01561c7c187824903b6012403f8f171abe1c1c068814d1a0634ba024c30f0b521b64369820b0d4e01247bf42498316035c38f80a701562a541e88efb061e14fc1b380ed143e0994047824900fe17ec65d8cb903c20842124c5a906fa1b643698cbb0d4e0b4c665812b0a0a195c32981870976331472f8cc8847b09fc1a6802980520922055c09701ae09ac1e88efb0b520d9c053816b03161c64139823d070239f439f826f069a19a4055423d81ae0f4477d85a906ce1c7c0b5818b0e320a443eb8261047a0c1c0af86a70cd20d341be878718dd09ce06b826b07a23bec2d4853f06ce029c38f86650d4e09cc095830f01a509ce38f87d30e3e029c0c580d704d60f4477d85a90cca1a9c183829106ce05ac29f812b030e028c595804904e60e0438c86d903b6112410285f702c60bac4e48dad0c560e4c3b84449841e022c50480fe860f04ac13042e38c7e1b92156c5b10d450a0629c8ed684d7029c54a41819c021bdc71b410999aa1bdc67d40ff95763352055c92101a1029e05380ab01fe0c6c747871f0fa6099207fc097031606041c080a70e7e02ac38f8281063603fc66185f509162ce46f78dc31b260b5c57040ff86360e0439f8281042a03fc13582f7053e05343d180e90be2009406840a7812e062c36486ad03020e04145825d01ae02ac38f816b0e322b8459180a706c608841a68a3f0fa60424612813d0042006c0748c8e84cb122c59c8cc483031c7c0558a1f01da331a08aca0b039616b422440ab8302062c1c080ab0e7e09e413a81150e3e2b843e9831b1d1e122c59c824c8157062c0c0838105160a3c12e81150e3e1ab4053c09715c209cc591891b123e29e451f87d3158e2c4c05380ab06de153c09e88e7052a3fbc3d887af000a1dcc3f3880105c6099443687450b92124c267424d99e61404669418382120d320c0c183049a060418d80d705223bec30d8cb90e19060618381830636025c148811501ae062c570870d040a17c4156855d0f321c2411c81631786060435442ad83060c1c156418182d6060443587088307062c06b816b022a0a441b180970636093438c86c50e721cec4c98cbb0c06180459f81830212309412c81210c5d0c1e38f80ec849b062c126873d0e7e15747b982ad8e3e287c18d8291022a1bac5708b230f320ab46488c9f05ae32340fa81f303d20c1c64d8c131916165464a47998e3e287c18d80d706c605547d3870d18be2a2c24481f519e6140616b8cb4849b0a4408a871f01ae062c35f86c50a02287c126450186360d8c63483d11df6186c13089ff0dfa09140ae8a5d041d09360c586c7022a1c7c5708b23049a0ab609e8a3e849b04545708aa506da062c3638b230d5a1c7c06b824d025628fc3928b1a84c30d8c29f87991df5093606b829106c63e9c0c586c70d5a0c6c04b81150e3e2b845528b23165a0db43888a3f158e2c1c0b38ffb052a0d5430785270f5a1ec43d782df0f2621fc3ec87e70e4640243ef82ad055e09840ff8d06822b062c36486a5062209341be8275022a06c419989211f61093606b829106c61c7c0c58a1f0d4a3d3c364850106221ee404b824d030e3e9c051824318be2a2c24480fb1b0a321c5528789055639445a28a2a9b8f0c5c80f4a65870605ac38c836714c937060758c24830705ac0c1823b0a2a0434612410985d6042208dc06f0236054a133c01104cd358e008800f01d1355e59f89929a4b399c7df85149a270dcc06c8f6498df03b462f4c698c421a343954c5f943e12245458cd298b33fac4c9420b8416082404785f68f470c6c3d14c55855a0aac689461582da1c6473e861482130424612c66d05410b7e1b782de977b0c6c3874b6f86a6149475f414182860502597c3631f4d27ce05789b91ef11f6e1b887da86eb0364772425b86ea096a443c76f09c91e661258186849b0c440aa824d0e191b36360849b09b90ad61aa87228317035c3b0871f209e28fc48e8921165e3bec1e885a906ce14fc04b868106360ad40c5861b051e162c2f581df0422082c024879883172cbc51f83771df60f442d48681056a062c53c86cd160e02c413946cd8316) (ReplayFast.packedGroup 6 0x2f3c38e87190c9a19045e840618e3a1c6c1c78a1e800700040f48d0316a600040f481ef179a00040f4871d0e3616f41f08003071a16cc67989d30bba01bc0308cd3190a072c38e8717179e3d9c5e341cb8caa2f42030c001000633cc2ee81e103be1c7438d85b3071a274c1f085bd03d221644058f4309862f545e885c500c22e5c40f8b8280df00040f581e9177d000e037800103d2072c5e98593006a017438d87170b621abc434877d0dd63a9435084a10005072e00081e9178101be00081e917820f8402e81cb0de901462ee86de8007164c1f38cbc800300040fd8bca800300045fb8245000617ac2e7834706820bcc60188f31765000e0d585a7009a07fc037824500061c7438d8cf30b162f1438b871917820f6c0ea8bd503ae1c5c38c80510486257c3aa896084871c5c358874b12b901461a3834105e601420eacbc107b61c5c38c81d503af17d449d874b1279075638d87190dbe0544370406f8002340c5ad81ff16a5014637888f6809b1c7438d838f054d000635c800117ce01441f38593009a1dfc42e8cb9176501360268bb280a31bec122404d80b61aba000cd030bc6084412283c50d72014400086f9180100061228d030bc608441e286b900a20004037858f0b220134605406f805e21a2028c5bb096e0142000cd030bc608440008cf30e2e163c2c88b771816090c22383f08003091468185e304220f1435c8bb307c201741dc8cf30b6e000c38c885503ae32e4167885910ba1924405877f03aa0f0c4ee800101ba130c037870f0dc501be2f08b79171a01bc22945bb97660f8402e8cf30b6e1c642dd86eb0de62e446018031010a1dec324880b16fa0f0c1678cde8b7733cc2db85bb00622e422ddc3e100ba1c64434808510da163c3bd880b13ba18e412e8647009a3022028c3e1077233cc2db85b300a2178c681871b0e2e0edc73786a10d52101c37581bd058210fc21e85bb101e21b412e8290901f2edc2f3c58f10d116ee017803116c50f1668185e3042201341ca880f0c9a2fea122cd03048a08445ed804d0cb22f72122c1ff177d072e42e877f0d5d000e5ec83c5000607fc5fb4003878a000c326804d17f5000e00183c50d721bcc2dd804d03962edc5ca8bb90b1e23d42f388591016171412248f587c2091647a8bae809b1c7438b804c8397016c044864910b21f243bf86f30b76214c15188f910aa02147a28c850b1a00b40e5824504862dca47cc05b01121f243bf86af07c2203a47ac71d0e323db2407cbef17ce2ff42eb8cf28d73340c5ac404d848a3dda001c3c503fe0d1c1a082f11a06000c5ac8bb3009a176c60146af87ce34da026c05b071e1c7438d8719035633cc2c5858d0b6201345fb86b90d5e1ba235ccba3181a1be47b446af80b61c6c28487190a1e138437086eb1ed22e72026cbf707ce2f9a001c3c503fe0d1c1a082f11a0601346798d3110ea1c6c38c86b900062d6c5a88b5f16aa0b5437085930dd6075a001c6b900061aba35cc71b0e322e7c5d18b9b1732333437486e109861bac1e18c831701000e16a8003107e338c5f840038e361c643e387c90f3a1dfc0018085098600d43748bea8d5f1c6c38c8bb5175e2eec5d586e10b2600d43758868809b2ecc2db8d0310ea0f140ff86af0baa301c5af8ba317e60f8467187c90c921dfc42c8f45010a35845bc8031181a090c0268b928d5f340c43a83c503fe0d1c1a082f10bc21abc16a86b88d5f142428784df0b6e34b43e3827b0d5d1ae65cf865317411abe38c86e30dd60c121e2c34706820bc468185090a1e06ac10885a71a121ae42db85eb0b9a17442738bd510ea0d041a382f1177e2f141a58341050a1c641e28b9517720b6426286af0c6e2bb21e2c0890f92203c1e28b968d5f2a5c54986af15310f1616b8719098a0f14576863517f923ce16b86f115c51ae60d5834706820bc468182110b4e342438e871b19e6162c1c7834706820bc469886b90bea2f645d9838f0a12143c2738b9d0e320b5447c88f511ee1abc60146b98a12143c1c784e7068e0d04178871911e624e449e86b917be2eec16a8ba29a632d645f783db17cd342638e871b0a121c642e786e91e7a162a683cbef07b22f9a681c1fd179533ce38e871b03560e342d9858a99a71bcc6014ccd8b7a16fc5d74cc99cde120c7464cc38b5e321a5c0c59307b22e0265cc5bf0bcd0f1603284c507892cf637e8b3c85cf0d0c17348e581be239265ac7191fb532b61b085311ded32861ae8e5d167e191264dc345067e0bc23e1c7c316f932562ab8ed29927057425f4c8f987e1c846214c8d904a1592645c52f192615aa643c52d1ca50b2e1ae81bd05951f8679c86270e3a1f82637ccaf1966063a634c51f12d1317e1c0873e984b17441e5443b8c3210ea60ac5631a69304e1a981788997153c2654b458a5239a259cc31b20152cb61b28c6895630dbc5584141861e0502595c2291f3d2c8e0198d84962730cc1f18c3c960f0d5c0bd4ae182a23422563c31920512aee2d783b6954b03646a24a8b8032003c0614a1f8bbe162a30ac4470c29282e5058c33143e30f253cc3610e610b1619d8331058900860108013018d297629f8730893312640a94a3f87ce383a515c51f10ad282e5058e1307b6389a50fc3d9186d282e1f083e71c1927fe28d8519160524860a8904c923716941da47df8a3a))) (q (q (ReplayFast.packedGroup 6 0x27743cf8e5113ad27764598a5f1225275e1b5889d1f6e2432260c1510981274e3478e5292c314c40c5868f097e1c3c25e89d71a7d257e0b5871706ce39f24aec33105e1254e4948757124501fe436807e92a31b5c484494988ce3b4234ec69d1401251e0ed868a90bb0a2442e82829283006400780c4927b04f417f86b306de396249dc0250f822b1a49cc29706160b1a49bc7110a461fd20ccc1991ef124d62a5846d07761182499c229087524b62d18a4a909b213407e49278dae1b442c549218a922a92488c0ad202a3c92254c4910aca34e425449098aba1cf2069c53f1df60f4446a80d2920314c42ab856b03161a3c6438ec71da6013c7ae48f986c21cb247bc5590a621d0446982d28aeb149408c85748cdb173c336858a91eb0b6416a8d9891e7352416b8d2a915700a445545938e5a13ec28187411cfa21a226bc59300b61abc26b8cb891ab0d941188b2d1d4e186c2c548d38baa3a9c2fd875c91931b247be48c780e62012460c5fb0bae162a041c86b09661aa202bc057005e020a077c6c901dd1cc606d840d08d23dc236fc55711c517262a485c90ac9170e37285c30dbd012e0258615076e16bc39847a38bfa026c20c4017802e1e8a45fc01718b109f600b827c8157005c05541b3802e06ca0a3c017028d13be00b84ee917b005c78240d1802e034245bc0171f3922be00b8fea9147005c65a48a1802e36b2445c0171fd921b600b8fae90d3005c445485d802e382242cc0171e5920c600b883090ab005c7954833802e3b7a40fc017140510be00b842e8ebb005c3ae458b802e162a015c0170055203e1ce85790831202e2ae86c70e791f2e02283b08f7f16fc43146b18c2228ca211c5cf0dbd095e00b825704a60264419442186860cd4161441f8842108c639841f18d9108e21184251c1d10867198c7908423852030c30b1bad005e00b80610d611eae2ac873c8ef70df4169472581b2313237cc5470ac91bd62a485648de732340bd418386ae060a371c7a103211ae63098f088d631d6c493464d991a297a312c13d0e490e36189838c8bc315942ddc819109116de1b28ea68b5b0e0c14545979d4618cc22f45838f5615921bac37306e915f6292867b1cc915d652f84539db612a21ffc21701be3f521e1c4671df10e4e1b3818687231b943a0438f8a762ab21c6c29706fa412216fc29505fe1acc16f43478a6e12ea121c317037a0b220f5c0cd0319018603082431201005e00b845283331394751879e804b1a5c7cb401f8f5213e200bc8a1004a16b42cb83ff03d600942cb84830a62160c2be801f07220e4c1a387330c82005c0cc850b1d162d5c1c688c701e22dd21c6c63512210d1e0128597090607ac2d680170a62160c00f8199067e142c19b8e8b17923a9c7ab83470e8226041478992868f05ac0b68953129223547a688c083331c5c1a340178e2e005c5068346804b0e440f58531071a06642258025002e0f0c31281a3018506662c1857d03d6163c320853100c215ac2ad8199071e24dc49e89351146232431a84670b6d0e3e1c7838d011e100a0f5c8a1002e16ec0f5802500c217842ac856b0a5e03142c185750c4e19344a888bf128e11cc0578c728c9b005c01280c50c9a2424239860f18ea02bc45b464d802e009406288bd128218a630780af08f231d22f0c1eb0e32160c2ba801f068e3a2c2f0893712a2120c31389410c1e2fe22f0c90102da160c2ba8017004a120c31380c517f21784469894701b62d8405788be8bc3183c48441eb82d614cc0f545bb92661d2c49645b781b633ba2d6c38d071e07ec2cbc061120116462ab84dc8b1f14c444041e183c2377a2c3c55709bd136629884418aae15aa1e2c2d502b2354a030c38d0b6e01841e2858f040a1642030c3c50882081c0fc82050b6e37146ca80610f6e19245be815904c901861c683c5088208146e982011af600fc0308df30b2e081c6e285750b0e3d846ec81b90c0a06ec1158d1118ca37dc1518fff1df604ac3544441871a0f542dd838f0f7e16b2030c3d50bc2110422180608333007c012819888830e443268441072617841e286b10c5214541ea84d88c53160c2ba871706720d2c0008bf70c52081412846b18bc20f541c7838d1a0e16b2326c5e107aa01822ddc38f071a341c5fb40618aea01842dd45e1878a0e3c1c68f530f7d16de1e2838f0b6e36ac0f98dde8b6f0e3c1e285b702c237fa2dbc38f0b6e360c1e28ddf040a389c0ac815d1ab6346467185c59caa216a2ddc347091916de1ea83c5071e0e3470682011c4e0f8c7108bef17da16b61a3848a8b2337a41eb8dd28b1f163c70783d91c61163e1ee83d71c250fc66e983db1bbd0f161e283d509160fc22b6c53b0e59114e01488ae878b0e341c78d31078a0fc41a3c39107260d1a1f8c38f071a0fc46198c3707ae30e21f8c38f071a0fc41ef83e51c190fc61c7838d1c1e0f6c71043c5871e0e347a38b56878714bc79743478ad2159c28a4341852e0d7477742a786162482122c0db17c5090e1c7838d0bea07ee047840483d71c642ac8e6683c337e42628d4283bf15bc2bc862a810703c404141d989763b8425e41d78ab2122a0eac6cb09b9072e34b870e80df3a842b240618e3a1c5c31340038352198416d856d0f960762000c00300c200040f48bc480c306ac00080610b5a177c0f481ef179a) (ReplayFast.packedGroup 6 0x10be00a897e85030054418427d802a2152126c015106506fe00a886e835f005442041ad802a10ba0d5c0150eb9040e00a858a8057005401540e980c632a2070ccc10e5900e618c82c2804f00ec3de401581c224740708905002a06fc0d681ab01d209347ec864280470d84353401d812600e200ac0e1122622ac08182811e2209e41c0871901c215dc00a81af003a009c0118905119203a414588ef04fa22cc44e8929121a245c29584730342054c46180db027a2dec42b88a311ad0a06081892305220384482858501d20d7432182810222055444e81a30c51248e070891d9156244e3ac892882070384081490592521d5449148fd8eb200a2070c0e1113923d61bf8240872f07041cb48f38a7206923dec1010f7923a62e686aa91bf141c28287ef20561dc245ec5f11d2d222e29b866c8ebf0d9c52e466d8b46168439443458aba19b20c2c18519610c3618683448db711c43af42a586de0a922bec1190af90b9e19d82e68cdb054436d44418a5a11020d8c1b10cd9130618984c090e714dc4e948718a5a3b1a3d1c5a316791d9e19e8766887310e43d148098c3a3ea21fac3f51aa1201e0008ba4839f06a40e747e386da40223d0c3811f550d161bc88bc85330d1414c476586261d923ccc36516c91d9e1a5888a8ea3157404e8933124d19c62ae89270e810a7e14f86708df31a3c1b3812b0ece3e4c25f8cd104c1090638b82408b130e041a6458592521d543ac8923123a093618b80e8807300e44388872832f02bc38f40e788e21f8a070c5850df20d9407082810ea20e04455848101ce028c0cb40e78df21f5c1b2828101c21d440d288ab09020f441c080e706fa15dc0d6858904c205740af812b02521e6435385f50dfa123446188ef11be036412647518df20d9414080e112be06920cbc8df0e3e230a073c01d0046065c073472582be12ea37cc0e1123a1c9445987510df11d7e06e8a2a8df3235c792878f108e147c37c890c8ea3038448e847112191c960df80e10052257c14883810e4916162c287258ea624ba2c2c0e1115515fe2a4880885630d4c7bc40e18346038445985850afe0ac43af8c62856315fc45985850ea2248c07082b106ca1f5c147890511be11e43a7892f0502230c630872485631d4449182b10e2e03843a88923116616142bf82910f421d0c13c890d08e6313406d81a111851e860d781b10e9e24bc1c0890d069a11cc5b4475f88e624322bfc8b30b0a03842bf8c648b0b02b405788d70fae24122bfc46311661d4429885850afe15dc3af85f709062434482840d015e14a43d08ea70c0e18ac216828f103a237c3c88a468f4314a4057834f06ca3de446b87a50c263ad23afc751124622cc07085310ebe3a9c1b288d7015a31e4309890509061e823afc751124622cc070880706ca1f5c3af48078b0a15dc31588d7090602b43d0c8fd0bca31da3afc5850aee18ac482828f015e237c15882811186318406c8c4e8ea332b4074471f92421a8e06c87a08c8706c40d5835d05850e4e785856a872312442ba437b8612251a140c16d05010a9609e875e841b098c6c941bf837e0c6c10642818e320e0c73e420d837e0c541bd81bf05fa15fc2c4815b02be0a0449188e911de22cc14a80a712260a940d2891d0ea21d5c4978929070615841068390854b23bc47489230afe15dc2c481a10a5a230c16f89170aae12546438ed3178612ec35186e1054a163a106c5370afe06b400e81ab1da612541ce820d09750a060df837b033a068c0af8577002a1624011892311d223bc48e88c305be245c1c986a30d4e0d9c29f8efb050232240c3439387a2254a1bdc30f037d082e23886f8837f15fc2bb81ad035606fc10542b18e9e24ba130c53f072506fe540871f035a05740ac81bf04c206b436488ef04ca37120dfc1bf0dfa06b4130c2f70f0e23ba0dfc5850afe06b42c481b103560b2438480e902060f440d2837b037e1ba432184c311d209846e58d770562342a130cc55035a06ac6b88d231afa098468247878f0e201c4798d3a900f0b6c47a8d8c8f0f373447a8d48820724a43a5892e81d30c6c44e80e9034605540d08111020618a60d681b1125222cc4618caf0f3e39444868fb7181e0dac17888ee81d3040c49488e9020606b400e8027004622740d181a1118618a4074890d01b611cc3a5892f119223bc7f78c0f00fa1eb40b1878f02a6277424a86c70976093415286de8eeb036c8094629916622742c28577002a008c2978569018a24143138628854b15fc00e880684b714b42b541038346040a128c4830ad5040e0d088c30342040c12840e1802a008c06187d701c109460d0831b113a22cc00a801d004603a448680db04a21f5c0628905015e312a128c89d1166005401180c311ae02b462541038206230a0bac08f2079040e47489d702061564464828b05a618cc3c3858f08c60bf43d687b10f1e219c4ee818b20020a92081c9d711d214c400a81af0356008c44e81751dd61f5c1b2868f018a3a9c1288607116624bc482891306ee0a3c057810311bd05d644e81ad035e2804497855506ee22cc46b88ef06a602b40ba879f1ca222247fe8be304b60b64066877511bd05d617e801513ba05d4088896094030bf40d681b105e2056400e802301d216142bf81ad035e1c7c7ac829093af275c47447878f0e23ba4ebc3310abe)) (q (ReplayFast.packedGroup 6 0x166406846f989363fa237ac29505fe029a2f0c3190e1113c60468141094f022c015446d81a2317a069c80b1df6175c1b3880b09de17ec069442990aa0054484838115a50fae0aa826087130e0c145894a870b0e143a98778870b1de422d88b507d60d141c2892b0eb2247a1c2c93106ce157c1a28915070a146448f438586ce157c48a83d10ce60d141c2838b094a20a475184291016243c319891f0a8e0e22214c3d10ce60e2c1c283670abe2454252882b108e29941a28959088a1bd44664389870e0e242378458884f0e0c0a543eb916a0d141f584f1120e13c42368545085211dc28d84270256012c1c2838b071215945f28be11b7d109e28d83850712109a236c54508520e141c488a50a3611b42538427884e0982253c51b070a0e2c088812b10be22a2236c465114d10a62368429113e15144088711120e11dc1c58389033a1594462884502ce1fda214c4a708da20441a288ad12860d140ce8429012e233c37c81670a9e14e43b84429868a1c441c2838b0712067446781670a9e1fe440c85e108511be61a280a30162061c1b188da8bc30d14234894c894f11b41a283eb025604a408888110a8a1be42f0838507160e1c25388291d3e0924356874d118a3a74498446d868a0e141c588b1128a256c23b85450a3611b4088812b10be255a236c34512b6146c2a28477070a0e244098565108e205c21480b111ba0d8c0c38539033a255c23688d090270d144ad851b0a8a11dc1c28389084d20461a2851d0a4e250a3b8c34512aa1dc447646f982ce2042278c6f90ef21d64495446d8a32059c2a28813064e11b42788844902714642a2838b07121fd4423846d88da1592408c9150ee223aa3bcc34507d51dc6388838507160e24291867f10251be61a283eb07a219cc1c2838b0a8a116c37c89150a3212944158847113e12042b245e1833a232a236c471129d116e3ad8924888b11bc487404b86ce14fc0258261009e369c1db85ab0ebd109e05185e108510fae01488ac868b227c0d088c5068a230c2928165088a23521a2c771113e0d1448c854f0ef224c421388ff070e0e2448780db08da3b2422d88f11046232440883eb12491de6461874f124a24541a289190a9a109c47f83870712068446283770ef224ac347890f0c6a11ac22c877311221f6c39b88f10d5a0c4c384477986ee0d1448c854d02ca1c4c1c583890a561fd43d68905113d111621388ff08da243a1a2c92f088a24c41a288b5033e227c462890f0ef20dbc3dc88f0868b1114498892f02ca068444f88c5068a245429288d5921e0e2c1c383890ef2036c2a9832711a90d161a288f1124e243a497c42711fe11ac4874445913e243c22288270f6a09143b84929882a040a493c36f0ef1248e69e85f687d70e141c385e508d60faa48ec55717850a06140802b075a12ea469c54f11a5245e1e588050ade003c1d94913876621c2486c3b1075e003c5a0477981b61de2317c3af0c5e16bc39448f781be1de246cc4870b1d22fe19f8337106122ee1c08830917314c42b548b78cf615d244dc29706163bf2222c551070e0e2431a8444884f109c3b8c1a11189109e0b38427113e226c23184830ee2241c4878553117e036c470877907020c9c418891706ce22d23b8c7711261226e21387710b1e24c23f7c36710611de61c383890aa61de40c84771913615541c383890ee2118c241893f114a036c4894771913615541bb871302ce227c3b887ef127e3edc3d688b70346149445c47ef8ee2227c21385550e26059c1c583890fae1fbc45d88d90a4a35cc7bd47ef913e15541bb83870712036c7db87b10ee611cc22d4771884e23dc3eb85310ad6155c2838505034624541d087710fde05745458f2691ef226c44f855506ee0e1c1c4893f01b63edc3d8877311ee116a44dc90d0aaa1c4c0b383870712229c31a846708b2208445b85290346226a48bc38507160e2429480af0fee205423c84289177068c45d490d883615541c3838911ee2434487891388b6209c3da8be2921b036c48748d78aaa1cda278ce511f6e253a213c92b084e148c388816707160e24461889f121a24c42ac88d70fee1e7c2788251120d24360b3838b07120ddc2aa89370f5a24167db890e884f2454296890511ae109c2b58559126124161bb85550e22059c1c58389121e230c482889e884f120c21349058a562eb47db4427884e23de47b846708e6229247bc93f08f2229a213c9070e22059c1c2838b0712149c3fb88150c1e109a128c52f04a123be16a8daa91af154c48748d5984e1fe2469c13d099220dc3da88e68d671acc1b7813d0999230e0d188b491830df441848139d86204a45fc55301be0e1c1c4846308b6209c3da8768833718a40cd46a3815e1a8c55248b787120e2c3fa48b386f23c4a457c619020522ae3aa89f6913b0b14826486f93ee1d2c4fc486d851e34ba373c53110d23a9c394833106c216bc3738e9a90d310f43174671867639fa00ac0150ce11d4600a875080ff005403f4859802a230242ac015124d210600a88d29067005446a40d3802a034a418c01511ed095e00a8256809b00540264017802a005a3dec015117d1d7600a8d248157005405541b3802a06ca0a3c015028d13be00a84ee861b005418640d1802a0342321c015116d18a600a88ae8b1700544364585802a21a22bbc01510b1) (ReplayFast.packedGroup 6 0x37450c490986ba398a04ec55d0c36188445188550139241e27e8f98859722f440642bb85760b2a482c85512111ef624a84dd00ee2f0a075c4271d3a032c07582670f7923fe2e884e2802f14ec00b48f781a21d4228ec51d0a3e27da47ac51f0a3227ba478c0d9153d23b627084dd029e3532475cb21159a297c4fc48e195ae2d2c52f8a0e91bb34442518dd291972bd44f48a5f1579217e1b284fd09361cb442f8ea69187169c2fb475f844223d239dcb09015e27d235cc9970d710ea61d484048d73232c4e1458994be2642227c44f017600aa225c46f08ea26da1f5c9850ed2269a1e4cdb305aa380219ec71904421622093c363005602e409381868473056c38640d381a607260a7814501720faa0e0c61b1d0a1d7a090c6b914b103060ce855d06c605ac29e80c1165e0724093812102aa07041c08f0f0c7a230c3a0862310a907063dc855d0e3203b422788dd067a070439d83c90472112a0e0c8091212254442a86d1103e070412c48dd8e820b4c7578d5691b72ad406d8a2291ab23545648b310cfe2c7246acb89159619dc56148d18a7e1b2c41944c195c2225c26048cf89fa3752465c9c70cfe266215cc3430571207e311861d0205113e40f802a8897122c2258f81089d22c658c80dd15550afe38282bf0e1917be2f485ef0205066e1bf819a9143126c270481f903e21ea443c22504b112365868563091a2bfa31dcae7181e2c6205ec14f0c7502e605c80bc90bf1884353483988e211dc58046b98cfe19dc516448d891a316a31dc1450055034e36380d309c518362448c6281e703b407940218a7e00822cbc1db061e1c1a236c18b0f4e18642bb4195815a4072082c597165211b44f88195020a0e344d587d714ee02b458881a1147a0ddc80e459788da27c40ca8105071a26ac2ac87d714ee02b45888473034228f480e855301b61dd41b588570f120b4c276859688db068c082431f86ca157a0cac105071a26ac582831f032a28f458880db074a2ca42ac88bb1e1e0d3c1b38633116227c21d2c0db0aa6091431a8886832b0c7c4d58b05020a0e340cf89f1032a2ca458883a5088b1d3c59243a58a5202bc2988cad158a0ac43d288191e3e181c3098ea706ca29da0cac19f13e214a4057853111761e641a78a77162206547bc431f95460c7c582885f14790c7e55189ab160a04141c683a5165218dc588855101ba18ec18f8199033e27c21d2c53114ca1e644f8818314ed08d65968584836f161462f40bd817a00aa082c839020a229a0dac60d036e08d20cbc1b5036e232a082c9ab071a11140cb848113e22c443ad851f164a041453b88570d72036c582846d147904161c681050349065e4f88aa3032e29dc36d8b10832f2a8c4f881970fae05b41c180cb1d3a2c1431983a516222b142a380dd06a60662236c0cb1d3a196c4624105965a032c4628e9c804323341c0836702d61c5c810846d07a23bec340868d03be034445086a5020a0a84010826088db0d9c1e8865b09de1a0423648cd965a20cc118846d81a21b1462f4445871a06741b389ab147a15243ad83d11df62c94340868d088a29dc2368aa301a22c443528c5f15be1b142778b0501623aea236c8e5162111163eb861b160a1614588844508da2a8a462c6bf01a119ae31c8b7e821719ac085849e917b188430d8102914f1d4c5944197954627c451e81970fae2c12452c6391291107645e8584871b0e34593417b86a605ea0cbc477032d0e36462838d114e22944d581a303420e0474d8f110c7a16142f8863311922c4456f89f108e614ac1ad8a3d06de091c06d8fef0aa63edc42b8b050f6229dc454877315ee11841f0828f1be10e3645388cd13e22a8c4628755164a232456f836d06b614ac2ac87191356233c582852f1152068457b841d162228f4076838d0c720ffc7f787690aa6407453b87ad0f62028c3c7877310ce0c6c0bc845f08c2044420583e107b62e1c6638cf919ea197c66d89b50be207fc3908f3b010633ea467c52b0c1e11e445a81a1147923360d188c4907300a44d54413882620e2465c76b1071227e2a38b10871b227c50e414982920e32462c8fd1355121638d8484918708841478fa2801b00343db441d88fe11cc59b406f883a0ed2001c06f00051d160378744839f01bc0e7400d80de003241cc06f1071214603788508ed701bc3b5454180de150245ac0af105122c62a98198915b154c06d8198856b148c33f82b4915314bc2418880914f1d2c59448a58eaa2c9244fc0d901b62aba42fc7f9162120a606c80fb0f121e2c72888171d8a2a92411cab90b85204e59f814d01d60a82408c08f1e7d1fe62a984448ef30d94418445b8d1e2ef2222c63901be1da43b78948883b004c24f43a58baa1c5c65d89931942203414b8fd087170e9479343898bb610721c3c84110b213721c2c55d06620cdc1698f3700290d162ae84950a6e1c5c3948ea70d320cc419b80151e6a0b4a037c06f08b61de2124c537035a1ca2037c06f0ef21d4c498406f80de0a2c3fc836b0702092447088f7121d01be037838502e60d140d2406f87123a74356891900de0926222877880df0e143bc851f07160e1c037824887130e243bc47f98b5a23121c4c5450a92151c1c488c4883b10741748073049d1dc636586c102051d360ef8cba8b3314dc39687290666187c30c858b00fe))))) (q (q (q (ReplayFast.packedGroup 6 0x15841c1847101ce01f4051820f019634f44da88870c8924a63ac8ae4922323f458b48f78eb22c5a432c90f0a761d32426c2bb109a05cc3a989b30902243c3a6880d0a76181c49b87d31286291c58c43c987923592426c19d129911c623880dd109a082a3bbc63916311d8e2068e56864314ec190865b01963a742c28d0d20751d36556890e8b270d841c186910b261d323a8c3610ea11d3639580cb03c61d32111c22310f51d460f182ba864f0c9c4ed4217842e244239fc20b10ca24d2392c3830b251be61b98ed8850b1d9c14242818a6a0a0217ac37d0d920c4c0a182f484e3113413883ab12510bee19982fa82a7004c00781528d172c4c61c4681809e0eca2cccfc9157515f668685d90d51142e0af8b3b0e49140e2ea81028623140c285876313010a76199895c824b0a740928edc84930c44081407f8492166430c861f0d0e034403f41e58a760c2c0f28a7912f20dea0f2c36107021a6c0f242a98afa1ddc15442499656166412486990c7e01fa190c65b0abe1a3c0c5833306620c8430c858502061cfc2e6870488db0c4c32d846c802f005c30c861f11ee215434486f8802f14ec53c8b2b002e1a6c31f87508af33c045bf41e58d1215e4068868b1266079413e45798a762104499858a836f0e0432d81b709de0ccc2bc80d11266040a2bcc681064106de2bc863f036d25e630c861f0b15233630f80168ec721043a044cb89961d8c55848a5881a2772154c35305510d661a98b6f0cf60d6242ccb6f1db615f23c9c4e3119e2164753412d81be2292091c123025a00aa33fc6a50d920c4c32187088cfb0c6c7474235901a1a4418c861b046a1c2233ac381119a13ec78787410c7a08d216ec49512f1087e0688f0e839f0d6c33f8a5f110a1f32089c35b0e220a540898675055e19f43c982dd043e073a45bc491116d27fe2a58e9493e315f476d8ec0838f071c01549dd8a963c624ecc3611061275e6598aa486230de40ed83110aee1c1a4e9c52d097926664cc88e6938f14a430980b313b63ae41e149c387660044007880e916b14a445a44e989d21b8a4ddc16b06c60cf24dbc6c70f55267e3ac89f6907320e44f649998f66224c3ed4997863a3de24cac75914f9164e1ae87190d222034596861b0b25262e31f8f5e92af089c4ab42c786860cd4163498792fa276c4b4497f8eb22c2a3b0c7610b5a256a4bcc5371e720d124b6c49b1e9125863a98a7e85cf076c10741eb83b63c5c179813503d60b9a4abc37913b124be3a98ae68fef14fc77d81df12ad12a63a98a4488cb20944ac432788ca32320c7cea31ca2059c206845907721374271848f026a1fdc193818e841b37ac1068cc4891b123449740638a8a12a2001c06300050ae61ae82b88b2f0de42cb495f8b423a1a4adc91515291d864878760925b012c082486d844221b228cc6fd12590dee1bc837a810716bc04144a98a3212a2001c5c7000524461ab891092b3147c2b2483993b629ca225c8390895255e1b0827d0e5925563fc8b1492a71d6c553494f8162291a4a6c75313f1252e3a98b20928f1b6c53d49458eb62c524a1c51b0f161e3440b8849085a13cc2b2493f8eb62c2249bc753161924c64c386371381135e1f384d6925f263c4bc80df138124ae15e8e40924f262c06f89bc924b26f44dd899f12da1bd44ca42538f823e3c12940e18e2e3bec29f80e08ed7331c07a8c2c86ab0d5455980db1441038607088bc819f0354067876a80a705540ac80530179248605e8162923f19ec52d4347892a0d1a48cc6dd05ed0a7e24d829e8423225c1084909912e3adc17b48f389fa13ec4678eb709bd084646185d104210a7e36a829e918708444618208891b23cc06c848c91e7295c06e8a2488031c3c2008407008a2aea468cde509b914462b78da289cf144427348b18466138a42fce01060638da3f2c0dd14991d5e3b8870c8bc321ac77844e78a1e1f941a6448d81b62ada21cc9af12d226744d483878dea26421aac0dd01b2294a165c35506a627da0e4caa90eae2a9a0d6cfcd1161012e02581ad03831d6c4d741ad809602743eb89a50ea626cc2d68f1b01d725c44c287f9134d030620680df1ee902763ac89b08097012c3eb890f122a158c2d6804b01820692025c04b092a027415d89150aba0d94069c537068a1cb430d86210d0e06b41c38950813b012c24a8563063e243c2ae85ad0d8e0a2c40584dd06760cfc2eb8fcb013a040c4798f36813b1a4c2f887048097158c02582bb122a034c7c4809d034a1c64075409d922a3e2415d855d090205ac5328efb0c36027442a88f10eb62c5458489191481034e02582bb0f72245424080d30eb62c5458e8ae315921cec4fa8b6f0f3e1e94728878d181e290482a842681a7217c1b2855d0e3205ac29f8efb03821454310842910aa10e42738155030d012e4ff848101a6243c02583a30d220b2c36585e0809712044ff80d300961d4c58c88eb0a8e3232025c48113fe034c48788d10a7e012c41987531642072427183c70919034e2b185ad1e360694069890881d705b406588a301d524662068f74922b1d6c3ac8b30921f1d4c3ac8b3492131d645548a430b0724842a4858285771d4c3ad8b3284cf242422740eb82da0d740658e9d084e0e0c07586d704ce285465082250bf6096415c82ba8d3b14dc34e48f1921e23c451c490f81b6) (q (ReplayFast.packedGroup 6 0x24b42a28049019606744cf80b909021d64071831b083902e60778049033a267c165892d0a8a027424087590172038e28f876e81730384379851f0092032c3198e9d0d8a03bc4968545013a158c7da8cbb11ee180406e819912fe2e3c051817a809303bc49685450096027407082a30f3611ec240875911ee02e44dd8049021a1ce41868e51108a159441a82ef0fbe0e847c340b988f61d6404e848101c21e6c077892d0096267c28e84270ece19fc494830d06de1722024c36302d608841c086a503ba1b2418982f5090a012427d850701a202e409380e304f2028223dc79b01de027424086f30e3e028c35e836308f61f7c2c1447b8a723dfa077c0ef033a027424085630ec204142a2899508e2267a077c09d01c21e6c2a484810eb203bc494836f08f63c6c0828739061a23dc3d880db0ee613ac3568c5f0c66117c27685c888f71e6c4ca875908f503be3ac809d132a1e6c3dc86a5130223dc08286330cfe036c3ef873f122a17d407747e58fca286a275c36f027a13aa376c0db0a6f03ec60e818c82f72a1c0bd441d8c7a190c20e8708884f1514326412b82ce1bb2070c56312b607040708a651286147c0958105125a109c06684810eb6215c53d412b8382158c4ad80e114ca250c2a284810eb6280c29b879908e229ea070c56312b61af41e88efb0b52208c1c080e1002a0412070c8230702158c4ad86bd1df60704151875b090204ac05188370442092c4c580e0906f2c540e0856312b63bec303883b14f6209480e893f10922192095c56312b60f4433982610222018c0958836904b146c05888249093158c4ad83d11df616a403f89790b2e1a9a411c56312b620ec3ad8823154d209678f8fcf0ee913ae26684eb0b9104ce261844b02650c9e54f89df14c60c9c54e413391ea1c2c2b2884710921e3c3c681330a6a27544a789ea9017261441289708b67187c30c8854882f146c3a9861307862c62111c28b0676088c19886c710161e4c467868d0e590ace1598c12843f21f415a406191ea1d641c0854509861e6c47688f71fce0c642378565108a394439c86a50d92018431e80d1026a3f742f78416804b0e040128ac71fce39dc2d9821e9407147c3268836864f147c1934a01938e284a3b7c64d163d1be64fc851f0a8a3234475412d825a1dbc37c47ed801e1fb21c4c3891d3927263fc8aa0922b1d6457e48378eb62c7220bc8f7122a1e6c20b8759106b15142618afd0776272427684eb099220d441b87730f6a11648118738939315142e4856506de21145728ea31d3e1a94264863312db13d422c48ed8eb22b2a15dc2bb0db51dde31b8776802b3eec31e801490cb0dbc57142818d8e23b4405416f82de0a02091c30b02450aee43282ba8e9b1d3415d40e186c60382351c4790d451d7e15d904e86230cdc188466f82da1d7a111c6c112d90436086866e817702ec11140e182d60382134c2691be50a860a281510541264e6fd8e07094634524c3c15f04c100f618782e6801b00f40d3800d1bb1260623d8a4292df3c8c4ac483986ee0dcc55547678eb22c7a092c14302491bb614a86ed11cd064e14a82ff032511ee58b88e51551105e23d846f15e505be0b88416826704cc53a8a5f14cd04ce4ed87671606046455f4107826605bc083439b873625ba29ac8391601105e29a8515082e0a024aec5db1939255e0658fb50bf6062a49cc6351261227e1878f1686b302cc14a82ff06b10aa614a82a88e17151444f42a985fe0aa2171c66505c51a5681081a4861b2c9c09e8ae4858f04a41af816b052e0de4186893885130a944ce4123852e3bcc09181ef82e2255a0f4c68506320dfc127815505920b1c6e381ef03d207fc14688c50e1507be14482830c7a07bc2c2870a8d0b1a1434a4959930e26924aac635147123361ab9015160d1e862b78571119909d613a87a088e311c44ac49538c1e0f0a34ac69501a2032a4a3c00b193924ce1ef8e268ed71dac6f4430d93920c32488cb0f0c6a2c8247ecd65098a38823b3c3570a3e05e22f6c5ed0be6040a143c7810ece0a1a443ce1b098a354a3b3c2831d063a042eb8766909b1d6c53d483b8eb62902412c0df134d208e4118955127d208e3eb8a7b11ca2c52409c8e5134d177e2ef8a8e8ecb0dbc09e85c88bbf1d642ef47518eca17d426045df81ce158c0d2895320422aa20e4c30b02a21b7417b85df09c503d6478898481cf039c54780f50ea62aaa07ac95301ea1c9437940f592a626140ce89df03922a7428d8a6306ae16b41488105110e151406680f4839307241c786f38eb22aa20e4c751039111c64128f24864315840b68320829315ec41d40e781ce26440a480e70db63a742b1824320661afc47e8acb06ca11c20a4c0e70292264236dc75315990526073819d029119be33782a08b2702bc0568a6a88e315841c1871902da3ed4112881284871d6c564414994ce278c36d8ac081cf11c442680e70262251c0a486970485039e073894702930d7441140e786320524392809d0e4a1f7c03a8593041621243c6835d037a039a2c9c563122111c64268471126503d62b18fc7206a331c61680a301ea1bca238c19d0b2623dc04e875908e1251e02585ad126706744a1875b1265250e3ad89f4926726bc4a38b14910f12045154823870605b40658e9d13261754112882288e327dc36d8a7c81cf) (ReplayFast.packedGroup 6 0x13c64343f186c625aa1d0c9b1071f1d2c4d943858e9e26ca1bfc5b90b7a16fc6d84363815e02c44ea435f8c3e22ba1a2c045192d0d063a383b1008a058a193cde91c62081461c430986120d02191c74f14890c863a58b0c86330f7461e430787d224ca17ac71902190bbe79b842885bb0cc480842cb8eaa2c22163c755148102e605c877715550a0614084fd110109060ed83791ffa09045f142bd9202055443942bb87963b2c2eb87aa853714c447c427d8d2e321a130cde1049e34a403b8d4d1f65092e18b870c84870fc46164241819a04d444f82f106662104338423f88f227ca11bc323046d05361b980d90af23fea090c14d024108d6361859684530ff402283b48157125429887170aae22fc1a282dd0a2a17f41c2885501561eac2eb88e2802f005c58d4217802e2be2105c95b1e2204320f7ce131ec2361a086c10d01cf1d5407341e9844231ac73a41e58a961cdc447889110021dcc4b684c683bf137c6ae84e0825b154c09641dd8f66155427b41c78b42352a0e0c74b148506b638d871d0205064e0c9819a833b14c4419419b87023a6a0c9c8c51e21061e3478879031505ee1e58ecb0ba21c320b5c1610e1d05360a68a290cee28ba0a6c679123d052e3588a10828f24ac33986ef057a390a094c43f1d21049e34581271c620f94709412787d228fa090c12114c1048e147884e8227068c014410d96621d2c59940ef81b6064a073c74f1669038e0ed884a812f005c04b408587aa0212070c017135900a600b80291359035e2d8820e817318dc31a8a9e81430c1c4b8409d86ba0c2c0f78123052e36bc77981c680c71f944b9404b92c6012c4e5402192ee0084511406191e2202a025c0dd139d01261b68112804b236c010c0dd01b2295200bc56300920094487875f002e408436d40178092005c01284a901ce0dfc48787170ac61d7c36d874d0d22203427d84ff06320084596866f0442166c802829b033618a442e814704960282010c025129a012415d8937004202bc28f896112de1e9440c841680430084012c01700920094025806114ca40845134061804a005c0ce879a8097005c2b1895b14ca20ea012c0250096018404e8063071e203430380b90cea29cc53881c3029902e604e804b004a012407380e280c7018c04ec061004a005c02488ed0f3626540b680e701961a144518319208101860258025002e01242b1822b00c2120404e838f019202e44f589cd0162039c06581e904f2183205cc061004a02744068607009601242b182170bbe04340d2409d80c2018e01280170092289c08680e680c3012c00b85630f36267c3b081050902049a025c025002e158c04e804b12e231a44b4838f107a203439285ad02ca26944d4860712fa0324082870b08ea12244d380b316d61d8a012c0170092158c0e0895b048620ec4a1836101ce032c0f1863d0c7e24fc13e80af0e56181c0a68944802f012400b86db0ac61d7c48790211a6900863a989b2802f008424080170312158c04e86950095008601080170312158c34a80610042009400b82ef182a018c78d82c701720412031c0490b06177a010c04911da018400b818901c6008460a4061804a005c04e804b204208d4077402580c6005c1c7809d009201841af853d0252061c051871f0bbe3c6c01282c7020a1f7c05cc765125101860318189002e0e3c04e8049133e147405c8995125a160c2ef802500c102e60318017071e027402480ad0e3e177c78d81270209018e00b8189009223b40db80e3009701244c840178382120400b893f0a36158c4ad8049048607040c48c1502d60f4477d81290d360984025884d049608fc2c185df0702228c7af404b8ac6256c024824307a21a2477d816b127e0d840e0822b0afe1fdc06b81df0bbe08a47dd85c318bd005e2b1895b0092090c1b0853b0e5a1a243d087d7038215244268471128604a413080a30e3e177c00b81e501a2041462f86ad09d61d6c57140498092243c3a980b912c2012c45385451366158c3af831f12961f5c49b847701c227e477d860707a219cc031811104c2028c0bd40e188ca297a05cc049017212a40ce8753009226cc24080b909520a8c4a6851f1e4a215c3c780cd108e038437c81ad0209038602489b30ac61d7c487868f0abe2ce41988aff0296038445340b98092243c3a989b3182a0d9c1e88efb0b52181c05c8937104a2c6205cc0490ac61d7c18d890f0abe252c30c84ef0bd602e4497836f0e1a1ab43658625114d02e62f580b883871124538417b96322c340a6c51b1daa16ec1054133981e2b9a093c54508e103862a2847d0ac902e618985770e19012607080490172049c086c675036e3a7406586bf01a217c4346810d1d56158c244844b1bd1049e07080490172008435e40ef934e25f44b489c7134902e602480e1054603bc05c410d849e056c38740ef81c616b4082903314ca0e0c0658e9d0ac205b438c8fb512ae180c077810d06ca09046e0814c821b1514099832681df032c7da86011d3a1b1465d89570b5a15840b687190a760c84394864b0385038e2b1848111e203b40d2853f01c603bc41986c506361e52077c2911989038e77d83670912122c7de84ef130e1b142f4870c817301240708985134e151c23780b912e229944ab896918d219344d440b98ff223944d287d712f9012604e80e101de))) (q (q (ReplayFast.packedGroup 6 0x156c4b8855913660ddc4d385430c6a26644ce83130512223439b83a10d5a063c384867307e10a260708559022625a41d0878f031e16220f1c6650a0503ae07080eb020a0aa44d2835903c62304144897086b303ac08283d709420d9c1b083f112d10aa6075810505520d9c1b0836512d226444f8897c855303840758105092220c44608383133a1acc4b840eb81c203ac0d18968825b04b44d340eb81c21ee44ce82a90a62128437580eb06b219942d980230d360e1a1acc0e101d61f5c4be8e9d033625c4409898481d703844d283591d3a066c075435981c21ee44ce82a90a621284375866507a2008c753869b06ca26441ac897c87a3199436b80e10e4e22f445d897d03062612154c0e10a62156439481a707a21cb44c8896906620d943a0897d055204143dc85b3133a0d644d242a981c214c4396836512fa1564198874107a225a40d389910e52216415480b3133a25e44d243d78ce619ec33b8991034e26c21eac61f0b621ca21dec9cd015e28da1ddc4fd119e3adc2c340f9815e036c23480f90f121e2c728878f0747265c7db41d98a5a07621cfc8871c190e2e1ea839e812b0f9c04a40818102025218cc46b01290c5e23f809486230f9404a42ef87c6025215fc3e101290aee1ef809485670f7404a429b87b60252145c3d901290a061eb809484fb0ef404a426187d20252125c5e50129090e2a986ec82670914099412b86de04aa11cc3530565002e00583ba8453008415d4175863605d2111c3f304c1042e26a810a83d7169411441a78536025a0d2c33f0621065e4ec8096831f32b404b417f8aa6063a0bbc37903d502260d3819680ef003c1c54063835a1d7202ac5a50d01008602a828b067e0cc478d89b700421574363806300ee02242e689b50c8a3a9c300831b08e9022602a86c70e0a1c340318f1b136e00842be815b044501de02a89b70aba1b1c27e88cf09ba01dc6a685f50471018e02a828b067e3c6c4db855d0d8e14b436f84950bb20bba02ac5ad0349012e23084f308b90086010809680732f0c24a88d0804315743638039057e17d414086c700720afc2fa89b705160cfc2d68f1b119215742318cad090e14bc07685d9083604441d182a30dd60c5c12585eb0e1226d408186730d2e0b045d385f90c023cdc228848f014605540bf84e3112e08cc02a8a8b045605dc010804b011228c2025c0630096148c22980b68113090c0448c9f05aa335a044c2d7063100860768a3300420224121c7fd197d05de121827d016e05dc2928b1e84fb279c4f68ebb12d1090e3cf87a51ca21e341f588f101f5022613e80891946349c65540899ec2090c3db8c91193e1924044427d999e349c66e42438b3e3d843db87bb0c92218407486171c8d00e6145833f06620cec78d89b707461574363827d007214bc454856b0bb2025418b824b0bd60b0c081820108e23cdc12184d302c500e6363828b06760cc401c827d862e092c0ff82c280730a2c198833b007209f43638e8d062e1c342fa8201012a090c6f2816280473a9c011872882df12543de8bc3028a05ba254c6c11141072e18b81ca891310140db84831b4d119649a80948897112c2324481927224c431c898e88fb0d54493897488f71d3c5554445888a2ca2204c5ed0425049e0938409012911de298809688e300043e08e6f08621e121ddc781193a0a0a183c3bb0129085e4d889af0e9226ca0dbc407060e02520a6ca0b0129025e04b80e0812b085c57b814d15fa06dc57f80950516120210bc9a3042e11dc4f4814d15fa14ac1ad8f79015e1e9440c895315e502762cd809c842f053457e8217036e2bfc23888c9090111c656c8af115e6152c10b852f036e2bfc2ac81a11102268c51a8463012a239c1b7813d01b61d0416987b10d5a18cc3b9845f09ea13321ffc49113fd053610b81b715fe236410b81b715fe11dc4f4814d15f611c455e83ff15ea1bd445b8ad90f722bda1ffc2170912085c0db8aff0ab2025416986330fae29bc4d1847713d202b457983ff1d7611ec54d447195e6085c0db8aff0fae29bc4ec838107062a6c4728a34836f1d2c57e81b708e10d1e2ab84950882266c1a341b7842e11f44d1847713d23bb453782bd015a06840db846d146a2b6475d8af288fb085c23e8489834228d223ec9a3031212243d6847d15e5122623884770f1e232c10b8cad0e962bf2242c0af0e5d12063aa8afa88fb091451a447b80fe2b6223bc1a3042d11d638485e10e1911c63a78afa836f068c0d08a350aaa27a42988cad13462af45788af705621a8c0db879f153608547288ad9081f0c4c12041b793d20d4c0a681650a62153c57f871315ea062c77681870c0e123c23781b708c623ec5788a6f134614a472589db10ae08fc207879f01aa03940198e510e8a04e47fe446f89fa34fa1c9c557072511964b3836313c9112e2c9897a87e326a41c8899087df16647dc41b787e20fba0a6c58f029a06dc54d414d8342156404a8a3513460b4c3bc828b0c6629bc0a68104836f06dc24344498766330c1d840e386f2038a091c08f02450ad652f888505690c6616d8c90850b0e040688284834b044c0d24287928e0a1a183c669060e0c6461b44278426174c10443f184560fc44b580ad13f50bd638b82f4883b0ff44894417870a26ba0e1c363038602b44f5414986ba0d940a443fd90e2) (ReplayFast.packedGroup 6 0x385471e828b1c51014e16482b902d100fe22b8a66805b14e401685a50be600a401f81f503f2225c29e8dd0807f16842d185f11b1e04342f885f30a72081c01680530b42168c2d38d850b4a15c42b78db300f608146ac803f0f6e192403885d91f6a03b410680671bb901ee2ac85a10b46169c29c802d1b0a081c2d285f30be215bc2c682a700f630941ce8de510e215ac299816300360a8c16281bb05a61edc2ec864900e101ee01685390b4a17cc2a2403f9ba200fc6e186051bd901c612e80671c423564166839d04220064007828f1916031c806402d805a014c070406b806604fc30240538be2014c3aa89ae80a716842d18d8f136100b610385a70b4a168c2f9848b090e14bc016805300d601ec0388c251bca32dc2b88c29010203c45d98d9d1aea2ec46dd8d3318ba1bdc1ee830309a20b646de407180e2368203dc1f5112e11fa029c05300d708140fc802d1b29014e2f9806b0ade0b34016805300e330a414d8daa80a717cc24585a10b46363c2d284870a5e014c2f88ead00e21524065810c80d700b42d28da103ea374a029c09f01321142016c5f10be600b424585a10b46363c086402d8be616842d182070b4a17c42b8856f00d6043c01680cf00a60f2c61780bf1bf5014e2458d8f0f7202ec03d8109026a014c1278a30819f00b42b782070be217cc087806b091614ec38c84870a5e16942b88573059e1b9411e83dd185e2f5c6fd84d1017f0a6c6ff407b817608f4245810910e2075c243852f07ba01ec05f8a3b01b62c3a05fcd4f02aa264a05dc48b03ae121c297823d07ba01ec1f88cd480f71c640b68e9d07a6093a016c10f00d617cc24585a10b46363c10385390be200b46128de504461ee403d82d51ada32646108d6f0e4203c437b8b470486298203dcae3021228c4029c0db0eaa2baa016c2070be217cc087806b0b42168c2d385a5005a0b242458d8f039a033c37b81a102aa01ec44e805306820fac390846e80a7323c61082d515dd00b62d085f30916121c2f885a30b4a169c1038d8f0e320734035810f0ade230c0eb80bb051e0e040cd8f1104de014c3dc82cf04ba06840898141005a12fc0aa887503a61f1c13d80bf019f3864716829b188502fe37b8304805b122c6c78369090e14bc08282cf039a15c42b9849f017e017c0e987c50f9200b41ee851511aa2ffa016c76d00be07340d4845110f6144c1a682eb00f600ac016814b01e20484067813918a6181462b4121824231ea0a5c76d1822024c2a0814b02720484621414b984606e460d40bf817e1144289834d05d601ec1f58c16817f0f7454583e9169e1452029c56f0ae61b940d0811306d2139c2c3814f05420d340b88bf900a6028c05f83eb169d02fe05f82d102962b0480e8a2682970bfc1f840bf8296036c56e40bb8e3214bc2b8856f0ae60a442ec80bb0f561dec16986e505ba21c408983dd017e041c490410f80d617cc24585a10b46363c24385f10ae20814663810f1f6a00961aa87550049043e2d28205039a16841c0839705060d0c113808b022602340ae8159018600ac7f2810e80d717cc24581cd03ae1684243852f040e169c2d28f7305a6176413c827f041201ac0d0854994120b8422843878b8e0e1a2a3c52d005115167078c3905363882103c5a7040635ec10385a50b4617cc6fb847f1bca350c0af88dd004e344223fc47f1bbd14fe4d8860f059511be53080db168d0e5e23783968a7b30ac14d8ddc8a771eac0cd85d88a7316842d185f30be200a46c78317063226fc18c83170eaa26f2293c681095e09ae2b7826b00320e72291cb030a4a27aa28fc7b9021914763aa89b08a37146c61f42f385d21e04179451b857638a2281c1c114890eae30f83ab07aa1a6444585b489ff0c8c52044578c262afa1e6c4571d960f3227bc9c500ad138671e8e29057e30fa23bcc3f0833385404a8e3c86f330fc1a0ce15053638a2176c3111c290a9e6c28b23007e30c2135c5710756106210bc7b901e600a4298810c81e71b3c0a888ce812f025c29684fd02a213ec27084770ad214bc185834109fe049c28c86cf09be226c27b82170a0603cc44b82a681e706841bc82ed04d60324079450382a20c2c44b81ff113913fe04b8151077513de299809689e717d418b43c18cca0f02275c431095d13761af8d8e8933275c791447f985a0a6c6e944759be2374c1458dde88df0cc4675446b99fe197467744698c32363a230c55101b63b3c122445d91fa38e2203c5f5080d114e14d8c7087e7025463643f1962a036c52043e987d20fae66d8095053633d41198ce087d3397c421856f073a33d415f8ce087cf321c24c89d287cb39bc48d87ed04110f7604d83dc87c70c3c0ed8f3f1186173c2e688b285c7066c1718f1087c3124446943df8c66012a1eec43508310f6e48e802887b3110401443d7805211042ab8d9f00110f462ab8784871f00a42378586870f03a416d86ba86b31d3c58642a99612063c55f409d86f20272144c0e1051226c42ac838e85130aa4070828913520d642ab89ab134e15644d9855b12e218d44cc846d13390d6615489a501c2269c2ac846707420a244d4835901c2269c27d85050d1e3c842af8eed031612e44e98969069e25f43038395022202cc75e8ee686b3149c29489b11e4225a2154c0e10ab2105a144c0e10aae26ac250811312d2)) (q (ReplayFast.packedGroup 6 0x5640b0815d0226068403e83e703d62ea4394870f059210e446a83d10eaa082c56543d195c629047f78b148417092c3aa820b1c150a1604f82a7011e05641368907050a137a014c15900510dfe1f583d105160dfc6ff8d5b1a32218c6d543d19c0635ac68e8e271b6e170443143418cb2380c6b58d1d1c4e293c6db4029893a0a1401442cb98ee1bec63342a7839e023c243420d85962c2a0e7c08f039d07060e2802d041d06a62398a3882e309b40fb82a702aa04c43d18bc281e7081c0b88e70813f09b40af80f304da027c1ec820c813f0704079809f0b4206a41a083d105420d621e8c75516150d0607981c1013e16840d48341082e0a8428e434181e6070404f85a103520f441a084058eaa2c5a1e8c60703820e8c089809f0b420e943fc89f9002a277a1d1c485102a207472887a9074506a658489af162a0e943fc8b33154e0a840d4409f883a0704079809f02260f44534807d0809107620e89a508e62c0220ec47908ce269a202cb09135e27d407c8b1487a309b407983d9041a070404f8127036e16ac1db83b9068a04d426d8147161226bc3988b14838307040d08a4501e6068415082c7858e290a1a1c26d02bd0a161368eb71ec5083617d8c808383068413682fb038103ce0d0826d05f6008428180f3004209b417d8b3501e6083413682fb044a081c1428b0a81e71d2c1368225040e03cc1a1820d0042044c3e98ae71d762c621a1c02104da0bec14fc1a10a050a161d28b16841b008413682fb0741082e57282ff166107de24a83d0839f056413688f30449027e136809f02bf081c112409f863609b417d809e81ef055c07088fe813f0c540b081f7024e16ac6a5820b034205840fb81270b56057c759829f076e358c30a8d4b0226027c07b89a50d7224940e784670c7238ea07bc02511aa314467880f7183107de288815b02be05840d081130b42071c313830f062a080c0fb85811d660a7c1a186e1050a03b43b589a5124a073c233820c839f26244b28983039e26321fece3f1c6a0acc71543eb9c7e0a2c715410f821e383c70682b31c25043e0878e21051638c2087c28105de389a014c10f005101c6038802887d33aa401442e385c600a21f3cc9500510f4e234802887a335a401443cb87a200a21ddc3e700510e5e24480288727359c014436993a600a21aacee9005109461288028869b11240144347883a00a21a1c3930051096e12d8028845308a401442bd857a00a21a0c4d9005102ae055802886171fbc01442fb917200a20c9c193005106760ce80288337066c01442f18ef200a2175c7ab00510b96460802885c322ec01442dd8dce00a216ac88100510b4e6c7802885a33a6c01442c59e2200a2160c8c900510ae636f8028855b20c401442a790e200a2150c58f00510a7e643802885073324014427f9efa00a213cceeb00510936126802884df1d0c014411d823a00a2136c5570051093e2ac8028847b156c01441a1834200a2113c483005108962b58028844715a401442178ace00a2108c533005108262988028840f14bc01440959ba6025461641d98702033a0ebc5910051073621884b2839315bc1da40b3816625a20dcc26d1a0106a600a810c834701b46bc414d880a05320cfc0290a12096a0abc02d0bed00561c0801482a30b240ab889c82971b0c383413f985a0aec6ef41218d3e078a039c07305c1005e587801713520d9429887d71d4e2c0c303813f14761e64590814b13de121440e87a905620484561414b802e1f5c09f819f147504fe581801706ca04fc59088bb139104fe4d483a5160504e609c813e8243063c090413f935228ec1bb8017034627bc056901d161d04e60d0801682431d3c58e410f893a161a04fc7510a3d025e04f81210916048404b84c102a2155c48e8c9507fa21c444b8eb7021e326c238813908620bd41e84139912e21c41fe8ddb041d027e0a884c1012e0484245809f02c2242409c409f827e04842b48113012e13040a8814b013e06a43dc8139073a1b7417d8ee9021904e63dc829f09c61b7409c41a985ca3fe204fc55702a2058c0d481b90b0e0534286850f013d06e644b8919073906a60a88121098209b407084e282971ee404b84c1029504fe08987b9012e130409f801b0297069c086413f82a20c3c0b14139890e137408641218052155c10b856a81c300b47434097805213040a88557012e0384296844117863b4c36a86dd112e0e74007810f02c604c414e8121055a20b410741219d4e0d7c243410f892a155c0a88bc30a5a0c2c285815f068e0762070c30f012e13040a8816303462e9c070814d112e0bdc36e839d00360b0410740e181c2043c4af84e2821f168c2e885f681c3155c070889704660bdc00d8ea90a3103862d184e309be1b5428c84fd0045025e26081510776058448484e3192a1b5404b80e10cda257c01140e1812e05440b0890909c61b7436a8c9507761304070835f1d4e008c19983310b5e0bc4084c1f308e903860a885570776121c2b5409782a205844848c95098218c40a8830b1212138c36a80970392155c2b584c1090e03841af8ea881c3226c0864081819e00b41c08e8701021cf2067c02d1245031e1b18a85015a27f205fc2250aee357a05dc2cd12a2231a04fc345020d02661838e26810317342ec85f680f710c402784af123501c62978d4680cf) (ReplayFast.packedGroup 6 0x25c202cc1c3134a02cc4be405798e631c415d8c10809f07b4639404d80aa108a022c26d03bd00de19882d080330064036800d1009006600c802b862e0c644d3401982b20e3c082845d0032173c71885d50ca60ff200cc04d020a117410382d502ba044c0b080370056015400c402b808a07ac01583b48033013410382d5020a1174374815d0226058401b81a1008a09c40928f850032022c22740199f0a33b40c58e330742140c06d8018806f0134103810508ba0b54022882f088e16ac15b804f00aa0d7c3748103006e04942ff887b094d00de1678d1b009a111c6398037008a20bc0cf8437040e068416a807d0dd6033403480ed1d16038c0fe8d8500ae12b442f40578a2a150c1d0850301fa3b943c583770f1e27e459a8f9514fd015624b866506d1013e1038809103e06cc44a404d808a1f2c6a083b30d2605aa015ce8100560ff201acb19003b1d2c58b4019962e1844539401185220252007c2090cd900260048011001e0aec719400f801e002428d8e2280230024007851b1875002600784e1001e0de4004801111d22fe41118217022600640ab80e105d6105c0868ea705a605240e140198b4a10c40ab80810af60c4401140119cbe31e2004ce5f18f2002437e8bf90b4a173c0d6821700321c040078e29044630fc3758163034200441d7810b1cc10046702805d1c8a00bc00e8d8900d60c0c07882cf002233da00ec1ff1be5004613983ba801330fc00782171c5200d468f8e5f18f2391c37580110f8200246c482b9020a13146b6815b1c0a0aac4298113009a36e40fa82548023088c5fd8e291c8e2fe420d84310a2a004415c84b3020a1c24262815b1ad9004601a8d1f1cbe31e40178e470dd639bc48d8d8900220074082802109c6336467b809301e2013c70282ab00ae017c3be8db90f0602d40fa8268809f1c0c16983a0803b246c00980111cde362472f8c791c52391c26184c5093e35b43338cd91c8a1c2467b82030b3a03c4134801c806b2fec5fc8034809b0e6c49d844a806b085c00cc07b00a9003e026839508ee309413685d1059a3794119804d072a00640278223001e055c243812908a1003e02680190ba20b345fd8233184a09b40278223187e309413684c31bca08cc44b85d117f200d46dc8d6d1be607fc6c48157090e167c3758129001e0f2c2688e4701d20e1c3e286610eda39140dd82a30bc1013e02c8225009e403202cc39505da30fa027c211040e250200cc233009a0e5400c8211040e088c4d28941083d00661198c2504da17446f2804d072a055c1148225090e04a422883a1001f003c00c8efb0fae030a026c04f1c7a072402c804f009a2fe46128233001e246c1e5843107b107260278e1d0ba237946aa8c250986225c6d28059040e01345fc81570dd604a42688e4705b603a41c387c70cc209ec70f8703060a37f2094c26d095210542f8810280b3013c026812917f2016417684871c21016648b826d00b20d34008800f073a203c2b783af09660d1a026cc0517d216940264129809e30d462385a50ba204a47b583b28253081c2d28b5d17f23094119826d001e0ed41e584310449013e61f804f072501662938746809f0984719804f00f236e460f8ecb122e231c6b68e47087e33dc07484f718f1013e1308e3317f62fe4136804f0a8e125428a843104d6270a027c90d112e36e40948c7904da130c5fd8bf9040e10c428a84d109a6391c6b682db01d21f1c3e4879d0efe016402b8d1f19ee013c0e482cc8727178c20c437f8b9a17ec08182af0c810d062e685a11976040415b413f827e37a2140cc7318da0a0463842ef9be20bbc6e943238b9a055a190c58505d50c4638b84b30e510b263078b0c828f38ac0a38e168103020408642af85d6066c68642a784123a9a142cb190e9e2c52131cdf1185a0afc6ef420b852211d207bc0f71bfd025604a8df083db31b41778c7683b3073c1ec8916839f00241d787cb076215bc7b581b6821315140848c33050230da0a3c29b188104262a282bb06223832080c24f0326076207bce03051637ea05ec26d017a135407940919b6e38fc1318cf480bf017c693406791de356a032c425134900ae54186550ca238f2014c0c30192026c1c9402786422c2a006c15902c20574261808d0116023c15381cf005200ac0488147004e03dc032800d00ce3462006c00d1bfe356c71381090f7e36aa032c20b1a2d009e27184c300421b2c01380651a32345c033c28b1a390196105810906fe0d0415b8066801b0a2c7018d6b02020194527800d1b6e07b46c3420b9bf6354c7068a4f02123682013c02109c607dc261802d040a08040fc86fd0ee20f4c1648d11004e082c6d08d53149e3832013ce071afe353c4c980268417082c7168d6f149e36ea105c2af09462b420a3c08b011a023c0e78285005200ac153846302ba07dc103809702b2058408981a100fa0fd41e78eb7073a225c38682eb0af615bc10580230886051c35383f505d60f3c386846300fa105c19181fd03e21e1c5714323884221ec06680fd0f1239441e883230e9e18ea1e8c4ff02662f8c5a441478e1a069c0a3856d066a21ec066841701fa1e243c58e510f1e23845f184fe84170fd475b82eb079e1c3408641cf811e022c0468159039e3adc1ce83db0391073e045808d011e073c153826d085e11c41fd8207012e)))) (q (q (q (ReplayFast.packedGroup 6 0x1bc437d82fd004612542a387190dd60684055851d004a3904721802d097604c4045804c805b1b5c375802517ea00340d084950a8e09b425b81af0b5e058c79b801503ce0242012c0ab07b205c41fc80b2804700c40038023002a00b417e86eb0df61bdc00380310de2010c3688023004a14740d0826d1e1e18f438c8e4109260134103841d044638c2026cbf504da08940068c3d029a134403983dd01fe03c41654025802a1ee4104866d001a39042d8821304ea083a011c00700621bac37d86f10dee010c36880250342082437580ed009a33d4336811f0046186c1488cc6809b23c407589a8804b00c400386eb05fa147402680bd034202cc012404d8df61bdc37586f1000e00c402182fd0a3a1bac0268519149615c47da802581da009407f404d9c8201340658064809b071c0d08108808709b439e8e431c92168c02182af0d41010e1bf8036806300c4003826d0dd60bf43a780e715ce082417f8225022606845668463001a0e144fc84ff0d3a069c1f48b210b521a24303852500862aac0268a7f015a3aec142404d8c360a3c0de8409084d010e06c88b510ae017a018c74f000e09b437580e70412089408980970342089c1c289f909fe0d6414280690746181c2db4007800e00c407386eb0e9e111457382ff03422b3427f883d054a2c82018c0070e9e2ca437581a109fe153c08989f9070a039c37b86f10df60bf402882a307222c84018804308f612d43518b0d0fae0a443bb8df480871d3c08989f90dd6076c0268e410d0e010c766828f1c7e29fc32b864f015a38c471e8f5b0595010e0ed804310220d9411085170fae21b41298e9901990136652804d06aa055414e4031822627e41678e4300f22aac44f81db02aa05646de8d21188a016c0e982ab00621f246c5877f03fe02141f1407984ba1a8c6fc8b0d0fae0a42028c0070e9e2ca437581a109fe153c08989f9070a0b3c07386fb05fa2b3418082971f1a069c3f48b210d121924292805106f611ec351849900bf2c343eb8a7e80a3343c65280510bb636dc5be8e26800f001c12787190dee1bc437d86eb05fa044c02f819b1e1e0e0431e82e314a217547208bff036202cc128841d00f206046a580050d56391470c842518f6032411d8df680bf093c02f81210e7a00dc72185a106fd04860d086eb1fa2294408f8e410cca078c37285dd012303b407f809101e9047e10485cf03561914137405f823e068402f411f849e1c643758e4317ea39047e88a510a0219940f185470dca38fc11285db023e089c0e680cc823f189c3278e3c80bf093c37580b304a2047c39e81c71c8e14fc076802500bd047e12886eb1fa229442e781030c4e1994084406581da009467d4007849e1bdc37d86eb04fe1b643bd81a1000e047c0328121169a3902090c0e10f46094465d810981da391467d80250a7d0196089824f0ef609fc36c824d05420a446f880191bee0384355810904a2374c6f980ed0192319481a8064823f093c3bd827f0da6034437b86fb05fa00b472085af0b620b9c0d18120800f093c3bd827f0da60df416786f70df61bac17e8197052e001c08f80d11de6172c0168e4109260534090c08f0199047e08f822b05460bf418087eb0eda06f40b48519092607ba08fc2911be214646fb4007849e1dec13f82fd094204c409082a3059e1bec375830906020a443f587f1003237c468887970efe30b40708031010a001c08f41218da618f406881db024207140a881c082a71c5c434862f05a6050621881408293056c271414190d616bc28a84b300dd04be71f8f4f19e9042e5fa8bed057e2d5a084c5fb028103de4b48119132103360a6816101ee05740a68475019a34747138e130212361c6ec87b70c9207cc6db883f02b235aa084c1fd029903360a68475021203340858d8310b61edc09781591ab504be324814d19c607cc6d5410b829a07f423a40cd85160424082814d08ea07f40f980cd078a3682084cd1705163462066c28b0b7a09f46c08da10b8a34b205ec227068502a6622829b1c5d009e2018108800b0014013820d134a093c160802104b604140548317039e08a4710810f02120c1c0b0815903f20f2457440a98bea093c12d802106362ce438686c507dd00160028081834228da002c113041a009c58589eb0a560d6c1608adb004204144d284630a9e239c09e836f18de1eb4088878f016e02a424385f51602036c56d88e70f621dcc3d6887f0f6a0dbc2a7818912060c6c047900b02c61c34339815305d21ab4391814d0c9e182c3048da9019a117c0258abf000a021427a83bf052a1df4331885080f30b4c178862a8033023c097846302160bbc00c800d02c237c41598ddf05f201e40ac81f10f0e02f404041418b52078a097c08f0253042c6f48df1021600345c5847507f619646f9410b821600ee04784c307ee05840ae81591a22078407086fd04021bac0fc8d7b1b8a099401d83031bce00ec15583030f86365a085c00d020903f616983e9078103a6199833b0559020618b89a080f70204097826d00f5038e4ce813d12e103362399030818711e405789b9168902f60b082f6816b13c40a08f0701e502ce070832305d5024e2e8815681171604503408184da07dc1d6807b817a05ba035c12703b206da034cb1914fe27e44e38b0c806f082401b8ea680bf220c67e405d8342) (ReplayFast.packedGroup 6 0xa445e48e61027d037e07085f10b9e0b0418d819305220f9423f40cf8006081c0668bbd0216050204cc5f10c3a0d04190406b8dfa0382031c003040e157c0c5868f0cb60bec19b8619177a0c6c21987a70b9e018a028c099082e000c06789ab00a202644d9820704a2089418d89a708c618d418381a1022601ac4b483a108da063c4d48991072207943399042819f02f404b8050813301443dc800313560144160837d135e269c12880898006092c06783cd0131014602e899d011226cc0738463044e014401089af01be26a4075851c81bf02ac28e4051934e154c1b789ab027a3e6c18387b10f5e1dcc400805f00a20b140cd86330d5a037a073c00302bd022607389a70c6a26743998089135206844b88999020a0af41d04089934e18d40d0897102ce15441b887330e26044c4b485250742063c3eb899101ee25f414a8a5f06a61e7c72888890fe63ff439b821b043204ec09b86b505b21adc044823881df000c12840e78e66105a06fc319060e25b4267404982ca0122038c30f00e1022e045879280a3062402840dd8bc6043a029c1bd00a502ee74c80ba816f0ddc46b409d8a8e0eaa048c20907a9022e1048840810f0824118408184121e6203cc643058901de10485b680e7081c2284049822e0122038c209048101ae4b883771365015e413879113da27d43aa874f13ee27e402b806b13be0b841b2881b13a901ae41387dd0f6a20843e7806b13aa0d8c309866b063a3bfa035c209049a1e644f38c0f1399015e4f680db03422732018c0030a1e07540d640178d96176c0664003847a093c00b800309fd007e18f8a3a803b0594248801f16dd000e00b826d022608f44e6824f0a06063c513835302ca29143898a39051204140018a370a5210344e38f7914261e7c18f89dd1475000e11e8017049e291451c863504da044c4e682890352140c08280030a4a015c51d877308da22443ed8a3080070a2400b826d022608f44e6824f0a061f5c50980ad02ca007451c80dd148a18d4389818f144e23c40828543160e1e7c3d288891d3e1f443ed81b5146211b451d849113ba104422a81db006201ac2648575098e000c6d54057802e09b4082823d0a861414276852508b228ec183868f1e0500761448017047a093c00e89551489007611e8017049e140c0c78017022608f42a18a39035227345138353033228dc3eb8e7b1425005e144801d049e005c323823d01da23c405c821719de13cc235401d849e105c12780170c8e08f4076801d00e6020200ec01d002e1d3c553401d803a08f412780171072150c24681910f621dcc02b89c1090225241d087d71349015e00b824f047a191c0768078803b08f41278017091a191c07682911996085c32b8cc4802f0a241278017003a2c62018c08f00610076089824f002e150c06d847313f2007453f80ad06ae1f5200ec113049e005c4fc84fb003a2c341d186070c1e16dc59a401d844211cc06d826d049e005c08287d7021a2cd402b801d1f4a04cc1b58313042e0a3c0ed82871bba048c183401d84da044c12789f90a560d6c08285050f5a1ec43c7887f0ee632bc4758111003a0da423286732089015e12780170fae2cd4110811313f2142404e81330f5a1e3c05b80a3204900c6136850709f6089c03b811502e9005e00b8288803b089c46f401780e2020400e80170316021c5874017822601c44f68081003a005c53980ad09f614140438b0f0d1e12f425c815d0116061c5de843d0062334402b408b8d1e2ce2043c26d022601c44f68081003a005c539818f1582041427d8f7b042a1e7c56e8e51081d005e0c78ac104da044c4f68105063e09e400b80858ce60e42040c24f050901c604083771f6e1ecc44987b10ee6036c2a186350e6e0564038408186ee3edc3d988930f621dcc06d826d020a150c31a84730e6e012c10b86ad07721172038c6ad0a86139410b826d020a08f412784730096016c1dc8ced036e117471a8e6d1bc621dc038407995562c64039c217151901ae1368065863605ea012c0250299016e002805b05422c34032874f16110196002805b034228dc1508b0d134a044c4f5818f157e1074580863501b6091423087ad09da1e3c42b8a5f14e20c7c581405b890e2c0403281050a96016a032cb0108c62694089800513d6068451b80db00ca02ac01087b91606148c5848adb0dea215c55f8a71034e0fa40cb83150d12186c7b985ed01fd0196586837706b22c2431a89a503420c6c2fa870d146e1ab40ee824480b72c0402d8b0d0c6a01ac0328ada80d72664040406596022c3431a89a503420c3c51b8377048a0d643d98b09112617d4624405b9602023c002824f00ca016c0a6807315b60b04126877b04fe01ac04383a701f901ce00281a1146e044c4f580731606085415282a880e700140d08a3711ce1ebc3f3883d157e24f422d8b0880b7269400281a1146e036c104866d0bea2c240358adb099603bc02d8b0280d700140d08a37049e09343bd827f0b1629c431e88e5153901964d28b01000a068451b80db01d2130c23183b90f02017c56d82e506fa0c3c179829c80bf239c09e87b10f5e3dc43b9880109ea012c26786330d5a0baa02dc83d157d014606f80f48087010c590404d890e01aa021c74b163d00c61eb8c24805b093c3bd402589a2172a011c6eb0509001e01880070dee)) (q (ReplayFast.packedGroup 6 0x1e7c44490370cf900e60088105004200e4028811300d1014600881050056062c243804b80ee186c0ce8b2d010e012a01cc0110056062c24381050062126c01c80770c360674596804b8bde0f1c36581490ead00e6018848f002200ac0c58463020a0af40c781a100b615443898151081a289c51d8a130a4202c41a88e4b065a0c94195839880630044015818b090e041402d8151006206740d08a13138e0472018c3c7024500ae008802b040e0204231810501de025c18d80210342140c089886f00f2036c09987b10f661dcc44980310e9618d41bb80b7009602d435683b914fa1c24271870d0072045c2d18155029e051435481bd1cd617ac21080ed103e099a018c011020a00840d08503005603bc04b807902661eb443f878f06360034089886f166a0d6c2958caf01ee044453f81630062002439186230c3a19cc3b887088063004408280ef012e0084573836f02661ec43b987ad1056154c06d82070102118c0d0864f0e42012c22f81a307720a6c27a8051094a17c4590803100f501e60088105004200d2015c011020a00840d08503022621bc00280350332054403c40118022044c4fa4011802200ac1c640518c9e1964028402b813e02f408687b901a6193c32c81a1162a0434059802b15c60b1c0c0812f821e1ec43b9805180960ee4097805081a72c54086809f017a02cc10387b9001a06840408009058e10f443280b5029a29ec311861d0851027e0028b310c1e0d6c07d8b14802304140d0801081172c5458489c714f50046008808b09fe0a1406d8553035e1074089815f02ad022e00880e9036201dc1b2861b0c42034c1aa82e1120a10a44da86451a1a3ca4006809f011601340a683970506056c16141b18f720044089805901fe21940848b1481ff294c5248a17138e2742008c7d70362290458a87b910ca02f401580db034603fc03e87b10ee602cc01587d70412020404e82dd0022053416283b907bd06c627f81af050a0424089804913e906be1bb8b3283570d5c05680b5046e04da0bac35702e906a6082850311ce06a47fe8ae6835306a4281413994ea04e459041959e0e06520d4c105027a0c343a58ae6815302a470d41a79822114c6364195844602aa00bc31b002e1c32093c0270466049a07dc0fb1d7205ea02bc1d700621dc420a80aa8017015c00540b5832a002a001c0030169068e818800a8187030c00541538006054a079c00301e5067e00184ea83330e8c0054191877a002a0c5c00305f5031e063800a830f119400540f981f2002a0c0c3f1001505fe24c800a82fb000c2544039800600e20bdc485001505d611f800a82e3000c12d416f86ea002a0b5c243001504ce099800a82d314dc00541078006041a0afc73b0015055e371800a82a30e940054141915a002a09fc6a3001504ee158800a826f1dd40054131848e002a041c003010504b6122800a8257000c259412380060752090c0030fc1047e81a800a822f000c3664115948e002a087cc0f0015042680e800a81ff3edc00540fb9ef2002a07bcf95001503c60018b6c81d7000c79b40e38006192a052c0a50015035606a800a815b02b400540db81b6002a058c0b1001502be057800a81b303ec00540c181e2002a055c0030a29028642b800a810b11cc00540818006089203cc2c9166901d60058aa700ea03641b984e880eb002c4148aa680bb344c00540518032098a024c00b015a29ea005c05d022606240058733074201444d28969009226ac03a897d12b2060c3cf89851ca201c4050407580161ccc20b83a1031e264418f8279010a26a2024c00300a226944b48529001615541bb8733082e0e840c7899105f6118c15e89a914be1e7c44489a70c6a40dc0bf400b801626cc4d7851d01d626a402480ab0209012602489a712d201d404080f712f901d64b4897101d626a441e899100a226944e382df12fa09344ce404981d626a441e899114ca0c2c4b8837d05be2672005c9b30092044c0054049800603fc02889a505f619d40ce808108c6269c4c286c5018225c2005c96900a226944d8860f009226a400582b51321002e0058985004226ac1608051134a01d44b880e3025901d602482c1133a002c4c2836d12d226c41ad8051134a183c38880ff0042032c03a80031d3a1754319838302da26ac4d48491130a01444d2852902ca1c6420e89a71f6a32ec650840d0a9613e41ff860105261fec12f8299044636d2024c003001626144d88969004226ac160805104b601244c884870bea072a024c99d06da0d6c3888051134a06844b880e30142153c0958c6f0f5a1ebc10e887f0fce01243e6400b800601444d289b10c1e25a407f802113560e0416281930442269c2f881090146043c0f4800b06ba264408a89a904b601e424383a71926053208ac7110a520594452821e821f0a3c07f4109804226ac4d3854b00a22694206841d06b6183c388852902ca0f0c725881d091e12443d489a902fa01e4088836881ff25f4089896901ef01444d289c7134d03d6300864081a7000c1b2849501a5038607a80f7184a03841918c5f01cd02760018207034a0a8404e843d08620c4204ec09d015603d204ec09d015603dc612810101cd03de001814d00220e041e640f59716033406fc205003101be61280df055e01bc0cd80e7852211fa037c0030e32081c2d2810100de) (ReplayFast.packedGroup 6 0x40028013006a005c1ad860f01f5005e0098001000a00d459a8151053d004e0098011098600642e5806d0f02005c2fa801b03262ce437f80d68037004c00884c3071201840098011098600642e5806d12ba1e0400b85f5000210746768cf5196e305c1f684d719b5006633e80168027005c2fa81fb0026064c00b85af1671004e089801302e2005c2fa87190002023c1d4814d00323d54062809b02562ce200cc0170bea0684047814d01da004c2a38001023e0a4418f8b3900c212b46708b8719ea305c6278121005e179c67b4013802e17d438c80010022130c00c801b029a00840b680cb1d3a3ed42ec8601076e004c0ca40218032005c2fa801b029a0a0c076806119c233d46538595182d006e04780168033005c2fa80010802058420340178002107400884c3090e01940b881cf004e037403e83268003000400b82070022130c07780650636020400c803500860c1c5f78bed00360684281802107c2036c7158ce10c9e194c31a88991c52389c6ef8ae7086607d413b814b093e02aa010c01700323a0c74086330022130c0778065006a0c1c000801b17da152c103831b0a06036c670818711323d3c413849f0f6a03ac099857702ed006e32380b91c55006607780190582004426180650326066c16285f1177a06fc066401983420b0400884c301de0194076806100320c1c670401980c203b400082070102118c077831b00222c3c56e8a39153e12442a783e106de04f40b784cd198e335415f82d719ea07d465b4001802e081c04084630022130c07780650636106c08981a1000217c400d87090d5a006416081010b0a01842fc8021162e2b7448589ed14722a7c388852b02ca153c1b7813d11ce05bc0bf816918de1eb43d887af00fa29cc05180a502221f643f3809900a60da43f180091582123c0e887210c160a543fa87150825008603080ed00220c1c2a58ce90056017c5218021143100ae5728a9100431c8431c8ce50bf6339a00cc017040e0684281803501b600442a7811310de0004077831b0be2006c38485cf0d5a020423184c300422cd429580a114fe0d6c00c81871042209c3c787b502f23e940d4818d022220e4092823503b621b405f8135051e207c14e827304ad006610380ef0636006c38486ad002e068428180350042044c437808108c6036c59a852b014229fc00884c300ca00042f885cf035a18cc05c8809051e040c00c8bc908fe067c02a40218c6a04b472780b68037000408980170022130c07780650d0601ac010802b015217ac0d98415003601cc0d385fb103e0bac0a3886f0e6a02b453f401b805603bc18d8011040e130c032800100d617c400d80210bd606cc20a803902c604d40d0808108c6028c01882eb03360b44319836b00c2004406c87891ca23a8c7cd8187147100e6258815501560e7c5ab829b17d900c6015831b02c6081c09a80170342140c051808108c605ac01a402b81be0002010c017000203bc2f8801b00d61a5c1038081086210f442184b7095a020c079833706922f240ff8259040a005c089833f05a221bc10381a10022130c07780650636058c5ab8e6d00420c1c53980ad01e100865c280c116cd006e2f581ac8003004426180ef00ca2ef406686930d2e12b4103808101de00442618065019a210c0778207010200442618065019a10f42188bbd002e03c4000808317f219645fa40018022130c077806506720d2c0008bef100e2fec12c8307045e29ca00bc1a100c61f5c07780110986081c00b815901021c5c03280cf00de196c2f584ef06620cd419b815301ce11fc0fa801b028608d4124849f01d610ea00dc31b040e0044261811b051a364407a80e30e11005e031865b0022130c07780650636005c0b1808d076a0334102803a802f004426180ef00ca1f5c0898063031e1c5c18d82070102057406785eb09de0ccc19b818502a6069c0738ad508fe07d401f83071bfe019c4f380ad14d9004600d8113002200c4077831b0056196c08282bd031e1c5c10480168037004401880ef020a025c015800d03421f5c01082bd0272044c18d865b0316118c0c7820902c604d40a780390466045c00d85eb09de0d7c1a78009008a04644f689f913aa27344f3871306ee3ff40b3816b052a1ecc116832e808b2b044f18a2714ce02b40b5403981de0c6c38684db021600e200dc011020a00ac006803101de0c6c0b1814f0466045c00d80090bd60d7a00dc011020a00ac006803101de0c6c0b1814f046604d40d087d700420af409c81130cb6062c231818f0412181c15382d3069e0cdc339806b00ae06e4247801b014601cc1ca891b0506358c01f804513aa273411780db18fd011629281791db612aa01fc9ed015a29ca00dc01b02d62b042ba89ec8037289c2ba811c802f006c0aa817d008a14340838345008e01cc30c835f0ee222c400b403989b6135402b4031802200ac08282bd031e008401c86071df601dc02c8069007e1c4c02d861314e6275453a8551006210340b28b6f0a4a123c6b9403982260044082802b0316121c01c802100960af4488865308c6063c38b82090192016403486350e6a2b0458089ed0a6a148408c80c30f4a01f440c85f5085a10ac5b88c7d08160e54268814c80730044015818b090e041402581a1002200e4015810500422c640c5848714720ddc2aa81130a6a))) (q (q (ReplayFast.packedGroup 5 0x4e002800102260054104874f13f2001c06d8081021e1ec43b9801313d61f5c11389d5049602cc47289df058a33d47558df08027001c06d85530ff2252400989de800f001c08989ec802b22ac000401186ce0d944ea4007800205cc00a8017000e008c00880ef018e107402d8a730a6a14a40ba861301ca006c3d280a1119a00cc1b0826f0fa2206443380d506522b04319842b036a029c32f838b10061aba00ac01702e6005400e848700322a2c21a843f00020014243820705ea008c00880b301c2069401b800d0049006600e8015002e05cc01f8001000a121c00f802300320042010c09d05b9007e0008005001a30440118011016600dc04e8c7701fa0fca00ec015002e05cc00e801f089a2a2c0148041024d007e06480c7000a0a04049804e803b02041038547039d005600b8001003a0204243843d0022186430f8023000a02cc0708429002a082a00ec207041218b200dc2e100362c0200bc001002e016c011801105e201dc1c086070037017454f40178fae00462028000800b1bac000c1130002005c08689f5003606841638011000a00740a081310c6600b4432401d8226000400b89f506b62cc2008c2070022118c04040118036005c00081a1058e036c08980110a9627d408680ef060e017c571802d04fe1b4c31981871042209c187878f0f6a1da40c68b31154e04d407b80d103b629ec14e87fe8037000458a40178002068400b8a5309fe02140d280e900361f5c03b8365067a2924303801c803700040d0801709fe044c1048011098603fc07780810033027416e80e0802f000458a801b00320d4c00b8019004e008400f40278002022c00c402181b60064000808514f6239405a80a1154e2194292807f1639006e00c800100361f5c0d0802114a613fc5168a17010a20f41b08a3b05c2149423e80a08043006c3eb80010022153c010802715122b3c41e836116860b84292817f1565009e000801b0fae29ec00081ab0c0e0fa4564402180361f5c00fc001035e0a140248108803700040d0801b07d2181c00f828509fe00640cc8b08803f0fa43038361083a00040d082e1161200760008113003a28144e887f913c1007600080af00ea290200dc00115910066089800113e9005e00087d700ee007458440138c660b12000c1130002004c00d8b0d002e063c566801900d227e403b8353003b181c07d401b8342006400b818f0002016c00d8151144d006e38980110032152c00b80010226016c0a889cd0322271c00e801f1425006600b818f002600040088b0116322b042a681a11472044c4f6813b027e1e7c54f8e5111ce01c456e40178026005c089886e802f) (ReplayFast.packedGroup 3 0x13fc001c001000a001c042800301b6154c3a7800d00b603bc004810d0fae29fc05681ab014204dc3278e78801b000c00380af0332193c0a0831d021100260028003000e02cc004805b009a01f407c4009800a000400380b30496036c004800b1ee633d2004c001000a081c04080070166092c3aa808501b606243dc800d001e10f4004864f002204bc5724011800a1f5c010400f800a001c05980db029a02ec67a400b800a0004044810480070004003874f022600544fc801313ce0b9401680110c66002c4f5800311ca277a001c27f0da600b43dc871701a2003c03f8091000600f2005c005000e036c2a9800b1291)) (q (ReplayFast.packedGroup 2 0x27343eb819701de289c04e800b14761ee437a8a30801b0014001800700120e0408989cd146e28e416382f1140100260028003001228dc08981911432273451c82c7022a060c3c58a13102e01dc303817a80130014003800905421f5c0778463052202cc00881290129001e00280068013001400182c6800f) (ReplayFast.packedGroup 0 0x6840018005058e00040018a39001a001c00483810226))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27034 : (runProg 6 (evenMask 217) (s27034,get4 s27034 0) p27034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h24 h32 h44 h56 h64 h72 h76 h80 h84 h96 h103 h108 h120
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27034 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1031 84),Z5162,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1865 u108 108),(R (R Z6644 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2719 113),(R (R Z7705 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z154,Z3875,Z154,Z154⟩,⟨Z1193,Z5464,Z1193,Z1193⟩,⟨(R u56 Z2050 56),Z7040,(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z2973⟩,⟨⟨(R u1 Z408 1),(R (R Z4516 u32 32) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R Z1434 u12 12) u20 20) u32 32),(R (R (R Z5717 u32 32) u96 96) u103 103),(R (R (R Z1434 u12 12) u20 20) u32 32),(R (R (R Z1434 u12 12) u20 20) u32 32)⟩,⟨(R u109 Z2316 109),Z7175,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3087⟩,⟨⟨(R u80 Z710 80),(R Z4810 u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1594 93),(R Z6122 u24 24),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2515 113),(R (R Z7524 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3682,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),Z5232,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1937,(R (R Z6772 u44 44) u108 108),Z1937,Z1937⟩,⟨Z2778,(R (R Z7769 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨Z244,(R (R (R Z4008 u32 32) u72 72) u96 96),Z244,Z244⟩,⟨Z1304,(R (R Z5535 u32 32) u96 96),Z1304,Z1304⟩,⟨Z2136,(R Z7083 u24 24),Z2136,Z2136⟩,Z2993⟩,⟨⟨(R u76 Z486 76),(R (R Z4536 u32 32) u96 96),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u29 Z1473 29),(R (R Z5737 u32 32) u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2334 45),(R (R Z7276 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u64 Z3169 64)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4846 u72 72),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1749,Z6280,Z1749,Z1749⟩,⟨(R u113 Z2549 113),(R (R Z7590 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1132,(R (R Z5265 u32 32) u96 96),Z1132,Z1132⟩,⟨Z1964,(R (R Z6865 u44 44) u108 108),Z1964,Z1964⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7820 u44 44) u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z293,Z4188,Z293,Z293⟩,⟨Z1353,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1353,Z1353⟩,⟨(R Z2188 u108 108),(R Z7108 u24 24),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3028⟩,⟨⟨(R u76 Z539 76),(R Z4592 u103 103),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1492 93),Z5810,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2381,(R Z7335 u24 24),Z2381,Z2381⟩,(R Z3260 u128 128)⟩,⟨⟨(R u84 Z922 84),(R (R Z4882 u72 72) u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1788,(R Z6456 u24 24),Z1788,Z1788⟩,⟨(R u49 Z2587 49),(R Z7634 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1161,Z5310,Z1161,Z1161⟩,⟨Z2002,(R Z6971 u24 24),Z2002,Z2002⟩,(R u49 Z2895 49)⟩,⟨⟨Z326,(R (R Z4379 u32 32) u96 96),Z326,Z326⟩,⟨Z1384,(R (R Z5658 u32 32) u96 96),Z1384,Z1384⟩,⟨(R Z2238 u108 108),(R (R Z7138 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3047⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4732,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1533 93),Z6030,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2424 109),Z7366,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3318⟩,⟨⟨(R u84 Z971 84),Z5112,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1828,(R (R Z6541 u44 44) u108 108),Z1828,Z1828⟩,⟨Z2626,(R Z7654 u24 24),Z2626,Z2626⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3639,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z1036 84),Z5181,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1870 u108 108),Z6676,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2736 56),(R (R Z7716 u44 44) u108 108),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3880,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1198,(R Z5485 u103 103),Z1198,Z1198⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z7046 u44 44) u108 108),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z2979⟩,⟨⟨(R u65 Z446 65),(R (R Z4520 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1441 84),(R (R Z5722 u32 32) u96 96),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2320 109),Z7218,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨Z724,(R Z4819 u72 72),Z724,Z724⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6154,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z7547 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1083 93),Z5240,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1946,(R (R Z6811 u44 44) u108 108),Z1946,Z1946⟩,⟨(R Z2782 u120 120),(R (R Z7777 u44 44) u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z258,(R Z4023 u72 72),Z258,Z258⟩,⟨Z1315,(R (R Z5540 u32 32) u96 96),Z1315,Z1315⟩,⟨(R Z2159 u44 44),Z7089,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z2997⟩,⟨⟨(R u76 Z497 76),(R (R Z4546 u32 32) u96 96),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1477 29),(R (R Z5742 u32 32) u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2338 45),Z7316,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4852 u32 32) u72 72) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1753,(R Z6404 u24 24),Z1753,Z1753⟩,⟨(R u113 Z2553 113),Z7597,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1136,Z5282,Z1136,Z1136⟩,⟨Z1971,(R Z6889 u24 24),Z1971,Z1971⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7830 u44 44) u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z297 u72 72),Z4216,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1357,(R (R Z5605 u32 32) u96 96),Z1357,Z1357⟩,⟨(R Z2211 u44 44),(R Z7112 u24 24),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3032⟩,⟨⟨(R u76 Z544 76),Z4620,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1496 93),(R Z5836 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),(R Z7341 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u64 Z3265 64)⟩,⟨⟨Z927,Z5058,Z927,Z927⟩,⟨Z1800,(R (R (R Z6466 u24 24) u44 44) u108 108),Z1800,Z1800⟩,⟨(R u49 Z2591 49),(R Z7638 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1172 u24 24),Z5433,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2034,Z6987,Z2034,Z2034⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4426 u32 32) u96 96),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1401,(R Z5672 u103 103),Z1401,Z1401⟩,⟨(R u45 Z2297 45),Z7142,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3051⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4757 u32 32) u72 72) u96 96),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1552 u96 96),Z6070,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u80 Z2476 80),Z7373,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3324⟩,⟨⟨(R u84 Z1016 84),(R (R Z5138 u32 32) u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1837,Z6552,Z1837,Z1837⟩,⟨Z2662,(R (R (R Z7660 u24 24) u44 44) u108 108),Z2662,Z2662⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3654,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1040 84),Z5210,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u45 Z1885 45),(R (R Z6724 u44 44) u108 108),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u56 Z2749 56),Z7743,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z194,Z3884,Z194,Z194⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R Z5521 u32 32) u96 96),(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨(R u45 Z2084 45),Z7057,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2985⟩,⟨⟨Z459,(R (R (R Z4524 u32 32) u96 96) u103 103),Z459,Z459⟩,⟨(R u84 Z1448 84),(R (R (R Z5726 u32 32) u96 96) u103 103),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2324 109),(R (R (R Z7231 u24 24) u44 44) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4827 u32 32) u72 72) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6208 u44 44) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R Z7569 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1116 u24 24),(R (R Z5247 u32 32) u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1951,Z6840,Z1951,Z1951⟩,⟨(R Z2786 u120 120),(R (R Z7797 u44 44) u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z263,(R Z4043 u72 72),Z263,Z263⟩,⟨Z1327,(R Z5561 u103 103),Z1327,Z1327⟩,⟨Z2172,Z7097,Z2172,Z2172⟩,Z3006⟩,⟨⟨(R u76 Z501 76),(R (R Z4551 u32 32) u96 96),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1484 93),(R (R Z5750 u32 32) u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2358 109),Z7324,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3209⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4857 u32 32) u72 72) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1760,(R (R Z6422 u44 44) u108 108),Z1760,Z1760⟩,⟨(R u113 Z2557 113),Z7601,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3767,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1142,(R Z5287 u103 103),Z1142,Z1142⟩,⟨Z1975,Z6898,Z1975,Z1975⟩,(R u56 Z2843 56)⟩,⟨⟨Z303,Z4247,Z303,Z303⟩,⟨Z1365,Z5636,Z1365,Z1365⟩,⟨Z2229,Z7119,Z2229,Z2229⟩,Z3037⟩,⟨⟨(R u76 Z548 76),(R Z4644 u103 103),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1505 29),Z5980,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2396 45),Z7353,(R u45 Z2396 45),(R u45 Z2396 45)⟩,(R u64 Z3270 64)⟩,⟨⟨Z954,Z5070,Z954,Z954⟩,⟨Z1815,(R Z6480 u24 24),Z1815,Z1815⟩,⟨(R u113 Z2604 113),(R Z7644 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3850,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1179,(R (R Z5455 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2039,(R (R Z7002 u44 44) u108 108),Z2039,Z2039⟩,Z2942⟩,⟨⟨Z354,(R (R Z4471 u32 32) u96 96),Z354,Z354⟩,⟨Z1407,(R (R Z5708 u32 32) u96 96),Z1407,Z1407⟩,⟨(R u45 Z2302 45),Z7149,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u64 Z3059 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4773 u32 32) u72 72) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1566 29),Z6078,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2507 113),(R Z7489 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3333⟩,⟨⟨(R u84 Z1020 84),(R (R Z5142 u32 32) u96 96),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1848,Z6580,Z1848,Z1848⟩,⟨(R u84 Z2669 84),(R (R (R Z7667 u24 24) u44 44) u108 108),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1050 29),(R (R Z5224 u32 32) u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1920 u103 103),Z6745,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2768,(R (R Z7751 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z221 65),Z3889,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),Z5531,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),(R (R Z7061 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2989⟩,⟨⟨Z478,(R (R Z4531 u32 32) u96 96),Z478,Z478⟩,⟨(R u76 Z1455 76),(R (R (R Z5731 u32 32) u96 96) u103 103),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2330 45),(R (R Z7258 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u80 Z759 80),(R Z4835 u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1729,Z6256,Z1729,Z1729⟩,⟨(R u49 Z2529 49),(R Z7576 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1121 u24 24),(R (R (R Z5260 u32 32) u96 96) u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1960,(R (R Z6856 u44 44) u108 108),Z1960,Z1960⟩,⟨(R u56 Z2797 56),(R (R Z7801 u44 44) u108 108),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z281,Z4155,Z281,Z281⟩,⟨Z1341,Z5567,Z1341,Z1341⟩,⟨(R Z2183 u108 108),Z7101,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3018⟩,⟨⟨Z525,Z4568,Z525,Z525⟩,⟨(R u93 Z1488 93),(R Z5763 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2362 109),Z7328,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3254⟩,⟨⟨(R Z906 u20 20),(R Z4873 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1765,Z6436,Z1765,Z1765⟩,⟨(R u49 Z2576 49),(R (R Z7613 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3793,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1146,Z5295,Z1146,Z1146⟩,⟨Z1998,Z6954,Z1998,Z1998⟩,(R u64 (R u56 Z2851 56) 64)⟩,⟨⟨Z308,(R Z4339 u103 103),Z308,Z308⟩,⟨Z1370,(R (R Z5653 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2233,Z7128,Z2233,Z2233⟩,Z3043⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4675,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1509 29),(R (R Z6004 u44 44) u108 108),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2411 109),Z7362,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨Z962,(R Z5094 u103 103),Z962,Z962⟩,⟨Z1821,(R (R Z6508 u44 44) u108 108),Z1821,Z1821⟩,⟨(R u113 Z2614 113),(R Z7648 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1184,(R (R Z5459 u32 32) u96 96),Z1184,Z1184⟩,⟨(R u56 Z2046 56),(R (R Z7017 u44 44) u108 108),(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z2959⟩,⟨⟨(R Z375 u16 16),Z4512,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1411,(R (R Z5712 u32 32) u96 96),Z1411,Z1411⟩,⟨(R u45 Z2312 45),(R (R Z7154 u44 44) u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3067⟩,⟨⟨(R Z694 u16 16),(R Z4783 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1590 93),Z6096,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),(R Z7503 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3341⟩,⟨⟨(R u84 Z1025 84),(R (R Z5147 u32 32) u96 96),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1856,(R (R Z6634 u44 44) u108 108),Z1856,Z1856⟩,⟨Z2681,(R (R (R Z7671 u24 24) u44 44) u108 108),Z2681,Z2681⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1033 84),Z5164,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1866 u108 108),(R (R Z6648 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2720 113),(R (R Z7712 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3877,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1195,Z5472,Z1195,Z1195⟩,⟨Z2067,(R Z7041 u24 24),Z2067,Z2067⟩,Z2975⟩,⟨⟨Z429,(R (R Z4517 u32 32) u96 96),Z429,Z429⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z5718 u32 32) u96 96),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2317 109),(R Z7176 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3093⟩,⟨⟨(R u80 Z712 80),(R Z4813 u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1595 93),(R Z6124 u24 24),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2516 113),(R (R Z7532 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3683,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1076 93),Z5233,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1940,Z6774,Z1940,Z1940⟩,⟨Z2779,Z7771,Z2779,Z2779⟩⟩,⟨⟨Z247,(R Z4012 u72 72),Z247,Z247⟩,⟨Z1307,(R (R Z5536 u32 32) u96 96),Z1307,Z1307⟩,⟨Z2156,Z7084,Z2156,Z2156⟩,Z2994⟩,⟨⟨(R u76 Z488 76),(R (R Z4542 u32 32) u96 96),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1474 29),(R (R Z5738 u32 32) u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2335 45),(R Z7308 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3183⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R (R Z4849 u32 32) u72 72) u96 96),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1750,Z6288,Z1750,Z1750⟩,⟨(R u113 Z2550 113),Z7591,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1133,(R (R Z5266 u32 32) u96 96),Z1133,Z1133⟩,⟨Z1966,(R (R Z6866 u44 44) u108 108),Z1966,Z1966⟩,⟨(R Z2835 u120 120),(R (R Z7821 u44 44) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4210 u32 32) u96 96),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1354,(R (R Z5601 u32 32) u96 96),Z1354,Z1354⟩,⟨Z2189,(R Z7109 u24 24),Z2189,Z2189⟩,Z3029⟩,⟨⟨(R u76 Z541 76),Z4603,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1493 93),(R Z5820 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,(R (R (R Z7336 u24 24) u44 44) u108 108),Z2382,Z2382⟩,(R Z3261 u128 128)⟩,⟨⟨(R u84 Z923 84),(R Z4886 u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1789,(R Z6458 u24 24),Z1789,Z1789⟩,⟨(R u49 Z2588 49),(R Z7635 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1167,(R (R Z5420 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2030,(R Z6974 u24 24),Z2030,Z2030⟩,Z2916⟩,⟨⟨Z340,(R (R Z4380 u32 32) u96 96),Z340,Z340⟩,⟨Z1386,(R (R Z5660 u32 32) u96 96),Z1386,Z1386⟩,⟨(R Z2239 u108 108),Z7139,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3048⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4751 u72 72),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1534 93),Z6036,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,Z7368,Z2435,Z2435⟩,Z3319⟩,⟨⟨Z979,(R (R Z5116 u32 32) u96 96),Z979,Z979⟩,⟨Z1830,(R (R Z6542 u44 44) u108 108),Z1830,Z1830⟩,⟨Z2628,(R Z7655 u24 24),Z2628,Z2628⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3642,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1037 84),Z5185,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1871,Z6680,Z1871,Z1871⟩,⟨(R u56 Z2745 56),Z7720,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3881,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1199,Z5501,Z1199,Z1199⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z7054,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z2982⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4521 u32 32) u96 96) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1442 76),(R (R Z5723 u32 32) u96 96),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2321 109),(R Z7227 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3102 u108 108)⟩,⟨⟨(R Z745 u16 16),(R Z4823 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6156,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z7550 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,Z5242,Z1095,Z1095⟩,⟨Z1947,(R Z6821 u24 24),Z1947,Z1947⟩,⟨(R Z2783 u120 120),(R (R Z7778 u44 44) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z259,(R Z4030 u72 72),Z259,Z259⟩,⟨Z1321,(R (R Z5541 u32 32) u96 96),Z1321,Z1321⟩,⟨Z2161,Z7093,Z2161,Z2161⟩,Z2998⟩,⟨⟨(R u76 Z498 76),(R (R Z4547 u32 32) u96 96),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1478 29),(R (R Z5744 u32 32) u96 96),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2339 45),(R Z7320 u24 24),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4853 u32 32) u72 72) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,Z6412,Z1755,Z1755⟩,⟨(R u113 Z2554 113),(R (R Z7598 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1137,Z5284,Z1137,Z1137⟩,⟨Z1972,Z6890,Z1972,Z1972⟩,(R Z2839 u103 103)⟩,⟨⟨(R Z299 u72 72),Z4227,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1358,(R (R Z5606 u32 32) u96 96),Z1358,Z1358⟩,⟨(R Z2212 u44 44),(R Z7114 u24 24),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3033⟩,⟨⟨(R u76 Z545 76),(R Z4627 u103 103),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1497 93),Z5851,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2393 45),Z7344,(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨Z934,Z5059,Z934,Z934⟩,⟨(R Z1812 u103 103),(R (R (R Z6468 u24 24) u44 44) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2600,(R Z7640 u24 24),Z2600,Z2600⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3835,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1173 u24 24),Z5434,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u56 Z2036 56),Z6988,(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4427 u32 32) u96 96),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1402,(R Z5685 u103 103),Z1402,Z1402⟩,⟨(R u45 Z2298 45),Z7143,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3052⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4758 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1553,Z6071,Z1553,Z1553⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z7377 u44 44) u108 108),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3325⟩,⟨⟨(R u84 Z1017 84),(R (R Z5139 u32 32) u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1839 u44 44),Z6564,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u84 Z2663 84),(R Z7663 u24 24),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1041 84),(R (R Z5211 u32 32) u96 96),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1894,Z6732,Z1894,Z1894⟩,⟨(R u56 Z2750 56),(R (R Z7748 u44 44) u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u1 Z195 1),Z3885,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1254,Z5526,Z1254,Z1254⟩,⟨(R u45 Z2096 45),Z7058,(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z2986⟩,⟨⟨Z465,(R (R Z4526 u32 32) u96 96),Z465,Z465⟩,⟨(R u76 Z1449 76),(R (R (R Z5727 u32 32) u96 96) u103 103),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2326 109),(R Z7235 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z750,(R Z4829 u72 72),Z750,Z750⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6228,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),(R Z7570 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3401⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1117 u24 24),Z5256,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1953,(R (R Z6841 u44 44) u108 108),Z1953,Z1953⟩,⟨Z2787,(R (R Z7798 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z267,(R (R Z4146 u32 32) u96 96),Z267,Z267⟩,⟨Z1328,(R Z5563 u103 103),Z1328,Z1328⟩,⟨Z2179,Z7098,Z2179,Z2179⟩,Z3009⟩,⟨⟨Z510,(R (R Z4552 u32 32) u96 96),Z510,Z510⟩,⟨(R u93 Z1485 93),(R (R Z5751 u32 32) u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2359 109),(R (R Z7325 u44 44) u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3211⟩,⟨⟨Z883,(R (R (R Z4858 u32 32) u72 72) u96 96),Z883,Z883⟩,⟨Z1761,(R (R Z6424 u44 44) u108 108),Z1761,Z1761⟩,⟨(R u113 Z2558 113),(R (R Z7605 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3465⟩⟩,⟨⟨⟨Z87,Z3773,Z87,Z87⟩,⟨Z1143,(R Z5289 u103 103),Z1143,Z1143⟩,⟨Z1976,Z6918,Z1976,Z1976⟩,(R u64 (R u56 Z2845 56) 64)⟩,⟨⟨Z304,Z4248,Z304,Z304⟩,⟨Z1367,Z5637,Z1367,Z1367⟩,⟨Z2230,Z7120,Z2230,Z2230⟩,Z3038⟩,⟨⟨Z564,(R Z4648 u103 103),Z564,Z564⟩,⟨(R u29 Z1506 29),(R Z5984 u24 24),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2397 45),(R (R Z7355 u44 44) u108 108),(R u45 Z2397 45),(R u45 Z2397 45)⟩,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨(R Z957 u20 20),Z5090,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1817 u103 103),(R Z6484 u24 24),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2605 113),(R (R (R Z7645 u24 24) u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1180,(R (R (R Z5456 u32 32) u96 96) u103 103),Z1180,Z1180⟩,⟨(R u56 Z2040 56),(R (R Z7009 u44 44) u108 108),(R u56 Z2040 56),(R u56 Z2040 56)⟩,Z2946⟩,⟨⟨Z357,Z4476,Z357,Z357⟩,⟨Z1408,(R (R (R Z5709 u32 32) u96 96) u103 103),Z1408,Z1408⟩,⟨(R u45 Z2303 45),Z7150,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3061⟩,⟨⟨Z671,(R Z4777 u72 72),Z671,Z671⟩,⟨(R u29 Z1567 29),Z6084,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),Z7492,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3335⟩,⟨⟨(R u84 Z1021 84),(R (R Z5143 u32 32) u96 96),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1850,Z6596,Z1850,Z1850⟩,⟨(R u84 Z2670 84),(R (R (R Z7668 u24 24) u44 44) u108 108),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1051 29),Z5228,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1924,Z6765,Z1924,Z1924⟩,⟨Z2769,(R (R Z7752 u44 44) u108 108),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z227 65),(R Z3979 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1287 93),(R (R Z5532 u32 32) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z7062,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2990⟩,⟨⟨(R Z480 u12 12),(R (R Z4533 u32 32) u96 96),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u84 (R u76 Z1459 76) 84),(R (R Z5733 u32 32) u96 96),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u45 Z2331 45),(R (R Z7265 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z776,(R Z4836 u72 72),Z776,Z776⟩,⟨Z1734,Z6260,Z1734,Z1734⟩,⟨(R u49 Z2530 49),Z7579,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1124,(R (R Z5261 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1961,Z6858,Z1961,Z1961⟩,⟨Z2807,Z7812,Z2807,Z2807⟩⟩,⟨⟨Z283,(R Z4159 u103 103),Z283,Z283⟩,⟨Z1342,Z5579,Z1342,Z1342⟩,⟨(R Z2184 u108 108),Z7102,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3023⟩,⟨⟨Z529,Z4584,Z529,Z529⟩,⟨(R u93 Z1489 93),Z5788,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),(R Z7332 u24 24),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3255⟩,⟨⟨(R Z907 u20 20),(R (R Z4876 u72 72) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1770,Z6444,Z1770,Z1770⟩,⟨(R u49 Z2577 49),(R (R Z7615 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1147,Z5296,Z1147,Z1147⟩,⟨Z1999,(R Z6959 u24 24),Z1999,Z1999⟩,(R u64 (R u56 Z2854 56) 64)⟩,⟨⟨Z309,Z4351,Z309,Z309⟩,⟨Z1380,(R (R Z5654 u32 32) u96 96),Z1380,Z1380⟩,⟨Z2235,(R (R Z7130 u44 44) u108 108),Z2235,Z2235⟩,Z3044⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4703,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1510 29),Z6008,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2412 109),(R (R Z7363 u44 44) u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨(R u84 Z967 84),Z5099,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1822,Z6512,Z1822,Z1822⟩,⟨(R u113 Z2615 113),(R Z7650 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3542⟩⟩,⟨⟨⟨Z139,Z3868,Z139,Z139⟩,⟨Z1186,(R (R Z5461 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u56 Z2047 56),(R (R Z7019 u44 44) u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z2962⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4513 u32 32) u96 96),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1412,(R (R Z5714 u32 32) u96 96),Z1412,Z1412⟩,⟨(R u109 Z2313 109),(R (R Z7155 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 Z3070 64)⟩,⟨⟨(R Z695 u16 16),(R Z4800 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1591 93),Z6106,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),(R (R (R Z7505 u24 24) u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3351⟩,⟨⟨(R u84 Z1026 84),Z5148,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1857,(R (R Z6636 u44 44) u108 108),Z1857,Z1857⟩,⟨(R u113 Z2708 113),(R (R Z7690 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1034 84),(R Z5169 u103 103),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1868 u108 108),Z6656,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2731,(R (R Z7713 u44 44) u108 108),Z2731,Z2731⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3878,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1196,(R Z5473 u103 103),Z1196,Z1196⟩,⟨(R (R Z2078 u72 72) u103 103),Z7044,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2976⟩,⟨⟨(R u65 Z440 65),(R (R Z4518 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u32 32),(R (R Z5719 u32 32) u96 96),(R (R (R Z1438 u12 12) u20 20) u32 32),(R (R (R Z1438 u12 12) u20 20) u32 32)⟩,⟨(R u109 Z2318 109),(R Z7203 u24 24),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨Z714,(R (R (R Z4815 u32 32) u72 72) u96 96),Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6134,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z7539 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),Z5234,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,(R Z6806 u24 24),Z1943,Z1943⟩,⟨Z2780,Z7773,Z2780,Z2780⟩⟩,⟨⟨Z249,(R Z4015 u72 72),Z249,Z249⟩,⟨Z1309,(R (R Z5537 u32 32) u96 96),Z1309,Z1309⟩,⟨(R Z2157 u44 44),Z7086,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z2995⟩,⟨⟨(R u76 Z489 76),(R (R Z4543 u32 32) u96 96),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1475 29),(R (R Z5740 u32 32) u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2336 45),Z7311,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3201⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R (R Z4850 u32 32) u72 72) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨Z1751,(R (R Z6376 u44 44) u108 108),Z1751,Z1751⟩,⟨(R u113 Z2551 113),Z7592,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1134,(R (R Z5267 u32 32) u96 96),Z1134,Z1134⟩,⟨Z1967,(R (R Z6867 u44 44) u108 108),Z1967,Z1967⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7824 u44 44) u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4211 u32 32) u96 96),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1355,(R (R Z5602 u32 32) u96 96),Z1355,Z1355⟩,⟨Z2209,(R Z7110 u24 24),Z2209,Z2209⟩,Z3030⟩,⟨⟨(R u76 Z542 76),Z4615,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1494 93),(R Z5823 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),(R Z7337 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u84 Z924 84),(R Z4887 u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1791,(R Z6460 u24 24),Z1791,Z1791⟩,⟨(R u49 Z2589 49),(R (R (R Z7636 u24 24) u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3826,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1169 u24 24),Z5426,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2032,(R (R (R Z6975 u24 24) u44 44) u108 108),Z2032,Z2032⟩,(R u113 Z2921 113)⟩,⟨⟨Z343,Z4401,Z343,Z343⟩,⟨Z1395,(R (R Z5661 u32 32) u96 96),Z1395,Z1395⟩,⟨(R Z2240 u108 108),Z7140,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3049⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4754 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1535 93),(R Z6055 u24 24),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7370 u44 44) u108 108),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3320⟩,⟨⟨Z980,Z5118,Z980,Z980⟩,⟨Z1831,(R (R Z6543 u44 44) u108 108),Z1831,Z1831⟩,⟨(R u56 Z2645 56),(R Z7656 u24 24),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1038 84),Z5190,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u45 Z1873 45),Z6704,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u56 Z2747 56),(R (R Z7734 u44 44) u108 108),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3882,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1200,Z5502,Z1200,Z1200⟩,⟨(R (R Z2082 u72 72) u120 120),Z7055,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,Z2983⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4522 u32 32) u96 96) u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1443,(R (R Z5724 u32 32) u96 96),Z1443,Z1443⟩,⟨(R u109 Z2322 109),(R Z7229 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R Z746 u16 16),(R Z4824 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6164,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,(R Z7567 u24 24),Z2522,Z2522⟩,Z3395⟩⟩,⟨⟨⟨Z35,Z3710,Z35,Z35⟩,⟨Z1105,Z5244,Z1105,Z1105⟩,⟨Z1948,(R (R (R Z6822 u24 24) u44 44) u108 108),Z1948,Z1948⟩,⟨(R Z2784 u120 120),(R (R Z7779 u44 44) u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z261,(R Z4031 u72 72),Z261,Z261⟩,⟨Z1322,Z5554,Z1322,Z1322⟩,⟨Z2170,(R Z7095 u24 24),Z2170,Z2170⟩,Z2999⟩,⟨⟨(R u76 Z499 76),(R (R Z4548 u32 32) u96 96),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1480 29),(R (R Z5745 u32 32) u96 96),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2356 109),Z7322,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4854 u32 32) u72 72) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,Z6414,Z1756,Z1756⟩,⟨(R u113 Z2555 113),Z7599,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1138,(R Z5285 u103 103),Z1138,Z1138⟩,⟨Z1973,Z6893,Z1973,Z1973⟩,(R u56 Z2841 56)⟩,⟨⟨Z300,Z4231,Z300,Z300⟩,⟨Z1359,(R (R Z5607 u32 32) u96 96),Z1359,Z1359⟩,⟨(R Z2213 u44 44),(R Z7116 u24 24),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3034⟩,⟨⟨(R u76 Z546 76),(R Z4631 u103 103),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1499 93),Z5868,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2394 45),Z7345,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u64 Z3267 64)⟩,⟨⟨Z936,(R (R Z5062 u32 32) u96 96),Z936,Z936⟩,⟨(R Z1813 u103 103),(R Z6472 u24 24),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2602 113),(R Z7641 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3837,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1175,(R (R Z5443 u32 32) u96 96),Z1175,Z1175⟩,⟨Z2037,(R (R Z6994 u44 44) u108 108),Z2037,Z2037⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4451,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1404,Z5697,Z1404,Z1404⟩,⟨(R u45 Z2299 45),(R (R Z7145 u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3054⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4760 u72 72) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1564 29),(R (R Z6074 u44 44) u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),(R (R Z7378 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3328⟩,⟨⟨(R u84 Z1018 84),(R (R (R Z5140 u32 32) u96 96) u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1845,(R (R Z6574 u44 44) u108 108),Z1845,Z1845⟩,⟨(R u84 Z2664 84),(R Z7664 u24 24),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3671,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1042,Z5217,Z1042,Z1042⟩,⟨(R u109 Z1905 109),(R Z6736 u24 24),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,(R (R Z7749 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨(R u1 Z201 1),Z3886,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u29 Z1255 29),Z5527,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),Z7059,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2987⟩,⟨⟨Z466,(R (R Z4527 u32 32) u96 96),Z466,Z466⟩,⟨(R u84 (R u76 Z1453 76) 84),(R (R (R Z5729 u32 32) u96 96) u103 103),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u109 Z2328 109),(R (R Z7241 u44 44) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u80 Z755 80),(R (R Z4830 u72 72) u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1712,Z6244,Z1712,Z1712⟩,⟨(R u49 Z2526 49),(R (R (R Z7571 u24 24) u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3721,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1118 u24 24),(R (R Z5258 u32 32) u96 96),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1954,Z6843,Z1954,Z1954⟩,⟨(R u56 Z2795 56),(R (R Z7799 u44 44) u108 108),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z270,(R (R Z4147 u32 32) u96 96),Z270,Z270⟩,⟨Z1330,(R Z5564 u103 103),Z1330,Z1330⟩,⟨Z2180,Z7099,Z2180,Z2180⟩,Z3012⟩,⟨⟨Z512,Z4556,Z512,Z512⟩,⟨(R u93 Z1486 93),(R (R Z5752 u32 32) u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2360 109),Z7326,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u64 Z3216 64)⟩,⟨⟨Z900,(R Z4859 u72 72),Z900,Z900⟩,⟨Z1762,Z6428,Z1762,Z1762⟩,⟨Z2574,Z7607,Z2574,Z2574⟩,Z3467⟩⟩,⟨⟨⟨Z88,Z3774,Z88,Z88⟩,⟨Z1144,(R Z5290 u103 103),Z1144,Z1144⟩,⟨Z1990,Z6928,Z1990,Z1990⟩,(R u56 Z2846 56)⟩,⟨⟨Z305,Z4252,Z305,Z305⟩,⟨Z1368,Z5645,Z1368,Z1368⟩,⟨Z2231,(R (R Z7121 u44 44) u108 108),Z2231,Z2231⟩,Z3041⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4655,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1507 29),Z5992,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2398 45),Z7357,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨(R Z959 u20 20),(R (R Z5091 u32 32) u96 96),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1818,(R Z6488 u24 24),Z1818,Z1818⟩,⟨(R u113 Z2612 113),(R Z7646 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3857,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1181,(R (R Z5457 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u56 Z2044 56),Z7011,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z2953⟩,⟨⟨Z360,Z4492,Z360,Z360⟩,⟨Z1409,(R (R Z5710 u32 32) u96 96),Z1409,Z1409⟩,⟨(R u45 Z2306 45),(R (R Z7152 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u64 Z3063 64)⟩,⟨⟨(R Z692 u16 16),(R Z4781 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1568 29),Z6086,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2509 113),(R (R Z7494 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3337⟩,⟨⟨(R u84 Z1022 84),(R (R Z5145 u32 32) u96 96),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1851,(R (R Z6630 u44 44) u108 108),Z1851,Z1851⟩,⟨(R u84 Z2674 84),(R (R (R Z7669 u24 24) u44 44) u108 108),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3679,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1056 29),Z5229,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1931,Z6766,Z1931,Z1931⟩,⟨Z2770,Z7754,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4006 u32 32) u72 72) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),(R (R Z5533 u32 32) u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),Z7064,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2991⟩,⟨⟨(R Z481 u12 12),(R (R Z4534 u32 32) u96 96),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u29 Z1468 29),(R (R Z5735 u32 32) u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2332 45),(R (R Z7272 u44 44) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R (R Z4838 u32 32) u72 72) u96 96),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1735,(R (R Z6268 u44 44) u108 108),Z1735,Z1735⟩,⟨(R u49 Z2531 49),(R (R Z7581 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1125,(R (R Z5262 u32 32) u96 96),Z1125,Z1125⟩,⟨Z1962,(R (R Z6863 u44 44) u108 108),Z1962,Z1962⟩,⟨Z2828,(R (R Z7818 u44 44) u108 108),Z2828,Z2828⟩⟩,⟨⟨Z290,(R Z4160 u103 103),Z290,Z290⟩,⟨Z1343,(R (R Z5598 u32 32) u96 96),Z1343,Z1343⟩,⟨(R Z2185 u108 108),Z7103,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3024⟩,⟨⟨Z531,Z4588,Z531,Z531⟩,⟨(R u93 Z1490 93),(R Z5791 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),(R Z7333 u24 24),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u84 Z920 84),(R (R Z4880 u72 72) u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1774,(R Z6451 u24 24),Z1774,Z1774⟩,⟨(R u49 Z2578 49),(R (R Z7616 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,Z5305,Z1148,Z1148⟩,⟨Z2000,(R (R Z6964 u44 44) u108 108),Z2000,Z2000⟩,(R u64 (R u56 Z2857 56) 64)⟩,⟨⟨Z310,Z4363,Z310,Z310⟩,⟨Z1381,(R (R (R Z5655 u32 32) u96 96) u103 103),Z1381,Z1381⟩,⟨(R Z2236 u108 108),Z7135,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3045⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4724,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1531 93),Z6012,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2420 109),Z7364,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u64 (R Z3287 u32 32) 64)⟩,⟨⟨(R u84 Z968 84),Z5101,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1824,Z6516,Z1824,Z1824⟩,⟨(R u113 Z2616 113),(R Z7652 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3543⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,⟨Z1187,(R (R Z5462 u32 32) u96 96),Z1187,Z1187⟩,⟨Z2048,Z7025,Z2048,Z2048⟩,Z2964⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4514 u32 32) u96 96),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1413,(R (R Z5715 u32 32) u96 96),Z1413,Z1413⟩,⟨(R u109 Z2314 109),(R (R Z7156 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3080⟩,⟨⟨Z696,(R (R (R Z4802 u32 32) u72 72) u96 96),Z696,Z696⟩,⟨(R u93 Z1592 93),Z6118,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2513 113),(R Z7508 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3352⟩,⟨⟨(R u84 Z1027 84),(R Z5157 u103 103),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1860,(R (R Z6640 u44 44) u108 108),Z1860,Z1860⟩,⟨(R u113 Z2713 113),Z7692,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1035 84),Z5173,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1869 u108 108),Z6668,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2734,(R (R Z7715 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3879,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1197,Z5478,Z1197,Z1197⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z7045,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z2978⟩,⟨⟨(R u65 Z441 65),(R (R Z4519 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u32 32),(R (R Z5720 u32 32) u96 96),(R (R (R Z1439 u12 12) u20 20) u32 32),(R (R (R Z1439 u12 12) u20 20) u32 32)⟩,⟨(R u109 Z2319 109),Z7211,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3100 u128 128)⟩,⟨⟨Z722,(R (R Z4818 u72 72) u103 103),Z722,Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6142 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z7546 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3688,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1082 93),(R (R Z5236 u32 32) u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1945,Z6809,Z1945,Z1945⟩,⟨(R Z2781 u120 120),(R (R Z7776 u44 44) u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z250,(R (R Z4019 u72 72) u103 103),Z250,Z250⟩,⟨Z1310,(R (R Z5539 u32 32) u96 96),Z1310,Z1310⟩,⟨(R Z2158 u44 44),(R (R Z7088 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z2996⟩,⟨⟨(R u76 Z496 76),(R (R Z4544 u32 32) u96 96),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u29 Z1476 29),(R (R Z5741 u32 32) u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2337 45),Z7312,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3202⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R Z4851 u32 32) u72 72) u96 96) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1752,(R Z6402 u24 24),Z1752,Z1752⟩,⟨(R u113 Z2552 113),Z7593,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1135,Z5279,Z1135,Z1135⟩,⟨Z1969,Z6869,Z1969,Z1969⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7825 u44 44) u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4212 u32 32) u96 96),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1356,(R (R Z5603 u32 32) u96 96),Z1356,Z1356⟩,⟨(R Z2210 u44 44),(R (R (R Z7111 u24 24) u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3031⟩,⟨⟨(R u76 Z543 76),Z4616,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1495 93),(R Z5835 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2384 45),(R Z7339 u24 24),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3263⟩,⟨⟨Z926,(R Z4901 u72 72),Z926,Z926⟩,⟨Z1799,(R Z6464 u24 24),Z1799,Z1799⟩,⟨(R u49 Z2590 49),(R Z7637 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1171 u24 24),(R (R Z5432 u32 32) u96 96),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u56 Z2033 56),(R (R Z6985 u44 44) u108 108),(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z347 u72 72),Z4403,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1400,(R (R Z5662 u32 32) u96 96),Z1400,Z1400⟩,⟨Z2241,Z7141,Z2241,Z2241⟩,Z3050⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4755 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1536 93),Z6066,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u80 Z2470 80),Z7371,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3322⟩,⟨⟨Z988,(R (R Z5127 u32 32) u96 96),Z988,Z988⟩,⟨Z1834,(R (R Z6544 u44 44) u108 108),Z1834,Z1834⟩,⟨(R Z2652 u20 20),(R Z7657 u24 24),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1039 84),Z5191,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u45 Z1880 45),(R Z6719 u24 24),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u56 Z2748 56),(R (R Z7741 u44 44) u108 108),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3883,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z1228 84),(R (R Z5510 u32 32) u96 96),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2083,(R Z7056 u24 24),Z2083,Z2083⟩,Z2984⟩,⟨⟨Z455,(R (R (R Z4523 u32 32) u96 96) u103 103),Z455,Z455⟩,⟨(R u84 (R u76 Z1447 76) 84),(R (R (R Z5725 u32 32) u96 96) u103 103),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u109 Z2323 109),(R Z7230 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R Z747 u16 16),(R Z4825 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6187 u24 24),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),(R Z7568 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,Z5245,Z1114,Z1114⟩,⟨Z1950,(R (R Z6832 u44 44) u108 108),Z1950,Z1950⟩,⟨Z2785,(R (R Z7780 u44 44) u108 108),Z2785,Z2785⟩⟩,⟨⟨Z262,(R Z4032 u72 72),Z262,Z262⟩,⟨Z1323,(R Z5560 u103 103),Z1323,Z1323⟩,⟨Z2171,Z7096,Z2171,Z2171⟩,Z3005⟩,⟨⟨(R u76 Z500 76),(R (R Z4550 u32 32) u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1483 29),(R (R Z5746 u32 32) u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2357 109),Z7323,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4856 u32 32) u72 72) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1759,Z6416,Z1759,Z1759⟩,⟨(R u113 Z2556 113),Z7600,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1140,(R Z5286 u103 103),Z1140,Z1140⟩,⟨Z1974,(R (R Z6894 u44 44) u108 108),Z1974,Z1974⟩,(R u64 (R u56 Z2842 56) 64)⟩,⟨⟨Z302,Z4235,Z302,Z302⟩,⟨Z1360,(R Z5629 u103 103),Z1360,Z1360⟩,⟨Z2215,Z7118,Z2215,Z2215⟩,Z3035⟩,⟨⟨(R u76 Z547 76),(R Z4643 u103 103),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1500,Z5958,Z1500,Z1500⟩,⟨(R u45 Z2395 45),(R (R Z7346 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u64 (R u56 Z3269 56) 64)⟩,⟨⟨Z953,(R Z5065 u103 103),Z953,Z953⟩,⟨(R Z1814 u103 103),(R Z6476 u24 24),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2603 113),(R Z7643 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3841,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1178,(R (R Z5454 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u56 Z2038 56),Z7001,(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u113 Z2939 113)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4470 u32 32) u96 96),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1406,Z5705,Z1406,Z1406⟩,⟨(R u45 Z2300 45),Z7148,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3056⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4765 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1565 29),(R (R Z6076 u44 44) u108 108),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),(R (R Z7380 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3331⟩,⟨⟨(R u84 Z1019 84),(R (R Z5141 u32 32) u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1847,(R (R Z6576 u44 44) u108 108),Z1847,Z1847⟩,⟨Z2668,(R Z7665 u24 24),Z2668,Z2668⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1044 29),Z5219,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1906 109),(R (R Z6741 u44 44) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2759,(R (R Z7750 u44 44) u108 108),Z2759,Z2759⟩⟩,⟨⟨(R u1 Z207 1),Z3888,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1281 93),Z5529,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),Z7060,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2988⟩,⟨⟨Z476,(R (R Z4530 u32 32) u96 96),Z476,Z476⟩,⟨(R u84 Z1454 84),(R (R (R Z5730 u32 32) u96 96) u103 103),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2329,(R (R Z7250 u44 44) u108 108),Z2329,Z2329⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u80 Z758 80),(R Z4831 u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1723,(R Z6248 u24 24),Z1723,Z1723⟩,⟨(R u49 Z2528 49),(R Z7575 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3724,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1119 u24 24),(R (R Z5259 u32 32) u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1956,(R (R Z6849 u44 44) u108 108),Z1956,Z1956⟩,⟨(R u56 Z2796 56),(R (R Z7800 u44 44) u108 108),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z272,(R (R Z4148 u32 32) u96 96),Z272,Z272⟩,⟨Z1332,(R Z5565 u103 103),Z1332,Z1332⟩,⟨Z2182,(R (R Z7100 u44 44) u108 108),Z2182,Z2182⟩,Z3017⟩,⟨⟨Z524,(R Z4560 u103 103),Z524,Z524⟩,⟨(R u93 Z1487 93),(R Z5762 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2361 109),Z7327,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3237⟩,⟨⟨Z901,(R (R Z4868 u72 72) u103 103),Z901,Z901⟩,⟨Z1763,Z6432,Z1763,Z1763⟩,⟨Z2575,(R (R Z7612 u44 44) u108 108),Z2575,Z2575⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3787,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1145,(R Z5291 u103 103),Z1145,Z1145⟩,⟨Z1996,Z6929,Z1996,Z1996⟩,(R u64 (R u56 Z2848 56) 64)⟩,⟨⟨Z307,(R (R Z4326 u32 32) u96 96),Z307,Z307⟩,⟨Z1369,Z5651,Z1369,Z1369⟩,⟨Z2232,Z7126,Z2232,Z2232⟩,Z3042⟩,⟨⟨(R u76 Z593 76),Z4667,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1508 29),(R (R Z6002 u44 44) u108 108),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2409 109),Z7358,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u64 Z3276 64)⟩,⟨⟨(R Z960 u20 20),Z5092,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1819,(R (R Z6506 u44 44) u108 108),Z1819,Z1819⟩,⟨(R u113 Z2613 113),(R Z7647 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1182,(R (R Z5458 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2045,(R (R Z7016 u44 44) u108 108),Z2045,Z2045⟩,Z2958⟩,⟨⟨Z366,Z4504,Z366,Z366⟩,⟨Z1410,(R (R Z5711 u32 32) u96 96),Z1410,Z1410⟩,⟨(R u45 Z2310 45),(R (R Z7153 u44 44) u108 108),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u64 Z3065 64)⟩,⟨⟨(R Z693 u16 16),(R Z4782 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1569 29),Z6092,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2510 113),(R Z7501 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3339⟩,⟨⟨(R u84 Z1024 84),(R (R Z5146 u32 32) u96 96),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1854,(R (R Z6632 u44 44) u108 108),Z1854,Z1854⟩,⟨(R Z2675 u120 120),(R (R (R Z7670 u24 24) u44 44) u108 108),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1057 29),Z5230,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1936,Z6770,Z1936,Z1936⟩,⟨Z2777,Z7760,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4007 u32 32) u72 72) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z5534 u32 32) u96 96) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,Z7066,Z2133,Z2133⟩,Z2992⟩,⟨⟨(R Z483 u12 12),(R (R Z4535 u32 32) u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1470 29),(R (R Z5736 u32 32) u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2333 45),(R (R Z7273 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3158⟩,⟨⟨(R u80 Z807 80),(R (R Z4841 u72 72) u103 103),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1736,Z6272,Z1736,Z1736⟩,⟨(R u49 Z2532 49),Z7588,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3738,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1131,(R (R Z5263 u32 32) u96 96),Z1131,Z1131⟩,⟨Z1963,(R (R Z6864 u44 44) u108 108),Z1963,Z1963⟩,⟨Z2831,(R (R Z7819 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨Z292,Z4184,Z292,Z292⟩,⟨Z1349,(R (R Z5599 u32 32) u96 96),Z1349,Z1349⟩,⟨(R Z2186 u108 108),Z7105,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3026⟩,⟨⟨(R Z536 u12 12),(R Z4591 u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1491 93),Z5797,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),(R Z7334 u24 24),(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u84 Z921 84),(R (R Z4881 u72 72) u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1782,(R Z6452 u24 24),Z1782,Z1782⟩,⟨(R u49 Z2579 49),(R Z7633 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1160,Z5306,Z1160,Z1160⟩,⟨Z2001,Z6967,Z2001,Z2001⟩,(R u56 (R Z2863 u24 24) 56)⟩,⟨⟨Z320,(R (R Z4378 u32 32) u96 96),Z320,Z320⟩,⟨Z1383,(R (R Z5657 u32 32) u96 96),Z1383,Z1383⟩,⟨(R Z2237 u108 108),Z7137,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3046⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4728,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1532 93),Z6024,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2421 109),Z7365,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3317⟩,⟨⟨(R u84 Z969 84),(R (R Z5104 u32 32) u96 96),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1825,Z6528,Z1825,Z1825⟩,⟨(R u113 Z2617 113),(R (R (R Z7653 u24 24) u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3566⟩⟩,⟨⟨⟨Z148,Z3874,Z148,Z148⟩,⟨Z1190,(R (R Z5463 u32 32) u96 96),Z1190,Z1190⟩,⟨(R u56 Z2049 56),Z7039,(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z2965⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4515 u32 32) u96 96),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1417,(R (R Z5716 u32 32) u96 96),Z1417,Z1417⟩,⟨(R u109 Z2315 109),Z7159,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3082⟩,⟨⟨(R u80 Z708 80),(R Z4803 u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1593 93),Z6120,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),(R (R Z7515 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3357⟩,⟨⟨(R u84 Z1028 84),Z5159,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1863,(R (R Z6642 u44 44) u108 108),Z1863,Z1863⟩,⟨(R u113 Z2714 113),(R (R Z7698 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27034 ok27034)
