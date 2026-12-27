import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s23132 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17046683715) (lf 57349) (lf 57349)) (node (lf 31338833174565) (lf 9371765731446508404766) (lf 31338833174565) (lf 31338833174565)) (node (lf 15570903238) (lf 1130533264412213352) (lf 15570903238) (lf 15570903238)) (lf 69826975031351)) (node (node (lf 110512261111943) (lf 1144052856904466556) (lf 110512261111943) (lf 110512261111943)) (node (lf 385065) (lf 9298113881832055013440) (lf 385065) (lf 385065)) (node (lf 135804116066455) (lf 738672804811276310) (lf 135804116066455) (lf 135804116066455)) (lf 14093884496544902529118)) (node (node (lf 711647915559436422) (lf 105563585773596) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339772813353) (lf 1130485979774369812) (lf 31339772813353) (lf 31339772813353)) (node (lf 15906676901) (lf 129755660517446) (lf 15906676901) (lf 15906676901)) (lf 3162411)) (node (node (lf 1269787) (lf 136351522422836) (lf 1269787) (lf 1269787)) (node (lf 4362592311) (lf 138004682096678) (lf 4362592311) (lf 4362592311)) (lf 1957999) (lf 3424633))) (node (node (node (lf 1335435) (lf 819747502097350696) (lf 1335435) (lf 1335435)) (node (lf 57728185999369) (lf 7379517376979811090472) (lf 57728185999369) (lf 57728185999369)) (node (lf 12249124504285601153092) (lf 9127116808) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 140204310192311)) (node (node (lf 11476787339) (lf 139647641436176) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 137997836648456) (lf 12148170899) (lf 12148170899)) (node (lf 1728667) (lf 1107975676205776932) (lf 1728667) (lf 1728667)) (lf 3162371)) (node (node (lf 1543675923) (lf 112160789856286) (lf 1543675923) (lf 1543675923)) (node (lf 106115288703145) (lf 1130493676490096662) (lf 106115288703145) (lf 106115288703145)) (node (lf 15638257863) (lf 135255768875116) (lf 15638257863) (lf 15638257863)) (lf 3178821)) (node (node (lf 10551816850382935736334) (lf 117660629778496) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819226783) (lf 1098979474550980664) (lf 12819226783) (lf 12819226783)) (lf 7449976937) (lf 3506559))) (node (node (node (lf 11074084997) (lf 900815593925050414) (lf 11074084997) (lf 11074084997)) (node (lf 15772016811) (lf 9372062974519473537064) (lf 15772016811) (lf 15772016811)) (node (lf 14430150867) (lf 90169349013516) (lf 14430150867) (lf 14430150867)) (lf 66528306077753)) (node (node (lf 112710479093899) (lf 7895963147455695224848) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702322573461) (lf 738675560435449868) (lf 134702322573461) (lf 134702322573461)) (node (lf 843877) (lf 557094) (lf 843877) (lf 843877)) (lf 3293449)) (node (node (lf 117108525670547) (lf 138549740404776) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056381) (lf 1098963531296833558) (lf 2056381) (lf 2056381)) (lf 1117020816129425608) (lf 3539285)) (node (node (lf 105563720745104) (lf 16643981390) (lf 105563720745104) (lf 105563720745104)) (node (lf 97926681115943860034904130) (lf 138005219033156) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 68727329415221) (lf 1134996725959720976))) (node (node (node (lf 9597689991) (lf 109962102161480) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 9371846805035894243374) (lf 1433647) (lf 1433647)) (node (lf 16376307922) (lf 134149948997646) (lf 16376307922) (lf 16376307922)) (lf 1024123)) (node (node (lf 25840603766799) (lf 9150395787665754980368) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633258007) (lf 828747553117241358) (lf 65424633258007) (lf 65424633258007)) (node (lf 1925283) (lf 130854232637496) (lf 1925283) (lf 1925283)) (lf 3359007)) (node (node (lf 47832446984199) (lf 105564793733166) (lf 47832446984199) (lf 47832446984199)) (node (lf 8389140541) (lf 1130537657895387172) (lf 8389140541) (lf 8389140541)) (lf 8389501005) (lf 3228003)) (node (node (lf 99517145063557) (lf 7379454319987958022172) (lf 99517145063557) (lf 99517145063557)) (node (lf 963880284776317062) (lf 16846225512) (lf 963880284776317062) (lf 963880284776317062)) (lf 139104664461525) (lf 12886237248)))) (node (node (node (node (lf 548871) (lf 756694358065217564) (lf 548871) (lf 548871)) (node (lf 2751782921) (lf 6420241649148895789096) (lf 2751782921) (lf 2751782921)) (node (lf 15570903176) (lf 1130538761970434152) (lf 15570903176) (lf 15570903176)) (lf 113038991888536552793096246)) (node (node (lf 756683911430455428) (lf 94567664025616) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4362444841) (lf 7896161336625625464904) (lf 4362444841) (lf 4362444841)) (node (lf 135254360244374) (lf 7305739397988488773654) (lf 135254360244374) (lf 135254360244374)) (lf 17114783983)) (node (node (lf 783713206178758790) (lf 116558702215196) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 66524279136297) (lf 828747553519894548) (lf 66524279136297) (lf 66524279136297)) (node (lf 7449944167) (lf 1044943972181147718) (lf 7449944167) (lf 7449944167)) (lf 3424567)) (node (node (lf 1302683) (lf 109963377180726) (lf 1302683) (lf 1302683)) (node (lf 4228309039) (lf 138005219033126) (lf 4228309039) (lf 4228309039)) (lf 7449731119) (lf 3375485))) (node (node (node (lf 1089541) (lf 1144006675268616232) (lf 1089541) (lf 1089541)) (node (lf 128105521160329) (lf 7822284270745919422504) (lf 128105521160329) (lf 128105521160329)) (node (lf 129756131049612) (lf 101164197019656) (lf 129756131049612) (lf 129756131049612)) (lf 9372063017957968232630)) (node (node (lf 15944059559947) (lf 6420178585559972954128) (lf 15944059559947) (lf 15944059559947)) (node (lf 16308920467) (lf 137997836812296) (lf 16308920467) (lf 16308920467)) (node (lf 6241820749) (lf 11006410788) (lf 6241820749) (lf 6241820749)) (lf 3260675)) (node (node (lf 12013723795) (lf 136350046027806) (lf 12013723795) (lf 12013723795)) (node (lf 864792845495992488) (lf 1130504671606538262) (lf 864792845495992488) (lf 864792845495992488)) (lf 1908841) (lf 3162439)) (node (node (lf 86441664369572064459407374) (lf 13422411848) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441187619047702584) (lf 108862053597252) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1990771) (lf 10939924496))) (node (node (node (lf 738671712145571973) (lf 963869287243235380) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 3020201997) (lf 9297969755648862617644) (lf 3020201997) (lf 3020201997)) (node (lf 14430134419) (lf 127552744914956) (lf 14430134419) (lf 14430134419)) (lf 13872496542763149099064)) (node (node (lf 95118293082253) (lf 7084324422609508073488) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915996881045) (lf 85221546950668) (lf 103915996881045) (lf 103915996881045)) (node (lf 106994141370981130044981282) (lf 15838576678) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211535)) (node (node (lf 117110136283269) (lf 100067101294636) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056383) (lf 90170355662884) (lf 2056383) (lf 2056383)) (lf 1117020815994978472) (lf 3277145)) (node (node (lf 352291) (lf 138552693194836) (lf 352291) (lf 352291)) (node (lf 97926681115943859833552900) (lf 138001997561926) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 68727329300533) (lf 10940039198))) (node (node (node (lf 13355835527) (lf 1144024269602144328) (lf 13355835527) (lf 13355835527)) (node (lf 7449468943) (lf 7822284277342989189172) (lf 7449468943) (lf 7449468943)) (node (lf 16376307860) (lf 6789077440436839301140) (lf 16376307860) (lf 16376307860)) (lf 2072827)) (node (node (lf 43432789794823) (lf 9150449830861283524624) (lf 43432789794823) (lf 43432789794823)) (node (lf 93696104730989123407855638) (lf 891797947900542990) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852597349) (lf 9076897063737167347768) (lf 7852597349) (lf 7852597349)) (lf 3490079)) (node (node (lf 100615985488019) (lf 116559910174766) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094009373) (lf 10402431014) (lf 4094009373) (lf 4094009373)) (lf 139104127639757) (lf 3211625)) (node (node (lf 8412490009117514285188) (lf 9150359765465805717532) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 16846274670) (lf 1646665) (lf 1646665)) (lf 9298276040563618513108) (lf 639043)))) (node (node (node (node (lf 1204357) (lf 107212853329948) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 7527046293573482151976) (lf 57727112241161) (lf 57727112241161)) (node (lf 7181295691) (lf 1108016360619688046) (lf 7181295691) (lf 7181295691)) (lf 136905775440087)) (node (node (lf 900812294115631238) (lf 105562780467216) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 532525) (lf 698139315229851656) (lf 532525) (lf 532525)) (node (lf 66526426865737) (lf 108861718052886) (lf 66526426865737) (lf 66526426865737)) (lf 2089213)) (node (node (lf 1140973577) (lf 139648446742556) (lf 1140973577) (lf 1140973577)) (node (lf 66524816023593) (lf 891797948303196180) (lf 66524816023593) (lf 66524816023593)) (node (lf 7986864231) (lf 16375513176) (lf 7986864231) (lf 7986864231)) (lf 3359035)) (node (node (lf 10478164980977407000588) (lf 117659958689846) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8523341871) (lf 1130512370469748792) (lf 8523341871) (lf 8523341871)) (lf 140203773485231) (lf 3473789))) (node (node (node (lf 4630585349) (lf 819749701120606252) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279962452104) (lf 9298059825442386935848) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 61028197523471) (lf 1044909887320522760) (lf 61028197523471) (lf 61028197523471)) (lf 2039929)) (node (node (lf 42333143965709) (lf 9150296708473952649232) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638464533) (lf 1071941932593037320) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241755165) (lf 129753378816036) (lf 6241755165) (lf 6241755165)) (lf 3350935)) (node (node (lf 1220629) (lf 95668786282536) (lf 1220629) (lf 1220629)) (node (lf 1116998273120764072) (lf 1130512368188047382) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 108807751456828358694338600) (lf 3293511)) (node (node (lf 10671595665) (lf 13690847308) (lf 10671595665) (lf 10671595665)) (node (lf 565315) (lf 10402594884) (lf 565315) (lf 565315)) (lf 16577880275) (lf 756694357259911184))) (node (node (node (lf 2617319431) (lf 963870386754863158) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884133) (lf 7379508373079091216430) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327135158341) (lf 90169483231246) (lf 64327135158341) (lf 64327135158341)) (lf 16712130793)) (node (node (lf 112711552835717) (lf 7084333429808762830864) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759956) (lf 16845471756) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1876163) (lf 1044936275599589432) (lf 1876163) (lf 1876163)) (lf 3162391)) (node (node (lf 954862087049461892) (lf 11543363628) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1400987) (lf 90170355908644) (lf 1400987) (lf 1400987)) (lf 16040960235) (lf 3391835)) (node (node (lf 1466531) (lf 138555109113976) (lf 1466531) (lf 1466531)) (node (lf 47834057990151) (lf 1130534361642156102) (lf 47834057990151) (lf 47834057990151)) (lf 136905641320629) (lf 11543085091))) (node (node (node (lf 9740061023700435124228) (lf 1117009266760155220) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 104465350082702) (lf 9372080995515052818484) (lf 104465350082702) (lf 104465350082702)) (node (lf 65426915254295) (lf 90169885884436) (lf 65426915254295) (lf 65426915254295)) (lf 2072701)) (node (node (lf 81605370723245044590043142) (lf 9298275985030361579536) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 855785096552530070) (lf 137998239465486) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 7315693605) (lf 720964) (lf 7315693605) (lf 7315693605)) (lf 3309861)) (node (node (lf 118208171532423) (lf 139649654702126) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559213) (lf 1269798) (lf 12953559213) (lf 12953559213)) (lf 139104127590573) (lf 3391851)) (node (node (lf 30239321546759) (lf 6715371534432717832222) (lf 30239321546759) (lf 30239321546759)) (node (lf 57730333745223) (lf 16510050422) (lf 57730333745223) (lf 57730333745223)) (lf 9298262528114529304756) (lf 16643981347)))) (node (node (node (node (lf 1204359) (lf 918823944785068062) (lf 1204359) (lf 1204359)) (node (lf 57727112224777) (lf 6715425583125804515368) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053954476615417994) (lf 738665108229881864) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 140204310421687)) (node (node (lf 2885804043) (lf 116557896908816) (lf 2885804043) (lf 2885804043)) (node (lf 335889) (lf 85221278269448) (lf 335889) (lf 335889)) (node (lf 680011) (lf 828752495148056612) (lf 680011) (lf 680011)) (lf 16980582593)) (node (node (lf 9731956873) (lf 98966650126366) (lf 9731956873) (lf 9731956873)) (node (lf 101717107974313) (lf 137998642118676) (lf 101717107974313) (lf 101717107974313)) (node (lf 7986798631) (lf 134155988795496) (lf 7986798631) (lf 7986798631)) (lf 3408193)) (node (node (lf 10537312397) (lf 109964048269376) (lf 10537312397) (lf 10537312397)) (node (lf 12953575583) (lf 138001058037816) (lf 12953575583) (lf 12953575583)) (lf 131407344877742) (lf 3383707))) (node (node (node (lf 4630683653) (lf 1135001675037114412) (lf 4630683653) (lf 4630683653)) (node (lf 11745468587) (lf 9298077839840896450600) (lf 11745468587) (lf 11745468587)) (node (lf 12322920488879339945998) (lf 129751499767816) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 66528440295513)) (node (node (lf 81000834017446539126980612) (lf 7084306408210998558736) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93091568025198314593337380) (lf 1107970729612066824) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376054815) (lf 12348489766) (lf 6376054815) (lf 6376054815)) (lf 3547567)) (node (node (lf 46731190509573) (lf 109962437656616) (lf 46731190509573) (lf 46731190509573)) (node (lf 1564861) (lf 1044920335768289302) (lf 1564861) (lf 1564861)) (lf 136904835899593) (lf 3490125)) (node (node (lf 1581215) (lf 138552156323916) (lf 1581215) (lf 1581215)) (node (lf 1630403) (lf 138004547862596) (lf 1630403) (lf 1630403)) (lf 2007157) (lf 819744752043212816))) (node (node (node (lf 4764852231) (lf 1116999922186387510) (lf 4764852231) (lf 4764852231)) (node (lf 1062944631225090188) (lf 9371765740242601426990) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327403610133) (lf 9530015758) (lf 64327403610133) (lf 64327403610133)) (lf 16712114361)) (node (node (lf 7527046286980976582794) (lf 9150368766067990708240) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1499191) (lf 1098963530625744908) (lf 1499191) (lf 1499191)) (node (lf 1892547) (lf 9076689898154307928120) (lf 1892547) (lf 1892547)) (lf 3391773)) (node (node (lf 30238650327059) (lf 138550008840236) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548349) (lf 137999715860516) (lf 1548349) (lf 1548349)) (lf 9224444023324234301610) (lf 3318163)) (node (node (lf 88255274414891845003001860) (lf 7379409283991684235292) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023060679) (lf 1130538759688732742) (lf 127008023060679) (lf 127008023060679)) (lf 139104933028053) (lf 12080930868))) (node (node (node (lf 9740205152083120300038) (lf 1135024764781297750) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 130854635823246) (lf 7896107283534492270646) (lf 130854635823246) (lf 130854635823246)) (node (lf 103367511432038939215151126) (lf 9002839851673342902292) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 114852565098911132447113276)) (node (node (lf 96217938927759) (lf 94568469331996) (lf 96217938927759) (lf 96217938927759)) (node (lf 1107989974287310998) (lf 1130534357884059662) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 15906709733) (lf 16375513156) (lf 15906709733) (lf 15906709733)) (lf 3227943)) (node (node (lf 963857191810515078) (lf 112162266251316) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980091061) (lf 127553751547942) (lf 16980091061) (lf 16980091061)) (lf 1135037413930598572) (lf 3252619)) (node (node (lf 88859811120682653817520134) (lf 9297933719155262193694) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166948361) (lf 130852286480472) (lf 48933166948361) (lf 48933166948361)) (lf 69827109511223) (lf 16912769148))))) (node (node (node (node (node (lf 90117) (lf 17047249022) (lf 90117) (lf 90117)) (node (lf 22542605918217) (lf 7822320294045380313118) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490503816) (lf 1071984265065775208) (lf 13490503816) (lf 13490503816)) (lf 65427854778423)) (node (node (lf 92918464454789) (lf 85771570872336) (lf 92918464454789) (lf 92918464454789)) (node (lf 4362461201) (lf 9298276011418640646208) (lf 4362461201) (lf 4362461201)) (node (lf 135254360342726) (lf 90170020102166) (lf 135254360342726) (lf 135254360342726)) (lf 14093884496544902529086)) (node (node (lf 783705509597364358) (lf 109961632350236) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 66524279136309) (lf 1130493676355878932) (lf 66524279136309) (lf 66524279136309)) (node (lf 16443547813) (lf 130855172161606) (lf 16443547813) (lf 16443547813)) (lf 3244331)) (node (node (lf 237595) (lf 138550545711156) (lf 237595) (lf 237595)) (node (lf 4362592303) (lf 134150821412902) (lf 4362592303) (lf 4362592303)) (lf 7449960527) (lf 3449251))) (node (node (node (lf 1597579) (lf 918841537642201128) (lf 1597579) (lf 1597579)) (node (lf 101716168319113) (lf 819747496393097256) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249124504285601153036) (lf 1044909887320277000) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 135805189939383)) (node (node (lf 13624270987) (lf 6198808649475800924176) (lf 13624270987) (lf 13624270987)) (node (lf 16308936883) (lf 1130512367248523272) (lf 16308936883) (lf 16308936883)) (node (lf 2056395) (lf 101166076067876) (lf 2056395) (lf 2056395)) (lf 3187075)) (node (node (lf 10134659219) (lf 10603839518) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184565) (lf 85222217793558) (lf 136902151184565) (lf 136902151184565)) (node (lf 16577847527) (lf 134156391448686) (lf 16577847527) (lf 16577847527)) (lf 3195205)) (node (node (lf 10551960965571011592206) (lf 136352327729216) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325167) (lf 1130537659237564472) (lf 17114325167) (lf 17114325167)) (lf 909421) (lf 3539327))) (node (node (node (lf 10000375941) (lf 954870335063883822) (lf 10000375941) (lf 10000375941)) (node (lf 15771984011) (lf 9372080988917983051816) (lf 15771984011) (lf 15771984011)) (node (lf 16309199059) (lf 828739301813977100) (lf 16309199059) (lf 16309199059)) (lf 66528305946681)) (node (node (lf 112711552835723) (lf 9150341744470226436112) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973625493) (lf 1130493675819008012) (lf 101716973625493) (lf 101716973625493)) (node (lf 942181) (lf 13288128550) (lf 942181) (lf 942181)) (lf 3326217)) (node (node (lf 117110136283283) (lf 139649252048936) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564851) (lf 1130537656955863062) (lf 1564851) (lf 1564851)) (lf 1117020816129425576) (lf 3424599)) (node (node (lf 1335331) (lf 16912449614) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 13288824902) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 68727597867093) (lf 1144003925214478352))) (node (node (node (lf 10134560903) (lf 109964249645128) (lf 10134560903) (lf 10134560903)) (node (lf 3154468903) (lf 954858784151945262) (lf 3154468903) (lf 3154468903)) (node (lf 14295908500) (lf 135249460641806) (lf 14295908500) (lf 14295908500)) (lf 1040507)) (node (node (lf 43432789811215) (lf 9297969740255699828752) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424633159703) (lf 1130504671069667342) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990819) (lf 134152767569976) (lf 1990819) (lf 1990819)) (lf 3408159)) (node (node (lf 10256777031044682629126) (lf 109962840309806) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4094074925) (lf 1130538757407031332) (lf 4094074925) (lf 4094074925)) (lf 8389500973) (lf 3309923)) (node (node (lf 125906229469349) (lf 7895963154052764991516) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035937878814244998) (lf 15838961772) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 139104664461493) (lf 12885450816)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878294296783290396) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 6641602578033813061672) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 1130537662727225452) (lf 1663051) (lf 1663051)) (lf 140204444672243)) (node (node (lf 900799099506311300) (lf 95667175669776) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3020234769) (lf 90170356359204) (lf 3020234769) (lf 3020234769)) (node (lf 1108003719927611542) (lf 101165136543766) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17114783935)) (node (node (lf 1187857) (lf 117658213859356) (lf 1187857) (lf 1187857)) (node (lf 35737953542185) (lf 1130504671472320532) (lf 35737953542185) (lf 35737953542185)) (node (lf 7986815079) (lf 15570108504) (lf 7986815079) (lf 7986815079)) (lf 3178809)) (node (node (lf 1269907) (lf 112162400469046) (lf 1269907) (lf 1269907)) (node (lf 4228309023) (lf 101165472186424) (lf 4228309023) (lf 4228309023)) (lf 69826438324303) (lf 3391869))) (node (node (node (lf 872488965) (lf 783720904101576748) (lf 872488965) (lf 872488965)) (node (lf 101166412497032) (lf 9298023796645367906344) (lf 101166412497032) (lf 101166412497032)) (node (lf 129756131049612) (lf 8560117987306438590472) (lf 129756131049612) (lf 129756131049612)) (lf 9150697582724241866934)) (node (node (lf 42333143932939) (lf 6715326490739862650896) (lf 42333143932939) (lf 42333143932939)) (node (lf 8929043885775664726162) (lf 1044920334828765192) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8389369941) (lf 108862657576996) (lf 8389369941) (lf 8389369941)) (lf 3285391)) (node (node (lf 14161207443) (lf 138549069316126) (lf 14161207443) (lf 14161207443)) (node (lf 1116998273120780468) (lf 85222218039318) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 7047258153) (lf 3211591)) (node (node (lf 10671546511) (lf 136352864600136) (lf 10671546511) (lf 10671546511)) (node (lf 1581247) (lf 138001997414468) (lf 1581247) (lf 1581247)) (lf 7986913395) (lf 9664225296))) (node (node (node (lf 1105927) (lf 1116991674574110772) (lf 1105927) (lf 1105927)) (node (lf 7315234853) (lf 7379517379178834346028) (lf 7315234853) (lf 7315234853)) (node (lf 16309182611) (lf 129751768203276) (lf 16309182611) (lf 16309182611)) (lf 16712130805)) (node (node (lf 112711552868493) (lf 7379472327789397770256) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322458773) (lf 137998105083916) (lf 134702322458773) (lf 134702322458773)) (node (lf 1892581) (lf 15972810790) (lf 1892581) (lf 1892581)) (lf 3244303)) (node (node (lf 810733704834072708) (lf 105564659515436) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1466539) (lf 137999715450916) (lf 1466539) (lf 1466539)) (lf 1925227) (lf 3293529)) (node (node (lf 417827) (lf 136353804124246) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 1044943975603830854) (lf 1630279) (lf 1630279)) (lf 68727329169461) (lf 10603749406))) (node (node (node (lf 13355901063) (lf 1144026466477916236) (lf 13355901063) (lf 13355901063)) (node (lf 61026049810471) (lf 9150449850652492824628) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761367) (lf 9002686729286012026900) (lf 1761367) (lf 1761367)) (lf 2089211)) (node (node (lf 43433863667727) (lf 900799095546380304) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669463) (lf 1130512367651176462) (lf 135802102669463) (lf 135802102669463)) (node (lf 7047258181) (lf 13288128580) (lf 7047258181) (lf 7047258181)) (lf 3522847)) (node (node (lf 118208171532435) (lf 117659421818926) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107757) (lf 16844881958) (lf 8389107757) (lf 8389107757)) (lf 139104127639725) (lf 3260777)) (node (node (lf 8412526037914533249156) (lf 9297933718055750565916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933166964805) (lf 16375832692) (lf 48933166964805) (lf 48933166964805)) (lf 9298276040563618513076) (lf 14228414548)))) (node (node (node (node (lf 1335429) (lf 1144003926019784732) (lf 1335429) (lf 1335429)) (node (lf 3825541157) (lf 7822194198753371848744) (lf 3825541157) (lf 3825541157)) (node (lf 15772262603) (lf 1130538762373087342) (lf 15772262603) (lf 15772262603)) (lf 136905775440055)) (node (node (lf 900812294115631236) (lf 109960827043856) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 368657) (lf 1130485978969063432) (lf 368657) (lf 368657)) (node (lf 12691900403601495457864) (lf 10067050518) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 2089209)) (node (node (lf 1140957193) (lf 92369580261406) (lf 1140957193) (lf 1140957193)) (node (lf 94300641436780481776877608) (lf 1130512368053829652) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 7449927751) (lf 16509747288) (lf 7449927751) (lf 7449927751)) (lf 3391803)) (node (node (lf 10478164998020038606868) (lf 136351656640566) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523341855) (lf 12349300792) (lf 8523341855) (lf 8523341855)) (lf 140203773452463) (lf 3506557))) (node (node (node (lf 1409392645) (lf 864785697394393132) (lf 1409392645) (lf 1409392645)) (node (lf 127555698237576) (lf 9371846801737359360040) (lf 127555698237576) (lf 127555698237576)) (node (lf 12322920488879339946054) (lf 108860778528776) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 66528440393833)) (node (node (lf 42334217707533) (lf 9297870661063897497616) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864357) (lf 1130534357481406472) (lf 64325255864357) (lf 64325255864357)) (node (lf 8389369885) (lf 130852890460196) (lf 8389369885) (lf 8389369885)) (lf 3449251)) (node (node (lf 29139004465171) (lf 98967321215016) (lf 29139004465171) (lf 29139004465171)) (node (lf 516147) (lf 10403102742) (lf 516147) (lf 516147)) (lf 136904835915977) (lf 3342663)) (node (node (lf 1302685) (lf 116561923440716) (lf 1302685) (lf 1302685)) (node (lf 581699) (lf 16845045828) (lf 581699) (lf 581699)) (lf 16577880243) (lf 774708755769425936))) (node (node (node (lf 4764803079) (lf 963877534855512118) (lf 4764803079) (lf 4764803079)) (node (lf 130303739076749) (lf 819750794927980590) (lf 130303739076749) (lf 130303739076749)) (node (lf 46734814781461) (lf 9529769998) (lf 46734814781461) (lf 46734814781461)) (lf 16712130745)) (node (node (lf 112711552966797) (lf 7379481334988652527632) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002839869819446395028) (lf 1044920335097200652) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1876131) (lf 108863999754296) (lf 1876131) (lf 1876131)) (lf 3277079)) (node (node (lf 7822230220957683957892) (lf 116559775957036) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056363) (lf 137999715696676) (lf 2056363) (lf 2056363)) (lf 15906726091) (lf 3473755)) (node (node (lf 1351717) (lf 139654620758136) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 1098987171132375110) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 139104664576213) (lf 11544059948))) (node (node (node (lf 9740205138888510980100) (lf 1117009268907638868) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130854635823274) (lf 7527172402059630149686) (lf 130854635823274) (lf 130854635823274)) (node (lf 65426780905495) (lf 828743699055034388) (lf 65426780905495) (lf 65426780905495)) (lf 14020088513050675347548)) (node (node (lf 87420906365067) (lf 9372062961325334003728) (lf 87420906365067) (lf 87420906365067)) (node (lf 1107989974287311026) (lf 1044920335231418382) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 7852564549) (lf 15570108484) (lf 7852564549) (lf 7852564549)) (lf 3326245)) (node (node (lf 118209782210711) (lf 100067638165556) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980123837) (lf 2056230) (lf 16980123837) (lf 16980123837)) (lf 130307497500845) (lf 3285391)) (node (node (lf 88858040197222780681601030) (lf 7379454321087469649950) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964745) (lf 16846340214) (lf 48933166964745) (lf 48933166964745)) (lf 9298276040562678857908) (lf 16644333688)))) (node (node (node (node (lf 1335431) (lf 1134996726899245086) (lf 1335431) (lf 1335431)) (node (lf 3825541129) (lf 7084360464600666636328) (lf 3825541129) (lf 3825541129)) (node (lf 1679437) (lf 6789140484234552836104) (lf 1679437) (lf 1679437)) (lf 135805995245751)) (node (node (lf 5033287691) (lf 117657408552976) (lf 5033287691) (lf 5033287691)) (node (lf 532497) (lf 137997836402696) (lf 532497) (lf 532497)) (node (lf 104576584825608356753915930) (lf 11006165028) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2072769)) (node (node (lf 9731940489) (lf 100066161770526) (lf 9731940489) (lf 9731940489)) (node (lf 136901614297269) (lf 1130537656821645332) (lf 136901614297269) (lf 136901614297269)) (node (lf 6912794663) (lf 135255500439656) (lf 6912794663) (lf 6912794663)) (lf 3440961)) (node (node (lf 12684861581) (lf 112163071557696) (lf 12684861581) (lf 12684861581)) (node (lf 12819292335) (lf 1044936279022436408) (lf 12819292335) (lf 12819292335)) (lf 139654017663150) (lf 3408255))) (node (node (node (lf 4630814725) (lf 1144008874291871788) (lf 4630814725) (lf 4630814725)) (node (lf 11611234443) (lf 963862685006020648) (lf 11611234443) (lf 11611234443)) (node (lf 12322920488879339913230) (lf 130851011411976) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 66528440295481)) (node (node (lf 95117487743115) (lf 7379454313390888255504) (lf 95117487743115) (lf 95117487743115)) (node (lf 101716973740197) (lf 1130538755527983112) (lf 101716973740197) (lf 101716973740197)) (node (lf 8523604047) (lf 1044936275599491110) (lf 8523604047) (lf 8523604047)) (lf 3178761)) (node (node (lf 46732801187861) (lf 112161460944936) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548467) (lf 1130531059885998102) (lf 1548467) (lf 1548467)) (lf 136904835899561) (lf 3359055)) (node (node (lf 1286289) (lf 139651667968076) (lf 1286289) (lf 1286289)) (node (lf 1663171) (lf 138004682096708) (lf 1663171) (lf 1663171)) (lf 68727597867123) (lf 864780748316999696))) (node (node (node (lf 2617434119) (lf 1135007172595253302) (lf 2617434119) (lf 2617434119)) (node (lf 1062952877763674252) (lf 9150449847353957941294) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327135043605) (lf 9530179598) (lf 64327135043605) (lf 64327135043605)) (lf 136905641238713)) (node (node (lf 7527046286980775231620) (lf 9297942718657935556624) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339772698647) (lf 698140415144149006) (lf 31339772698647) (lf 31339772698647)) (node (lf 1892515) (lf 12348751928) (lf 1892515) (lf 1892515)) (lf 3473693)) (node (node (lf 47830836371475) (lf 139649520484396) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362575925) (lf 1130531060825522212) (lf 4362575925) (lf 4362575925)) (lf 1941613) (lf 3514795)) (node (node (lf 99517413531813) (lf 6346436651858344083484) (lf 99517413531813) (lf 99517413531813)) (node (lf 118210990497927) (lf 1269848) (lf 118210990497927) (lf 118210990497927)) (lf 136905641205973) (lf 12214255651))) (node (node (node (lf 9740205152083120300036) (lf 1144031964036055126) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1071961176664260750) (lf 9298059833138968330294) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038389123694614) (lf 9076626827968315326484) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16980549869)) (node (node (lf 96217938911371) (lf 95667980976156) (lf 96217938911371) (lf 96217938911371)) (node (lf 1107989974220161174) (lf 1130537656418992142) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16443580645) (lf 127550328864836) (lf 16443580645) (lf 16443580645)) (lf 3260711)) (node (node (lf 963870386419851410) (lf 12080234548) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12684992669) (lf 138004279394342) (lf 12684992669) (lf 12684992669)) (lf 1067481769849749676) (lf 3277175)) (node (node (lf 88859811120685952352403462) (lf 7379481342685233922078) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 138004682096728) (lf 57729259970569) (lf 57729259970569)) (lf 66528440148023) (lf 16912449603))))) (node (node (node (node (node (lf 155653) (lf 734173611149213724) (lf 155653) (lf 155653)) (node (lf 57727112241189) (lf 9298059819944828796958) (lf 57727112241189) (lf 57727112241189)) (node (lf 127556839325832) (lf 1130534363923857512) (lf 127556839325832) (lf 127556839325832)) (lf 113039213253971786519593046)) (node (node (lf 110512261111941) (lf 86871082516496) (lf 110512261111941) (lf 110512261111941)) (node (lf 532527) (lf 9372081002112122585152) (lf 532527) (lf 532527)) (node (lf 118211594469526) (lf 9002749780780306956310) (lf 118211594469526) (lf 118211594469526)) (lf 14093884496544902398014)) (node (node (lf 783713206245908618) (lf 112160655638556) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 35737953558569) (lf 85222083575828) (lf 35737953558569) (lf 35737953558569)) (node (lf 1099008067021611172) (lf 134153707094086) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3424565)) (node (node (lf 253979) (lf 139650057355316) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 138005084799014) (lf 4362592287) (lf 4362592287)) (lf 8523735119) (lf 3187075))) (node (node (node (lf 1335443) (lf 1116985077504344104) (lf 1335443) (lf 1335443)) (node (lf 128105521160357) (lf 9371765736944066543656) (lf 128105521160357) (lf 128105521160357)) (node (lf 15839371466) (lf 828737102790721544) (lf 15839371466) (lf 15839371466)) (lf 9372063017957968363734)) (node (node (lf 7453250302387237781643) (lf 6420169578360718196752) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 10402988040) (lf 12282388627) (lf 12282388627)) (node (lf 1663131) (lf 8560118002699601379364) (lf 1663131) (lf 1663131)) (lf 3195139)) (node (node (lf 12013707411) (lf 116558836432926) (lf 12013707411) (lf 12013707411)) (node (lf 136901614280873) (lf 137998775926806) (lf 136901614280873) (lf 136901614280873)) (node (lf 16040911047) (lf 135255903092846) (lf 16040911047) (lf 16040911047)) (lf 3293509)) (node (node (lf 10551960982613777399830) (lf 138551351017536) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325151) (lf 1107986673805738040) (lf 17114325151) (lf 17114325151)) (lf 909417) (lf 1335363))) (node (node (node (lf 11074117765) (lf 1144021519413788718) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 7084333445201925619756) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 101164465455116) (lf 14295916691) (lf 14295916691)) (lf 66527500640313)) (node (node (lf 95117487743109) (lf 9297915697060171284496) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702591025317) (lf 85221546704908) (lf 134702591025317) (lf 134702591025317)) (node (lf 827427) (lf 720934) (lf 827427) (lf 827427)) (lf 3178765)) (node (node (lf 117108525670533) (lf 95669054717996) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564843) (lf 1107970730551590934) (lf 1564843) (lf 1564843)) (lf 1049465172316979368) (lf 3178841)) (node (node (lf 303139) (lf 17046683726) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 16845946950) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 68727597867061) (lf 10940022812))) (node (node (node (lf 13355786375) (lf 963880284506996808) (lf 13355786375) (lf 13355786375)) (node (lf 3154436111) (lf 7379517383576880857140) (lf 3154436111) (lf 3154436111)) (node (lf 134154714497172) (lf 6051207677487115059220) (lf 134154714497172) (lf 134154714497172)) (lf 1007731)) (node (node (lf 43433863553039) (lf 9150404794865009737744) (lf 43433863553039) (lf 43433863553039)) (node (lf 93694038668630720082395158) (lf 85221681168398) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8929278100447367282850) (lf 135252279214136) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440927)) (node (node (lf 10256777044238822162438) (lf 112161863598126) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094074909) (lf 101165472088102) (lf 4094074909) (lf 4094074909)) (lf 7315497005) (lf 3342691)) (node (node (lf 99517413499013) (lf 9371702679952213475356) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466154191170060422) (lf 16846258284) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 139104664330421) (lf 13423370312)))) (node (node (node (node (lf 1106053) (lf 774708756574732316) (lf 1106053) (lf 1106053)) (node (lf 31338833174537) (lf 7084324435803647606824) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302231115) (lf 1099009161364930670) (lf 5302231115) (lf 5302231115)) (lf 136905775538391)) (node (node (lf 7379454313395251101828) (lf 98965710602256) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 368681) (lf 698134917183275016) (lf 368681) (lf 368681)) (node (lf 66526426882133) (lf 828744800714293270) (lf 66526426882133) (lf 66526426882133)) (lf 17114718399)) (node (node (lf 9346855575561) (lf 136349911810076) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524816023605) (lf 85222083821588) (lf 66524816023605) (lf 66524816023605)) (node (lf 7047274567) (lf 15838576728) (lf 7047274567) (lf 7047274567)) (lf 3277113)) (node (node (lf 1269899) (lf 12214452278) (lf 1269899) (lf 1269899)) (node (lf 8523341879) (lf 138001057873976) (lf 8523341879) (lf 8523341879)) (lf 61030076637231) (lf 3416479))) (node (node (node (lf 1409359877) (lf 878297596391964716) (lf 1409359877) (lf 1409359877)) (node (lf 127555698237604) (lf 7822320299542938452008) (lf 127555698237604) (lf 127555698237604)) (node (lf 15839371404) (lf 891787497708224520) (lf 15839371404) (lf 15839371404)) (lf 9372063017957162926262)) (node (node (lf 15944059559941) (lf 7084261372214724771856) (lf 15944059559941) (lf 15944059559941)) (node (lf 1482805) (lf 1130531058946473992) (lf 1482805) (lf 1482805)) (node (lf 6241820701) (lf 11006574628) (lf 6241820701) (lf 6241820701)) (lf 3293443)) (node (node (lf 14161436819) (lf 139648580960286) (lf 14161436819) (lf 14161436819)) (node (lf 1116994424628740264) (lf 137998776172566) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 8121032777) (lf 3227975)) (node (node (lf 12819095703) (lf 138551887888456) (lf 12819095703) (lf 12819095703)) (node (lf 1581245) (lf 1269828) (lf 1581245) (lf 1581245)) (lf 16577896691) (lf 13087408144))) (node (node (node (lf 1006706695) (lf 1144013272338382900) (lf 1006706695) (lf 1006706695)) (node (lf 7315234829) (lf 9298077842039919706156) (lf 7315234829) (lf 7315234829)) (node (lf 8929188018558074372242) (lf 82472901722126) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 136905775554793)) (node (node (lf 95118293049477) (lf 9297933711458680799248) (lf 95118293049477) (lf 95118293049477)) (node (lf 6936804533563976614036) (lf 891797947766325260) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1925349) (lf 891813885987291192) (lf 1925349) (lf 1925349)) (lf 3195157)) (node (node (lf 954848892909928580) (lf 109962706092076) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1466523) (lf 828752501791981604) (lf 1466523) (lf 1466523)) (lf 7449976939) (lf 3342681)) (node (node (lf 1351843) (lf 138552827412566) (lf 1351843) (lf 1351843)) (node (lf 47834058006599) (lf 1130531063107223622) (lf 47834058006599) (lf 47834058006599)) (lf 139104933028083) (lf 13087522846))) (node (node (node (lf 891795199122014343) (lf 117658683621454) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 61026049810447) (lf 9298023803242437673012) (lf 61026049810447) (lf 61026049810447)) (node (lf 65426915254343) (lf 9076473705580984451092) (lf 65426915254343) (lf 65426915254343)) (lf 2056435)) (node (node (lf 81604190059559036492267526) (lf 9150539902853831098384) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 135801968418967) (lf 10403037198) (lf 135801968418967) (lf 135801968418967)) (node (lf 7047258149) (lf 108857557303364) (lf 7047258149) (lf 7047258149)) (lf 3178789)) (node (node (lf 118209782145171) (lf 136351119769646) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107741) (lf 108862053597222) (lf 8389107741) (lf 8389107741)) (lf 130307900154029) (lf 3309929)) (node (node (lf 8412526040113556504708) (lf 7379517370382741323804) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 16846323828) (lf 57729259987013) (lf 57729259987013)) (lf 9298276040563618382004) (lf 14228676692)))) (node (node (node (node (lf 1597573) (lf 1144021518205829148) (lf 1597573) (lf 1597573)) (node (lf 2751766537) (lf 7084333443002902364200) (lf 2751766537) (lf 2751766537)) (node (lf 13758980235) (lf 1108019659154571380) (lf 13758980235) (lf 13758980235)) (lf 136905775308983)) (node (node (lf 1006739467) (lf 112159850332176) (lf 1006739467) (lf 1006739467)) (node (lf 4362412049) (lf 738675560167014408) (lf 4362412049) (lf 4362412049)) (node (lf 778333) (lf 135249997512726) (lf 778333) (lf 778333)) (lf 2089153)) (node (node (lf 79724190736521) (lf 94568603549726) (lf 79724190736521) (lf 79724190736521)) (node (lf 11511308765289750364200) (lf 10403086356) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 7449927719) (lf 129757942218856) (lf 7449927719) (lf 7449927719)) (lf 3350935)) (node (node (lf 10478164998020038606860) (lf 138550679928886) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575607) (lf 16845832248) (lf 12953575607) (lf 12953575607)) (lf 139654017663206) (lf 3539325))) (node (node (node (lf 2483134469) (lf 963864889196724268) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 7822338313941447966760) (lf 1400875) (lf 1400875)) (node (lf 12322848423038629232654) (lf 9127526408) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 66528440393817)) (node (node (lf 42333143932933) (lf 6420223621556246741008) (lf 42333143932933) (lf 42333143932933)) (node (lf 64325255864341) (lf 1098963530357309448) (lf 64325255864341) (lf 64325255864341)) (node (lf 6376054863) (lf 134151425392676) (lf 6376054863) (lf 6376054863)) (lf 3482023)) (node (node (lf 46731190509587) (lf 100066832859176) (lf 46731190509587) (lf 46731190509587)) (node (lf 417835) (lf 16845553686) (lf 417835) (lf 417835)) (lf 136904835915945) (lf 3375437)) (node (node (lf 12953313425) (lf 117661435084876) (lf 12953313425) (lf 12953313425)) (node (lf 614467) (lf 127553751547972) (lf 614467) (lf 614467)) (lf 16309182643) (lf 783715955024183312))) (node (node (node (lf 1543626759) (lf 1116992774085738550) (lf 1543626759) (lf 1543626759)) (node (lf 846771849111306380) (lf 7896026214343152943150) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327403610181) (lf 828740401325604878) (lf 64327403610181) (lf 64327403610181)) (lf 136905775456441)) (node (node (lf 6346382602072256233604) (lf 783705505234534416) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9002857884217955877012) (lf 1130533258238197772) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1925351) (lf 891813887195267128) (lf 1925351) (lf 1925351)) (lf 3326231)) (node (node (lf 954862087519248516) (lf 117659287601196) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 2056347) (lf 891802896575283236) (lf 2056347) (lf 2056347)) (lf 15906726059) (lf 3490139)) (node (node (lf 88255274414894044227608610) (lf 139654889193596) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 98531217821732469624815622) (lf 1130537660177088582) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 139104664576181) (lf 11677319203))) (node (node (node (lf 79791760605864921497911300) (lf 1135023667417153620) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130853629149326) (lf 900819986267308086) (lf 130853629149326) (lf 130853629149326)) (node (lf 103367511432038939215151174) (lf 1098959680723795988) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 14020088513050675216444)) (node (node (lf 96216999387275) (lf 86871887822876) (lf 96216999387275) (lf 96216999387275)) (node (lf 9076653869361651925142) (lf 1130531059349127182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852564517) (lf 15838576708) (lf 7852564517) (lf 7852564517)) (lf 3162407)) (node (node (lf 118209782145159) (lf 105565196386356) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685058221) (lf 10402594854) (lf 12685058221) (lf 12685058221)) (lf 139104127393965) (lf 3482023)) (node (node (lf 88859811120685952419553314) (lf 7895963155152276619294) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259986953) (lf 127553751547992) (lf 57729259986953) (lf 57729259986953)) (lf 2023543) (lf 16643981379)))) (node (node (node (node (lf 1597575) (lf 1144003926154002462) (lf 1597575) (lf 1597575)) (node (lf 7046897705) (lf 7379508369780556333096) (lf 7046897705) (lf 7046897705)) (node (lf 42336231399437) (lf 90169080578056) (lf 42336231399437) (lf 42336231399437)) (lf 140204310323415)) (node (node (lf 9597722763) (lf 136349106503696) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 828747552714588168) (lf 3691421747) (lf 3691421747)) (node (lf 1728715) (lf 1044925280483065892) (lf 1728715) (lf 1728715)) (lf 2040001)) (node (node (lf 79724123619464) (lf 105563719991326) (lf 79724123619464) (lf 79724123619464)) (node (lf 106115288719529) (lf 1130538756333289492) (lf 106115288719529) (lf 106115288719529)) (node (lf 16040927463) (lf 130857722298476) (lf 16040927463) (lf 16040927463)) (lf 3522881)) (node (node (lf 846763051944411276) (lf 12885540928) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292319) (lf 1130531062167699512) (lf 12819292319) (lf 12819292319)) (lf 139654017630382) (lf 3441023))) (node (node (node (lf 9463472261) (lf 864786796906020910) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 9298113868637915480104) (lf 15772000427) (lf 15772000427)) (node (lf 1728595) (lf 134149546344456) (lf 1728595) (lf 1728595)) (lf 66528440164409)) (node (node (lf 112709673787531) (lf 756683907470262288) (lf 112709673787531) (lf 112709673787531)) (node (lf 99517816152213) (lf 698136016963354636) (lf 99517816152213) (lf 99517816152213)) (node (lf 6375989279) (lf 1098979471933243430) (lf 6375989279) (lf 6375989279)) (lf 3211529)) (node (node (lf 10182981046450943836164) (lf 11274928168) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1548459) (lf 1071941933532561430) (lf 1548459) (lf 1548459)) (lf 128108474212521) (lf 3457359)) (node (node (lf 1581213) (lf 14227767374) (lf 1581213) (lf 1581213)) (node (lf 1728707) (lf 134150821412932) (lf 1728707) (lf 1728707)) (lf 66528306159701) (lf 900799095143424016))) (node (node (node (lf 4764917767) (lf 1144014371850010678) (lf 4764917767) (lf 4764917767)) (node (lf 8707709974640019669132) (lf 900815588220796974) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974726248130400632900) (lf 129751902421006) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16712016057)) (node (node (lf 7527046286980976582788) (lf 7379508356586416799760) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 65424767508519) (lf 85221680922638) (lf 65424767508519) (lf 65424767508519)) (node (lf 1990891) (lf 127555697705016) (lf 1990891) (lf 1990891)) (lf 3490077)) (node (node (lf 47830836371463) (lf 98967723868206) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362575917) (lf 1130533259848810532) (lf 4362575917) (lf 4362575917)) (lf 8389501035) (lf 3162467)) (node (node (lf 95119098552453) (lf 6715371533333206204444) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023044231) (lf 2056280) (lf 127008023044231) (lf 127008023044231)) (lf 136905641205941) (lf 12215148598))) (node (node (node (lf 92918464454791) (lf 1144050655733727352) (lf 92918464454791) (lf 92918464454791)) (node (lf 4362461229) (lf 9371846809433940754486) (lf 4362461229) (lf 4362461229)) (node (lf 135804116164807) (lf 134150351650836) (lf 135804116164807) (lf 135804116164807)) (lf 1139548161054703804)) (node (node (lf 96217938911367) (lf 98966515908636) (lf 96217938911367) (lf 96217938911367)) (node (lf 1515577) (lf 1130538755930636302) (lf 1515577) (lf 1515577)) (node (lf 15638241445) (lf 13288276038) (lf 15638241445) (lf 15638241445)) (lf 3309863)) (node (node (lf 963870385950048390) (lf 116560312827956) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091053) (lf 138004547862566) (lf 16980091053) (lf 16980091053)) (lf 1135037413930401964) (lf 3309943)) (node (node (lf 1384489) (lf 7379508364282998194206) (lf 1384489) (lf 1384489)) (node (lf 57730333745161) (lf 138005084799064) (lf 57730333745161) (lf 57730333745161)) (lf 69826975260759) (lf 17046683683))))) (node (node (node (node (node (lf 155655) (lf 878288799225069596) (lf 155655) (lf 155655)) (node (lf 3825541159) (lf 1144001175227056158) (lf 3825541159) (lf 3825541159)) (node (lf 127556839325832) (lf 1108013062084804712) (lf 127556839325832) (lf 127556839325832)) (lf 113039213253971786519593014)) (node (node (lf 110512261177481) (lf 92368640737296) (lf 110512261177481) (lf 110512261177481)) (node (lf 385041) (lf 1144024264971239496) (lf 385041) (lf 385041)) (node (lf 135254360342678) (lf 9076536757075279380502) (lf 135254360342678) (lf 135254360342678)) (lf 14093884496544365527102)) (node (node (lf 783713206245908614) (lf 10469621788) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 66524816023607) (lf 137998641709076) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892455) (lf 135253218738246) (lf 1892455) (lf 1892455)) (lf 3359031)) (node (node (lf 1286299) (lf 105565330604086) (lf 1286299) (lf 1286299)) (node (lf 8523358271) (lf 135250333057062) (lf 8523358271) (lf 8523358271)) (lf 8523735087) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 1134999476013858856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447385737) (lf 7379562412976084877352) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758972044) (lf 7305739390291907379208) (lf 13758972044) (lf 13758972044)) (lf 9372063017957968363702)) (node (node (lf 1155085) (lf 9297861653864642740240) (lf 1155085) (lf 1155085)) (node (lf 16308953267) (lf 16845438984) (lf 16308953267) (lf 16308953267)) (node (lf 137453047988378) (lf 9076626836764408348708) (lf 137453047988378) (lf 137453047988378)) (lf 3227907)) (node (node (lf 14161191059) (lf 117658348077086) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184553) (lf 828747553654112278) (lf 136902151184553) (lf 136902151184553)) (lf 16577781959) (lf 3342661)) (node (node (lf 10551960982613777399822) (lf 139650862661696) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 1130538758749208632) (lf 1581121) (lf 1581121)) (lf 893033) (lf 116561319460899))) (node (node (node (lf 11074183301) (lf 954862087988478004) (lf 11074183301) (lf 11074183301)) (node (lf 7315234859) (lf 7084360466799689891884) (lf 7315234859) (lf 7315234859)) (node (lf 16309215443) (lf 9395961868) (lf 16309215443) (lf 16309215443)) (lf 13872496543863466164280)) (node (node (lf 112709673787525) (lf 6420241635954756255760) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702591025301) (lf 828747552983023628) (lf 134702591025301) (lf 134702591025301)) (node (lf 843843) (lf 15570108454) (lf 843843) (lf 843843)) (lf 3162383)) (node (node (lf 117110136348821) (lf 98967589650476) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564827) (lf 1130538756467507222) (lf 1564827) (lf 1564827)) (lf 1117020816129196200) (lf 3211609)) (node (node (lf 319523) (lf 117661971955796) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 108862053744710) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 66528305913909) (lf 10469531676))) (node (node (node (lf 10134610055) (lf 1144024267454660680) (lf 10134610055) (lf 10134610055)) (node (lf 7449468967) (lf 7896026217641687826484) (lf 7449468967) (lf 7449468967)) (node (lf 134154714497172) (lf 675621310516346900) (lf 134154714497172) (lf 134154714497172)) (lf 1007723)) (node (node (lf 43432789794827) (lf 9371765723749927010320) (lf 43432789794827) (lf 43432789794827)) (node (lf 93696104730989123407855654) (lf 137998239301646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1876069) (lf 1107986671322464312) (lf 1876069) (lf 1876069)) (lf 3473695)) (node (node (lf 10256777044239291965446) (lf 11677581358) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8389107765) (lf 138001057775654) (lf 8389107765) (lf 8389107765)) (lf 68726792233005) (lf 3178857)) (node (node (lf 125906229502117) (lf 7527046286976412385308) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575395639430) (lf 15973179502) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 134705544077493) (lf 1335374)))) (node (node (node (node (lf 1138821) (lf 878307490923020316) (lf 1138821) (lf 1138821)) (node (lf 57728185999399) (lf 7379472340983537303592) (lf 57728185999399) (lf 57728185999399)) (node (lf 7181279307) (lf 1130537662861443182) (lf 7181279307) (lf 7181279307)) (lf 136905775538359)) (node (node (lf 900812293645844612) (lf 100065222246416) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362444817) (lf 1130481580922486792) (lf 4362444817) (lf 4362444817)) (node (lf 66526426882121) (lf 9076626829067826954262) (lf 66526426882121) (lf 66526426882121)) (lf 1148555360443678910)) (node (node (lf 1140973581) (lf 138548935098396) (lf 1140973581) (lf 1140973581)) (node (lf 66524279119913) (lf 137998641954836) (lf 66524279119913) (lf 66524279119913)) (node (lf 7047274535) (lf 15972810840) (lf 7047274535) (lf 7047274535)) (lf 3309881)) (node (node (lf 1286173) (lf 116560447045686) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 891813891691561016) (lf 4228243487) (lf 4228243487)) (lf 69826438094895) (lf 3441021))) (node (node (node (lf 2483101701) (lf 810742501865848876) (lf 2483101701) (lf 2483101701)) (node (lf 127554691563656) (lf 7896107275837910876200) (lf 127554691563656) (lf 127554691563656)) (node (lf 43435743043599) (lf 9127362568) (lf 43435743043599) (lf 43435743043599)) (lf 9372058511608756486326)) (node (node (lf 24740957921293) (lf 7379409277394614468624) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987412501) (lf 1130533257969762312) (lf 64324987412501) (lf 64324987412501)) (node (lf 8389369933) (lf 127554355527716) (lf 8389369933) (lf 8389369933)) (lf 3326211)) (node (node (lf 7748434236364146507923) (lf 94569274638376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1116998273120780456) (lf 891797948437413910) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 7047028777) (lf 3260743)) (node (node (lf 855771350710796430) (lf 139651399532616) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581241) (lf 2056260) (lf 1581241) (lf 1581241)) (lf 16443662515) (lf 878287698908119056))) (node (node (node (lf 1543577607) (lf 900827140072210486) (lf 1543577607) (lf 1543577607)) (node (lf 130303739125925) (lf 9372080991117006307372) (lf 130303739125925) (lf 130303739125925)) (node (lf 1744981) (lf 6789140487533087719438) (lf 1744981) (lf 1744981)) (lf 136905775554745)) (node (node (lf 112710479093893) (lf 6715398548333900709904) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857885867424759972) (lf 10403020812) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1990885) (lf 12348588088) (lf 1990885) (lf 1990885)) (lf 3277077)) (node (node (lf 954862087519248530) (lf 112161729380396) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 2056371) (lf 1130504672546062372) (lf 2056371) (lf 2056371)) (lf 109412288176133265261412394) (lf 3359067)) (node (node (lf 1400995) (lf 139652339056726) (lf 1400995) (lf 1400995)) (node (lf 56630687948871) (lf 1071965573368102982) (lf 56630687948871) (lf 56630687948871)) (lf 136905641320661) (lf 11275624488))) (node (node (node (lf 1122313) (lf 138551552344142) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 9150539922645040398388) (lf 61026049777679) (lf 61026049777679)) (node (lf 48934106488855) (lf 738671705299648532) (lf 48934106488855) (lf 48934106488855)) (lf 2056427)) (node (node (lf 81605370723237347941498886) (lf 9298113855443775946768) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 135802505322647) (lf 16845488142) (lf 135802505322647) (lf 135802505322647)) (node (lf 7315693637) (lf 1044943972181000260) (lf 7315693637) (lf 7315693637)) (lf 3195173)) (node (node (lf 100615985488007) (lf 138550143057966) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559221) (lf 138001997414438) (lf 12953559221) (lf 12953559221)) (lf 139104127590605) (lf 3342697)) (node (node (lf 30239724216359) (lf 9298023790048298139676) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 16509747227) (lf 40136939708425) (lf 40136939708425)) (lf 9150688575524852891828) (lf 14362632278)))) (node (node (node (node (lf 1138823) (lf 900809546275553310) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 7379481348182792060968) (lf 7046766629) (lf 7046766629)) (node (lf 15772246155) (lf 1130538762775740532) (lf 15772246155) (lf 15772246155)) (lf 140204310421719)) (node (node (lf 2885787659) (lf 9664315408) (lf 2885787659) (lf 2885787659)) (node (lf 532521) (lf 1130493675550572552) (lf 532521) (lf 532521)) (node (lf 778315) (lf 1107967979624792086) (lf 778315) (lf 778315)) (lf 2072825)) (node (node (lf 9731956877) (lf 95668115193886) (lf 9731956877) (lf 9731956877)) (node (lf 106115288719541) (lf 16845537300) (lf 106115288719541) (lf 106115288719541)) (node (lf 7986798663) (lf 130857453863016) (lf 7986798663) (lf 7986798663)) (lf 3375425)) (node (node (lf 85837127663780156267462668) (lf 139650191573046) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575599) (lf 101165472350264) (lf 12953575599) (lf 12953575599)) (lf 1144045712696983726) (lf 3359103))) (node (node (node (lf 4630618117) (lf 1116987276527599660) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 9150503887250951602216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12322920480632667160590) (lf 127552476479496) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 66528440393785)) (node (node (lf 42334217805837) (lf 6715371526736136437776) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987297813) (lf 1130537656016338952) (lf 64324987297813) (lf 64324987297813)) (node (lf 8523604055) (lf 135250937036836) (lf 8523604055) (lf 8523604055)) (lf 3514795)) (node (node (lf 29139004465157) (lf 105564391079976) (lf 29139004465157) (lf 29139004465157)) (node (lf 94905178124558540946620442) (lf 137998776336406) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 128108608430249) (lf 3457357)) (node (node (lf 1302673) (lf 136353133035596) (lf 1302673) (lf 1302673)) (node (lf 680003) (lf 138004279394372) (lf 680003) (lf 680003)) (lf 9224480056519836713138) (lf 878297594512916496))) (node (node (node (lf 2617368583) (lf 1116992771199623222) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877763674276) (lf 9150404811357684154414) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48933972254741) (lf 101164599672846) (lf 48933972254741) (lf 48933972254741)) (lf 16712114409)) (node (node (lf 7526974222789667537028) (lf 7895990169053459496976) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9002857885867424645268) (lf 1071941932861472780) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1990887) (lf 8560181064089500958776) (lf 1990887) (lf 1990887)) (lf 3375389)) (node (node (lf 1237015) (lf 136350985551916) (lf 1237015) (lf 1237015)) (node (lf 9224227824150015983770) (lf 1130512369127571492) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16040943819) (lf 3539291)) (node (node (lf 88255274378863047984037892) (lf 6198817663272125448220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768159698950) (lf 1107994370387132486) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 134706483601589) (lf 11678277678))) (node (node (node (lf 9740205152082650513412) (lf 1117010366271782998) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071961176664260750) (lf 7822320307239519846454) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103366625961301253300994070) (lf 1107966880112754708) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 14020088513050138345532)) (node (node (lf 96216999387271) (lf 92369446043676) (lf 96216999387271) (lf 96216999387271)) (node (lf 1107986675685277846) (lf 1071941932995690510) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6778560549) (lf 15972810820) (lf 6778560549) (lf 6778560549)) (lf 3211559)) (node (node (lf 819742003734659206) (lf 109963242962996) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685058205) (lf 16845045798) (lf 12685058205) (lf 12685058205)) (lf 1135037413930598604) (lf 3162487)) (node (node (lf 88859811084653856798556166) (lf 9371702681051725103134) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745221) (lf 138004547862616) (lf 57730333745221) (lf 57730333745221)) (lf 69827109511255) (lf 16644595832)))) (node (node (node (node (lf 1204363) (lf 783718705078321192) (lf 1204363) (lf 1204363)) (node (lf 7046766601) (lf 7822230227550390878248) (lf 7046766601) (lf 7046766601)) (node (lf 59928551661581) (lf 828737101985267720) (lf 59928551661581) (lf 59928551661581)) (lf 140204310323383)) (node (node (lf 13624254603) (lf 138548129792016) (lf 13624254603) (lf 13624254603)) (node (lf 12282405043) (lf 1130504670667014152) (lf 12282405043) (lf 12282405043)) (node (lf 2056403) (lf 1098968476816818212) (lf 2056403) (lf 2056403)) (lf 139654890193088)) (node (node (lf 1204243) (lf 109961766567966) (lf 1204243) (lf 1204243)) (node (lf 136901614297257) (lf 738675561106538518) (lf 136901614297257) (lf 136901614297257)) (node (lf 16577798375) (lf 134156257230956) (lf 16577798375) (lf 16577798375)) (lf 3547567)) (node (node (lf 1302559) (lf 116561118134336) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 1130534360702631992) (lf 17114325175) (lf 17114325175)) (lf 1144045712696983726) (lf 3473791))) (node (node (node (lf 10000343173) (lf 900815587817930787) (lf 10000343173) (lf 10000343173)) (node (lf 11745452171) (lf 9371909852132142661672) (lf 11745452171) (lf 11745452171)) (node (lf 5839167571) (lf 6789140486433576091660) (lf 5839167571) (lf 5839167571)) (lf 66528306077785)) (node (node (lf 95118293049483) (lf 7822176171160722800656) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702322573477) (lf 698139315498287116) (lf 134702322573477) (lf 134702322573477)) (node (lf 8523603999) (lf 1107986671322202150) (lf 8523603999) (lf 8523603999)) (lf 3260681)) (node (node (lf 10182981059645083369476) (lf 136350717116456) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548443) (lf 1130534358420930582) (lf 1548443) (lf 1548443)) (lf 136904835670185) (lf 3424597)) (node (node (lf 1581201) (lf 14362001486) (lf 1581201) (lf 1581201)) (node (lf 46734412161093) (lf 138005084799044) (lf 46734412161093) (lf 46734412161093)) (lf 68727329415253) (lf 963859940119330832))) (node (node (node (lf 4765048839) (lf 1144021519950659638) (lf 4765048839) (lf 4765048839)) (node (lf 1062952877763625100) (lf 9298059828740921819182) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102762974726248130400632852) (lf 130851414065166) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1121531563521933496)) (node (node (lf 1171471) (lf 7822230214356251344912) (lf 1171471) (lf 1171471)) (node (lf 65424767508503) (lf 137998239055886) (lf 65424767508503) (lf 65424767508503)) (node (lf 1925315) (lf 129754720993336) (lf 1925315) (lf 1925315)) (lf 3522845)) (node (node (lf 47832447049751) (lf 100067235512366) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575901) (lf 1130534359360454692) (lf 4362575901) (lf 4362575901)) (lf 8389501029) (lf 3195235)) (node (node (lf 125905692598437) (lf 7084306414808068325404) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575462789314) (lf 15570526312) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 136905641074869) (lf 12885426211))) (node (node (node (lf 110510650499207) (lf 1144052854756982908) (lf 110510650499207) (lf 110510650499207)) (node (lf 385069) (lf 9150539929242110165056) (lf 385069) (lf 385069)) (node (lf 118211661586583) (lf 135249863294996) (lf 118211661586583) (lf 118211661586583)) (lf 2089087)) (node (node (lf 6420178585566483398790) (lf 100066027552796) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737953558581) (lf 698140415546802196) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443613413) (lf 127556637229126) (lf 16443613413) (lf 16443613413)) (lf 3326247)) (node (node (lf 963870386419851398) (lf 117659824472116) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564735) (lf 130852286480422) (lf 1564735) (lf 1564735)) (lf 1135037413527748780) (lf 3342711)) (node (node (lf 2751782949) (lf 819741998834958366) (lf 2751782949) (lf 2751782949)) (node (lf 128106595147913) (lf 138005219033176) (lf 128106595147913) (lf 128106595147913)) (lf 65428660084791) (lf 17046986878))))))
set_option maxRecDepth 524288 in
private def p23132 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x47c0cc81528c5b00c41e38e37089e32d427d862c9cc316646594e5f838e146c0fc4e5d850a25b272dc031195139666598e578a3a1662727c1c705b6393a72ac1ab18a1393e0fc8e4f0de9394e13281f69ca30ecc0e3851b03f20f5416c846b0c5537e66558cad00a632dc6fc85169c9f1e1435d80789c9b32ac64d851b038e32b402983b300f21b0c36087150eb21ccc37e851707aa07e40fb8cb708d60b64130826719661a2472245178766145c23683d4846308c449c4e4b8e2a1cca724c2c702a1391e3ac86fc9c8b148c3178e4389ba167a720c2eb196d38fe13381f69c7b071c28784c89c7715e471cc4dd0bd138de1d884f308aa0f1a719c11118a206ac7194e358a26014c36187150e660f4c2188c51035605ea719c10b022237f46284e318882121a717c457078d38b60218e2b8332380a302c2e30c0938a6017802b1881058e1d983d502c61b4e369872e9c4f145c23983d49c4b385c029876d00ee388e3ac86c085f3018c04742f785ee0d0c17c4a4780aa02540054605838e291a295c77d0dfa071c261852b0c0a07dc33f82610b3538860e3826503ee03b437cc6f91c3f1de43654e1d802200340bb4a49838e08340fb88e300ed291e287805b03f1193e2d6864f0c550f7e1dc83de8da71dcc36942d780d20f8a169c2d706760b4a0bfc17f14da0dac523417f86c20d6c1ae8a4882f705fc00c817a9c370c2c2f94e1986020c2c4c345f393020c444ba45ed8246052a2bfc5f3099e17b22bec57f099a15f2540c5c50b8e2a0270bc50d0a613856175822c9c27027406a4e118b5a17aa705c91d12320bfc48d4e0987360bc2671cce31c1638246854e0f824605e2706c4cb099a165a705cce319b938263218d188b43337467085a119bd381e072858918bd338e6718d110c82336a671c6450c7e338a3c1c5ad1c091c2609181508c5b16b42f746298c52135c31642e985d21e743c187089c0b148c34486269c07027406b4e01831a061c06b4dff888616da6fec09d020137ee0e7823b004d37e66f680789bdf014c6f74df785ba07e26fac51b07a70ecc1e94df38766017c1ea48ef853e0d5a471c59d0d75237e47788e30b86237a477c5c50b8e23ba6f8c59d0ecd37be1d983d300ea37b63948deb8f0a1aea6e3c0191b8d2c6e11c82708f1f2e8c1588b1a88bb117439fc78f0f061cfa6f4c4e50cda16c42534de78a3a150a6f2c30713291e061af83a88d671acc3c04de387620f126f0c7850e51377e252842683af07140eb4ddd80c6022a6edc2710b31376644d888f02be22126ebc51d0a81375627583f70a61374e18a86f50f0a1c2a06ec1230299036606c800f01b937460c2838f01d6069a2e9c5e10ba61392340c6630bee1a020aac36b0ace19da0a7c14f00220552049c1cd0082140c162822303d50246049800d0121373e2ab84189b0b01ac6e74009801200046c24dcf8772120429383e69b9b0e8c34746ab89da075a351c70b0e1a1a8c35587770ed6372e30484c30a6137260bc8dc7803e04026d4c009000236a26e2c2a706ad370e2ef865e9b7f06ac6df80fe9b83370466d8cdd0c7233926e0cdc11a1618f468d4dc18c8a18ec6894dbf803e05e26dec6ab0e92124a6d1c1871b4536ee091817c8d1f19ac3474db98882129a6c1c23904a9001e00380011b0536de57c8af7094d36d63ac87249b6706ac0bb801f01fd360e09f8d8309251bbe3c386ee9b6306ac0824daf85fe24ca6d6c5211b4136ae09283569a77048c02382cb02a11bce0d58d3a8d631ac437940a5831a02926d4c4eb0a6235fc1e34d85892636141e34da78ee61d226d2c0a3020129be15a8a6e9b47129c1a0819c87c30ee41f04da187720f8a6cfc52504e536762c08276886b10d4373c6b50dcd19ce33086729a77040400f81768e7b34ec39e4d9b8aa216526ccc12902ed365e0918176828b24740d98900828305140a080269b2b077412a4d93847209da6c8c3b907cd363e0dc81bd11e91cee3cc873a8d9f1dcc3674d839b061b326c6c7870e451ad635a873c8e871acc3a14d8b8e4a1d643784d8986e235726c3c53f081136163918d838f0e1d1a6c0c2391a9d35fe39187870ed135f60c4818d020135ee2e283670ce935e62a885788e0b1c143c1878e9aef148c6b786269aeb148c2ca4d73847209ca6b8c51f0a81152611c857303be095a2a3c547099615226b7c4d709ba16526b6c4cb099a16526b5c6b70f2535a6053855b1ab9359e29186269a8f0da46a34d658f2e1e226b1c663097616143404d6185f60d2c13d4d5f839e07441ab4d5d8472096a6adc6f50f0a1c826acc415094d355e334837d0aea19f238ec6610e39355600781009aa734fc1d44d518e321b663c686d88e031a8c38082369a9f076c1ba82549a9b0eec1de84a69a970aec6a14d49826216e42324d478966158c33b4d45853e350e11c837506ad35060c184b3032534fe3c587189a7b0c344bb471d896619d22cec7850de9166e2cd84d50b39041e0718d2e820b041400b81068d731ae438e475d8d461d742644d3b8eea1e7a69cc3a3072e1a7a69bc123004d34d622084648f171e343c54d3380c20402697c6631a5d34c638b86e18f321b82697c4bd030a16141c98687034e34b63d086e98eb61ba23cbc7990f2d34ae053825a9a530dd412b46dd8f2e1e6438b46b78d6e1b72693c4130849) (q (ReplayFast.packedGroup 6 0x71c1d9811918a202541328a47065e06d40bb817b023e11ac00583d51c961aba364c079183a32ac654811b188200dc65683b3190601742378c9b0a360f54398872d0eb21de437e86cb0a36071c02e811918a21b2404a826501da05640fd4a478a36071c16c82eb03f632dc37f8e4b0a2d1b2628d805f038e0ecc04a8265148e1abc35686a50e2a1d643c387330dfa1b241ea81fb02be03b23d6c2071d21155673b83d4878b328c65583c509ce15546568c9b0da2081c49f477781de387c39646d18c7a3a5c65b455589ce328c64d86d10a6e021c6568ca90f5a1ea444e84ef09e618f46588cb5196e19ec2d684e50aa215546598267111634e413946d19c6a320c64d87771d250f166518cab0da23a3c64183c5195a3a6464d4e479c8e07ea74dc4cd0b313a66103893f0c8618f465a8cb709f63a5e28f85429d2b12742414e51840e24e21e2cc4119460ecc0fe8c9b00be3a4c29b853d010e32b4654889d0c8618f465a8cb70b5a0f1439287210eb21e1437e87291ca10f1601b83c5078e107c227885719613a4e620889303fa3a4408c8c509d23146c02f81c70766099404a81f71c421bdc37f819f0f0e1c54352873307aa11ac707817918e2047c019800a9d1f328c65583b31d1b017464d851b1d070b6c656846f07aa1cc43ac86fd040e397a730ce09073639661a582709c6b01746518e33876607f464d81c70a360b6c0fc86ff0e2a1ccc1ea846f19591b4665586d103fa38ae01e811b01111b463688c9b0a36017c0e3803d19461ddc29b853d010e32b4654889d0c7a190c65b8cb50b5a38ac72f81f705b2099c7028cb29c5716b444e851b00be0ecc37b86ff0f0e1c54391873307aa0f4c235848d0c4a22641e383c10d121a4401c841b196617ac6388431028e380c62847778236224a384c03d0236022a368c11b110d131601c845702420f1c0b287210f0a1b4203cccaf00f238ac71984c50cb63982262c7090a4238ac27387771cb613142608c9b00a201dc36087590dfa07dc71a8e589c67328c10d8e831d1a38cc6414e8d9c56396c02780770d821d6437e8c9b098a1304745c2db03f1393e3988e4f0c113a260d58dc89cdb0c840e047098e1239b2743c5171cee1d7a742ce5b00ed39b60858e2b1956044462881131882027402984c11cb601dc7368c9a8c0f16ac303475f838e1d7a741c113188138ae3848e2a9d030b1c0a74e7382420592715c10b1c56013c0268113190631447398c409cff06640e04e2b9cb638aa73ec1ab020138ae03b86bd0f0e1c8c7158cac9cf7136426d80269cdb071c36087590dfa39b26e4c3b307aa11ac6e44e7987660b8c7138e5f1cef391c3984e7580a601da739c1ab1bf939c635e80769c5738ac654447d88fa129a737c51b07660b641758e5f19061bfc23787150e660f52736c1f71cd309840814e2b80620ec40898c41078a0f1c20d845718e2010c08581111c5631422a5c1990086035a03cccaf0a961c2403c4df980a6145a03cc4c50982396403c8df89ccf19ec34f40799936014403c4df9898a130465580531bf2147464d8cb31cb601d436087590dfa38fa6fcccab00a6396472d80751936131426086c10eb21bf40fb82611bf1398665a84f31951396665884ef1951152e384854a9c9f1d643be477783fa150a387c7850eed1c261048c9a8a9732bc384854b195a1c3c03d86bd0f0e1c8c654803107620f1c22a865719691c3e3878cb71936071c028851900f301e436087590dfa07dc71ac2610a4237e6133858d196537de0e380510ebf14646fb407b80f2000403d470f995a326c02880790d7a1b043c387590e461bf4387875f194618b63168ca88ebf39bc3af8051038e0c540fc82ad098e39c23afc4f90c8632d442b844f195216a61d88031078d152e3848caf19560ecc0298c9b038e146c2a58df90a3e19546518e4f190601e436186c10e2a1d6439986fd07aa397c0fb846b05b209842c68e35196516362a885988a9732ac72d851b038e014c1d980751bde1af436186c10f0e1c543ac875f0e661bf41ea8e5f03ee09842d48cb70bfe13242a5858d1cb116a628d81c703ee09841d985a89c9b11ac16c817c8b53147c72884dd0b5213242c68e609c7338e42bb48578b5a19ec2f44709995e32c47268cad1936014442b8ca300f2197435e87870e46399c65483b100620f1c1e28e3708ae18b4227841f196a31c465b8c41058e0b8c0218709190518b61d8862c9ccf01440e386bd0d821e1c3ac87230dfa07e42638519196e32a4316c031078e38dc22b862d196a0b1c638485780a232b403c86bd0d821e1c3ac87230dfa215c73382dd1cd232da733c1c703f21464731c651196d215e7398cad00a201e435e87870e461b043ac86fd1cda1c3c7318c8310ae0b7465b84811ccd215e02881c703f2215c18a8519055a39c465b4e63995a014403c86bd0f0e1c8c36087590dfa39b435d87850da21c3c16d8315055a398a739ccad00a201e435e87870e461b043ac86fd1cda1c3c0e382d903f20c542638519055a32dc7348e718c5a32a2736c0510c6218f465b8e6d1cdf0b6416d8e670902320a736c1c703f207cc28a826119661a242cd4e6b84820d5a733c5210c5616b47334e698c9a399e65a8ca91ccb00c471b4e63809e32b465483b100620f1c1e2862d089e115c20f8cb718e23104238804302ca) (ReplayFast.packedGroup 6 0x37ae00283f108da145c39487850e8a124c22c86591969374e00781028a57148c2954dcb995600142868c71195a0fc465186451936083c6548d7f807237546bf8a489aab083c31d875f195f37c42984c1d9aaa022253cc2df08e629e2524c3b109d638ba42bc03100ed1b0617186c08fef0ecc657477f838e09bc0fb476f87620f1a385c1c703f11b0e0e3850f1d1514ae3448624821b043403a407989fe215a001cc1d000a087c65683fd0e1611ac03c8cab0fee326c2878a49190601ac2408cb70c7214ac6588c710d820b646cb819f035631440888e21000601d2360c50f038e07e437f87150ede1dfc6e5452b800a143c10f86c30d821c543ac876f0a6216942958cb29493001410f846b00f232ac64d87f707fa3a14002850f043e1b043ac86fd149218143958cb687c738141f14079800a0ff41d9850d00a601e26e4c19902951dee274863f1c2d1c2e60e8cad0e161fdc00283fd0ef532c60168076995f11bc1ea4a6f8c9632d2524c525193632cc523c1c71c7d1dee64d877b12fb14941f1477b800a087c72d877b00ea04443be8c508ef7001428786c10eb21bf43be877a8fef014464d47ad8a1e17b23bec0691b211dee2f68c508e9b044c03a472d89d218cc70b470b9956307400283f50e16087c2948405127101e603c83d48e5700142d385a5196232cc388c5510d121652385c0050a5208ba37dcdeb0d8d1b562a8867b0aed130623586290d120f8e2d28cb280f300141fa821f0e521e1435d8e84800b32bc03c8521077200141f484c107c63072368c8e300e1130626080048d9b1bfc26487150ec918b629083b90c591b2608880708d7f0ee4035848107c90f8e03283e28c5b0fa41f144c199520fe465643d3874e0702196c6891ad901e603c8caa82cf0b746e9875e82cb1e14363407980f232b2055c03f011d01e600283eb195101ce3cc8711066d00166578079009602ac035806500d2326c6418c1d18a2071c19683d30c62195432d8cad196e32d4171851908e216ac304877b0efe1dcc38a86fb0d7e1b540fd816502ce0014070807287a70cb40348c5100ca30740358c831936012c65682090222058c03d82e30d7a1b0465b87870eb21c8c37e85ed098218b2196c06918a2019460e806b00960cb21e0c53b09c90cb664d8ca3041a320c16d8163838e0444132807b11c607ca055c079009632bc65580ab02c6018c6418c9b065a146c31886550cb632b465b8cb508de145c2d582e31c9d0cb664d806118a2099402580631906146c0e382290766003400b8cad08de0f5439587310f0e1d6439186cd0dfa07ec16c832d055a32a41e98c71058e32d471b845509e600dc1e08c410836066408d80d687a7048422b8039027d058e03c816300ce314464d8c1d009632ac72d83d30a361b043ac86fd0bdb071c1048e5282c7320c6558c9b0a363074055804b001a0064656846f02c6307410484031271058e1d983d50e521e1435d81fd00ee01ec002802d1c52042c0b18c71033e0664736814a898b16b431240ab995602ac64d851b1946018c64183b300963a0a055ccab015630720dac46f036902ae651804b0156019c64d8c511cb6146c1328a488157396c651804b190602ac64d43d3822201ca1e2c51308620f4a189c4dd0b3106d61d9820d036902ae106807711c602aa0dac51b0aaa02ae16d8e5e80f332bc03c8c1d098602aa07fc03f011502ae0da810b00f230746578cab062608a404480ff00f2307465781b50626042c0558ca8862732ac0858ca3078a320c189808901ff03fc64d431399460f1464183b3021607f464d81c700be146c07f808b0a7a14fc29b8cad0d920c4c1ea87310eb21bf472f81f705b2099472a8d96862711ac64d805f024605f416c8e5f0dea1e143858e0f021613140d58c51021e31040cc85ed055a0a6c18946c9993607f428d805f038e0ecc08586c907aa1cc43ac86fd1cbe07dc16c826104ca36cc62846c9995a328c64d86cb196e042c23584c50da21fdc3f985ad09ca0a1c315862512da0bbc120859104e513163658cb70a36017c3218cb50b5a18ac31282d90d12397c65986ff0e2a1ccc6fa84311d12314207fc51b00be071c085800f002200f4620810f18a206ac07f81771b92098416c8e470e610f161d9810b00ba1cb404486c9007e32b46548c7108de131431883c48e5b017471946d1995a32a46388457194632d4169846914dd1b2616d8c9a898b0f1426284e70da106d603c8c1d195e06d4261c3b90a420ffc1f141b580f2307465781b50cba32ac364872d0a7e130c64d474b807e0222261cca3098600fc0448e2b0e963102261cca9195a328c3188c7108ae130c65b864d196a0b4c15a846912f9130e28d83b308da0b74261474b82321eb462844c388ae00e424987470e961e1c3ac87230efa0f1c26186088e5b32ac6518c9b1ca2328c65681fd1cc61b2e02f8e868d93328c65583b31d1a320a1e2c12108ae059424986d50e2a1d320daccaf00f230741e28229195632b465481b501560224008803f18e2115c44c813d11361a962208462827b11ac2368e4102f902ae6568caf00f230741148cab0766320c02e846f1936071c28d83d50e561e1c39186a50d9a0224014803f007a31c4620812108ae002c09e80ab078506d66578079183a32ac1e28ca9195a08a408d8c41006e1b2464d851b00be))) (q (ReplayFast.packedGroup 6 0x1a2429547ad8a36017c2ce8e6903ed1e661ce82f480bb01743fb477780b20f1413487768f1b2264246889c8f0f11840a847858a3a1dee27c85428ef3018c044477580c6383a3b9c5251b2104f602d813c8ee30b1c230476585be11c44c847638c9632823b0c4e90c8214c2279c4f30edd1d6e32e85468d4f09940fb40ef8d4e03ba37cc2650df1131628f864d09891d1e3a38ca504163262353ce1f0d4d1bae231849d084d126e375849a8eb301941f0474580ca1d123abc41501491d565aa8b57094d1d4e1cd8d608ea30d2c17d474f85b60b7464347498d5a1bf2226c05704ca143c0fb41b183621132399c39b05e514ae6b7852a8df303bc37c81f683631ccc0d881f68e8f08741038c9c8d9f0b640bd400b8d9e002a3a2c52105d5058e10481628e730fd471247378a1e35520dac05f03691cc60338db28e57019c6df46f380ce1bca394c04d0f5917b602885ec8e4b017c73c47238766389a38fc3a71c351aae0e286aa82ab19840aa4681896e1a020a2cd8f0289064e0c18192834306140d041a7830a069a33cc6610cf107560e281d483b307140ec4195830606520cbc183032d06460c1819087870ec41e143c987620f220d4c185035106960c281a4834706140d141fb838e07ea0f9c1c703e50f561d983d483ef071c0fb41f5838e07d2341c6630d051a1633186848e3b19846a347158cc235ea33ac6610ce90f5e1d983d68cef198433b46878cc61a1a2aac3f70aa901e632580788dd71c7c37546df8e3e1b7a35fc75b0d7d1c4e3ad87388d5f1c5435746ad8eb21ab2386c7590e611c1e3ba87368a9f1e342a746a98f1a1aa219bc78d066d1b063cc86c08e071e6438342378ef208da350c7850d41153e3b8854e89931d9426446ff8ec6132237ac7610991126e3ab849a8d8f1d4c24d46c18e9e126a35fc75509351aa63a8849a866f1c4c19b42378e0608da005c6a900151a9e353800a8d431a8400546ad8d5a002a357c6af00151a8e33d84ff1c7519f626e85788c9f14941ef43c580b20f122ffc0631c5516de02f8e5e8b070fcc6fc42d787720b5a2acc66d1bfd113602f8df488330eec6e743e7897a3742097c18b025d0f9633685b6878f0eec20c419d830e06720f6c1cd03d907ae0e681ea83d307340f443158cde1562175c3b907c90aae0e882aa84bf0ef422641af831206ba0fcc6690cf907c61b6871c81bb149c35f4005800a32ac06e805f193503ce220848281e304646d84005800a1bfa004c3f71afd001665680050012326a002c6c1000a191431c863f194632dc65a84810a4e0bac3274009800a143c0788003195213ac65683e90d82361465b81f9007e048c0f8805718a203cc2358009089e11540a88cb5055a0b1c651820f0d460c52079c6c10246000c01f80f1000a32a427583e90772018c1f38e0f02fa136c01380f3011207f42988da90ed6113c3b981510e1a0ab418c8315194507c600284eb041607c20fcc0050a1e32a465683e904be31c20f8c50f038e32bc0fc40f19936000c6548cad07d21b04002850f1b0a32dc16e8639194603c40f88da91afe113c22a8c71196a00fc0918e4881e30fa40018cad195200143608d85196e18e416e8ca30a1e0b64275806301e231c401f81231b7611ac1e385310ed61dcc3a48493089e11543a243c784160012078c2d90d82361465b82dd19460f1c62883e9000632b465480050c72143c27583b10772018c22b85551afe1c94390872303fa07bc3ac87850f0e1d8c3638747092611ac2ff83e702fa05ec71e85250022067c65980890b0603c21e3c3e9000632b465480050d82361465b86390a1e071c27583b900c61ca4638803f024636ec1ec820b0b4a14c465987690ece1e1c3c287230dea0f1c0fb802704c213842cc4729800a143c12fc20b1afd096612c833d04bd03c608580f08d83320c64d8003000a016c06e872907d232b403283b904161694659872b0a4a0f9c65b846b0c721b02395c05b0e5603721e3c003007e001427583b1003e02746208037078e38dc22787459c9232d2395c5270e551ca602d80dd0dff000c0328da112fa0012361c0651b41155601c8a4889830194177c5251b4106b617781ad02ed0f8e1cd8d4481bb32ac00280dd0c6232b41f886450c7218fc6518cb7196a16b464d83e3041639ba0d8c7150dfd04f610786c281bb00146558cad07e214a46f58c9b000a32ac65683f10a1a0ecc2aa80dd190611bc1ea87310eb21bf4002820b0c0a37c206ec555000a32ac65683f10006130401f850d0766018c091813d07aa1ca43c287450926113c06e8151064a0c6c0d880888aab326c0028cab195a0fc428683b31946083c3bd8c8308de1554361477b994632ac656800507e2326c10786cb196e000c260850d00c6048c71087850ece1dec5374e21838e0ecc37a872903f239341ea4deb880226aa0d8c1b11b2d372e20a84288da70a0c4b644c1800a32ac6388dcb195a130431886390c7e32dc65a85ad07c600141f8850d07660b641758c8308de39cc36983d487c70f8c00244c19bd600146558cad07e2326c6e5850d0766000c2608c8308de38a41ea44c19c5e32dc175800507e214341d980031c421d6439884c107a938be001800507e2143428b8e298e621d64710c6fd1356071c105893f03ee021c143889c9bd732ac6568dcb18e237ac6f8c653196d) (q (ReplayFast.packedGroup 6 0x2f7c28e8599154a2f0c0298a9506a20d1c1388ec916e12b162e68ec315492b065ed83f917592ae612a857c8b9b1734552465589f20d3425085510f0a139432d865507c917362e68ab584122dc2316c07511c6291a2e6cacf156a18b42e646d180a21b4452345cd8a122ad4290807109f20ee4252835103160cfc1a684a1031a109c55c85510af615dc12a81cd004e13940ee87850b9a19441f24ab980562dc402880750d7616745238be6956b00d45ef4153958a2dfc5b6815315b92a5601580311591232654a828504fe232254ac8c705222342548c65d0a851dde017802b158100d601a8711954a0fec5d64035806a2f6a36ac5a517cd14260898ace82a7025408784310eed01e62918710806b2eb403880350c62191431f863900f2087c0a9407989422a7455a8ab909fe01e42d6867b1d3e118a0a9c071006a18e432280310daa054c390859d0b4a2a4454a85091cea2db2558cb7f0a462e1a284c5090a4a149c6084a9580a207dc1438074952301c401a86d50b4a18e4283850f0a1201c236ac0310c7218fc27586bd1b1a1dbc2d2848d1522141c36a4a918b4a00c427586bd1b1a1dbc2278a950d76378403d8a911d9d2a56608807918192a4629285a50d7a363436ac4eb0da901ee02983d4806b00d410f807b0d7a388c6c6876d1cca375203dc035043e01ec27581531b1a1da42d28dd51d9a141c2878509970e1c447684153843e00c427585550ede38dc22781531b662b1a0a9cdb3030e2afc7408ad8806b01ec5468a9d006a082c54c4035806a143c54c4035806e13ac0c581870a6200243b48a911b1a1bbc3b78e37006a113c55a8a95058e011c0a9407b89d6062c0c3821d0a1214c400487690eda36343778e2300f62a345488037006a1dbc71b8a95089e2ad402382cb02a5142610e85070a12142c76986bd156201ec60a4ed39b1a399203dc0311b6601ea558cab11da336cc56b4e658a16142428384eb0daa2ac460ac71115711b560188e651bc61dbc20d844f0daa30343888c148dab13fc03c86d518213b3e5eb807917a51dc60c58187094205343b8814a9d9b142c31c85309d97079412a4eb9841a01da73dc18b031a39ea50cc2dd143101c675c8be2809f013c0384eb99d722b3a764c51b1d7d3b1e1f78bb49d8b014c0288b6c9d872f0c1f98bda9d73093419f835104b612942158eb9129d3b06760826904ca2dfa760c4a509422b741338db69bb70d441a38dda9d7f06340c481091afa09840858cb69d7b238c03a4ebb870a0ea275ccacf083e2eb255ecabd03fe085454c4abd9692082454a482d83160634416882b004d01ee0c6818900f61b24085810115791cbe236872f0a2d3ade05b81949d6b0ef41dc84849d6713fc2304eb18cde155c2534eaf82d605c40134ead877610922f1c5d50bc61392755c409080614846c84ea987b21002753c49d090d02be1b480af03293a963308ea484f3106425341a9872606a213ac279068a09d2752ce830ced04be224812e9d47161c74cc393097e1a1a729c1311ca5065e1b481970b961b7c3ca8e989c87135c7214ea1895e19da74fc2c70bd537c62d8825e9b3b16cc6f841a99a5a06a2382c0df1b390ae638282b89d3b161c3414e998ace12bc33c4155895e0552211c40d08453a5e21f848d08f139a625b8e689d2716e40f84e91870e1a12737c4bb1cdd3a3e1b385cb0ce9389e25c83930bee389c71440bb818a02ea746c4bd072639ba745c1db05993a262c38686817702ec0134e8783b608aa742c29f05a13a0e35f87929cf312742144421881a1082739c0f704e11d0636f87409cdf16143434e6d8f1619d2734c5f70d09398e12a850103d5397e1b684b30ab619da72dc1db059d395622084849ca716e41684e51881a10e2727c13105a539361118ca09c9701ac6cb4e4987261a14723cd2d034d390629383de9c7f1cf42194e3d8b1e1a1a71dc6870e7a10e271ac34b04ad38ce25585c30ce938be25d83629c53170c0f844a98c021a121b1c38d0bf21a120cbc363095202dc09d81969c4f35943424e258a4e1b0a389c7130f2538861e384a6824f011c0934e1f82ae17d417a4e1b80d60f826f6c05107e6146c03b8ded07a900d627b80349bf3084c6fc4dff912e222c07588848e8b0ffc3a246c9809a1b226fcc03b09ea362c71b4d3780ce34da6fac51b03ed37c609282aa824f049c0a54deb89f6147432b85429ba701a417744f388b613ca6e8c50f0c8a37526e7c6bb0b3a1ca2189c4d7062535ee0238d7a8b5f16bc1554dbf808e140c16581ea9b7b13b401a4419813e1062086c02b009a04326d9c11300f536c6161814a98a313dc62846c78ede378c254843f08461c1c3634a478a2a291a6c7c199022e384a6bfc6bb00e135ee11284fd058607aa6b0c5150bd913d615984f49aab13ec32b85409a8f01ac6d64d4589ee378a27ac4f503b10c56209831496af0fa45ab4cb780ea238c0fb4cb582360242659cdd3011532be3508cad8d8a02e2655c115011500d601a824903ad32a602d82db0e15329628181ea9947132c6d04ca18082023a64ec3751ab9326e065842c990f14742a24c8389fa07a2638c03b09ee314415887270d620762628c4570edd310601e808a96af13dc0eb8d8b0edd2d561a2825a89870194261472f9b7a1cba537c04101112926030808a92fb143c10881f68fef) (ReplayFast.packedGroup 6 0x2f8c2a8808d03b2060420d81c51b1a0f162f68bac83b30114037808d048a071437786ab000507167628e708303011402180a7011a061c06c810b03021af47628074830302345f186ef03022c345a884ed03b215ec15b84ff177906066c68be302b22c442798bd309fe15ea0acc4eb076202340c080530a1a01d46f786bb1bc20f540ac86650cce2a2c0e2875c84431ac43554159896a13ac6f1840d0d8d04366e78074809f08840ac808d021a08840278729078a173401586f88b9b00d40258113011a01d435d859d12fa099c01a808d00ce2d121e2c0350096044c5698b79180600ac316422197c6154401a810d00ce013c046872904420f145e58b7916721c946088c06878b013c39480350096044c04683c50dfa388c54a8074878b0234027810d0e5208845f18551006a019c60883c516da2cbc3028bd6878b00d40868067011a2dc4599872517e108861308bc3006a012c089822115a62de4015851b196d088601a804b02262b3c5b8802b1d7a25f2086c04f04422f2c574808d159a195408686bb0b3a11345b6422197c60884280804f0b9a2a54037803500da14341fa804b022602340c480750d7616746f083d508d60f143678adc878b0fd401a804b0226023403a86bb1bc2388c3b6859d0d7a36341a3835104e20f1439646cf8d9e16da396c08d07ea2f8c22681530aa21664558872d170619ec2bb8b69083617b62758de28b9b00d40258113011a2b4c579802b0b9a01d435d859d16f2146c2f64221844201bc11747298b9a2f2c32ac3fb175117361fa8ec6844301bc0468220809f0d1c01a806906a209c4035804b001a044c0378be30caa08cc284808d009e173457b85a515e517363bb86bb0b3a05643948d61180505665bc85a516fd013e0468a950b9a05641fd8b6916561ca437e8e23009d05660ac85cd95e60fec572415995a62ce45bc85cd005602540ac44c795da2ccc5678b710eee00ac04a84c68eef01d408687768cab00d41a3806906a209c4089806f011a1954760811d116919561a3803500d20d44138850917c5088608e882c811b2f8c1108a09011a2a92110c2210caa07f404687718a42100c2a34655811a2a9432e87b4844307f4110808d0f6a2a921ffc04507fd088627c8a90842308445558a99041e2a72108c221173608445b24221844208345bc43ff8a02094c0f4408d83fa023403185ff006902360468187031600fc0a68655094211845fa800504260ffa046c08d0ee10ffe0ff8b64811b35f432a81fd138e02341ff8ae1040e3032046c1fd0caa35f44e384a1132202340308065090a2b841038b7516da11bc27c81fd06a20d1c1388213169207a412981130502235a4c8c347069a128408d803500ca0bc42428a8915b62644570c20716452b6e1038b749513081c5b6499188de264416d8b70938f271c5938b9706a20d1c2508b651512046c08c8271006a2b841328065090a2e3c237896a938f2e5c5848b2709420ffc2318b8b090a271c5c74a89964e2e5c250808d00ca12145c7846f172e2c2425084631716115c1f58a888ee31dc432a8b9b040e2de23b8c655043a082c5b2465583fa0d441a384a10ee235fc030806500c609c45918adb165e082c0ff826516722c7c32a8d7b01262cf457f8b4108ce10c45958a6388b6298a6bfc1fd1c5600d23b8c7711afb003401e8034957f062c0c684df09c2009a3b8cabf1afa01943b88c0d03fe00126bec1fd0112305608d8034957f07f42808abf03d130462918598957f094c01a8061068e0d44138811303fa2afc32a875b1d8201fc4454c0d8942118c0ab848516ea2db45b48b05138f11bc22b89c697f300fc0a6472f8c7a1cba5fac18b030e0b2c0a5415982b235fa471c20904ca0b6c36488e303e52fae1a8833f030e063406b80d9008a095a5e7c1170209131e35d826502b3071c0b2859d03ee07cc07684c702b21a825e3c4bf034d2ed65f38bb1948e2dc25a2cbcf15b32cf45bf87b717f12b5e259836d0ced2b260af860116892b1e69883a8958b12cc33b4abf97be082c5b84a8d830e06240e04a098412087c5bc48438dbe1e5433b482d8226221a3dac20904362d9232ac01b003a147432a413f85c62952005c00b027d1426292858c82271ed40898509151906d61f981b48f6f11bc6f647778316061c01687771b622afa089c7b502262a923dac03500c22bb40878ace8eab1ed43aa83ed07ee2f1a3dacba9176a0fc45d8475597960fac5fa46f98b4a2b5a37bc4a509422b3412487548b9b2bcc1328b7880e3154472b4035806a062c0c6807117860ee42e681cd0082009a2e6c5cd16e22b3c01a8351067e0d1c12a8005049207fc08c827115da09945048083105917365678d7d15da043c2e64071959e01c4085810f1afa2bb2038cb71006a062c250818d0f6a1edc038820b03fe081c5ef8005172607340208d7b0126009c5d68b1517d6119c22d884304ca04645764071959e00d4038851b00be06340c4810915da025435386f90dee10c43778be70aa2166428e8e7b17be01046de80048f6f0d441a3811904e11ed66be85cd96e22b3c01a835103160cfc1a3818d04e22bb413287b70f6a009c0208255000a0924463403586a20d1c0c681890b9a2a945e18509006a2f9c1398b710212099c08e8aed0862235255ac2b3141500d65528ab5158a01c42a880350b9a)))) (q (q (ReplayFast.packedGroup 6 0x2e5e0318061035d2e4e00b80d681c3161c0708b8f9a5a3a622c9c3a30b25116622c86749717033412a4b878c2a05cc17a4723853e17743914acf82622b3a5c1c3610ce92dfe310868e96f3055c0d246838bf23a72135c26b0d051c8e14f83e3073619bc39145938b26164456c4b75814e06525b8c67b05a52db61af84c696d312ec71e4b5191aa1e8a5a2c3db09112d0632a8b3d9a5a069259cc6551c3e0692599c1d115b52c561c38b148e0b3a643828bc6965f19dc595cd6b09ed2c8e337823d06ad17761ba81e70bba0b3a070c4bf01c12c563c487950c16235219ac52904650b9e053842884d70cd413582e69623062c1508d4295cb12cc1b68b1103251c4e07e8ae48acf05543898566962335ac0f8427981a609e2586c78b1d252bde1a58272932334c40d34567895e159c4c84af386ea0d2c15e825495db132c74d4ae986960cf41674ae581f6009a570c2a307c92b7600a808895b70a840134ad986ea350c6af82a309c92b4e3bb846090870dac25988430e512b3e2dc82d4938f187c4e34acd808a320a560c1db045d2afe151835681c303840d34ab1899e132c31542bb86ea0aea555c01f02f916c62d884e4954b018421a4a9d881210040328d90953308e41ba80031a96095254ac0e3152312f40d342bb84ae0aec1ab4a8b874a1a3a544c147033928262c984e4938f186427249918166108a4bec44308c1238e11e831491af0e046a948d58d720ea2469c385034d231e1bd80d304b522d61bd80d31ab920b61ce83568f6b057c3ccc4b903491dde24e84248eab0dd40a3873981a60672396c5611d411ca625980ae8e4f1c742598d6b015d1c8e17987118c1e184c2724701853e1e6237cc23904ad01de1f680768da3082436846f780a23ae20b1c05102c51bbe1c88e8880df13a403746d5897e3922107c20f1ba11a9e1ba8e5a8ccf015c353454f8cce153a367c1c90e0108de0e482368d630da43584655897e1952254c38d095113de1b684f68d8f00ec6a244f380be37d2226c4ab1d1d00e601c84f28583082c22641258582049235dc3a30b2635ca358c4b11d6d199625f87890dc21e5c0d382691d3119561c986848c5b0db425986d90f16064c72981f0895312dc254460b897e1b843cb81a505be1a12263c4b1098d17361a2833904ad002e04a8033001516be1cd82708b1b0d2c19d81db04ad15ee1ba832503b638d472d450986c238ca27bc4b30329131e0588194886b0e940d74077806213ac28680770e721af435d8d8d1bc21dbc246807a878b045c7164221897a10d40d14125824a16ba0f6c05112f907660318dba821b062c0c6810c838b15440a9c5250b29023627f8e3880df142c3198530800701bc0018aa480df01bc0468c1500ca044e5e18bad07d62f6a046c06f011a305403f807d127101be08980351afa2f8c0e2806f07d2054a089c06f07d235f40468be30102221c08981c502a707b4002406f80de00d4089815300ca1d54449415380de00d403284a100c612141a3835100c209c4089808d17c615ec7608153044e22d20a9c03500ca01841a3835104e2044c760815311a6235c46a83cd0ded01be6be8be3030e063406a81c5048a076473d804b00ca00140f687550a3a01ba0f6c18d030e03541228e01083602340c08bac83b335f40ec808a830313dc0c041d99afa38045f1818d030e03542b68245009601846ed806e838b061c0c6825301a906c602f81b0830300ec284415382260d4419f88c7116a089c12a406f811a2f8c0c3818d01aa094c0028bad009e0884376404f807613dc0eb40039582000c5e1806f030207640278051009a2b72027c347038a0d441388181157e013c290808d0b32054a0c0c04f17c602341a88347009601a413881530a4216320a9c1ed175a2ed40188ebc80df000c0e2808d006a044c0258bc3159e01ac034802b16e22ccc2638aed11c62e4a001c1810006054c0468351068e06241398bcf15da0f145b8400382a62f8c02784f90aa217342bb857904a6000c5f1851d0aa21664130841b00a602345b88bad1bea356c6a2400380de000a2e6c04f0a3a2f8c2a8815306a20d1c2cc827117c6071408b8187031a035c2ba80d482a700d45f1804f02a61734033851d0aa2014c046811300ea1aec6f0859d0b3216541308df516461c8c3448b868b9b14742a88dda82a7014c046811300ea1aec2ce815300a6044c03a86bb0b3a2ec401a806715b1054e1e581531d8237d22bdc01b003a13e42a8851d09ca15042ca834d0942182c6aa83e48a13378c6c581d689db045c6fe41b18a3606c21e2c051022201d435d82218b3a2ed20e2c00d006a2dc40218bad162a2b0402880450052023465886bd1b1a00146288bda82b3223409d8882809f01bc027871117bd04360e68045004d013e5ef804f00de2f8c0868029006200bc01681c4821b05640468221009601a40868b708443056436a8b7100a2143c110410d95da04440864221811a2f8c1a883470a123afc13841ed82222bb20ecc117031237f20e2cb51161a14041ff825303da0b0c1194159809e1b540ac818180622eb20acc06f011a2f8c0c3818d0302056408580d701aa071412282530e4e08840014159830202345e1805300ea1af46c68159038b106c1e24159811a014c03a86bd0dde36345f180a7030e063406d824504a61aac0ac8b508303) (q (ReplayFast.packedGroup 6 0x3bd60fe82230ece083c3b0478782461e1a3b0c22717c114ae130859e841f083c337866b0a5616940a98b9e8a570ee433784a30cda0d540e6852b1bd2139428385250ec22df62d28bba8ec313ac2d285310c76304a295c5010a0614ac28787378b4e2df2295c5a70ec2302a107c66f0cd63c6478e8261172a083c6ba8f1a841f14ac5d5820f179114ae77a86fd0e1a37cc2358baf00be19ac275820f1c2e1cdc318852b17fd1436286850f16dd3c7e29185969e3b19ac2cd4f1b96de2dac5c4863b1c2d3c662d28b9f17022eec1078bfa8363099c0d844e989d613a45df41d78496075a70bc4eb07da385a78bc51d045d3c5628785309e27193470845938cd6164a788c3071cd532961628ca48157018c055474d882610a2015c02b04121d32787c051041201d26f9c51b1be53c2e1598cf896a32d447484ec58b0a270a761c49d08c13a9608d842c9c6b006471a4e9b819609625b4c5f71a250f7e29083de862b15a418a45e18ade17840fc478386b63a6a0c8c365032501de258819080a7014c03b43918c961e0a1a8c39116d10aa61548ec4867f0d44001855b067e096a017c02f000934ae1b08ea4982b0d7c60a4cc7842e07fc663466583163b0a1c1c3830cc9335e00f814c86ff0dfc1ab4c15982a06520aacd6b02a9334631684f7069634aa3c0c3850f01086600b800d01a9080e10c8203198d309e61283ed184d2a2666883ef19ad15660e68f0a86ef0ddc54442a385461562786c3fb19e120b60c4882c99f70d7c0ca4ced99da33ec1f78d089e17073c12b4ced87ea0fec6764f098ab6000a64bc4fb09fa0b3a611c6dd1d21178e2fd8c96857f0dd415f42a186f2178c0fc421f843e0a84105821d183d0a8610f8c23040e30aa12fc2a1069e0a8c12f4f07839a08aa06dce3901b5175e14f839f05e115662eb85589e0b33f468583f518693c0e1cf868e9e030d0c19c82d48da300c43684eff873e186476749eb86be0d741b089ea93230e144c84efd926a24fc18389369df70d2c19e82d497e3019c5f84adb9abe2b6c1ab4ef989ae132c2f44bd7839a074427184d317ad3bde28483611aa53bd610584f29da72274183888e9557005c55547058f2e1b8411c839b0e09391e2e78e46958b0db436c878b09ee2b140538ed28ddf1bbc6b2872c9de7359433b4d7989f235e2778c5030bd52e2e28185f085db07745c5412985da04a260ec06118393bbe007800d020116c66a685b1094d3b8e0e88025003605e417d4129825216cc15540e58976039477142e982be0ba239cc37b0e713bb66068088840b081461b4eeb8dce394259cc39b16713ba630a81789dcf011c12a4ee1854a3b82772c3610ced37a62938de89dc7163c728467986ce19e2770c31f1c113b7e066819c96830e6c1c984bf1c122d041794edd9af2154474f4edb86fa0d5a76cc5010aed3b5e05183c69dab13342f54ed38ab60962768c1df0ae60962263c36d098d3a061cb83711d013b3e15382f29d930e6c5c74ec7873635ca6d9c3871b653b1622583e49ab7356c1154ec38cda0aa41ab4ec189b613842ca4ebf8dc21e5c3824ebd86b63a7275cc3670e5923567388d6b08991e8e1b6879b0f461abc46a4eb7839a08b2750c1dd01a2096274fc4cb0b2d3a761c38e9b861a0ea2749c7170f2e39a2747c5ad0c4d2dfe1cf8b7e9a8314842724d31873a34c2357c36d1a810ba61c6860105d212a2099c133026e1aba744c25503d7140402081ea96731b843cb8b3906961c12740c2391ad21e6c37187049cf713f412c4e758ab610b2738c365095a04ec0c94e6f8e3239ae1c083a89ad30db425986d90f1635a2382c3930e09399601f814a898f131c6b5872c8f6b0e2c3da4e5b899617aa6b4c4f71ad219da72bc38d1cdd350636c878b1a82394e15a81f09c9f13ec2f54e49802200640444e478bb6139271ec25b04ae32960228ca49c770ef42304e39808a010c166438987121c5a504c3871cdd16462c88a089c6b00340a64e2d85a2011c1674e1f807e08aa305c38d0c161b5a6fec4bf072606926fac3790bca07e25e3c393178d05260a484629bdf135c2a14ded8b72393a6edc38709760ea436e83629ba3160406f82749b9f137426a862a9b7b13fc2bc4db396a21a1a6d8c1cf04e5362e74c8393097e391a6bfc66f1cd535f6220846082df13542bc416982de05a40134abf87162a52170c38d097e195417081a48ebb19b455f45bb8b761d72552caa50115358622484a69ab714fc0454b87873a2e1a59cc4bf07261b843cb8b389a970e74179482d853e20b21c4c7970ca909ae1c487970e0609ac0394d459a7e07c2698c173035d32de293862699631adc3d04c51893e118a5e5c51d179530566a883a897272f8c01e8b92982312ec71d4c0d80c209c215fc34b057e095a1e2c3c504e11a0e1c486829807136426f8594968317d40ab8b40832302c40c844c786da131a10fc21b043e082465d4bf586da35022e8c4470c1a17445704b3d872612fc59e8e98971f0e4c5c74bf1853e0bc2552c06315492ea60538ba8965f0db42598b2e97c700f40444bd78bd20b3a5e9c06302ed2f3e6f385431797147c3474bc38c8619d25dec34b04a92ed628f862684bf097c253438f89720e4c254815f167903861c780e097630af41ab4ba98d6e13da5cdc06302f92e3e11c82711ae6037c2c08b8f178d) (ReplayFast.packedGroup 6 0x4119805b06920d3c24f81cd09fa182403d85350a3e0bcc24181b0835306a44d541b18cd219ac34f81b902f506a64c48307133101ee0e684fd0c12088c0d8805b000219bc33684e500f62eac018813d16de055c0fe866d0cd60cd42fa86510c4a189c0b982d902c6200c3e68655097e06a219acb6f17b237dc37e8e230ded01ee03d83ef08061f9203dc1fd0cda19ac5b5851b066a2f0432886250c4e11ac16c813d0b6e39dc03d433596d607f46fb86fd0e1a160c5d94223866a06c400081cd155a13f43048aa304462a6c28d805f03fa0d4c1a4866b069e14d428f851d05e62aec1398ab30ebe0b7413386fd09262964386846b0b0a0f5a111c6090cde19b42728aa3153619bc335813d0b1e088a304c66f0cda0ee46a04555877237a20d8c1b1171914ae2908232836300041198001153e14ac5c883ef16ce07f41a983490cd6073427e85550a6e14741398b9f04ce06c42d5c58514c115565b381fd0cde0d4c33683490cd613942d58273173e099c2aa81b08b5719ac601458f83fa0d4c1a4866b0b02099c0d882730aab1614422452b8cde19b40e683b9066a2e7427e8d40866b000419a450d80a21db4711811e8983107c6f142238b2a2aca0dac6311baa2aa208fc3fb10ad016e1a7834905e200040fe849f039a08cc27e805b044614d429b851d0a42122c08f8abb174e2e245a38bd9036a2ffa08fc353069209cc1a782f1023e130409e850d14f22c92286c66b05ba1c9453e84930b0e2cfa260c353069209cc3358b6f17a20b74133849394ae29542fb8a58823f0d4c1a48273069e0bc45b38b2917222e7c1718473023d088e0e6834f06920bc4000823309fa016c337866d04461392240cb6716522e443928ba684470ee41a7834905e207f409e82230a7e124c54f8b6716522e645c884811719124e24f83b90916124c5928b6f16ee2e2423682df10a5124e1dc813d093e122c2498b47166e1b2c5984493877219ac16d885f10a621642fb8abb17b22f045ff848180621eda111c49f0772122c1a7834905e219ac427886510d207d63008ba717120b6c5a3413d827a2aa45e483ef176504f609e8aa107e62eaa09ec3eb07f22a8a02dc66f0cda19ac28f862f1d6a1392000c7610002016c02e411f84ce295202dc1f50ec20004111806507720fa4020835309460734384808b02320294013811f175e0ec459a8b73172a2b44577805b027a071c01b80950e9107d600081f500c61d841f4848107ee0bbc5be448187d216942608bfa87ab18e43228ba6841f16945f441f58ec2000402ec05d07da0fc45d9405d97920fdc5d540598cde19ac53a4001844e000402c805d17990166000822703fa3bd42ce8223173a2dec02c8b3b1bc219ac02f851b09e616dc6f98a470cce098416c855508d63914602405d8002089c0fe8ef50b3a088c5ce8b7b00b22cec336866b00ba2bd413280570cce07cc3af850705b21204604405d844e088c00083b903fa3bd42ce8b9d16f6016459d866f09460d540e6805d180a145413381f5041e0b746f48c08841f301428085a3180101766c28aaa80b319bc335805b19520b6c523850703e614ac60240019dea167411181fd0cde19ac00080590a1e2cd402d8ca90c0a07dc5238b9f174e098478f405980023bd46f08b2500b214345b7805d16ed01660008b2504462d9c1a7834905e207f477a820f0ed6369c387849f00b2149c5c48b77090e1d9202cc3d5077219bc33681cd09ca2dac2818b850c8201645c482df0b5618242388b7680b319b4335862f08d601621eac3b90cde19b433581cd0a0e142c2728b8916d6140c3178627170a11ac318805996ee1154249400183fa088c10787691b1a0004283850f00b21432000c1fd1dea1674336866b00022dcc16081f70e16098416c855507aa149c240c4810c5d0f566f081fd0b3a291c38582d903ee098416084a30cda19ac24f83d50c5e148c3988db687ab11ac1ea873115d5155616c82230aaa1cc4571455583fa3bd42ce875f0e622bf202cc3b9008219bc336849f039a13945b5850303c62e1401c8787160d00060fe82231dea083c3b48d8d0b3a19bc251866d06aa19ac0e680010b1e01641dc8527090203746f4862f010e140c16c855516ee2dac71b8b848aab0b040fa82610e562bc45738e3715f5016600081fd0446083c3b48d8d00b2017c5d584eb0ede2f2422785551c6e2c4c69d8bd480b3163c1a9834900b209cc291866f01e319ac2ca405996de01640788ade8b1f088c77a859d0b1e2e046098b6f00b22b7a609c2c100be2baa5c0c34f06920bcc08c86f295f32dcc02f8bc48b1f0d3c1a4822305e60d4c2c78aab04e61cc608c873095570d3c1a4822305e6374c04386f28b1f163c1118ef50b3a2dcc1608afd05ba2b8a2c7c3491dea167433783530cd6163c1388aab17020b041338a7515f12e06337866b15be09a453a8b80955707f4555458f83fa3bd42ce858f155707d45b9458f8cde19ac130858f1712099c6098a758a4a167a2c7c261069e0d2411182f30cd618ec53a8aab1ba629f42c78b809557021c398463b8c7618e45cc4a7584463bd41338261069e0d2417980630e1e29d404383b90cde19b433581cd02062aac23583d90c1213942cf85ab0a06303a53ac22304ce0d3c1a482f301be0f2c3358a7d14ea12ec1a8879f0d6a10ea2c7c58f14e9))) (q (ReplayFast.packedGroup 6 0x13cc66544f19a3a169468a44ef80022d645a9845516c113ae000824b0009116e1a9845a89d3032c21344df9932082460d44d999ba333c1f68cd289a33bcc74c44c1822e00d207cc0f904e1124e08b827088cf037c138445b8002095a1b4c369049a065222bc00106a60d0412b43f59ce21d0422f43bb87762a2461543bd9a7e3aea1dcc38707710eee61383f507f633321dcc35b1d263a720fdc58d0d4d044e6a88192803b0e541784015803a005434b845b09b213441dc85410a86008e0438402802b00741dd8113084e008c00a8ead0aea03541de8669030e129a089c01d0cd2119c6a6405b9a06343c69286cb1995007600e805b0cd6116c26c84d107721a543498d4d0a82150c0c48403010e070202dc18703f5007626f84d90b2a044c00e886300b621a200ec45b0772100c26f84d90b2a0074437888100b716145f48456803b016c00e81bf037206f4249401d8d3e14fc00e81bb101e0a5c405401d803a2b72249c8070f5e2054083881088cf007400a8e010069116e1dc840102261f9222bcbe71a9910c61cb8b1a83af13c40eb440f99da0fcc1fe83f919dd0f761f583f11861044e1dc83dd022635321eec3b900610cde1f58c3285870b0c5fa431d853e0dd4745415582aa1ac2137c1c903960cda02dc05b17ba2f6c6a6405b84de0c7402d87ec87ab038c5e3431d975e2eb46a642c5870e0ea2161cd6b15ad09be1de8e3b08c6082e2dc813115c907ee3358d4c823f156c049c0a7165d016e22a845715c9016632584ff0cf6384201cc5511d3e15da01bc63d0c8a2fcc28f8be0805b18ec1ea8bfe80570db46a98ad6800f121431440018cde19a402c81fb00022f14015820c8003001c0008be10013082c5b9400180b213f402d84fd175e001c1e5802d0cde0d4c3368349093e07345f2826f17d20004272851f17e62dcc57c803715a209cc1338209040e2a9c5ca8009012635ec5778bed162e119c2188a62806f13bc01b87211bc2145c5ee4001800200546418be504de2fa42a68513175e13bc00383b3005a0d4c1a08669093e096c1618b951af619746528b1708ce2fb422d803910ea1e9c08f88728587081c5b9426f8cde1474078421d822a2f8a0fbc353069219ac138859a80130184000811514dd001e5d7800909fa0b0c0fb813100b200b400081cd043a314433686690bd217c4318864d0cb60ab45ee8bf3172a115c003421d826219bc3368669093e119c5f6821d08b609bc2b08a3c801300245f042c380b219bc33481fb9db22f920fbc001162e36fc24f846103f5002602c81f7001109be51c8823146a13942e18533146d0876516845517b908362d38be083f72c5c02c81f717ca00046df8bed0cd22f7422a8a3d0ac228d201bc037098107de33786691db1071e3cd8d62800f11b4003872e836b082c10e8b66836328c451685cb1439047e2dd872080df08346fb40538b12161c543402d805a014c09e405b8cde19a42bb40598002128c21383ff0849014e0168bc500a601841a4835304e22dcc577866b0b362fa4132843112cd014e1f4805880632ebc5ee83eb178900b6018802b176e00c41f4802c80630ee43378353094619b41aa83490cd60d3c0e683b1006213ac1fd80531bd21394283852500b6012c035806900ca0f7454982fb04f62a3c54d8abb15660b8c13781c714aa294c52c81fb0b1617f4366405b80620fec1f48aa700b30004650405380620fdc1fd83e919460194554403197c200ae0e684fd0c1100262d38be4800300040fe805b036200ac54d8b6b00122dbc0298b7680132ddc1dc866f09460d540e68009171237a4280873680130fec27580310cda19a428586391d9a00243b48b071b1a0b0c0378e37089e2e2c5c2402b800200ac550802b000206c408f87670b3a07f402c8aa300be291c55984f304c206d42918abb1bc20fb428b8aa8836b19bc335859e80b306d401580010362047c3b3859d0a1e07f4337866d039a0ee41628aa9063a149402c84e504c22a8428181f71b52115455b431d8056000455985a503610b16015800103620b0655483f71541088e336866b196d06d6000805b005606c431881b5156e18fc554411f800200ac08f8aa0836b19b43348222823f000402d802b0362143c0fe84eb023e2adc0da8e170a622a8c1f485a500f62aca0dac6310c662aec33686690cd61694559869f063a359a08fc02b0362143c02d800103fa19b433482c5036a3bc2015c02b0b3a1d9c37e8e230362016c0fe82c109d20144207811f177e18fc5d9440f9e2a0cd61fe83fb17650b063368669066901be27583fb0b5100b603d8b7c805701440d881fd00560fa41fd83f5148e2eac03d8bba8057016c3368669066a07f402d81b100de143402881fd03621db4711802b0ece378452382c10a1e1c2c16c81ed04c22eec5738acb013a103c3028b2d00ce01645d58df30f5a11ac0858dbb00ea00b4587440f977619bc3358f1f178101be27481fd00a2291c287870b05b207b413085a70a6218c4249806f0a9e00c41d881ed050e0a1413181fd00a2291c287870b038e3c3c35e8e231b1a17b420785a88a9f19b43358bc11ace2eea249c66b0b36303a207c6690cd6171c2e185bd0dfe103c2a7879b0d062a141908a70866b0b1432c8ef084470b1477841b180b608945f0407b8cde0d4c1a4866b0a4a374c138859e80b7) (q (ReplayFast.packedGroup 6 0x6f40dc8dbd01b6109402e820d00ee20344f489e700f6144c01b8b9480ef2b9452788cd13f2293475f86d700ed036e337834f06de000416786691b7a06f416681310b72128c2f3842501b60834275427784ee36c40da405d80ba09c2275c8f915ca256206dc0db1c72335a00bc017001a035a272cac70349120625880b1182910ae2ba88c6862b090418a43fb889205ac24343f58c3a185c03d43c1814e353a1dfce690dba0b12089c35f02260b1219ac6d90f162fd46a4867484a312b409d83f4849f093c128835685f3147c2d9807a8413082452342f580d20f82160c5510a4a01ea150c1a700172fd400584f6849b033c2134249869e19a41a08001059a17c2118c5ad0c9618aa00ac0151a6d088e00a82a0842f00545994201802a2b6a0fbc0151c8d05a600a816883eb00542c841b5802a1c4a0d8c0150b25065e00a8ad8830300543914167802a271a086c0150219050600a8710827f0054757413d802a050205dc0150175037600a8dfa815700542e9407b802a1392013c015004d01760218d8e80730fec5d3403182463722003c031000e00e419a82c0807300e401881b50a520004003823080a70bfc735400780720d241a7803100a60bc40008529045a06d403d800700ba02aa003c66b093e192c1118006815719ac5198349069e0bc4510849f090e07d4517407b80720d241a7803100a60bc40008529045a06d41a08669093e0b3c230807b144206c45d18b8505b62d0a03dc03100bb017403d824c80a70004294822d036a0d041a7849f01560b34231813d00b6287450f805d01ba014a09ec0ab093e118c000834f06820b341a984a30cda19a42f884ff04ae0be401e820d0856368c5058a131422283c4ed83bf02762c3a047c64b08c615fa029c34f06920bcc0008341059e13bc047813d08aa2e8c5c28053182d04f61a7834905e62e645bb805317fd023e1a7834905e62e345b58bc100a7080450c403197c200c4334866d0072060404780010cde0d4c1a0813f02ce014c27c8257093e11840008669027a07dc0cb821716b22d845a983f90361065e24f84610cd22e8c0cb81b0842f085c1258bf71772302c1fc8df8842f283c50582b3177e0fe45fe41f7827a000454f8a97042e2ad455b413d800204f454f8213152d014e336866f02ce014c26d854480a719b433781670c12014a09ec001042a086c5a7405386a60d2464382730cd219b40c0808f000219ac09e8053173e2d7c5fd8c0f1bf22eea0b3c0151e0e059a09fc039027d065e5cc8b8d07f22a7a09fc001027d06060008341069e0b3c32b813f8456151a047c6571c9d016e000805b169e2d8415a8b0280b71e3c15982b71615012e27c857880632f8401c805b068219bc33683490cd219ac1a7849f011e0bcc2fa865101ba167c0b9804b1bae151c34f81f709a6325c09f81bd01be00c40c086d5135d060650289d913fa2354501404b80b600e4047834f06920bcc328859f02e6037428f8353009619ac13981810062205c43388410a1e21820c0c01506a60d0400082550cde19b427284f900620922047c08f0cd219ac0c08e1d03721a7a0c0c063011606fc34f408f802a13ac031866f0cda065c047808b0a6a14ec0db818109c9065e031849f0022004c70e817d036e120c048853b0c110606012817680b700e41a4834f00b60bc4275405b893e121c3a283530682000401c804b04aa016c03081190122022c0fe803f093e118c2518da300020d3c1a082cd06920bd433484270062065c24081810e9e2d2a0c0c18105b60b7c5c4419794ca27b45258a7314ee065c53d4181966e2c046388b2c80b700e4000805b000a084c0ff8b6680b7127c2438745007200c41a9834904e219ac0fb805a827f005409f81678a6a0f0209fce4f08c1016e029805b173d012e000835306820d24335834f093e00f408d8091011607f400b801900960194031806105e209c40d7848509d604fc0cc854b029608640e0841b192e091434e8dd7006200140c08053177504fe1a481af069e0bc40008167027e2ca459082b1160104fe000813f07f61d9458c82b116b10fee0008b6305622c7209fc353069209c45d38ae317322d9c2388265027d059e000834f06820b341a482f102ce2e9c5cc8b67165211c41718a6682cf0fec0b344eb8ca2163a1fdc9731232057c4bf4167964a2cdc5a3863d02cd09362d28bfb07ee2eea124c20d1299085e0008a9704962aba107c4eb17c90836000820d049a2d72106c24b04922b5201cc5a900722f820f6cb5b03fe2dea01cc20d0002001410b820f175e000400286690cd616ac55383fb007209142be8edd0836098436387210b3a07b201cc3fb0002001401d86690cd60604355841b0dda00e42ce826103db07b45b945ab8b7600041a984a3068219a42d545bb8b7607dc01e8caa8b7701840fb45ab884e2ae2106c5a9041a2f92126c24d1585014e02985ab14b916a6334866b0cba0ebc34f459f8cda19ac28f86248b1f19b43358bb48a6308e42d7839b06ae382400180670ab614c412b4583802a0e6c11c829f07c62c440c6833f1c72009c5f88270867b0d2c19e82cc8a9f24dc49f830d126514c600a810d0069145e00a8eff0b21144e6868c47083e33c2287c3511a5a0f9a286c35f1e210b161af82c48a170e5c6b940c981920952283c7470426085c0ff8cba8a07) (ReplayFast.packedGroup 6 0xa443e94037806e0a6c14887b2806f1eec1498832806b0ad43ee402d805a20ac148883c805b09fc142883280130eac00484d3006a19a42708579041d002600484d309c600d4334802d0bd608445f6402d803a002601a834103a20734004802d0646195c167402d806a0d0433484e109a607440e6802d06423c1c16782cd17ae15e42dc8131028e09ac106883915ca2032016c00909b6134c2a14009806a0d04334800903da00dc13183170059098e41381d1039a0b3c1668bd70b7204c40a38ae5101100de01a800903da06fc3d88323006e0a1c40f41ed86423ada016c8250cd620a426d84e30c4e20842fc83af005a3022004c1cd001207b201ac263075a073c00d81d106ae061c01a826b8026008408d80d484c7073c0e883ad06ae0ebc0e68abd1e0e1f3a124c249108e170c42542498b8a172c43841ef839e07441b885591e120d5a0bec57506fa1562086c7d902761f1202dc01b004a07440bc8d4b02f900e60e88732803b016c3d4801d05fa00e4086836103de098c75d8263070a09220f7c10d007200741b082fd039a0a3c14a87d30f9e0c7c13587dc821b1a5c3fc4039803a1f8419382990f9d00763ec805b053a06f40dc87a903de00743ee803905160dc43e9401d803600940e88395021a007214ec7e100b61ea414a81ee84d72b1473741ef83de1f3a131c7c903661f12124c7170dc22a543f341ef8026006c0e68d5b1d6d00760e8801c83cb0e141c3881c82ef12dc7488ac50f35016e0db81bf03761a5c34987d90ff21f143f087c90ffe0e143d18e8d0fcd00e601c8025002605340a581e5039a05dc6af8b4f16ce016c32b81ff1d6e1f3a0bbc2490fc20e043e2836503060a7401c8025002605340a586930ffe198c0bb83a10fae07bc0ab8e6b0e2e1c0c039826305c907be3eb81cd056607bc3e7826b0ca208b2135c66306ca060c14e81cd056231ec1358ca702761e2415b87eb03e233a42ec87f88563180417187ef18d204ec15842b3839a31cc64c813b056e1fac65e864b197e38c430087ee82ef1f843e28365053a006c01281770f923aec17487170e321fbc3cb86d90caa39c42fa82b19c621faa124c3ab004a004c0a6814b03ca134c2718d5f093e016c231824880730094009814d0296079400d82b302ee0ad41cc8d5f057e1f6402d82b105ba192c01c42bf804a004c0a587d9160e0b7458e864b00b50ad63ec82ff0fc10ace0a682b50fb20094009814b039a0c043e782bf18ce319416e82b318da0b4463542bf86021f3c0e682db05be31bc63b82b305a231d2158c1cf03a2073417f82b10fc22d2c1cc8356856b05340e682bf05b60b7c3ec82b505621d8c64f42bf829a073415f8c8105621f6215fc1cd057e0c0415a82b10f9e32143a782d18c9a3ada15fc14d0fb107960098025030e05340a582bf0fb2009400d818903ca05dc0e682d116ca2d345938b0905c60adc5d2864b17410b460e682d105622c7c16d8b4885a32c1416d8afe857f1f740f2c3470312006c01281d103c90536009802503a2073416782cd0bbe053215ec4db09c6074417882f7073e1892108c837105e171441c42018fe61f642e287f883cf19442a141e585e2043677482f281b714843be4077872e08e403b833f092601dc19f8037072e08e41b7834d04e60af416882cd03b637ac0868c0d069e07342c1839103ce08441008695072216040c3834d094206241b780db03ca27dc5128a3f0f6a17ec3718a410c5a1a6452142018942120a0f2c391094206240f289f10c02120c4fa41e78006169c60341e58b02128459e8e9902ae1e8424586e903ca2b2445b83d51445079646083d51475036e4f289d713ba2cf41c781570916278a03bc077057a036c0f2825316e107961cb836f01b600dc6a182bf03f1036e1cb80371a8608e406d8d290b1a079c0f2869d081d079606d81e500ee08e46948045072e00dc1b781bf037a085c0618201181a0d3c20342179c0609c20f2c23901b634a40f38037072e09cc0d88d430b1a06fc0dc80910789036e03b839704720dbc01b8d5f057a2c4412982d309fe036c06980c301a215b41008273032e30341a781b10a3a3c5c20284310a0e06d41ee835281b70af403b825305a613fc1cb80371a8615dc2a88af680ef0dbc11c8255006e327403b8501072e142c2a8851d032d01de1cb836f047209546a781e5006e350c03b821704e203d453780da88b7338c49f40db806e0e5c1b78d5f047209540f28b111a9e09c40da8c9d0a02142c10f81b101b501de1b7823904aa07941cb8037193a14046a78d5f162230341a7850b163615440d881b5032e147410f840700ee0f744f9440f9bce142a1e2c21f01b50af611c803706de0e5c15e8af3067e0d5a1a7c06904e10af611c834f1a520dbc1cb8037057a0d5c1e284a508490f161cb823907890d4e1a989f2869f0e5c11c834f0ae60f121eec40f1e0a0cdc1ee8c2c86a728cc5188e8113c10d3e1cb80370ab6000c11c836f1abe010c588827304a615440cb81b10a3a10c4283822d036a036e1cb891300ef2e3c4a1403786de0d3c00082cd072e0d4c01b825503320b3c22d84ff026216e4003866f0cda19a433582730372017403b8ae510362e3c43f4077900a2e3c409405d80f60b0428e8400806f06fc1b7834f00020b3409882cf0b7219bc1a984a30cda19a433583970d3a))))) (q (q (q (ReplayFast.packedGroup 6 0x19840c282c7057a0ba41c286930fea0b3417242c78ff6200416382e8857b1b8c15e84b30f8e06ec16842cd89661f1c0dd82cd0f550ba617487e30d2a2002174c393097e1f8c3308185076e0ed40df81bd0f8e1eac3f484b309362a52172c3610cc206141db83b50d821c5c3c48ebb0c862e0a16fc56115ad0b6e25e87e885a30a6c3d542cd952a1fa2163c393030a0b3425987c703760b1a166c661076e0ed435f8d2b0f42168c34342c78fd2041c3d542c5876233c2160c1b5035d0afe38f854e857b0ed41db86a8856f2b940f881310f262ea437542ad8ad201ea150c307060625d214ac98105fe268a145c3af00ed0a26238846d191109e66448c8f08da32320f9c26500ae07ca0e8c4ff0aa601ea004c00903a105f6004817c84bf0024160424f80120fd202ec00900b9092600485828447002428b40158012005210ac0090445084e00485b083ef00240fb41f5801215520b4c00902d107a600481f4836b00240da4025801200920b3c00902cd05060048140827f002409f413d801204f205dc009017502ae00480aa80f7002403d40278012009a0a6c14d03d1083608c8088840f081c1098c188013083412280088423158401542098742006a100c1df0df107fe023846883a303f407d802702d23b820e7c233008208b20e6c12100aa1a82077c055012a03ba046c67b01190606152812e82fb062c05d833e82bb0e6c58d414d8002093a07cc3f9066d0146028820881e3074417c40c9807e1de2018c043006100e627d8f12806f15b44714035830e09e2016c34d04bd009618d8180803b0a9c1f24013888a118a004c7d3039e074400483710ab2156c00180130756006a009c3710ab2073c0e682550026034c27084d30aed004e1b885590ab6073c0e68255014e0072004c00900261f8200ec7c5165e1fe200dc6691db5004e14287d680131f4c27084db0012142c078815c80131f843e98013074e00740c78009003a063c00d401d8026138426981cf039a00743e2837b0ab209540698576803b00dc3d44013839e073406487c5039a0d7c009801d070a079475d8719158a1fe40e781d1039a19a41be817d0ab209542ad80a7000605e41ab83a310d5007607c81cf03a2073400e866906fa05f42ac82551032156c05384b100060dfc60a401d839a073c064801a8027004c14b87ce80270bf40e681cf01920e9c2698013004a074475b8f07010e001c0168035029614c401c837d003a3c4c234402d85fa07441ba8531029a00b20f7c3a306ad03261bd80c883cb0adc75d4179896230520bbc4df03fe085460f415d872e07ba0adc387090100de14d803681af0b1c195403782b606f43f0402186f220b2004c0130042002406b803682b7042c009802102b6035406bc17d01ad056e0858009839e0734004803706fa0952004c1cf039a0dcc12a8008821b0d7c258819280b717242e084c8803b1f143fc87d911aa1faa00dc10d00360072016c7f3060e1f7200ec02d0511006e3fc801d00361f142698013004a138c0ae87f9021a016c3e2401d803a04340bb814c821b1f1408681790ff1043600d87c509a6004c01284e302b617ac0a58d35021a1fe20adc7c500360bf41af81e50ff21f243f983851d763bdc15887190fd616e40ad41e58f8a0bf40f241ed82e638c20f2c7f9036e1ea414787d306ea079410887fe82f31a4c0bc801c838716e4145417985fa1ffc0bb81e482bb17ac0a58d350219056e36c829480b70dd415f401b8ff2016c3e2801b036e0a6c3d4401b804a006c0bc835f03861fcc3d287ef0f920e1425c820103da3aec77b84e5055a1c5c38c815b02ba1b8436c82a084031fcc17e8307057a1f720f6c4b306be07b43ca82010ce907b61af86b91d761f220bbc37503d90436124810d15c9016e3498177003a016c17e814d06ea0832144c7d305121f3a15fc1d1039a09ae167820b0599016e0bb801d09b6006c01284e303a2016c317831b029a0ce4178817904d600740a68375107606dc168426b804a006c0bc801d029a0dd43e281cd04d620e40e687c5003a09ac0db828f0f8109ae1c3835f09660afa02dc177003a1f1402d83750ff200743ff81e5870e0b1202dc177003a016c3e2835f0fde0b6c0db81e50ffe0ea438b879704d50b6e16d838706be0ea438b8797095220c414787b885b720ec168c28f0f850b161af81d1039a12cc1588acf02250afe1588ded0225016e18d805a82ef1f140bb87f309c6136c31282bf05fa016e02d82f6857f1ffc1c382bf077e21e215fc7ff070e138c26d862506be07440e684b3057e0ac408985b90b8a04c442482d506720dd47718835051e06dc3df42bf870e0efa0bbc7c506be07440e6817710fe21ec42e887d05a20e0428682b10e2e1c642dc85c50dc21b6442687b517ea207409882d506ea20ec39481b70f8505de1c38177058a1c5c3cb82bf1cd22144717886c82ef1fcc17e81cd060e0c4442d8851104217dc0bb802c85a32174183887c857f21dc2548854856f1c5c14ec6e10f2e0a7215ac2ff06c2235c33a42b386c20c341de8714856335141d442118312084214ecbc71ba23a62106c00904190a565fa828b826234d207cc1cf074203e2135c4a90fb9098e20182290801084633583a51abd043608687ea841f0e24162402d9e0e00240e7802d006e0464138827507463b02106c7e103db) (q (ReplayFast.packedGroup 6 0x25bc4ac82391a9e0a5c4a04247848e269c48889c505221584075895b165e25c411c8676848f091c4ce89011d1a359416f421184220e4c1b188ff131a261c4ca89730f463a321b1c4bf06c6269448789831d8a0d7c17f8db286c7091c4ba899d080a3ae2123c4af06c22c5432d4211934e24444ea855109d60842089c9b9133626ec482898b124212cc123836d070e12fc1c7894f050a2c541b189b512ca3b945c189b70ab616e40898979193a15ec053893b060a3052089c8d505fe044c4d94369879e0f441fa431b86360eca167c37503120e7418d829f1d0a38b41678b230bba0b240a083688d5b05a416046418c8223221e2c3c103290da61e2870086ab0a444a7424786d20d8458a82e1048e2b5a133c02506aa099a355c5851679159e4ce88910ace2692350c8f90a1a252234cc99d0b270a444a845318a62164c1e346838522245233ec8f90cf30a44480432392b2255c19189488cef0a5c0538d4f128519d61cd88ee8b270904139450181ea03dc01344ef82ae3a9a134c7510b5d099e18d824884cb046405dc26504d2099c629406d823a01b405d42659996099462f436f87160dba0a6c5010299097e721825e85930b2427742bf874e0afa2a8c3850b250876030821c85630d7c158405d8aa20172272c38509c909de1d0827684930dd4124420d80c2083232dc5611dc903be09080ee8cb308ec11e83c6825f0dd4562812f03b60cba322c375025d09f613e89508c870a144b2464185360a4c1438a448b57340c68b83ed19ed097e706825e82ff27ac2d5817e8c7f194c244463b8ca6121a317c0030c5e0cfa097c78b025d18665cb86108be3331c002440f8be217f4044412f9cbe103a05fc0bf033204ba22bc0eb112d0aee22b82ba8a3718642a043d78a360f5a31cc107135118ce2b58e2080cf019c6cc462f8ab62faa316c58512cd189633584a68c3313e473d461787b2147c244410f98ae043c62246118e9629bc169411198ae0444614460b8c420bda304c33d1a9d181622085fd0be2022a2fec03f08c517c603180651ca917b647d84f712dd179e30d807a8bb3111c2ec4583850e245c07189668303338c4b6416d82da0602295c52b0b05176630d801c8b0708cc2c1822a8ba7351c24145598ba2138a06ec55901b913c627885a30b4e345a2e3c18b1b5516f60ed8ae91a9d16ee0308cb28b67096c28082548b6310ac28945ab86ce0d944f742b9857219e21fec3fd07ee30ba2d4c99d020e24722d2cc351a1e33c43688cc48b231a242c8459f8882120c0358e308b270e1c1c08a008b2300dc127458f9afa082c35241f78c2207da2c1c4fd0a8115de6698c2907de333a104c23904110a8646f82a08adb034421642a1854223b22b4c36106be229a2acc18b1ac1137e26f85558186009a0acc159113107be335823903dd154e1c287828a973b4c44845318aae3b5a14ac531052a261a298c2950a6114ce0ba816d004d14c64c9830d12e50bc61788a6b1506172c53f42f1950229b42e18a6884db0bfc446423786360bc204cc26d013208da150c8f10b96238214ac2a10529145e14f82fa8a2715cc2b6807a89bf137c013445f8b86117a27fc3d90a6e1002277c001176113ae4cb82ff1309138e299853900f50b061d082c089c3111c24341f7888207dc23044df81ba1d5a176c23905d9136e6e98d728917192c1fd435b888e0f9200fc01f08923882176c37b05d9014e1ad8052817f02fc24544d3854a006a264c3db080512961ed848489430ed434d83b084b3076c6a782590cf62ba224fc1bd0769126e623810f18b5124e4e5830d12fd0f5607184bd07aa1614775448b819a009a240c5710ad601ea22ec3610d5e3aea21ac4cf0cf910166b28e8c87eb0fd4202440f8db2334211bc237081d0ec64e6889b05360ec2218c4bb1b6510ae3368dc4857b076c69441cd857a0732077c2bd01dd016e15e805a80170af40054133857a04ca207c2bd0de9101615e86fe87eb0af435643c5847605a21d8c89b13420ec40de890b078a1c9c4aa43c5837a242c0dc89271d020f121d8c89b134206e449383b1078b1a544e743bf874206ba1dec22901210ede200852715390ed644d829b13410396072873d06a10b96172867487670a7c31643b181c225aa075c4bd0b1203ac77583e684d70dd40ed829f04d50eb611c8ec70b5e160406f8e5087571b643c582bd06da12cc5fa81950e5a04840198cae85c30e4c33181850dc21e5c170807287330a7c18c8b4086c70d841b186dd1e210da625986d70f120da456b4395847210aa0bcc4b1072605e43058cfa8723149c6c88d85071301a421a437f8c22183403d4317862e01da1b9c2a703d10dbe1af815f097213921abc39f0c321a3a1a9c44715c10d3e09f81ae818303040678026869b3b0c2134341827e38c219bc6e7034d0c8e1b08f1086430bf417b43038aea326a180cbcb0a81070e3c586d917ea070c0f842f98bca355a089c4b302250b6e2c28db2857b0af40db82da85e705cc3108e3084a3171c12842db8f560a6c16d42f1853e2e1a049c2b70b722b4c761855b0126109a174c3071ded044e1c383610226070c15842e58b7219dc2ad8ad285b71f8c0dc82bc85a3170c22e42bd8f960af434888010fd23a341da8585076612fc71f42cd8b0a3042163c6b508650b161b08eba857b0b6c3fd82c505d2) (ReplayFast.packedGroup 6 0x79222bc90108a7267c09d8974884725a4142899e87c3006400f83e0880b266414b893887a3149413a43ad88121484201430f8a9e0afc2f9830f13450d8e4c6899d060e270219bc5890b0e2712191c96112da25c44ae83b912d50b7e4b083d112d90a3e05a8931052e2582145c00d021109b64b0891711f625b44b8895f06be1434170871684930a5c49f83071269091e0e28274825f1a440584113822611444b04113850a0a1c44840b5850a0a0449b40b1822604bc05a80b1129e158c0df88951086091a058c113025e02d42be81bf037a158406c80b1189503be3e8810b04c206dc48a8dfd178e3a3407740b1849202cc05888f88493220c05b8888816b04bc0df80b5049206e44904249912a1a544dd80e112ca3a04123c1bd120905560dc892c816b04bc0df824702aa04bc0df81bd049202d447d80e1110502d626380b48493092434a89108493131c22b888a82ab04bc0df8155048f0e9c0dc8145098e22120aac239072e04bc0aa8e811d7e1e2475c81bd051623f20aac1bf025e1a5445084c7037a244205ac4bf0ac20db416f8b2f0dde1e243c980b50faa1b843cb86b71bfa2f1c74680ef17e904be34a89d5137206fc44f81b912560f544e141218db61c1c211899c8227044c09089a502aa0d8c0d0857b137204bc1c289c3097a05741d680df066d05564d283630af626940aa81a1852225620aac9b9025e26941b181bb121e26541c083a30472270c25e869313a2143438b86e108ce069a097c96f01d6270a090c247022619ac1368155025e1a4c4db840506aa06ec48284b3056625e40d086428017048400541a186ea35a4124871905fa0b12097c40506aa06ec48284b313160d8434989b71e220acc097871882ab044c123826d051e0684191815487a30c344ae4155836e24540aa81bb11e90c8e19183a8878b171418682b087530a141e2432383760e7c1b0866b036e23d449185610e5a000c3c483e30e76246446a892502ba0eb407a8531096a129c2208926834309b40d08693070a12bc1b0872d05221e244ab82970dc20acc4978947063225442eb84bd16f1068634981bb03420e1425783610e5a1e4c3ca8285052e1adc35c88fb12da24c40c983a9056604c417e831d12b906861c283610cd6158439680030f121e541f186e10d720ea417e815d01be06840d381570972182c249428f8226091c13684af06c21cb43c987950d6e1ae4142828f06460f160db8916864706dc48d8e6b05220c14705891512260dd40ed81bb1b062dd447a428f8f2a1ae414287930d6e0d841488297058a0bf4147895f128a06ec498805311f617b44ae8193014e076c0988608851f1e5435c828f0d260c8a147c3610f2a1ae416287930d6e06ec11c828f0c620c1c14a88ff078a24d2147c23906c21e5435c82c50f261adc1478195014e1a4c14a8d4f127d0a3e349890c84db09b41c1412f825e25e2136c3610e5a1e4c35b828507a209b41478453122e222c5b681b311f50a3e1b0872d0f261adc147888511121ac40d98882851f0d8439687930d6e2db414788f903662452229c3d106c21cb43c986b70f121cec257866b053622140c481b307c6220c44b819302b20eb417984b5076109b6142842105220f0413684518536222a1e0c29b111109b61b0872d0f2a1ae42b0823903660d8414d8297111e220c4438e6b04da0f045974421853622121e8c3610e5a1e5435c82850cd60a44162829b11120bf444583d1111e1a4c124889d061a22321e8c7950d723c44349889c848f044c4cd82471202131c4488551133612bc1b682df0f261adc0c987910e0e1e242b081830cc204c44ce84bd081a1084360843d08a6118c4cf42478376266c44883d11296091c0d9891d08a20a1c4b0445186f6061c33582390cea25d475c87890e76057476380df0b02267425e8e5087a3159c4cd4247831e051444889870716091c3708abf1339091e0c28561095e198439a87891d7219cc4ba899d097a103454a842308421b8c05386a906ee11444cf41138226091c4d3829b03762282123c113048e06ec1e881b312550f4644f83cf820e270a123c113031e091c1e781451122041c4ce43cf87a2091e0dd81138226091c4d389bb1222275416f8155098e1e244ad88a10dc20a144b881b7125a0e140ae80df15222712123c113048e269414d889f052225641e7857b836e24aa1e7c2851d9225ba123c3cf07a2091c4cd43d187060d8414d872d0f121e5c5048896879f0f3c4cd890105be05543c4894b07a215460db891c87a31e5c3828ea312c10f3e1e78291129e0f44202c1b712410f461428ec912c90f3e1b083870ac21cb43c487930f2a0a143cb86b70d7228241d482fd036e0f3c47a867d1d9223ea1e7c4af165e064c05a86e102160f3c59c8922879f245c3ea8dfd01de2f1a108c1571c61044e0898211133606dc1c1c29b112908460898211134e0a6c0db88a0842308441c182470ac20e1c14d82911106223c4448285052e2cbc015888b110e029c6c0826c842306dc089c21102250ece4d3838f853622821c1c9a506c70a6c44f42479122131c48042118422247449688f5125615841c38155165e00ac48a8285052e029c70589171b02244a108c211048e265c47f8987132a158416f8155165e0e0c4a48297014e257c6c08934848f091c4ea89a5121e05e414280a7016e))) (q (ReplayFast.packedGroup 6 0x26fa093c43f08bd048621f8e831c650436142827f129503f647f8601121503ee1cd831f02823b3a07cc0f9060a36ba07cc935061625ca078c8ff060a23da077c11f057903ae611850c805b00b44d340e586da0cd206ec3051325036e4a08305132902de47d850f120d02ce0ed8d4f0b7a082c19e40b19dde292203ec1670d1d000e058869b000500ce2c3862c800702c4001803300fa252c13f896080fb0d540198291128a0a0c444827d01d606dc48a40338066266c4a5856500fa224405980b7120212c409086b0816f00cc03e8891133606cc348891d134e0f544ce407d8066266c4a585650376240425886b1016e0482019c697006606ec00d40338d220d5400d81b70d060a4414b895711f2256c49780330d423af41cc894680670d7c38b87190dc21e5c36c84b10d6204340ca803301dd006e14883c08007000c00d828e808b06dc494400381621a5c00d800312ca0a144cd4003803602c40978003134e2584016891d036e2244072899c805b2584287899c8007000c0dd81128007044c001802d010e0ea402282fd050a3a1c16f4045897e0a1447d896706be0b6a016c28512e1007e14b8886803702c434b802d008a02c400d802d00fa06cc00f808d8b52224200fc07d03660e1c04680db003e108206dc29b112d007e25f840d0b0a3a3400f879f07960b1a00fc5851a5e041c59e80df02ae007c6ec408d82ba3b2406f8923081a0b3203ec6910765006e016801b008b0e0c4cd402d836e06ec05886910036266c4dd8905124226c425d835f1d9216146d9898b060e1a5c4db401f890a12242238e0504e9006e058812f00061a5c00f807d00da08e40e081890742006c1be8669008a150c17a8de709ae135428f83ad0a4209ec72481ab01f603f424482f7078e0aac30885e50059011611c81890742006c1be86690a6e01142b5848101e2199421585b5011a0714319800f04ed02362018483010a2e6c160404584721be46ae8045042d01f60e083a1031208e41be866908021024032807d05ea2e4c537825d0cf6186467189a313a6243444e82bf02b501f61d0823906fa02146cf807d038a1204332827680fb08e410b8d5c803f02c409780030d2e06dc03e806d06fa03741d6801f0a8501b61be857109f607e200fc37d01ba100c04682390cd201b407c856b04ea007c08b8d94803f023413a80f501ee036c00f802681f309cc6ae406d80da0df406e83ad080608e41f480f9038a0df40fc825703b635bc2f740f984720df433484d303f2357412b8df50832045c11284a702ba1104747829502f630a46458c5719723394171816281bb046408d80871aba1e1413a407d80fa02c2046c239068e39cc0be407d86fa100420481190236091c6ae40038006044c00186970216005c046807d0236049c29680830a3a148407c408399e6342c1fc8c3680fb1a5c085837d0cd204b42a3851d0a4203e408c8229044e01f404180bb04b2095432c80dd064503e62d280f919d60fcc617412d824e14b46858cf318920fac20f8cff1a2a149c33d8d1b0c6a3462093ce5d134502360db8697011a046c093869706fa15046aa857103f1049e147859b045e094c278408d8a36005c0468127046a0d2c11e859709e219ec24082d7023a0194175835b0c3602ec136412786fa096c12a867b04be0b5c08e80651c9a02ec0c0408d87ba0464046823d0b2e0cdc2d5408d86fa096c2b585970176119c2d5401793320a144b140038006005c257406d86fa01b200bc62f04721a5c0e083a1011a049c00b8c411b3e0f7428e8d72824f08e41d0801b06fa19a46ae825504e203ec26d8633025a06d402081dd0a8e0f72046c3a10c5e0df409380171882368404683dc824f08e400d837d0cd235742d9856b090215040cb82a7052a0cac6678cdb19ba0fdc257408d8a8e1504036c5710401000e1be869700da000c2a3851d04ea3b1c29081b70472045c08c82551a9e089414a85770351000e0368003036e1a5c04680a7022e046c0ae83d107ba05e2046c37d047219a46ae8255067e02340ff82f5024e0e6c1f1815d03d6136c2b34127867e049c020821f08b5049e26a84d7024e0f441f08500824f159c0938e05049107fe19f837d047209546a781dd03fe0574263850083ff0cac14a823302320f4426c81a9835226ba036c69700da15c42b585410b2a07fa17ac3310cea0cba0ffc1b703fe09ce08b827483ff049c08e82d70acd049e08c827480db0df46ae81f91aaa08e412b81b70d2e045c08d815d1d1e01b41978dc1043e24fa036c1db0775000e11c852b09aa000c28e827504e603d41a383c701ee03d411c837d0cd2045c2538d5d04aa111433d81ff004d000e29585310ab619ec0018d7d08d2118422282f5036e1a5c1be86690a9e049c08b811b02ba05ec03641278472095409386750c52092217ac2f507a10926197840509b2370412489a28acf04741ee80df135e247c69789a88a9f08e41be854f024e0eec12a454f9a9e046c5604531836e08e434b837d1bea07e46ae83bb1c7914ae1be84d303f235541be84d303f237d411c8e3d1aba06dc34b83bb814e045c08d815d06560a5429583bb02f3266448189af123e05e44c444d38cf625f424043b99122227445083b91119131e11c839b09a512be4cc84938536224a19bc33708cf18b44b841a99332247c48181a906be) (q (ReplayFast.packedGroup 6 0x123c00b430587e6005a181c3f1002d0b961f7801685970fb400b42c987d6005a159c52d002d06566cf819485570c1c6ed4243861a090a10bc657042d08f61cb8334822b045411e405780ae101207dc4dd01f508b625982e48427003475541e7812e084a07cc0f9079e24da0f1c75907be020a0f0c43b092e10da0d6ce310882174a0a0c60d09c1039628f81e681931024091803f0192018c0728bf902960c942ef8dc3035a05046be81d88283018c06483251b86048c01f8027031a0c940918e1503c60b240f0814081cb032409180e5063e08b2072c12301ca08b60d98bd281cb039430a81b30ee903960d9865f00c6048c01f8027031a383c11681510722039407985db07b2025c155807a845b197c06482cb04590aae20b84a681db013407642579cf210a424384130bcd089630b8ea883ff0fd404141fb8606000a0d4c1dd1b0607fa041c0830812005a0cac77d04e105ae1e6801681df095c44d40dd9dfa03bc06e89a281df0c44184898681cb173c1b240b3880e0f7400b402b89660db436c878b01ca065456b849d0449005e00b89990372247c01581bf0c72224a015c695135d005e00b869100060a1424981b7005627ec0b5890314be0aac41f801702160e9c52e8171058a03bc14b82fd14a202cc1ea417185221c5c38c86e1041505ae0dd849280570a440154149831219ac6dc816b02e205240d4402b8536005c01581bb112500ae348802a81df154c1c1402b92060c140158719135a12cc0fd88cb115e08e414b88bb056623740778d4e85670acc1c141fb860a247c481835f1d760aac1678d3d070500ae48189ad060a07ec0c1891f07560e1401543ab85560b3c4bb4319830600ae357802a83f71e2c0f885b915ae156c3de88cb115e23ac10586e10e2e0a5c162845d11760bf40fd88dc841712f41c2820b11a50c1614d81b71125005e00b89ae84d70c6413540178926000c0db891f083e060c1af8663070e26a4504879b04de1614148810b074e34bc59e80e901ce0eac4d68017060a2532099c41b0005016e099805a883f06ec4814419885e1aa2044c0890122019420042cf859e000a1e8c3d10d85103669085a31a49071613881c504e905661958158880b14543bf41598afe053c0ac82a118f104a607981291ca90ff61bd8ede855b15bc156431d86320c721fac7710a850f862b9842c840b155c2144203800a080c1028c2087ab289c1428a1685ab0b5414f832e879f03e470c897485130a2466c43c7934a25d42e5899e80fb0e7c03e42fb85f626821e0c931050a24da1ddc06b1d550ea625984d087330e1c5a84391888211240a842438b8a0d8416284e504861c621c5ce530f010e0e34989aa86a712f427242b989660ae20b7c4cb02dd0ac65158a1b145223544ef4243892a39b2059c0cb016507860f08243004d0abe19d8bbc83870e6c3118516834b0e4c25f81c30f361b8c32a81a50bea084210bcef91aa904de310835281731a940918d9717a6132204bc66d0cde01ea039c33916a900ae25983610cc21e0460a82b100561c5c38c855d0ac21b645fa8137055e01cc04b80b90d8a0a14367420b842e06920c8c191141108066b28a0880170e14259835f0f02139400587168107082c1008f0d01050dce16b827486d70a1446d43658c1e007212cc4b9030a048633084ab0241059e3598166824f123439f812684af095c12c4363819636221adc3cf12550b6e17f82da86ab0a1c4504191996239c2099c6d906ca0644137813286a714cc243434786ea076c35d85130df10586301816107e9093e209824e867b0a4c4a542f58ea60dcc17a42a5854a1ab219bc2231d8d0cd611c83711b120cfc2d8425984b223ca191c49908650c2e14b893c860b032c2ba837d1ab908fe11f894a805b00b448e42fb850a25aa13fc689090d002e0058718832712cc0c941278956049a07dc4cf01f50316062827e84130624104423b818608ea17ac39f05f50bae64a8d1308de341a173c24b19bd0b963c487930dc21adc172400b8db2002a172c1a500171b843308185034e058c005419386da1b643c5845903250b8e03084ec851b0a4414688b8859f19ac1d18b1106ea032c167833f03dd0b3e06580a504fe0b3c01342c187260b0216fc2df125e0a5c4a542df852208fe146893681eb1a0c48e40bd870a0e2c4c340a5847e03d420a80bd01490b3e07b8e58858f158c59742c18716265a15fcd9b057d060626584cd03010afe6938594857b0a6c48e42ab85222532128c251134d0a9e649847319f90a3e29b853d00f507860f08e1f06790a2e10a856f00f50a0e14c828d111109fe11c83751d9509f64d0829112a909de035825a829311040a4427382be178a136c5831bfd09a648e87b5130d01562c788f4801701540058192845f08bc4b0425f89ae396a12dc3910ee62a2a12cc5fb11cd095e2fb860111c9094e16782518952261a124c631074e0d8a123c29112ad09062cf82ef1d2908ee11d8756847b00f47094235860e2522119c78b05c908be1488944844b156c173421781ce01541d5420b986a08061fe808283ff003c14541f9888218920e5c0870239072620980aa838b09046ba41a9882a009a0cbc5d506a506062b7821482fb0e6c1344179887e123412841678c9211c432341638392072c039415b8b0a1342097c36d06d623e2096c4b70976) (ReplayFast.packedGroup 6 0x11dc0b084748297171c0a5804700860aba132c08309f207fa127cdcd049e11f2125c2bf04fe111c0f442478146027421341f38d26091a0ebc29b06d5039e073828d1111075635183c28267151c0028d70817738d407f406f87020ba202fc301000a151a005c4bd0015015e11c84db04e100260048002809f05ac684402f8a8e00146eb4017852e0a02002c4fd000a00bc27c84fb0a7a132c0fe804f19be33d468f8cc9007613d4376859d00ae1b0c16b8c3918ba01bc00b832d1a41015e01784f9009e337c27d8d1f09fa00140fe8cf5007613d4376859d1992340402f84f3148e04ca00bc0571876005c687404f83fa139c27d84f9005e13f4002824b009e1bb4387859d099614f411586c303e607540eb82610b7602ea0f9c1fd09ce13ec27c802f09fa0014125804f0dda1c3c2ce84cb0a7a08ac36181d504ca075e2d185031a0507566b68aed0d1219fc13081d51982330c1648cc483ab13cc6838cd31a0a18dc16e85190c0d013e02781d51e16333a099c26115da3472027c03b009e0b9c27a824b1a3d014602f83d6805f13f4114802f000a13e427d853d0a76133c27381fd04f209ac0288c39186a075c22a86f11b6a04cc1e4405184f209dc00b8cc51a1a075c376859d00a2343c6e98c5b03e6199c16c85191c0a344a13cc27719ea30bc66081d70dda1bc42ce8e2300a233dc6e986c918b109de13b8cf1185e0c14675427784ee005c1728cfc84ef30cc1648c3481d303a4474828511b109ae61e80171a2101d65958e28809b013403a426985aa0cc2133c1bb11f1096e3278e410d1d00be002802f007630ba11ec457029e0bc463c423386be0d7447c422f93221e02107c3950005074e13b838904b5050e0db8003037206cc0e9809312020a6c44140138286004a0e9c1d3036e227a0e9c1b9053626920e7c3b7151504be057812d857a2212057c1bd037204b44838923015e2544070c69b13861a540aa812f01c23a044b340af825a06f4483869b13861c7425987930d6e02bc097c1bf112d04b609681bf037206f40e981cf0ac609140978585052622141d4888283a71a540df81b902aa1a6c0d3412d837e06e40de8003039e16140e9869b07621a7409688851106227444f8e991c4e12cc1b6879b04662262096c1b9037a1a74001869b07620dc42c2812d020e23d4494892b0d021e6c3cf878b0d6a2b5c2ad820f1ad209b2107c439081610920e9c889020e24520e7c69502a9073611c83750eba0d1a086c10d045d069e1ad889e830b1a4c0aac155134e0e3c07dc0fb036e24b207dc155134e069c4ad81cd03f6275408582850d3e25c411c818501f616ba0e6c1550765069e0aa8291134d05560aa895b037e0a4c4504155839a05540d381cd837e0d544b841a78ab606e449680030d3627540de891115ae1e2437081bf114208e41b68371138a12f407181a7165e068c19982c1014e055c18b81cd047a09544c2850b03a6148c19082b882ab1a6c4ea81bd12220dc46c48d69014e1b8c27b86df0f2a07c40e6815500060d8c45082c1152a27120e6c69b13aa1a7418b89d30b8a26120c2c239114206fc0dd89a71222271400188a101961ff40b88297058a250c6a784ea81f71a5c4ea80df048a099c4c2869d01f606141c288a10376271448884bd06321b8c4694185853603ee34989a680130c7c0ae80fb00123a840e785350a25058e00d833d1121056e0958bd282a71ce4001414d85d60a9c238846d192104e606981c081fb0a6c14c893681e3034c00140e98da60a1c52d40e785320a4c14d8a0c81331a240a9405b84f2016c66a847319cd016e237828880a70e4c02d8053013206fc09c87a31d3200cc38286d70e2e1e241c58bf48133016c02981bb013102de14b88f680b706ec02d80fd0376016c07380999d9202da02dc05b01ce02644bd850f1d92257204cc36d072612fc13580991b661a1c17e80c58c8a1e6a04cc003019600cc14f8375067e08e40628c9d0736053412a405b89660db40df819f0cfe000c065802d12ea267464e855b02b5014e25f867f0582067c00181bb00a61f6c47f88d5131e26340df802b034a04e43cd86e302f6069c074805a80a70d9c25f81850cc2091407884b3037e04e40298b1505fe0ad438b8ad71b66083c2e085c90dc2058c170854d0a2202640d340f1837603c407ec1bf120103c60dd80530e2e1e5c746890681cf000c06581bb01ce03f447e828511f608e46a780f1053a1c5c16240fd86c22c540018e7515ad039e0dd88ff12e60dd44c6850f12be35a43cd8e8c80b73a6432a83870376016c38c80531d1a263202dc511030a19843c5844d01fa26f448480e70b1612cc02d81f081fb17d4001802b1c6203f209cc1cd134604e42a841cd800607ec4d281bb1202171446a82b7133d04e60dd890103f626940cf800311aa267c01586930f361b8c4d38e99178e06942c080df005a26846c9839b04d1049e60e827081130224041409b897212cc1c2818506c21984714812704b210fc24687890f2604e416886e102c61adc3cc81a709ee026c0e6841d19590f0e2ec82ac824f049c71943458566342a168c2d10a1101ce1a28e8900e50eae6828cf905923442139c30904e50a061d588b9050223421d5c299050e285203ac3e900e90e0e1f483c2802f0fe400b43658a5e005a19ac3f7002d0c4624880168613)))) (q (q (ReplayFast.packedGroup 6 0xb3c48b800b12dd00fe00180cb03f600fc4958919124a171415b403f86be000c25e800b130627244e68941061a3b4427285910421002e1c284bd06be12cc1e2800b045a2f0a016c0230cfe061400181bf003a001401681bb120223e448681fb01960cfc159890f050a0a5c0db88fb11ee23d468582cf1da20c4418488fd1212242c12181f90b2213ba016c1bf0091008e0df8023036e03ec01f802d009306ec33c403f83760152016c267004706dc07d8023037e00b4491899d00a6164a016c1bf00460db407d8183036e198c0028003021600b42b1803f070e28242d3879b0f4209bc374820b1a1600ac0c98924807f2474029894a805b16141b684b309a22b5c100891c804706fc0db802301ea07ec4954023800a007407d802d0046063c01f899d134a1aac697815701be01241cd81c502f901264ce8585130e1a5c4d182b30bf2345c6bb8d1a807f08cc0d08593097e16143558d2f052236cc0ab80df05fa39844a482ab0d2e255a011c0fb097e00b400181fb019608e44e189a50b0a34bc1af8db301be0a5c4a0815d1a9e265417f8982803b06ec0df81b7003a008c0fd803f009203ec016805506be019c5c7805303ca0e6c06d405583f623d4029890e809306ec0df81b7004600fc00e80b7037606fc0db8023007e0074033830b0d2606ec0df81b7004607ec01f801d097a012416782391a720c3c13880df045d012614b83c0807f07ec0018901123a26744d28053012605540c2899f1346235471489750f120b3c37083e712c1008e0df82df003b00140438082802b0a444d140058006007428e8005019600542ca8d9b040900560118005037e01c400180cb07c20cfc0dd81fb003a14740db8693074606c40f48bcf010e072c34480150426077402481a9049608ac0a7835902ae0bf401f805513860d4c4d240558b1e2404486824311f900fe02a892a802b03dc34980a5036e140422582a90afe3aac37581370029001600e8003000a00fc3488d79022e10b201fc005003a147400185951b36155c08b8428800b00740388003004602940db81bb037e00fc043853f000a072c05380c708061474294800300c21a441d1868903d235e42128777081601e40518773032a01ac17a834b07ca16e403480b5017a24ac487899506de273205ec68303e60b1438d816704f902d64f58295054602d434181f3060e09f412c898e816b37944e8406980d201e2051c69100f2000c125813702ae01a603481f3052208d203cc901134a0b1c4a5406993d61a0c05e84e5092a12f460a8906807f000c00e81bf0376008c05281b71bd601a4261811d00c2031c56686930d220e8c344878515a61ddc01f8487026e055c72580dd065e09c477d823d052e05fc34c8353122500fe00180610d261e1456983a30ee6065471a8efb047e0a4401f4069803a160403881b7000606fc0348de701ca061407a8b3d02ae12240a6827c803b008c00e827480d313e47528402803b007403881190805019e14b8912803b06fc0388023036e000c290807907b6028c06f81170982109c216849d0946104c27c824f00f603ec00e853f0d3e07ec07a80691b1500762a180e50cae050400e806707c9028e13a802280d306fc03440798efa09d2038c071004601e433f8061000501c60388023037e01e40db806880f305540c2807880e3008c0518d0f00e2340a051c52106e501c61648cf680d31614491899d052225440fd8053138500fe4aa895311f2255c0bc89468047008c28e81bf000601c42cc8557007e10a2011c003036e008c0df802d0d261a442a3821b0266017c00284d50a420e7c034817b09063a543bb84e90af101a6244814d05f5008e001802d0d2606dc0df81bb02161a44086803f07c200dc034807d0146008c05a40a392ce1f544b68961122e23ec4b7895f06c2087a034c4c3023a091c034810880f30e8c02f40738a3a01c4693859880c3147415f402d81f606fc0db8061050a00b2030c1b7037e245c4b08291128a014c0fd896e807f000c065810c802b365c01f400d837a0dec11c8187001a083c030800301a61ce434f866b074607bc00a85c7024a0bb41a68150802b000c0308015116a15cc0ff4061841e00340de81bb036606140968061034e023425f83610536225c16d888c80c3223c083898c807f0e44243401583760dec11c81b3002a049c0788072802b08e400a88c7000500d60328772802b0dec00a80f11b05005601f81bd037600d41da800d002a01843ac807902990186113803f006a02043b98400807f06ec0d9827505c601846d2803b884e000a01ac00d002a06ec1bd82390366061c0a9803f0722121424380651b3a02fc12a8d5d000201e42538da504e900560dd837b047206cc0ad8bd30246371c0ce827504e20d2401a400d841e054c11c837b001a0334773400d801a000c0ae80d3002a028c213400f80762d5a006c00d001e061c11c839b06f610ac17b86130006040606985130859003e006831f037a06ec1bd81b31cfe0a02006c18704720e6c1bd842b037a00340018ec70a9207a434f400d84720e6c1bd81bd037606cc1988287001e0034066804704ba000c2b9810104f6088c34f428780060dec06982818472398c6ae421f82e23c4210dc547000a1502103c65d02ef05dc10d820683d7141c0f5821e84f3087412a426b8cfe06120b0c4b506d2) (q (ReplayFast.packedGroup 6 0x12ec2c286690312002400f80df0d2e001400d800902160e9c44482f90aea08ec2b68067077e03942cd829506563382033c00502ae04fc0b4889b01de041200fc005070e0e9c03382cd076a102c6dc401b822e055400480050216006c3aa80f6803702d400d4009800a042c1d381550012007c0b1810b016a001444c88971106064444640b5800a0034442889704da34ba00fc0050012042c0aa801b016a034c44288971a5e09b46c0801e816b001400480f08037006c0854009800a00240aa80b50216225c00281b311060d7c44e8a090b0a12ec14882ab0f3636cc142888908a2223c3c5830d04720424010888c816b1a5c002810b0366220c44c889f11aa0a4444688890ba202d41928897018b031450440098012055408d80fb022a00140c3810b074e0a4469786ab1bb209b44448395001a009434f411b8012045e00280f187a6042a033c16b141216143cf86b503c10026002889b021606cc08b869701e200244418005074e0d7c0aa84b71d220e643cd82fd0db2226444f81631ce219144464009800a019c1d38297000a058c0048886822f045c078810a823300143c64117822e042c1d3869f000a042c14888890aea0df41048d5d0ada030c1524117800a042c1d3869f0312152c31480ef052222246ab8575081a166c6b78d6d19ca0e8411c82bb0bdd0456002889682270de414f866903860f8c6bf81d5042904360ba8b44809f0acc02f830904b6013a085c00511221a54002869d113a02bc00281b902aa1a6c0de8883113e221444b8e8d0f361e2c0d28109800a220c44c8e29113d04160b5832308f503ee00288848037001400d40f785222222078c00501d70a1444540e7882a0202010c669004103961ce81ae81bb001473e40b98676052a031c0b902f50126031804881b707f40f540d98746073206ac4010015032e2308469088a3992060c98f133e03ac484403f800a1104207403d8106001401d863f000618ec22486531d4e1a741ed83d902821a4c3bb842700aa144c01e80c1022a00fa01dc65d0076002a048c005020900ee32e80830eb2001404880cb00ca310401d40cb8cba020a048c005093a18ec048831f064e197404186f307a2031e0028112817f00145464091800a19740488082817b00140e040b5800a000c00b8886814700141de4081810a0204013406d9b9610a429982570c463a9a030c57f18f900d604180350801010e0218cd701a901462db8e7700a1005e00b806d0131012e00681c0802f01840258005015e005a030c1fd00da018403f84f9085a1ddc2ff848480ff02d407285ff1d2a109a030c1fd00c201b4200404b83fa01b4025840103fa01860028090809702f403080c704ea0874216842708260464025869b01cd018627c842d043a38ac13a8cb500fe028c03040bd817a08e405f84f90ada3a6c2e68eec817f02f405f80c783d2018205fc2391ae609d419c8278817b010427e80bf00f614741068274816b0394244406d816a01b40fe8089017a17c2044c521084e10b420984e30ef501b605e806d040607f401e811b011101b603680c7037e0a0a063c0b50a4201b405e81fd018e150c2618206818f130c0fe853909f605dc0638eab000a08640cc819b04d1031e29c84fb09f22b4c2128777098607f40bb841507b6031c1978027026e05b434f81990302053a063c1fd018e039a036c0bd016a036429085131a4e138c03d87770986032c03683af02ed01b603680c301a207f434f8137065e05da065c0d3019602bc036869f03a6070206cc0cb03fa020c0328be2819b01ec289874c817b07f405e852109fa01ec05fc4131a4e0ffc21340bd800a07f4041806514dd02de39c81c0816b07f40028091010607f426185210a8a13f43ad8176814b0fec0e040a38d2a039a00bc1fd002d027e11483308133100c13b40938a42086a047c4dd1da9021e2678dee80f306ec24f40778a96016a038c1c1065206ac698406b8a3a086c3bc83bb080501a61848b68802b249445988ad002a22c2023c123008e009a033c1850c02223a000c371047209540008d890ab60e5c54c807680ab149415f40538ca23a9a024c4630bfa048c013402389aa132c545807d1b2d002e011800a808b0a6c14288a8807f137c13a8640805b1274753855701321212015c0d501b2027c2124023804633cc1648cfe8047002c181833519d500760c68d58802b01bc455400b99e233f41658d0a800b0074011867f037e0614005800505660052002c00b004619fc0c281bf002a002c0168023037e0074002802b17be091434889a51a16158c18883091a2a0b0c4cf89a102de10d409881f908820744232402b8522002e011867f030a007400582b306ca255c49f8045004619fc0c281fb13a2000c0df80cb1da21fc44d189c1005a042c142817112da0b14167802a801700b4011867f030a000c0df810b036e002c4e08957134624a43f881fb01960a1414b89d112da24fc0b882cf1da20b14015c2fd066e0a52005c005036e00b401181bf003a00ac48a895112961a444ac8d0b0622002a015c005000606dc5ef802d004606fc00e81fb1a160c44184803f123a26744d2899f134207e401584410dc60f9c4b082cf074625d42e28ae51a3204c404782410d1d00fe00e83090622008c0fd802d050a0a5c01f89231386259c1c282cf078a25ea01fc1fb007e) (ReplayFast.packedGroup 6 0x6e434b804b00d7267c4d288d5006225d44a582370ba201ac00b81db126d01ae0c2899f134a261c46a8e5712ea1e6c58682d2809701ac71a80991b5a020a014c19f0289009e025864b1af9009634b802502860052012c0150032067c0a280150372006401286971349009600a81b9008200640c4807309ee2fd4013802908a612cc0188661030612d43ef894b133e0dd421f8135004a1e6c3ce878b06361aa40c9874315ae07c44c384110abe16fc0b04025830a19fc1a88251004a2582039c0310ce200540dc804100321b5c36f87970f2a07c42dc81851296094c1e3404b9afa1a9471886570095005600c801480e305342448040800b0014038406f800a1282021c005008501ae00280ba80cb00146ee4063800a181202fc0051a6500ae002802a8013043c004405d800a04ba02dc0051cfd014607e8008809b00140b1404b800a0322024c0050161011e0888008808b126c0044041800a0ed201cc107001100d6421800880631c9c004402d9c0e0022014c0a90011009e05680088047038c004401f800a040a00cc29b0011005600a81bd003200140468184803300540de89a2802b02f400a869d1251005634e89c10023002434a810702a9002e0c3800a801f16142fc805080130024001400b87c60032004c005021603dc0028019001e0024005826b00221a4408583a7003e2dfc00a86c300ca389477c868f011603fc2a5804107fa3c040ac40158012003c005826b0029007e005800f03c500660058009001e0bbc1358065002b024c041400b801209ac0028011001e002434880150016151c02f821706861a9c15083aa8017003c0054015801e035405180988023003c0088015035a0f7c00f8547003208a404c40198012003c00a801f002200bc5458f03035a0f7c002889b02160e9c2a5817b00b50056004826b000a042c1d38009001e004400a889b003202cc70d81d304b60e7c1d1803080331d640054015800a03cc718859f1b420bbc0118a8b016d0046007800902160e9c00885ad0032009c30e85130ada040400a8082804f003c00880191c82002a00fc26b0011006632681328023003c004826b02661a2c0084015800a2a940e040119afa096c06a400f8012042c1d3826b0022003c00980150d160edc5e5823112fa18aa00ac0050022002408583a7002a2b4c2308469069a15cc221805d151639fa00ac005001200546e680eb021500560028011001e006408583a70012004c44d826b0d1a00d40398deb047207a4221819508c6100c13181d900ed004e00980148033132c27d8a9c802b0e7c01b868f06ae01f430f83b70a2613ec5694013800a02fc13586910cd6004c0e081d30806100403983e30196027c27d83368027034c1bb834d001a097c0478598801f001400880090cd6042c1d384410d4a0074007862105e6043409e81c0801f00140088d7d0d4a110408583a7001e070473f806306ee10b402c8486801f001408583a7001209ac008854b1afa1a9406b866b017e36e4220801d089e1a44122841b033e0e9400980150d1200b404e859f0682009c0a480dd0092011c2f580290ada099418981fd04c20064612800f1835006600c8c4318aa025407686fb009900660078383189e30fc390809502ca03b200ac4411516164475984fb0b41004e220801302460fec01c827f00b21682008c009002200545bf80190011005600a8009002200dc1f0807d00331a440374015800a226c008804b00320024135810b074e005426b83571b22035404c8087045204642a58cda802b001408580090d22034c00f889b002200dc025818b074e09ac3358017002a129c2058045051e073c0e04045800a228c45e88bf118a230c0c184b50241005600280d31136004401b800904d61a4408583a700d6132c03e809b07460e94022801481370044004868f17960eda035c5130eed0046002804b0032002413586910cd6042c1d386890d1a026c05580d3014a226c3b9814d000a00643b98011031601aa052c005014901ae0958eb101aa0a3c03540ab801219ac348826b00961a24346809b07c203345e585250801026e18982a9162215fa025c005021600241d3809b015602d421683e11bbe017418981b1009502d600280ab02160e9c09c40ab8012026c346826b0156074c04c8401172e02d40688554816b10b421380e70f0902ae00281b30312002404d868d0d1209ac348810b074e0274013842d084e0174016831302e606c42a58158804f03440618027027e2d1204ec3e115da034406181b5069d026e004866b0136007404e8117151602ac2c883e10ae60344033813f094902ae1d2826b076e074c5e5809901022e5c2a18e2b07c1027601b80090d22034c1f0809c8137002424e8777084e15cc069809b1516045a04ec00900fa01be085800904d60014037409b8b2237c2037c899113e2274037888e80cf009c26f809d1b950116004826b0d2209140858005074e0a1421181d701d2026c4524031800a042c1d3828501d2011413988ce803f00142b4401b8cd235f427f81c91b7100260aa801b0366001400488970216007c002858506c210c417e829114120e1c4448883018a1e8c446401f800a227a004c0050012042c1d38291003e1a5c44482f91aae15d42168d270eee02ac2318031044a0ee444d401f80360454085829114121e7c35a879d0e86))) (q (q (ReplayFast.packedGroup 5 0x8401383110612249403780630105008600280150002006c0138311061201bc34f801f8002000c063804d00a200641d080570aea08244cf858d0251006e0c480138002005400180c7009a014400c81b30d2203640a183c708ae053c03040098002002c00c891c8003002c00280af037a004c00081b911ea1a5434d83af1246055449580090b1e011449281930c7a071a000c00b002602bc1d3869b03720514495858f0062249448a88d5123200040484013801606e40098925014e002c00281bd11ea1a6c03a892a8027002c0de88f5015e1a6c2c7892a802300541ce802102e634c408980a1003d003600a801a80170034012800a801b0044014400b803200d400586951201002e01a800d0026001403c81bd0052008c25e819f001605ec01e81a30dca00e401f87430bea3a5a005c691000606f43358019009a002c06983e10059004e00a8005001a01e401a81bd005200dc1cf8003009e004c0264037801a01e401a81bd030e067c0bd803d006e00fe0028019130e17ec64a4037802a067c0bd8ab11b9e00da01ec15f007700644c34037800a17d43358029004612f40d186e50d161d0c01b84a703ce07d421e8bcb08f210041844037881600ec1e58036807700a40118220806f00a4011819f02d6000c201841500be3132006c035006e06f400c804d0d22000c0de818701a60f842c8802d001a06c46e6402d800a005401c89a50b8600a4011819f01222584630802d062617a201cc019133d00de01a8003030e07e40de819f082a35f4352805b027a051c21680590b3d00d6014803902a9006e00d85e1007e07fa014c029120e06f4015c019133900a601589c3005200c44a8402b8d360092014c0e10049009e1a28004804b063c0cf80bc802b18c4002c0150372006400289a2803b0e84334857505f208e410487770172118a003c14f030213fc1568d2700f5001600c80150372267400a8019004a000c003869700521a4c0dc803b008e03541ed83d900aa00142678017003a38ac51580270859007600a8005099e03541ec83db0d2e06cc0dc8085003a009c216802b03be019c2458504804f156c28980351295007600a81b91349001606a83d90d2e009c0d981b9012e0014042801d028200f403d8413006e109c021806a803b11fc00e813e800b03541ec83db0d2e009c0d981b91c56109c216841306fe01ec75385d1000a036c15840478a7e14e4261807e80771a5c0dc83ad1b0e02640418539012e00ec0a08053002e0224212811f145500ee32e81b9031206ac0b9847f094e104c023855901f1001e0018189000e00ec0318db9082607dc0d68082807700ec00180290366) (ReplayFast.packedGroup 4 0x7a00ec1890011006e0058d12802300542d685ef09f6020a005c005002211ac246801b0016017200dc015000206cc001801b0d3e0084063801d009900860008038802300240c4801100260552008c06f0012001400a8001004e003c00f83db0cfe06cc0018025002218d401185850042348c2438e670eed004600080150cfe1a7c00181891a4a1614483898d03da00444de814f12f604ec63f4027800a0054000800f003e0f6433f82d90bf2000c34f80251a4a1614019899d04920c54672832b032e0a2a012c0550005007e00f8023800200aa00fc015000219fc34f8e9500e2007c01080010016000c05e80f51236093406983e10aea01b2010c00102e600ea00fc00b0002001425d8483087a03cc038866305b20e342fc868517de341c3cd8019028a063c00f81ab0182318c2568418803f002c000891c801f00140008015004204cc017802315161a7c012806f001e0c4400f400f802a00140128021005e04cc0118a8b02aa151c0fe80931a2633f4687800f1989009600a8005004200bc0998023151601a40aa4023802a00140058021005e04cc049802301e601bc1848d1319fa17dc2fd816b140e3c0c4ff4023802a002c00280010042024c099800300e2249418880230092019405e80cf0089008e00a802101260262010c0050016)) (q (ReplayFast.packedGroup 2 0x14005869f1aae15d400387f7098a13c2003c01500020014005869f1aae16b400780070c4e147c2938400800f00540048001000a002c34f8d570b5a005c2ba81b3001e10b40618019126e001c18e816d01020042005c01d00260022002c01d0012008c00d8013000a000400581550bee16140208d0f004a) (ReplayFast.packedGroup 1 0x18001009a000400a801d00161a7c002800f1aae0df4003800d098a0eda003c0150002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23132 : (runProg 6 (evenMask 217) (s23132,get4 s23132 0) p23132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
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
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 58] [12] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  intro h12 h24 h40 h56 h64 h76 h80 h83 h88 h98 h103 h112 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u128 (R u112 (R u80 Z2471 80) 112) 128)
  have u110 := (R u128 (R u112 (R u80 Z2477 80) 112) 128)
  have u108 := (R u128 (R u112 (R u80 Z2480 80) 112) 128)
  have u104 := (R u128 (R u112 (R u80 Z2481 80) 112) 128)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23132 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4119 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z991,Z5257,Z991,Z991⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6656,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,Z3018⟩,⟨⟨Z177,Z4732,Z177,Z177⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5736,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2235,(R Z7307 u83 83),Z2235,Z2235⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z348 u103 103),(R (R Z4910 u12 12) u76 76),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1415,Z6172,Z1415,Z1415⟩,⟨(R u113 Z2555 113),(R (R Z7771 u40 40) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3517⟩,⟨⟨Z618,(R (R Z4988 u12 12) u76 76),Z618,Z618⟩,⟨(R u29 Z1554 29),(R Z6436 u83 83),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2787,Z3860⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4266,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1009,Z5353,Z1009,Z1009⟩,⟨(R Z1945 u40 40),(R (R (R Z6810 u40 40) u83 83) u104 104),(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z3044⟩,⟨⟨(R u65 Z232 65),(R (R Z4750 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),(R Z5992 u98 98),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2324 109),(R Z7499 u83 83),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3317⟩,⟨⟨(R u1 Z408 1),(R (R Z4928 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1450,Z6240,Z1450,Z1450⟩,⟨(R u113 Z2604 113),(R (R Z7810 u40 40) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3632⟩,⟨⟨(R Z745 u16 16),(R (R Z5006 u12 12) u76 76),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1593 93),Z6522,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u56 Z2841 56),Z3885⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4382,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),Z5416,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2110 109),(R (R Z6951 u40 40) u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3067⟩,⟨⟨Z282,Z4793,Z282,Z282⟩,⟨Z1343,Z6046,Z1343,Z1343⟩,⟨(R u49 Z2490 49),(R (R (R (R Z7589 u40 40) u83 83) u98 98) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3357⟩,⟨⟨Z492,(R (R Z4950 u12 12) u76 76),Z492,Z492⟩,⟨(R u93 Z1488 93),Z6282,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R Z2675 u120 120),Z3715⟩,⟨⟨(R u80 (R Z824 u76 76) 80),(R (R (R Z5033 u12 12) u76 76) u103 103),(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨Z1733,(R Z6564 u98 98),Z1733,Z1733⟩,Z2953,Z4042⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4558 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,Z5550,Z1148,Z1148⟩,⟨(R (R (R Z2183 u98 98) u108 108) u110 110),(R (R Z7149 u40 40) u104 104),(R (R (R Z2183 u98 98) u108 108) u110 110),(R (R (R Z2183 u98 98) u108 108) u110 110)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z308,Z4835,Z308,Z308⟩,⟨Z1376,Z6126,Z1376,Z1376⟩,⟨(R u113 Z2517 113),(R (R Z7708 u40 40) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3460⟩,⟨⟨Z532,(R (R Z4968 u12 12) u76 76),Z532,Z532⟩,⟨(R u29 Z1504 29),Z6392,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u56 Z2748 56),Z3769⟩,⟨⟨Z923,Z5078,Z923,Z923⟩,⟨(R Z1813 u103 103),(R (R Z6608 u40 40) u104 104),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2989,(R (R Z4078 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4126,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 Z995 24),Z5313,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z6668,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,Z3023⟩,⟨⟨(R Z188 u76 76),(R (R Z4736 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1212 24),Z5768,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R Z2240 u108 108) u111 111),Z7344,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R u128 Z3242 128)⟩,⟨⟨(R Z352 u103 103),(R (R Z4914 u12 12) u76 76),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1422,Z6190,Z1422,Z1422⟩,⟨(R u49 Z2576 49),(R Z7776 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3575⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4992 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1564 29),(R Z6444 u83 83),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u56 Z2797 56),Z3873⟩⟩,⟨⟨⟨Z35,Z4310,Z35,Z35⟩,⟨Z1035,Z5366,Z1035,Z1035⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z6831 u40 40) u104 104),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,Z3048⟩,⟨⟨Z249,Z4770,Z249,Z249⟩,⟨(R u93 Z1299 93),(R Z6004 u108 108),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2334 45),(R (R (R Z7523 u40 40) u98 98) u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3323⟩,⟨⟨(R u65 Z446 65),(R (R Z4934 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1460 u76 76),Z6252,(R Z1460 u76 76),(R Z1460 u76 76)⟩,Z2628,Z3642⟩,⟨⟨Z750,(R (R (R Z5013 u12 12) u76 76) u103 103),Z750,Z750⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6534 u98 98),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2893,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4446,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u24 Z1107 24),Z5441,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z2122 109),(R (R Z7010 u40 40) u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3078 u64 64)⟩,⟨⟨Z287,Z4802,Z287,Z287⟩,⟨Z1350,(R Z6062 u98 98),Z1350,Z1350⟩,⟨(R u49 Z2505 49),(R (R (R Z7607 u40 40) u83 83) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3384⟩,⟨⟨Z505,(R (R Z4954 u12 12) u76 76),Z505,Z505⟩,⟨(R u93 Z1492 93),(R Z6350 u83 83),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R Z2680 u120 120),Z3729⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5040 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1737,(R Z6576 u108 108),Z1737,Z1737⟩,Z2964,(R (R Z4054 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4588,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1158 24),Z5601,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R (R Z2188 u98 98) u108 108) u110 110),Z7177,(R (R (R Z2188 u98 98) u108 108) u110 110),(R (R (R Z2188 u98 98) u108 108) u110 110)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z318,Z4856,Z318,Z318⟩,⟨Z1383,Z6134,Z1383,Z1383⟩,⟨(R u49 Z2524 49),Z7730,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3465⟩,⟨⟨Z550,(R (R Z4972 u12 12) u76 76),Z550,Z550⟩,⟨(R u29 Z1508 29),(R (R Z6410 u83 83) u98 98),(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2768,Z3794⟩,⟨⟨Z932,Z5099,Z932,Z932⟩,⟨Z1818,(R (R Z6616 u40 40) u104 104),Z1818,Z1818⟩,Z2993,(R (R (R Z4091 u12 12) u76 76) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4160 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z999,Z5318,Z999,Z999⟩,⟨(R u45 Z1885 45),Z6694,(R u45 Z1885 45),(R u45 Z1885 45)⟩,Z3033⟩,⟨⟨(R Z192 u76 76),(R (R Z4740 u12 12) u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5962,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2256,(R (R Z7362 u40 40) u104 104),Z2256,Z2256⟩,(R u128 (R u112 Z3293 112) 128)⟩,⟨⟨(R u24 Z359 24),(R (R Z4920 u12 12) u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1431,Z6198,Z1431,Z1431⟩,⟨(R u49 Z2586 49),(R (R (R Z7800 u40 40) u104 104) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3589⟩,⟨⟨(R Z693 u16 16),(R (R Z4996 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1568 29),Z6500,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2828,Z3877⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4322,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1039 u83 83),Z5380,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨Z1996,(R Z6842 u98 98),Z1996,Z1996⟩,Z3052⟩,⟨⟨Z262,Z4781,Z262,Z262⟩,⟨Z1321,Z6014,Z1321,Z1321⟩,⟨(R u45 Z2338 45),(R (R Z7541 u40 40) u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3328⟩,⟨⟨Z459,(R (R Z4938 u12 12) u76 76),Z459,Z459⟩,⟨(R Z1465 u76 76),Z6260,(R Z1465 u76 76),(R Z1465 u76 76)⟩,Z2652,Z3649⟩,⟨⟨(R u80 Z805 80),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6542 u98 98) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2933 113),Z3986⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4490,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1139,Z5511,Z1139,Z1139⟩,⟨Z2144,(R (R Z7087 u40 40) u104 104),Z2144,Z2144⟩,(R u128 Z3083 128)⟩,⟨⟨Z292,Z4815,Z292,Z292⟩,⟨Z1356,(R (R Z6072 u40 40) u104 104),Z1356,Z1356⟩,⟨(R u113 Z2509 113),(R Z7691 u98 98),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3422⟩,⟨⟨(R Z509 u76 76),(R (R (R Z4958 u12 12) u76 76) u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1496 93),(R Z6362 u98 98),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2708 113),Z3735⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5054 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1783,Z6588,Z1783,Z1783⟩,Z2976,(R (R Z4061 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4662,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1195 u83 83) u88 88),Z5652,(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨Z2199,(R (R Z7207 u40 40) u104 104),Z2199,Z2199⟩,Z3158⟩,⟨⟨Z325,Z4901,Z325,Z325⟩,⟨(R Z1407 u83 83),(R Z6144 u108 108),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u49 Z2529 49),(R (R (R (R Z7741 u40 40) u98 98) u104 104) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3495⟩,⟨⟨Z556,(R (R Z4978 u12 12) u76 76),Z556,Z556⟩,⟨(R u93 Z1528 93),(R (R (R Z6418 u40 40) u83 83) u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2778,Z3803⟩,⟨⟨Z944,Z5196,Z944,Z944⟩,⟨Z1826,(R (R Z6622 u40 40) u104 104),Z1826,Z1826⟩,Z2997,(R (R Z4109 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4218,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1005,Z5340,Z1005,Z1005⟩,⟨(R Z1920 u103 103),(R Z6793 u83 83),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z3038⟩,⟨⟨(R u1 Z206 1),(R (R Z4744 u12 12) u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u56 (R u24 Z1220 24) 56),(R Z5978 u83 83),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u45 Z2306 45),(R Z7490 u83 83),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u128 Z3303 128)⟩,⟨⟨(R u80 Z384 80),(R (R Z4924 u12 12) u76 76),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1441,(R Z6208 u108 108),Z1441,Z1441⟩,⟨(R u49 Z2590 49),(R (R Z7805 u40 40) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3615⟩,⟨⟨(R u80 Z708 80),(R (R Z5002 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1582 93),(R Z6508 u108 108),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2836 u103 103) u120 120),Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4362,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1070 93),Z5388,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2001 u40 40),(R (R Z6858 u40 40) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3060⟩,⟨⟨Z270,Z4788,Z270,Z270⟩,⟨Z1329,Z6022,Z1329,Z1329⟩,⟨(R u45 Z2395 45),(R (R (R Z7580 u40 40) u83 83) u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3339⟩,⟨⟨Z477,(R (R Z4942 u12 12) u76 76),Z477,Z477⟩,⟨(R u93 Z1484 93),Z6270,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2668,Z3677⟩,⟨⟨(R u112 (R u80 Z813 80) 112),(R (R Z5027 u12 12) u76 76),(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6552 u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2946,Z4002⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4504,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1144 u88 88),Z5531,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2152,(R (R (R Z7129 u40 40) u98 98) u104 104),Z2152,Z2152⟩,(R u128 Z3091 128)⟩,⟨⟨Z297,Z4823,Z297,Z297⟩,⟨Z1360,Z6090,Z1360,Z1360⟩,⟨(R u113 Z2513 113),Z7703,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3452⟩,⟨⟨Z524,(R (R Z4964 u12 12) u76 76),Z524,Z524⟩,⟨Z1500,(R Z6376 u108 108),Z1500,Z1500⟩,Z2731,Z3756⟩,⟨⟨Z907,Z5063,Z907,Z907⟩,⟨Z1799,Z6596,Z1799,Z1799⟩,Z2984,(R (R Z4070 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4686,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1199 u83 83) u88 88),Z5666,(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨Z2212,Z7245,Z2212,Z2212⟩,Z3183⟩,⟨⟨Z334,(R (R Z4906 u12 12) u76 76),Z334,Z334⟩,⟨(R Z1411 u83 83),Z6156,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u113 Z2549 113),(R (R (R Z7745 u40 40) u98 98) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3501⟩,⟨⟨(R Z560 u76 76),(R (R Z4982 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1533 93),(R Z6426 u83 83),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R Z2782 u120 120),Z3854⟩,⟨⟨Z960,Z5220,Z960,Z960⟩,⟨Z1833,(R Z6638 u108 108),Z1833,Z1833⟩,Z3006,(R (R Z4114 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4120 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z992,Z5270,Z992,Z992⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z6658,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,Z3019⟩,⟨⟨Z179,(R (R Z4733 u12 12) u76 76),Z179,Z179⟩,⟨(R u24 Z1209 24),Z5750,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7312 u40 40) u104 104),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z349 u103 103),(R (R Z4911 u12 12) u76 76),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1417,Z6180,Z1417,Z1417⟩,⟨(R u113 Z2557 113),(R (R Z7772 u40 40) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3521⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4989 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),(R Z6438 u83 83),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u56 Z2790 56),Z3861⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4280,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1029,(R Z5355 u103 103),Z1029,Z1029⟩,⟨(R Z1948 u40 40),(R Z6812 u83 83),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z3045⟩,⟨⟨(R u65 Z233 65),Z4752,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1287 93),Z5996,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2325 109),(R (R Z7514 u40 40) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3318⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4929 u12 12) u76 76) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1452,(R Z6242 u83 83),Z1452,Z1452⟩,⟨(R u113 Z2612 113),(R (R Z7812 u40 40) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3633⟩,⟨⟨(R Z746 u16 16),(R (R Z5009 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1594 93),Z6524,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u56 (R u24 Z2844 24) 56),Z3886⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4396,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1088 93),Z5417,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z2115 109),(R Z6982 u98 98),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3068⟩,⟨⟨Z283,Z4796,Z283,Z283⟩,⟨Z1347,Z6048,Z1347,Z1347⟩,⟨(R u49 Z2492 49),(R (R (R Z7597 u40 40) u83 83) u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3359⟩,⟨⟨Z495,(R (R Z4951 u12 12) u76 76),Z495,Z495⟩,⟨(R u93 Z1489 93),Z6284,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R Z2676 u120 120),Z3719⟩,⟨⟨Z830,(R (R (R Z5034 u12 12) u76 76) u103 103),Z830,Z830⟩,⟨Z1734,(R (R Z6570 u40 40) u104 104),Z1734,Z1734⟩,Z2958,Z4046⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4560 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1149 24),(R Z5559 u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R (R (R Z2184 u98 98) u108 108) u110 110),(R (R Z7150 u40 40) u104 104),(R (R (R Z2184 u98 98) u108 108) u110 110),(R (R (R Z2184 u98 98) u108 108) u110 110)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z309,Z4836,Z309,Z309⟩,⟨Z1380,Z6128,Z1380,Z1380⟩,⟨(R u113 Z2519 113),(R (R Z7709 u40 40) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3462⟩,⟨⟨(R Z534 u12 12),(R (R Z4969 u12 12) u76 76),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1505 29),Z6396,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u56 Z2749 56),Z3773⟩,⟨⟨Z924,Z5082,Z924,Z924⟩,⟨(R Z1814 u103 103),(R (R Z6610 u40 40) u104 104),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2990,(R (R Z4079 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4128,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z996 24),Z5314,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1871,Z6680,Z1871,Z1871⟩,Z3026⟩,⟨⟨(R Z189 u76 76),(R (R Z4737 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u24 Z1213 24),Z5899,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R Z2241 u111 111),(R (R Z7345 u40 40) u104 104),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u128 Z3244 128)⟩,⟨⟨Z353,(R (R Z4915 u12 12) u76 76),Z353,Z353⟩,⟨Z1424,Z6192,Z1424,Z1424⟩,⟨(R u49 Z2577 49),(R (R (R Z7797 u40 40) u104 104) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3581⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4993 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1565 29),(R Z6494 u98 98),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2801,Z3874⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4314,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1036 u83 83) u88 88),Z5371,(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨(R (R Z1975 u98 98) u110 110),Z6833,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,Z3049⟩,⟨⟨Z256,Z4772,Z256,Z256⟩,⟨Z1304,Z6006,Z1304,Z1304⟩,⟨(R u45 Z2335 45),(R (R Z7531 u40 40) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3324⟩,⟨⟨(R u65 Z447 65),(R (R Z4935 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1462 u76 76),(R Z6254 u98 98),(R Z1462 u76 76),(R Z1462 u76 76)⟩,(R u56 Z2641 56),Z3644⟩,⟨⟨(R u80 Z755 80),(R (R Z5018 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z6536 u98 98),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,(R u49 Z2895 49),(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,Z4458,Z88,Z88⟩,⟨(R u24 Z1108 24),Z5444,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z2128 109),(R (R Z7011 u40 40) u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u128 Z3079 128)⟩,⟨⟨Z289,Z4803,Z289,Z289⟩,⟨Z1353,(R Z6064 u98 98),Z1353,Z1353⟩,⟨(R u113 Z2506 113),(R (R (R Z7608 u40 40) u83 83) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3385⟩,⟨⟨(R Z506 u76 76),(R (R Z4955 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1493 93),(R Z6352 u83 83),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2681,Z3730⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5044 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,Z6578,Z1765,Z1765⟩,Z2965,(R (R Z4055 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4618,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1161,Z5605,Z1161,Z1161⟩,⟨Z2189,Z7185,Z2189,Z2189⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z320,(R Z4860 u103 103),Z320,Z320⟩,⟨Z1396,Z6136,Z1396,Z1396⟩,⟨(R u49 Z2525 49),(R (R (R Z7733 u40 40) u98 98) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3467⟩,⟨⟨Z551,(R (R Z4973 u12 12) u76 76),Z551,Z551⟩,⟨(R u29 Z1509 29),(R (R Z6412 u83 83) u98 98),(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2769,Z3797⟩,⟨⟨Z933,Z5100,Z933,Z933⟩,⟨Z1820,(R (R Z6618 u40 40) u104 104),Z1820,Z1820⟩,Z2994,(R (R Z4094 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4186,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1000 24),Z5320,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u109 Z1905 109),Z6696,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z3034⟩,⟨⟨(R Z193 u76 76),(R (R Z4741 u12 12) u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5968,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R Z2266 u12 12),(R (R (R Z7370 u40 40) u104 104) u108 108),(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R u128 (R u112 Z3296 112) 128)⟩,⟨⟨(R u24 Z365 24),(R (R Z4921 u12 12) u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1435,Z6200,Z1435,Z1435⟩,⟨(R u49 Z2587 49),(R (R (R Z7801 u40 40) u104 104) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3591⟩,⟨⟨(R Z694 u16 16),(R (R Z4999 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1569 29),(R (R Z6502 u40 40) u104 104),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2831,Z3878⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4326,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1040 u83 83) u88 88),Z5381,(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨(R Z1998 u40 40),(R (R Z6848 u40 40) u104 104),(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z3054⟩,⟨⟨Z263,Z4782,Z263,Z263⟩,⟨Z1322,Z6016,Z1322,Z1322⟩,⟨(R u45 Z2339 45),(R (R Z7542 u40 40) u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3333⟩,⟨⟨Z465,(R (R Z4939 u12 12) u76 76),Z465,Z465⟩,⟨(R u29 Z1473 29),(R (R Z6262 u40 40) u104 104),(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2662,Z3651⟩,⟨⟨(R u112 (R u80 Z807 80) 112),(R (R Z5022 u12 12) u76 76),(R u112 (R u80 Z807 80) 112),(R u112 (R u80 Z807 80) 112)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6544 u98 98) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2934 113),Z3990⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4492,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1140,(R Z5524 u103 103),Z1140,Z1140⟩,⟨Z2145,(R (R (R Z7099 u40 40) u83 83) u104 104),Z2145,Z2145⟩,(R u128 Z3085 128)⟩,⟨⟨Z293,Z4816,Z293,Z293⟩,⟨Z1357,Z6078,Z1357,Z1357⟩,⟨(R u113 Z2510 113),(R (R Z7697 u40 40) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3427⟩,⟨⟨Z510,(R (R Z4959 u12 12) u76 76),Z510,Z510⟩,⟨(R u93 Z1497 93),(R Z6364 u98 98),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2713 113),Z3738⟩,⟨⟨Z883,(R (R Z5055 u12 12) u76 76),Z883,Z883⟩,⟨Z1788,Z6590,Z1788,Z1788⟩,Z2978,(R (R Z4062 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4664,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1196 u83 83) u88 88),Z5663,(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨Z2209,(R Z7216 u83 83),Z2209,Z2209⟩,(R Z3179 u64 64)⟩,⟨⟨Z328,Z4902,Z328,Z328⟩,⟨(R Z1408 u83 83),Z6146,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u49 Z2530 49),(R (R (R Z7742 u40 40) u98 98) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3496⟩,⟨⟨Z557,(R (R Z4979 u12 12) u76 76),Z557,Z557⟩,⟨(R u93 Z1530 93),(R (R (R Z6420 u40 40) u83 83) u104 104),(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2779,Z3823⟩,⟨⟨Z957,Z5198,Z957,Z957⟩,⟨Z1827,(R (R Z6624 u40 40) u104 104),Z1827,Z1827⟩,Z2998,(R (R Z4110 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4246,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1006 24),Z5341,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1924,Z6795,Z1924,Z1924⟩,Z3041⟩,⟨⟨(R u1 Z207 1),(R (R Z4745 u12 12) u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z5980 u83 83),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R u45 Z2312 45),(R (R (R Z7493 u40 40) u83 83) u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 (R u112 Z3306 112) 128)⟩,⟨⟨(R u80 Z390 80),(R (R Z4925 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1443,Z6224,Z1443,Z1443⟩,⟨(R u49 Z2591 49),(R (R Z7806 u40 40) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3616⟩,⟨⟨(R u80 Z711 80),(R (R Z5003 u12 12) u76 76),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1590 93),Z6510,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R Z2837 u103 103) u120 120),Z3882⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4366,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),(R Z5391 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2002 u40 40),(R (R Z6859 u40 40) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3061⟩,⟨⟨Z276,Z4789,Z276,Z276⟩,⟨Z1335,Z6024,Z1335,Z1335⟩,⟨(R u45 Z2396 45),(R Z7582 u83 83),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3351⟩,⟨⟨Z478,(R (R Z4943 u12 12) u76 76),Z478,Z478⟩,⟨(R u93 Z1485 93),Z6272,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2669,Z3680⟩,⟨⟨(R u112 (R u80 Z818 80) 112),(R (R Z5028 u12 12) u76 76),(R u112 (R u80 Z818 80) 112),(R u112 (R u80 Z818 80) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6556 u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2947,Z4006⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4506,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1145 u88 88),Z5539,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2156,(R (R (R Z7145 u40 40) u104 104) u108 108),Z2156,Z2156⟩,Z3093⟩,⟨⟨Z298,Z4824,Z298,Z298⟩,⟨Z1368,Z6106,Z1368,Z1368⟩,⟨(R u113 Z2514 113),(R (R (R Z7705 u40 40) u104 104) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3455⟩,⟨⟨Z525,(R (R Z4965 u12 12) u76 76),Z525,Z525⟩,⟨(R u29 Z1501 29),Z6380,(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2734,Z3763⟩,⟨⟨Z920,Z5073,Z920,Z920⟩,⟨Z1800,(R (R (R Z6602 u40 40) u104 104) u108 108),Z1800,Z1800⟩,Z2986,(R (R Z4073 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4690,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1200 u83 83),Z5670,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨Z2215,Z7246,Z2215,Z2215⟩,(R u128 Z3195 128)⟩,⟨⟨Z340,(R (R Z4907 u12 12) u76 76),Z340,Z340⟩,⟨(R Z1412 u83 83),Z6160,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u113 Z2550 113),(R (R Z7748 u98 98) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3503⟩,⟨⟨(R Z561 u76 76),(R (R (R Z4983 u12 12) u76 76) u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1534 93),(R Z6428 u83 83),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R Z2783 u120 120),Z3855⟩,⟨⟨Z962,Z5225,Z962,Z962⟩,⟨Z1834,(R Z6640 u108 108),Z1834,Z1834⟩,Z3009,(R (R Z4115 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4122,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z993,Z5275,Z993,Z993⟩,⟨(R (R Z1867 u98 98) u104 104),Z6660,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,Z3020⟩,⟨⟨Z183,(R (R Z4734 u12 12) u76 76),Z183,Z183⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5752,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R (R Z2237 u108 108) u111 111),Z7317,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z350 u103 103),(R (R Z4912 u12 12) u76 76),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1418,(R Z6182 u83 83),Z1418,Z1418⟩,⟨(R Z2574 u98 98),(R (R Z7773 u40 40) u104 104),(R Z2574 u98 98),(R Z2574 u98 98)⟩,Z3566⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4990 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),(R Z6440 u83 83),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u56 Z2795 56),Z3866⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4302,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1030,Z5362,Z1030,Z1030⟩,⟨(R (R (R Z1971 u98 98) u104 104) u110 110),(R Z6829 u98 98),(R (R (R Z1971 u98 98) u104 104) u110 110),(R (R (R Z1971 u98 98) u104 104) u110 110)⟩,Z3046⟩,⟨⟨Z244,Z4754,Z244,Z244⟩,⟨(R u93 Z1292 93),(R (R Z5998 u40 40) u104 104),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2326 109),Z7516,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3319⟩,⟨⟨(R u65 Z440 65),(R (R Z4930 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1454,(R Z6244 u83 83),Z1454,Z1454⟩,⟨(R u113 Z2613 113),(R (R Z7813 u40 40) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3639⟩,⟨⟨(R Z747 u16 16),(R (R Z5010 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1595 93),Z6526,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u56 (R u24 Z2847 24) 56),(R (R Z3899 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4420,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,Z5420,Z1095,Z1095⟩,⟨(R u109 Z2116 109),(R (R Z6984 u40 40) u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3072⟩,⟨⟨Z285,Z4797,Z285,Z285⟩,⟨Z1348,(R Z6050 u83 83),Z1348,Z1348⟩,⟨(R u49 Z2494 49),(R (R (R (R Z7605 u40 40) u83 83) u104 104) u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3372⟩,⟨⟨Z503,(R (R Z4952 u12 12) u76 76),Z503,Z503⟩,⟨(R u93 Z1490 93),Z6286,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2677 u120 120),Z3725⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,(R (R Z6572 u40 40) u104 104),Z1735,Z1735⟩,Z2959,(R (R Z4050 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4568,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1154 24),Z5588,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R Z2185 u108 108) u110 110),Z7174,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z310,Z4846,Z310,Z310⟩,⟨Z1381,(R Z6130 u98 98),Z1381,Z1381⟩,⟨(R u113 Z2521 113),(R (R Z7710 u40 40) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3463⟩,⟨⟨(R Z536 u12 12),(R (R Z4970 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1506 29),(R Z6406 u83 83),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u56 Z2750 56),Z3774⟩,⟨⟨Z926,Z5087,Z926,Z926⟩,⟨Z1815,(R (R Z6612 u40 40) u104 104),Z1815,Z1815⟩,Z2991,(R (R Z4084 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4130,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z997,Z5316,Z997,Z997⟩,⟨(R u45 Z1873 45),Z6690,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z3028⟩,⟨⟨Z190,(R (R Z4738 u12 12) u76 76),Z190,Z190⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5954,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2245,(R Z7346 u108 108),Z2245,Z2245⟩,(R u128 Z3246 128)⟩,⟨⟨Z354,(R (R Z4918 u12 12) u76 76),Z354,Z354⟩,⟨Z1426,(R Z6194 u98 98),Z1426,Z1426⟩,⟨(R u49 Z2578 49),(R (R (R Z7798 u40 40) u104 104) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3585⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4994 u12 12) u76 76) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1566 29),(R Z6496 u98 98),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2803,Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4316,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1037 u83 83) u88 88),Z5375,(R (R Z1037 u83 83) u88 88),(R (R Z1037 u83 83) u88 88)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u110 110),(R Z6839 u98 98),(R (R (R Z1976 u98 98) u104 104) u110 110),(R (R (R Z1976 u98 98) u104 104) u110 110)⟩,Z3050⟩,⟨⟨Z258,Z4773,Z258,Z258⟩,⟨Z1307,Z6008,Z1307,Z1307⟩,⟨(R u45 Z2336 45),(R (R (R Z7539 u40 40) u104 104) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3325⟩,⟨⟨(R u65 Z452 65),(R (R Z4936 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1463 u76 76),(R Z6256 u98 98),(R Z1463 u76 76),(R Z1463 u76 76)⟩,(R u56 Z2645 56),Z3645⟩,⟨⟨(R u80 Z756 80),(R (R Z5019 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R (R Z6538 u40 40) u98 98) u104 104),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,(R u113 Z2921 113),(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4466,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1111 24),Z5479,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2133,(R (R Z7060 u40 40) u104 104),Z2133,Z2133⟩,Z3080⟩,⟨⟨Z290,Z4811,Z290,Z290⟩,⟨Z1354,Z6066,Z1354,Z1354⟩,⟨(R u113 Z2507 113),(R Z7688 u98 98),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3413⟩,⟨⟨(R Z507 u76 76),(R (R Z4956 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1494 93),Z6358,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2682 49),Z3732⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5045 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1770,Z6580,Z1770,Z1770⟩,Z2973,(R (R Z4056 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z139 u83 83),(R Z4626 u103 103),(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1164,Z5606,Z1164,Z1164⟩,⟨Z2197,Z7186,Z2197,Z2197⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z321,Z4886,Z321,Z321⟩,⟨Z1402,(R (R Z6138 u40 40) u104 104),Z1402,Z1402⟩,⟨(R u49 Z2526 49),(R (R Z7734 u98 98) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3488⟩,⟨⟨Z554,(R (R Z4976 u12 12) u76 76),Z554,Z554⟩,⟨(R u29 Z1510 29),(R Z6414 u83 83),(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2770,Z3799⟩,⟨⟨Z934,Z5128,Z934,Z934⟩,⟨Z1821,(R (R Z6620 u40 40) u104 104),Z1821,Z1821⟩,Z2995,(R (R Z4096 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4188,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1001 24),Z5329,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u109 Z1906 109),Z6702,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3035⟩,⟨⟨(R u1 Z195 1),(R (R Z4742 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1218 24),Z5974,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u45 Z2297 45),(R (R Z7375 u40 40) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u128 (R u112 Z3300 112) 128)⟩,⟨⟨Z380,(R (R Z4922 u12 12) u76 76),Z380,Z380⟩,⟨(R Z1437 u12 12),(R (R Z6202 u40 40) u104 104),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u49 Z2588 49),(R (R Z7803 u40 40) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3613⟩,⟨⟨(R Z695 u16 16),(R (R Z5000 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z6504 u40 40) u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R Z2834 u103 103) u120 120),Z3879⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4346,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1042,Z5383,Z1042,Z1042⟩,⟨(R Z1999 u40 40),(R (R (R Z6856 u40 40) u104 104) u108 108),(R Z1999 u40 40),(R Z1999 u40 40)⟩,Z3055⟩,⟨⟨Z265,Z4785,Z265,Z265⟩,⟨Z1323,Z6018,Z1323,Z1323⟩,⟨(R u45 Z2393 45),(R (R Z7543 u40 40) u104 104),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3335⟩,⟨⟨Z466,(R (R Z4940 u12 12) u76 76),Z466,Z466⟩,⟨(R u29 Z1477 29),(R (R Z6264 u40 40) u104 104),(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2663,Z3671⟩,⟨⟨(R u80 Z811 80),(R (R Z5023 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6546 u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2939 113),Z3994⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4502,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1142 u88 88),Z5526,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2150,(R Z7118 u98 98),Z2150,Z2150⟩,Z3087⟩,⟨⟨Z294,(R Z4818 u103 103),Z294,Z294⟩,⟨Z1358,Z6084,Z1358,Z1358⟩,⟨(R u113 Z2511 113),(R Z7698 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3430⟩,⟨⟨(R Z511 u76 76),(R (R Z4960 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1498 93),Z6366,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2714 113),Z3739⟩,⟨⟨Z905,(R (R Z5056 u12 12) u76 76),Z905,Z905⟩,⟨Z1789,Z6592,Z1789,Z1789⟩,Z2979,(R (R Z4065 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,Z4668,Z164,Z164⟩,⟨(R (R Z1197 u83 83) u88 88),(R Z5664 u103 103),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨Z2210,(R Z7224 u83 83),Z2210,Z2210⟩,(R Z3181 u64 64)⟩,⟨⟨Z329,(R (R Z4904 u12 12) u76 76),Z329,Z329⟩,⟨Z1409,Z6148,Z1409,Z1409⟩,⟨(R u49 Z2531 49),(R (R (R Z7743 u40 40) u98 98) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3498⟩,⟨⟨Z558,(R (R Z4980 u12 12) u76 76),Z558,Z558⟩,⟨(R u93 Z1531 93),(R (R Z6422 u83 83) u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2780,Z3830⟩,⟨⟨Z958,Z5202,Z958,Z958⟩,⟨Z1828,(R Z6630 u108 108),Z1828,Z1828⟩,Z2999,(R (R Z4111 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4250,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1007 24),Z5342,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1931,(R (R Z6798 u40 40) u104 104),Z1931,Z1931⟩,Z3042⟩,⟨⟨(R u65 Z221 65),(R (R Z4748 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),Z5986,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2322 109),(R Z7495 u83 83),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 (R u112 Z3309 112) 128)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4926 u12 12) u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1444,Z6228,Z1444,Z1444⟩,⟨(R u113 Z2602 113),(R (R Z7808 u40 40) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3619⟩,⟨⟨(R Z722 u110 110),(R (R (R Z5004 u12 12) u76 76) u103 103),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1591 93),Z6512,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R Z2838 u103 103) u120 120),Z3883⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4378,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),Z5401,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2083,(R (R Z6860 u40 40) u104 104),Z2083,Z2083⟩,Z3062⟩,⟨⟨Z277,(R Z4791 u103 103),Z277,Z277⟩,⟨Z1341,Z6030,Z1341,Z1341⟩,⟨(R u45 Z2397 45),(R Z7585 u83 83),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3352⟩,⟨⟨(R Z481 u12 12),(R (R (R Z4944 u12 12) u76 76) u103 103),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1486 93),Z6278,(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2670,Z3684⟩,⟨⟨(R u112 (R u80 Z819 80) 112),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6558 u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2949,Z4009⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4510,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1146,(R Z5543 u103 103),Z1146,Z1146⟩,⟨Z2157,(R (R Z7147 u40 40) u104 104),Z2157,Z2157⟩,(R u128 Z3096 128)⟩,⟨⟨Z299,Z4828,Z299,Z299⟩,⟨Z1369,(R Z6118 u83 83),Z1369,Z1369⟩,⟨(R u113 Z2515 113),(R (R Z7706 u40 40) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3456⟩,⟨⟨Z530,(R (R Z4966 u12 12) u76 76),Z530,Z530⟩,⟨(R u29 Z1502 29),Z6384,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u56 Z2736 56),Z3765⟩,⟨⟨Z921,Z5076,Z921,Z921⟩,⟨Z1811,(R (R (R Z6604 u40 40) u104 104) u108 108),Z1811,Z1811⟩,Z2987,(R (R Z4074 u12 12) u76 76)⟩⟩,⟨⟨⟨Z173,Z4726,Z173,Z173⟩,⟨(R u24 Z1203 24),Z5671,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2229,(R (R Z7269 u40 40) u104 104),Z2229,Z2229⟩,(R Z3209 u110 110)⟩,⟨⟨Z343,(R (R Z4908 u12 12) u76 76),Z343,Z343⟩,⟨Z1413,Z6164,Z1413,Z1413⟩,⟨(R u113 Z2552 113),(R (R (R Z7769 u40 40) u104 104) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3505⟩,⟨⟨(R Z562 u76 76),(R (R Z4984 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1535 93),(R Z6432 u83 83),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R Z2784 u120 120),Z3856⟩,⟨⟨Z989,Z5237,Z989,Z989⟩,⟨Z1838,(R Z6644 u108 108),Z1838,Z1838⟩,Z3011,(R (R Z4117 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4124,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z994 24),(R Z5291 u103 103),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6666,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z3021⟩,⟨⟨Z186,(R (R Z4735 u12 12) u76 76),Z186,Z186⟩,⟨(R u56 (R u24 Z1211 24) 56),(R Z5767 u103 103),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R (R Z2238 u108 108) u111 111),Z7318,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z351 u103 103),(R (R (R Z4913 u12 12) u76 76) u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1420,(R Z6184 u83 83),Z1420,Z1420⟩,⟨Z2575,(R (R Z7774 u40 40) u104 104),Z2575,Z2575⟩,Z3572⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4991 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1557 29),(R Z6442 u83 83),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u56 Z2796 56),Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4306,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1031,Z5363,Z1031,Z1031⟩,⟨(R (R (R Z1972 u98 98) u104 104) u110 110),Z6830,(R (R (R Z1972 u98 98) u104 104) u110 110),(R (R (R Z1972 u98 98) u104 104) u110 110)⟩,Z3047⟩,⟨⟨Z247,Z4766,Z247,Z247⟩,⟨(R u93 Z1293 93),(R (R Z6000 u40 40) u104 104),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z7520,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,Z3321⟩,⟨⟨(R u65 Z441 65),(R (R Z4931 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1457,Z6250,Z1457,Z1457⟩,(R u113 Z2615 113),Z3641⟩,⟨⟨(R Z748 u16 16),(R (R Z5011 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1606,Z6528,Z1606,Z1606⟩,(R u56 (R u24 Z2853 24) 56),Z3946⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4442,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1099 24),Z5432,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u109 Z2121 109),(R (R (R Z7009 u40 40) u104 104) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3074 u64 64)⟩,⟨⟨Z286,Z4799,Z286,Z286⟩,⟨Z1349,Z6058,Z1349,Z1349⟩,⟨(R u49 Z2497 49),(R (R (R Z7606 u40 40) u83 83) u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3382⟩,⟨⟨Z504,(R (R Z4953 u12 12) u76 76),Z504,Z504⟩,⟨(R u93 Z1491 93),Z6288,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R Z2679 u120 120),Z3726⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5036 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,(R Z6574 u108 108),Z1736,Z1736⟩,Z2962,(R (R Z4051 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4586,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1155 24),Z5592,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R Z2187 u98 98) u110 110),(R Z7175 u83 83),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z315,Z4848,Z315,Z315⟩,⟨Z1382,(R Z6132 u98 98),Z1382,Z1382⟩,⟨Z2522,(R Z7716 u108 108),Z2522,Z2522⟩,Z3464⟩,⟨⟨(R Z537 u12 12),(R (R (R Z4971 u12 12) u76 76) u103 103),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1507 29),(R Z6408 u83 83),(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2754,Z3793⟩,⟨⟨Z927,Z5093,Z927,Z927⟩,⟨(R Z1817 u103 103),(R (R Z6614 u40 40) u104 104),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2992,(R (R (R Z4090 u12 12) u76 76) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4148,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z998,Z5317,Z998,Z998⟩,⟨(R u45 Z1879 45),Z6692,(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z3029⟩,⟨⟨(R Z191 u76 76),(R (R Z4739 u12 12) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 Z1215 24),Z5960,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2250,Z7351,Z2250,Z2250⟩,(R Z3263 u111 111)⟩,⟨⟨(R u24 Z356 24),(R (R Z4919 u12 12) u76 76),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1428,(R Z6196 u98 98),Z1428,Z1428⟩,⟨(R u49 Z2579 49),(R (R (R Z7799 u40 40) u104 104) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3586⟩,⟨⟨Z671,(R (R Z4995 u12 12) u76 76),Z671,Z671⟩,⟨(R u29 Z1567 29),Z6498,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2807,Z3876⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4318,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1038 u83 83) u88 88),Z5376,(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨Z1990,(R (R (R Z6840 u40 40) u98 98) u104 104),Z1990,Z1990⟩,Z3051⟩,⟨⟨Z261,Z4774,Z261,Z261⟩,⟨Z1317,Z6012,Z1317,Z1317⟩,⟨(R u45 Z2337 45),(R (R Z7540 u40 40) u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3327⟩,⟨⟨Z455,(R (R Z4937 u12 12) u76 76),Z455,Z455⟩,⟨(R Z1464 u76 76),Z6258,(R Z1464 u76 76),(R Z1464 u76 76)⟩,(R u56 Z2647 56),Z3647⟩,⟨⟨(R Z776 u111 111),(R (R Z5020 u12 12) u76 76),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R (R Z6540 u40 40) u98 98) u104 104),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,(R u113 Z2928 113),Z3980⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4476,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1128,Z5508,Z1128,Z1128⟩,⟨Z2136,Z7084,Z2136,Z2136⟩,Z3082⟩,⟨⟨Z291,Z4814,Z291,Z291⟩,⟨Z1355,(R (R Z6070 u40 40) u104 104),Z1355,Z1355⟩,⟨(R u113 Z2508 113),(R (R (R Z7689 u40 40) u98 98) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3417⟩,⟨⟨(R Z508 u76 76),(R (R Z4957 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1495 93),Z6360,(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2705,Z3733⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5046 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1782,Z6586,Z1782,Z1782⟩,Z2975,(R (R Z4058 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4644 u103 103),Z141,Z141⟩,⟨Z1167,Z5635,Z1167,Z1167⟩,⟨Z2198,(R Z7202 u83 83),Z2198,Z2198⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z323,Z4887,Z323,Z323⟩,⟨Z1405,(R (R Z6140 u40 40) u104 104),Z1405,Z1405⟩,⟨(R u49 Z2528 49),(R Z7735 u98 98),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3489⟩,⟨⟨Z555,(R (R Z4977 u12 12) u76 76),Z555,Z555⟩,⟨(R u93 Z1527 93),(R Z6416 u83 83),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2777,Z3800⟩,⟨⟨Z941,Z5146,Z941,Z941⟩,⟨Z1822,(R (R Z6621 u40 40) u104 104),Z1822,Z1822⟩,Z2996,(R (R Z4098 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4214,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1002 24),Z5330,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u109 Z1917 109),Z6704,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z3037⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4743 u12 12) u76 76) u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5976,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u45 Z2303 45),(R Z7381 u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u128 (R u112 Z3302 112) 128)⟩,⟨⟨(R u80 Z381 80),(R (R Z4923 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1440,(R (R Z6204 u40 40) u104 104),Z1440,Z1440⟩,⟨(R u49 Z2589 49),(R (R Z7804 u40 40) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3614⟩,⟨⟨Z696,(R (R Z5001 u12 12) u76 76),Z696,Z696⟩,⟨(R u93 Z1581 93),(R Z6506 u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2835 u120 120),Z3880⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4358,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1065,Z5387,Z1065,Z1065⟩,⟨(R Z2000 u40 40),(R (R Z6857 u40 40) u104 104),(R Z2000 u40 40),(R Z2000 u40 40)⟩,Z3056⟩,⟨⟨Z267,Z4787,Z267,Z267⟩,⟨Z1327,Z6020,Z1327,Z1327⟩,⟨(R u45 Z2394 45),(R (R Z7544 u40 40) u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3337⟩,⟨⟨Z476,(R (R Z4941 u12 12) u76 76),Z476,Z476⟩,⟨(R u29 Z1483 29),(R Z6268 u108 108),(R u29 Z1483 29),(R u29 Z1483 29)⟩,Z2664,Z3675⟩,⟨⟨(R u112 (R u80 Z812 80) 112),(R (R Z5026 u12 12) u76 76),(R u112 (R u80 Z812 80) 112),(R u112 (R u80 Z812 80) 112)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6548 u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2942,Z3996⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4503,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1143 u88 88),Z5529,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2151,(R (R Z7120 u40 40) u104 104),Z2151,Z2151⟩,(R u128 Z3089 128)⟩,⟨⟨Z295,Z4820,Z295,Z295⟩,⟨Z1359,Z6086,Z1359,Z1359⟩,⟨(R u113 Z2512 113),Z7699,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3451⟩,⟨⟨Z512,(R (R Z4963 u12 12) u76 76),Z512,Z512⟩,⟨(R u93 Z1499 93),Z6368,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2719 113),Z3741⟩,⟨⟨Z906,Z5057,Z906,Z906⟩,⟨Z1791,Z6594,Z1791,Z1791⟩,Z2982,(R (R Z4066 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4682,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1198 u88 88),Z5665,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2211,(R Z7225 u83 83),Z2211,Z2211⟩,(R Z3182 u64 64)⟩,⟨⟨Z332,(R (R Z4905 u12 12) u76 76),Z332,Z332⟩,⟨(R Z1410 u83 83),Z6154,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u49 Z2532 49),(R (R (R Z7744 u40 40) u98 98) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3500⟩,⟨⟨(R Z559 u76 76),(R (R Z4981 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1532 93),(R (R Z6424 u83 83) u108 108),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R Z2781 u120 120),Z3850⟩,⟨⟨Z959,Z5207,Z959,Z959⟩,⟨Z1832,(R Z6636 u108 108),Z1832,Z1832⟩,Z3005,(R (R Z4112 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4258,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1008 24),Z5345,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1943,(R Z6807 u83 83),Z1943,Z1943⟩,Z3043⟩,⟨⟨(R u65 Z227 65),(R (R Z4749 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),Z5988,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2323 109),(R Z7498 u83 83),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 (R Z3312 u120 120) 128)⟩,⟨⟨Z406,(R (R Z4927 u12 12) u76 76),Z406,Z406⟩,⟨Z1448,Z6238,Z1448,Z1448⟩,⟨(R u113 Z2603 113),(R (R Z7809 u40 40) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3620⟩,⟨⟨Z724,(R (R Z5005 u12 12) u76 76),Z724,Z724⟩,⟨(R u93 Z1592 93),Z6520,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R Z2839 u103 103),Z3884⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4381,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),Z5407,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z2084 45),Z6948,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3066⟩,⟨⟨Z281,Z4792,Z281,Z281⟩,⟨Z1342,Z6034,Z1342,Z1342⟩,⟨(R u45 Z2398 45),(R Z7586 u83 83),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3355⟩,⟨⟨(R Z483 u12 12),(R (R Z4949 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1487 93),Z6280,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2674,Z3710⟩,⟨⟨(R u112 (R u80 Z823 80) 112),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u112 (R u80 Z823 80) 112),(R u112 (R u80 Z823 80) 112)⟩,⟨Z1723,(R Z6560 u98 98),Z1723,Z1723⟩,Z2952,Z4026⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4512,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1147 u88 88),Z5549,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2159,(R (R Z7148 u40 40) u104 104),Z2159,Z2159⟩,(R Z3102 u108 108)⟩,⟨⟨Z300,Z4831,Z300,Z300⟩,⟨Z1370,(R Z6120 u83 83),Z1370,Z1370⟩,⟨(R u113 Z2516 113),(R (R Z7707 u40 40) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3458⟩,⟨⟨Z531,(R (R Z4967 u12 12) u76 76),Z531,Z531⟩,⟨(R u29 Z1503 29),Z6388,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u56 Z2745 56),Z3767⟩,⟨⟨Z922,Z5077,Z922,Z922⟩,⟨(R Z1812 u103 103),(R (R Z6606 u40 40) u104 104),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2988,(R (R Z4077 u12 12) u76 76)⟩⟩,⟨⟨⟨Z174,Z4730,Z174,Z174⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5735,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2230,(R (R Z7270 u40 40) u104 104),Z2230,Z2230⟩,Z3211⟩,⟨⟨Z347,(R (R Z4909 u12 12) u76 76),Z347,Z347⟩,⟨Z1414,Z6170,Z1414,Z1414⟩,⟨(R u113 Z2553 113),(R (R Z7770 u40 40) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3506⟩,⟨⟨(R Z563 u76 76),(R (R Z4985 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1553,(R Z6434 u83 83),Z1553,Z1553⟩,(R Z2786 u120 120),Z3857⟩,⟨⟨(R u24 Z990 24),(R Z5250 u103 103),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1854,(R Z6648 u108 108),Z1854,Z1854⟩,Z3015,(R (R Z4118 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23132 ok23132)
