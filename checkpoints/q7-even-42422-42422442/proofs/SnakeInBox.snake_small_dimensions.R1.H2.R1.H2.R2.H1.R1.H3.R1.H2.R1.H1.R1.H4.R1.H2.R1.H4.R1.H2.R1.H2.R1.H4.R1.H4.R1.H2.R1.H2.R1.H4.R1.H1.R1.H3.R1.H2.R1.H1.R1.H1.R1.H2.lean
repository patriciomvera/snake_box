import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s27841 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1490998) (lf 57349) (lf 57349)) (node (lf 101716168319113) (lf 1107970730551590934) (lf 101716168319113) (lf 101716168319113)) (node (lf 8707854107422429315212) (lf 1062968266563715142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986913395)) (node (node (lf 11476787339) (lf 100066832859176) (lf 11476787339) (lf 11476787339)) (node (lf 1369155862459154472) (lf 1130534361507938372) (lf 1369155862459154472) (lf 1369155862459154472)) (lf 778333) (lf 9445881521099734106302)) (node (node (lf 100615985488019) (lf 123158724870216) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655849) (lf 666607516339306504) (lf 3825655849) (lf 3825655849)) (lf 1925349) (lf 3424567)) (node (node (lf 10773348927599370608644) (lf 140754333827084) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 17114341567) (lf 7231952420594004721684) (lf 17114341567) (lf 17114341567)) (lf 16040960235) (lf 3441023))) (node (node (node (lf 2483134469) (lf 138552156323916) (lf 2483134469) (lf 2483134469)) (node (lf 15772016811) (lf 1071946881670430756) (lf 15772016811) (lf 15772016811)) (node (lf 16175079629) (lf 1153055659521900632) (lf 16175079629) (lf 16175079629)) (lf 1135041812513980596)) (node (node (lf 918820095354028164) (lf 139649252048936) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93091568025198314593337364) (lf 138005084799046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1728667) (lf 9482770506746634698944)) (node (node (lf 3825393673) (lf 1130485978969063432) (lf 3825393673) (lf 3825393673)) (node (lf 516147) (lf 7969741112153366380552) (lf 516147) (lf 516147)) (lf 15906709733) (lf 3293511)) (node (node (lf 30239724216359) (lf 1071941932995690510) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907571875973) (lf 1153049058022850582) (lf 125907571875973) (lf 125907571875973)) (lf 132507057823917) (lf 98966650126366))) (node (node (node (lf 1105927) (lf 6641602571436743295004) (lf 1105927) (lf 1105927)) (node (lf 1062952877763674252) (lf 1062940781927301158) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1761367) (lf 140204310323383)) (node (node (lf 11745353871) (lf 8855401020266358947884) (lf 11745353871) (lf 11745353871)) (node (lf 9002857885867424645268) (lf 1071984265065775208) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 16980353229) (lf 3227913)) (node (node (lf 1269899) (lf 1130533257969762312) (lf 1269899) (lf 1269899)) (node (lf 9224227824150015983770) (lf 1107960283043250184) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7449927751) (lf 3539297)) (node (node (lf 819750800968704134) (lf 137998641971220) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 48933166964745) (lf 7969822193439333613606) (lf 48933166964745) (lf 48933166964745)) (lf 13503521126143666995246) (lf 1376296))) (node (node (node (lf 11208417415) (lf 131951999451166) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260774) (lf 1062950677531951160) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1108007568553951382) (lf 14020088513050675347548)) (node (node (lf 99516339626131) (lf 7896107282434980642868) (lf 99516339626131) (lf 99516339626131)) (node (lf 100617327796375) (lf 1130537662861443182) (lf 100617327796375) (lf 100617327796375)) (lf 1826975) (lf 3178789)) (node (node (lf 8191210140077751713934) (lf 1130494775330652172) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12684992669) (lf 9076861010750892507148) (lf 12684992669) (lf 12684992669)) (lf 13282128667113555558440) (lf 3342703)) (node (node (lf 3825541157) (lf 1130494776001740822) (lf 3825541157) (lf 3825541157)) (node (lf 1044953874296242312) (lf 9076770962947600744504) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 62129856946281) (lf 100067235512366)))) (node (node (node (node (lf 1106053) (lf 112163071557696) (lf 1106053) (lf 1106053)) (node (lf 828755251310133384) (lf 828752501791981604) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1826959) (lf 140753058463814) (lf 1826959) (lf 1826959)) (lf 16443662515)) (node (node (lf 42334217805837) (lf 7896107275837910876200) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282405043) (lf 1130538759554515012) (lf 12282405043) (lf 12282405043)) (lf 104576584825608356753915930) (lf 141304359002353)) (node (node (lf 118208171532423) (lf 139651399532616) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719541) (lf 1153002877594271752) (lf 106115288719541) (lf 106115288719541)) (lf 1990891) (lf 3375425)) (node (node (lf 99517145063557) (lf 747682759824424974) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819226783) (lf 9076861015148939018260) (lf 12819226783) (lf 12819226783)) (lf 1941613) (lf 95667980976156))) (node (node (node (lf 4630814725) (lf 1966192) (lf 4630814725) (lf 4630814725)) (node (lf 7315234853) (lf 140748495478820) (lf 7315234853) (lf 7315234853)) (node (lf 712787) (lf 1153052362329145452) (lf 712787) (lf 712787)) (lf 138554908639412)) (node (node (lf 918828892453707908) (lf 95669054717996) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702322573477) (lf 17181925446) (lf 134702322573477) (lf 134702322573477)) (lf 794717) (lf 3187075)) (node (node (lf 5972860937) (lf 1130494775062216712) (lf 5972860937) (lf 5972860937)) (node (lf 1548459) (lf 7969822176946659196936) (lf 1548459) (lf 1548459)) (lf 16443613413) (lf 3391829)) (node (node (lf 10847144912192706764806) (lf 140747891392526) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 125357748953220) (lf 7969822192339821985828) (lf 125357748953220) (lf 125357748953220)) (lf 139104127590573) (lf 117658348077086))) (node (node (node (lf 4764803079) (lf 7896071240443822080028) (lf 4764803079) (lf 4764803079)) (node (lf 3154436111) (lf 1098969578946330662) (lf 3154436111) (lf 3154436111)) (lf 65426780905495) (lf 1144050111280365750)) (node (node (lf 12013707411) (lf 8855256906177794457646) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508503) (lf 1108013062084804712) (lf 65424767508503) (lf 65424767508503)) (lf 6510338135) (lf 3195149)) (node (node (lf 10478164998020038606860) (lf 1130537656016338952) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389140541) (lf 8781623031379431981064) (lf 8389140541) (lf 8389140541)) (lf 6912794663) (lf 3178857)) (node (node (lf 1035927981531652230) (lf 1130531059751780372) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259970569) (lf 140748629000230) (lf 57729259970569) (lf 57729259970569)) (lf 132507192058031) (lf 98967589650476))) (node (node (node (lf 110512261111943) (lf 7527046293573482151976) (lf 110512261111943) (lf 110512261111943)) (node (lf 3154485289) (lf 1130537659237564472) (lf 3154485289) (lf 3154485289)) (lf 6510288983) (lf 141304224653533)) (node (node (lf 98966516703378) (lf 138550545711156) (lf 98966516703378) (lf 98966516703378)) (node (lf 135802505322663) (lf 140754334679156) (lf 135802505322663) (lf 135802505322663)) (lf 1585320401457348696) (lf 3326245)) (node (node (lf 15101075613) (lf 85221546967052) (lf 15101075613) (lf 15101075613)) (node (lf 4362592311) (lf 7231952417295469838350) (lf 4362592311) (lf 4362592311)) (lf 128108608430249) (lf 3449251)) (node (node (lf 57728185999397) (lf 85222218055702) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758980235) (lf 1153051259327840312) (lf 13758980235) (lf 13758980235)) (lf 132507192107241) (lf 131953073193006)))) (node (node (node (node (lf 1204359) (lf 138551351017536) (lf 1204359) (lf 1204359)) (node (lf 1044936279962468488) (lf 90170355925028) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1679561) (lf 140753863868486) (lf 1679561) (lf 1679561)) (lf 9224480056519836713138)) (node (node (lf 95118293049483) (lf 9298059825442386935848) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308953267) (lf 138003205521478) (lf 16308953267) (lf 16308953267)) (lf 2056413) (lf 141304358772929)) (node (node (lf 963857191810515078) (lf 85221278965768) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 864792845495992488) (lf 7969669054559328321544) (lf 864792845495992488) (lf 864792845495992488)) (lf 7852597349) (lf 3547567)) (node (node (lf 125906229502117) (lf 882790748645785614) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 7231952421693516349462) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 62129722466349) (lf 112160655638556))) (node (node (node (lf 13221568645) (lf 2080894) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125925) (lf 882796796832153638) (lf 130303739125925) (lf 130303739125925)) (lf 133055269986450) (lf 69826975162455)) (node (node (lf 1215997189164187654) (lf 98967589650476) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 134702591025317) (lf 1130533263338471512) (lf 134702591025317) (lf 134702591025317)) (lf 761933) (lf 3326211)) (node (node (lf 1261056277933637652) (lf 1130511267736879112) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1564843) (lf 7969876220142187741192) (lf 1564843) (lf 1564843)) (lf 16443547813) (lf 3359067)) (node (node (lf 127005338443943) (lf 1130493676355878932) (lf 127005338443943) (lf 127005338443943)) (node (lf 1468229558448218118) (lf 1098968476817080356) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 9298240007368016167084) (lf 139648580960286))) (node (node (node (lf 2617434119) (lf 7379454321087469649950) (lf 2617434119) (lf 2617434119)) (node (lf 61026049777679) (lf 140754334040102) (lf 61026049777679) (lf 61026049777679)) (lf 122610110881943) (lf 9372058511608756486326)) (node (node (lf 14161436819) (lf 7896107279136445759534) (lf 14161436819) (lf 14161436819)) (node (lf 93696104703966975552176150) (lf 1071986464089030764) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 6376054815) (lf 3244303)) (node (node (lf 8117414155484147122316) (lf 140754333794312) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107757) (lf 9076861008551869251592) (lf 8389107757) (lf 8389107757)) (lf 16577847527) (lf 3342697)) (node (node (lf 22542605918217) (lf 1130534358286712852) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490495625) (lf 882806686732550200) (lf 13490495625) (lf 13490495625)) (lf 17114718443) (lf 112161729380396))) (node (node (node (lf 900812293645844612) (lf 9297933724652820332584) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7583686697) (lf 138001863196740) (lf 7583686697) (lf 7583686697)) (lf 729161) (lf 9445872513899808129212)) (node (node (lf 1237015) (lf 9371909859828724056118) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 639585918575034376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 17248821465) (lf 3309863)) (node (node (lf 123158188507292) (lf 1044920335097200652) (lf 123158188507292) (lf 123158188507292)) (node (lf 4228309023) (lf 1153040261392826382) (lf 4228309023) (lf 4228309023)) (lf 1080992019110461640) (lf 3391869)) (node (node (lf 7046766601) (lf 1044920335768289302) (lf 7046766601) (lf 7046766601)) (node (lf 42336231399437) (lf 140750642266180) (lf 42336231399437) (lf 42336231399437)) (lf 16175194345) (lf 100067638165556)))) (node (node (node (node (lf 872488965) (lf 1638472) (lf 872488965) (lf 872488965)) (node (lf 11745468587) (lf 1044925283906158628) (lf 11745468587) (lf 11745468587)) (node (lf 1974473) (lf 8781713147352444665944) (lf 1974473) (lf 1974473)) (lf 13724936101522781798452)) (node (node (lf 112710479093893) (lf 9298122875837170237480) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638464533) (lf 138004547862598) (lf 31339638464533) (lf 31339638464533)) (lf 2056415) (lf 141303419248833)) (node (node (lf 7896026205551422750854) (lf 1130481580922486792) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105565532881064) (lf 9002749773083725561864) (lf 105565532881064) (lf 105565532881064)) (lf 7315693605) (lf 3293509)) (node (node (lf 1026915284316102788) (lf 1044920335231418382) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1153027620231151800) (lf 1153022669743390742) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 132507057873069) (lf 139648446742556))) (node (node (node (lf 11074183301) (lf 7895963154052764991516) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 972868789379727398) (lf 130303739076749) (lf 130303739076749)) (lf 7852302357) (lf 140204310421719)) (node (node (lf 11745222795) (lf 7527172396562072010796) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759972) (lf 1130538760896692312) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6241755165) (lf 3547567)) (node (node (lf 253979) (lf 1130522262853320712) (lf 253979) (lf 253979)) (node (lf 1466523) (lf 1044909887320539144) (lf 1466523) (lf 1466523)) (lf 7986815079) (lf 3408225)) (node (node (lf 100617059360903) (lf 1130504671472320532) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964805) (lf 9076861023945032040484) (lf 48933166964805) (lf 48933166964805)) (lf 9298240007367613317292) (lf 105564391079976))) (node (node (node (lf 10134560903) (lf 7895981169550786134046) (lf 10134560903) (lf 10134560903)) (node (lf 105015105872015) (lf 138001057890360) (lf 105015105872015) (lf 105015105872015)) (lf 999917878962176150) (lf 2089211)) (node (node (lf 3557007381) (lf 139649654702126) (lf 3557007381) (lf 3557007381)) (node (lf 105015777091751) (lf 1108015261108060268) (lf 105015777091751) (lf 105015777091751)) (lf 1827031) (lf 3522845)) (node (node (lf 10551960982613777399822) (lf 1130485979237498892) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980123837) (lf 1153002877862707212) (lf 16980123837) (lf 16980123837)) (lf 1908841) (lf 3309933)) (node (node (lf 7046766631) (lf 140754333892628) (lf 7046766631) (lf 7046766631)) (node (lf 15638143177) (lf 1107986671322316856) (lf 15638143177) (lf 15638143177)) (lf 16040911023) (lf 1409068))) (node (node (node (lf 1006739467) (lf 7379508369780556333096) (lf 1006739467) (lf 1006739467)) (node (lf 7583834157) (lf 1130531062973005892) (lf 7583834157) (lf 7583834157)) (lf 15034163414) (lf 14093884496544902529118)) (node (node (lf 5838921751) (lf 8855401031261475225664) (lf 5838921751) (lf 5838921751)) (node (lf 1515577) (lf 5534689829625983565832) (lf 1515577) (lf 1515577)) (lf 843877) (lf 3211569)) (node (node (lf 10773132750418941878276) (lf 1071941932861472780) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 8523341855) (lf 6789077440436839301140) (lf 8523341855) (lf 8523341855)) (lf 1080992019110232232) (lf 3539325)) (node (node (lf 128104447402149) (lf 1071941933532561430) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906480325) (lf 9076861041537218084932) (lf 15906480325) (lf 15906480325)) (lf 17248952557) (lf 138550545711156))))) (node (node (node (node (node (lf 90117) (lf 138550679928886) (lf 90117) (lf 90117)) (node (lf 128105521160357) (lf 1130538756467507222) (lf 128105521160357) (lf 128105521160357)) (node (lf 1958091) (lf 1071975465952673862) (lf 1958091) (lf 1958091)) (lf 7986896979)) (node (node (lf 7453250302387237781643) (lf 9297978760649094119464) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1369155863667114024) (lf 1098986071620747332) (lf 1369155863667114024) (lf 1369155863667114024)) (lf 761939) (lf 9445881521099733975230)) (node (node (lf 118208171532435) (lf 131954818023496) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543157) (lf 7969660047360073564168) (lf 4362543157) (lf 4362543157)) (lf 1990885) (lf 3359035)) (node (node (lf 99517413531813) (lf 698140415144149006) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292335) (lf 7969822183543728963604) (lf 12819292335) (lf 12819292335)) (lf 15906726091) (lf 3506559))) (node (node (node (lf 4630618117) (lf 131955757547606) (lf 4630618117) (lf 4630618117)) (node (lf 1053937981860438154) (lf 1130537657895387172) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16175079625) (lf 1153056759033544792) (lf 16175079625) (lf 16175079625)) (lf 138554908754100)) (node (node (lf 918828891447050372) (lf 6641611587432091074604) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973740197) (lf 135250333057094) (lf 101716973740197) (lf 101716973740197)) (lf 2056395) (lf 1157564758318907584)) (node (node (lf 5972877321) (lf 738675560167014408) (lf 5972877321) (lf 5972877321)) (node (lf 94905178124558540946620442) (lf 8560036922513145774088) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 16443580645) (lf 3342663)) (node (node (lf 10846928735012546469894) (lf 1130534357884059662) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 125358017413317) (lf 9076861016248450646038) (lf 125358017413317) (lf 125358017413317)) (lf 139104396091565) (lf 105563719991326))) (node (node (node (lf 1006706695) (lf 7527046286976412385308) (lf 1006706695) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 1130533259983028262) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 65426915254343) (lf 140204310192311)) (node (node (lf 783713206178758790) (lf 131952938975276) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1499191) (lf 1130534363923857512) (lf 1499191) (lf 1499191)) (lf 14832738461) (lf 3293449)) (node (node (lf 1286173) (lf 1071941932593037320) (lf 1286173) (lf 1286173)) (node (lf 4362575925) (lf 140746615734280) (lf 4362575925) (lf 4362575925)) (lf 7449927719) (lf 3162467)) (node (node (lf 1035927981531660455) (lf 972862741596012564) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 57729259986953) (lf 8560118003799113007142) (lf 57729259986953) (lf 57729259986953)) (lf 16175194347) (lf 138549740404776))) (node (node (node (lf 747680011046158471) (lf 6420241649148895789096) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 1071952929991475342) (lf 1130533261190987832) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1777753) (lf 14020088513050675216444)) (node (node (lf 99516339626117) (lf 109963242962996) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968418983) (lf 1108016360619688046) (lf 135801968418983) (lf 135801968418983)) (lf 17114587295) (lf 3195173)) (node (node (lf 12953313437) (lf 828747552983023628) (lf 12953313437) (lf 12953313437)) (node (lf 16980091053) (lf 1153052355886694412) (lf 16980091053) (lf 16980091053)) (lf 13282160193960348811304) (lf 3277173)) (node (node (lf 2751766537) (lf 1130504671606538262) (lf 2751766537) (lf 2751766537)) (node (lf 1486246156249423882) (lf 1153040264211398712) (lf 1486246156249423882) (lf 1486246156249423882)) (lf 7584211053) (lf 105564793733166)))) (node (node (node (node (lf 1138821) (lf 117660629778496) (lf 1138821) (lf 1138821)) (node (lf 1044936279962468516) (lf 1130504672546062372) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1958031) (lf 1108015258624950342) (lf 1958031) (lf 1958031)) (lf 16577880275)) (node (node (lf 9887652997285959254020) (lf 8265042157312772997160) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12148170899) (lf 140750642962500) (lf 12148170899) (lf 12148170899)) (lf 1827037) (lf 141304359002337)) (node (node (lf 118209782210711) (lf 131955086458956) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107974313) (lf 6124994647185017716744) (lf 101717107974313) (lf 101717107974313)) (lf 133056612319460) (lf 3408193)) (node (node (lf 125906229469349) (lf 1130494775464869902) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325167) (lf 1153052356423565332) (lf 17114325167) (lf 17114325167)) (lf 68726792478797) (lf 98966515908636))) (node (node (node (lf 9463472261) (lf 138554572243056) (lf 9463472261) (lf 9463472261)) (node (lf 7315234829) (lf 140754334023716) (lf 7315234829) (lf 7315234829)) (node (lf 16309215443) (lf 9076897092324469669996) (lf 16309215443) (lf 16309215443)) (lf 2023543)) (node (node (lf 1171471) (lf 7379508371979579588652) (lf 1171471) (lf 1171471)) (node (lf 134702322573461) (lf 1044953871208480856) (lf 134702322573461) (lf 134702322573461)) (lf 6510321741) (lf 3195139)) (node (node (lf 5973155861) (lf 828747552714588168) (lf 5973155861) (lf 5973155861)) (node (lf 1548443) (lf 8560117987306438590472) (lf 1548443) (lf 1548443)) (lf 15906676933) (lf 3424597)) (node (node (lf 10847144912193109417990) (lf 140754333843470) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125358017388676) (lf 8560118002699601379364) (lf 125358017388676) (lf 125358017388676)) (lf 130307497500845) (lf 131951999451166))) (node (node (node (lf 1543626759) (lf 105563585773596) (lf 1543626759) (lf 1543626759)) (node (lf 7449468967) (lf 1130537658029604902) (lf 7449468967) (lf 7449468967)) (lf 103367511432038939215151126) (lf 1144050111280234678)) (node (node (lf 14161191059) (lf 100067235512366) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258007) (lf 1130538761970434152) (lf 65424633258007) (lf 65424633258007)) (lf 8523620447) (lf 3244301)) (node (node (lf 10537312397) (lf 1107970729612066824) (lf 10537312397) (lf 10537312397)) (node (lf 4094074909) (lf 1153040260990173192) (lf 4094074909) (lf 4094074909)) (lf 16040927463) (lf 3211625)) (node (node (lf 1384489) (lf 1062934734143586324) (lf 1384489) (lf 1384489)) (node (lf 57730333745161) (lf 1153040263003439142) (lf 57730333745161) (lf 57730333745161)) (lf 17114734831) (lf 100067101294636))) (node (node (node (lf 110512261111941) (lf 7895981175048344272936) (lf 110512261111941) (lf 110512261111941)) (node (lf 4362461229) (lf 1130538758749208632) (lf 4362461229) (lf 4362461229)) (lf 5973401673) (lf 9445872513900345131228)) (node (node (lf 98966046916740) (lf 8855337975369133785142) (lf 98966046916740) (lf 98966046916740)) (node (lf 135801968320663) (lf 140754334695542) (lf 135801968320663) (lf 135801968320663)) (lf 193520556818524) (lf 3162407)) (node (node (lf 12886196380) (lf 137998105100300) (lf 12886196380) (lf 12886196380)) (node (lf 4362592303) (lf 1153022669206519822) (lf 4362592303) (lf 4362592303)) (lf 132506789388457) (lf 3187075)) (node (node (lf 57727112224777) (lf 137998776188950) (lf 57727112224777) (lf 57727112224777)) (node (lf 1925323) (lf 1153052358839484472) (lf 1925323) (lf 1925323)) (lf 141303419363565) (lf 1425454)))) (node (node (node (node (lf 1204363) (lf 139650862661696) (lf 1204363) (lf 1204363)) (node (lf 1044936279962452104) (lf 137999715713060) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1843405) (lf 8707908156658962727000) (lf 1843405) (lf 1843405)) (lf 2007157)) (node (node (lf 112710479093899) (lf 9371846801737359360040) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308920467) (lf 127553751547974) (lf 16308920467) (lf 16308920467)) (lf 1810587) (lf 141304224686305)) (node (node (lf 963870386419851410) (lf 698134917183275016) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105565532897460) (lf 1153003977105915912) (lf 105565532897460) (lf 105565532897460)) (lf 7047258181) (lf 3178821)) (node (node (lf 125905692565637) (lf 85221681184782) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575609) (lf 828744799506333718) (lf 12953575609) (lf 12953575609)) (lf 68726792429645) (lf 131951865233436))) (node (node (node (lf 10000375941) (lf 139654889193596) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 1130511269750145062) (lf 130303739125901) (lf 130303739125901)) (lf 7852466245) (lf 69826975162423)) (node (node (lf 1215997190170861574) (lf 9297969755648862617644) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 134702591025301) (lf 1071975468972752984) (lf 134702591025301) (lf 134702591025301)) (lf 1024093) (lf 3350935)) (node (node (lf 1261056277933637640) (lf 85221278531592) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1564827) (lf 8560172030501967134728) (lf 1564827) (lf 1564827)) (lf 15369543845) (lf 3391835)) (node (node (lf 100616656707719) (lf 747682760227078164) (lf 100616656707719) (lf 100616656707719)) (node (lf 12027736550504451858438) (lf 140748494782500) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 8855504637150434525356) (lf 94569274638376))) (node (node (node (lf 4764917767) (lf 92369580261406) (lf 4764917767) (lf 4764917767)) (node (lf 96218744414351) (lf 882806692436803640) (lf 96218744414351) (lf 96218744414351)) (lf 135804250415255) (lf 1024123)) (node (node (lf 7748434236364146507923) (lf 9371846805035894243374) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 1130534364192292972) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 8523603999) (lf 3424537)) (node (node (lf 1302559) (lf 698136016963354636) (lf 1302559) (lf 1302559)) (node (lf 8389107741) (lf 1153051256106614792) (lf 8389107741) (lf 8389107741)) (lf 16040911015) (lf 3178861)) (node (node (lf 57727112241189) (lf 1130537656821645332) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906181) (lf 7969876246530466807864) (lf 128107668906181) (lf 128107668906181)) (lf 16040943791) (lf 117659287601196))) (node (node (node (lf 900812293645844612) (lf 6715398561528040243240) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7583834159) (lf 972885282054144068) (lf 7583834159) (lf 7583834159)) (lf 6510288969) (lf 9335178535360133824700)) (node (node (lf 2080563219) (lf 131953610063926) (lf 2080563219) (lf 2080563219)) (node (lf 9076626847213796245654) (lf 7969633025762309292040) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1843417) (lf 3326247)) (node (node (lf 15033958558) (lf 1130531059214909452) (lf 15033958558) (lf 15033958558)) (node (lf 8523341879) (lf 9076861011850404134926) (lf 8523341879) (lf 8523341879)) (lf 1080992019110461608) (lf 3416479)) (node (node (lf 57728185999369) (lf 1130531059885998102) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551661581) (lf 8560262135479863541828) (lf 59928551661581) (lf 59928551661581)) (lf 17248952559) (lf 105565196386356)))) (node (node (node (node (lf 1409359877) (lf 139651399532616) (lf 1409359877) (lf 1409359877)) (node (lf 11611234443) (lf 1130531060825522212) (lf 11611234443) (lf 11611234443)) (node (lf 1974497) (lf 9076861052532334362712) (lf 1974497) (lf 1974497)) (lf 139104664576181)) (node (node (lf 112711552835717) (lf 123156577386536) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864357) (lf 130852286480454) (lf 64325255864357) (lf 64325255864357)) (lf 1826971) (lf 1157564759124345056)) (node (node (lf 1543675913) (lf 698139315229851656) (lf 1543675913) (lf 1543675913)) (node (lf 516157) (lf 1153011673687425032) (lf 516157) (lf 516157)) (lf 7852564549) (lf 3162439)) (node (node (lf 1026919682362613892) (lf 1130531059349127182) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1613893) (lf 1153029266813255702) (lf 1613893) (lf 1613893)) (lf 139104127639757) (lf 92369580261406))) (node (node (node (lf 13221666949) (lf 92369446043676) (lf 13221666949) (lf 13221666949)) (node (lf 846771849111306380) (lf 1130522264866586662) (lf 846771849111306380) (lf 846771849111306380)) (lf 12544308438262711205956) (lf 140204310421687)) (node (node (lf 96217938911367) (lf 7896107278036934131756) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759956) (lf 140754334449752) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8389369885) (lf 3383707)) (node (node (lf 1286299) (lf 1044920334828765192) (lf 1286299) (lf 1286299)) (node (lf 2056371) (lf 1062924286098456584) (lf 2056371) (lf 2056371)) (lf 7047274567) (lf 3440993)) (node (node (lf 127005875364007) (lf 882790749048438804) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 1153051257985663012) (lf 57729259987013) (lf 57729259987013)) (lf 1957999) (lf 109962437656616))) (node (node (node (lf 11208302727) (lf 6715398556030482104350) (lf 11208302727) (lf 11208302727)) (node (lf 131404458746023) (lf 1130522266074546232) (lf 131404458746023) (lf 131404458746023)) (lf 9076798002144061571222) (lf 2056435)) (node (node (lf 237589) (lf 7379517383576880857140) (lf 237589) (lf 237589)) (node (lf 101717107859607) (lf 1130538762238869612) (lf 101717107859607) (lf 101717107859607)) (lf 17114587351) (lf 3359007)) (node (node (lf 10671546511) (lf 738675560435449868) (lf 10671546511) (lf 10671546511)) (node (lf 12685058221) (lf 1153011673955860492) (lf 12685058221) (lf 12685058221)) (lf 13282160193960349040712) (lf 3342701)) (node (node (lf 31338833174537) (lf 738675561106538518) (lf 31338833174537) (lf 31338833174537)) (node (lf 14564270217) (lf 140749836959800) (lf 14564270217) (lf 14564270217)) (lf 17114718383) (lf 138550008840236))) (node (node (node (lf 5033271307) (lf 98967321215016) (lf 5033271307) (lf 5033271307)) (node (lf 7583834153) (lf 1062957274601717828) (lf 7583834153) (lf 7583834153)) (lf 14564376776) (lf 14093884496544902398014)) (node (node (lf 30238650327059) (lf 9298122889031309770816) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953558581) (lf 6051198663690790535176) (lf 35737953558581) (lf 35737953558581)) (lf 942181) (lf 3244337)) (node (node (lf 10773348927599370633253) (lf 1130534357749841932) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 12953575607) (lf 7969669061156398088212) (lf 12953575607) (lf 12953575607)) (lf 1080992018976014504) (lf 3359103)) (node (node (lf 101716168335497) (lf 1130534358420930582) (lf 101716168335497) (lf 101716168335497)) (node (lf 13758931085) (lf 1153051260133146692) (lf 13758931085) (lf 13758931085)) (lf 17248952553) (lf 139650057355316))))) (node (node (node (node (node (lf 90119) (lf 139650191573046) (lf 90119) (lf 90119)) (node (lf 128104447385737) (lf 140754333909014) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663119) (lf 1108004263508508742) (lf 1663119) (lf 1663119)) (lf 16577896691)) (node (node (lf 1155085) (lf 7896071247040891846696) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 1130537660042870852) (lf 3691421747) (lf 3691421747)) (lf 778323) (lf 9445881521099197104318)) (node (node (lf 118209782145171) (lf 9372026963314640552008) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825639465) (lf 8707529810309797806088) (lf 3825639465) (lf 3825639465)) (lf 1925351) (lf 3391803)) (node (node (lf 95119098552453) (lf 1130485979371716622) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292319) (lf 1153022669609173012) (lf 12819292319) (lf 12819292319)) (lf 16040943787) (lf 92369446043676))) (node (node (node (lf 2483200005) (lf 1753174) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 1107975678689460260) (lf 1417261) (lf 1417261)) (node (lf 131956429390024) (lf 9076861061328427384936) (lf 131956429390024) (lf 131956429390024)) (lf 134706416615604)) (node (node (lf 918828892453707914) (lf 7527055302971760164908) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702591025331) (lf 138005219033158) (lf 134702591025331) (lf 134702591025331)) (lf 1663131) (lf 1157563658807279808)) (node (node (lf 5973155863) (lf 1130493675550572552) (lf 5973155863) (lf 5973155863)) (node (lf 1564861) (lf 9002758780282980319240) (lf 1564861) (lf 1564861)) (lf 15638241477) (lf 3260747)) (node (node (lf 10847144912193109426215) (lf 1098963530759962638) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 112163609419908) (lf 6789149506826970382372) (lf 112163609419908) (lf 112163609419908)) (lf 132507057627309) (lf 109961766567966))) (node (node (node (lf 1543577607) (lf 94568469331996) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763625100) (lf 1071947981182058534) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 48934106488855) (lf 135805189939383)) (node (node (lf 1543675923) (lf 138550008840236) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 1099005862830047336) (lf 31339772698647) (lf 31339772698647)) (lf 16980353181) (lf 3326217)) (node (node (lf 10478164980977407000588) (lf 1130534357481406472) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575917) (lf 8560262102494514708488) (lf 4362575917) (lf 4362575917)) (lf 7986798663) (lf 3195235)) (node (node (lf 1035923583082487942) (lf 1130522263658627092) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 57730333745221) (lf 1153022670817132582) (lf 57730333745221) (lf 57730333745221)) (lf 132507192090799) (lf 139649252048936))) (node (node (node (lf 1122313) (lf 6641602578033813061672) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260750) (lf 1071957876786708536) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 6510288983) (lf 14020088513050138345532)) (node (node (lf 810733704834072708) (lf 9371846808334429126708) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968418967) (lf 140754334629998) (lf 135801968418967) (lf 135801968418967)) (lf 1843297) (lf 3227941)) (node (node (lf 15100797085) (lf 1130504670935449612) (lf 15100797085) (lf 15100797085)) (node (lf 16980091037) (lf 1153011674090078222) (lf 16980091037) (lf 16980091037)) (lf 13282160193960214593576) (lf 3252619)) (node (node (lf 7046766629) (lf 882790749182656534) (lf 7046766629) (lf 7046766629)) (node (lf 1679563) (lf 1153049060304551992) (lf 1679563) (lf 1679563)) (lf 7584211049) (lf 109962840309806)))) (node (node (node (node (lf 1204357) (lf 131954281152576) (lf 1204357) (lf 1204357)) (node (lf 1044928033423917192) (lf 882795697320525860) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040681615) (lf 140753326932038) (lf 16040681615) (lf 16040681615)) (lf 16577880243)) (node (node (lf 9887797112474035109892) (lf 8855337967672552390696) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16308936883) (lf 140754334285892) (lf 16308936883) (lf 16308936883)) (lf 1810643) (lf 141304359002305)) (node (node (lf 118209782145159) (lf 138552827412566) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288719529) (lf 6789077433839769534472) (lf 106115288719529) (lf 106115288719529)) (lf 1876069) (lf 3506497)) (node (node (lf 125905424130181) (lf 828747553117241358) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114325151) (lf 1153055654958497812) (lf 17114325151) (lf 17114325151)) (lf 68727060930637) (lf 100066027552796))) (node (node (node (lf 10000343173) (lf 139654083887216) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 828753601303609382) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 1153055660864077932) (lf 14430134419) (lf 14430134419)) (lf 69826975260759)) (node (node (lf 9961448981879698046982) (lf 7527082324569524437036) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 103916265447589) (lf 1130531064315183192) (lf 103916265447589) (lf 103916265447589)) (lf 8389402717) (lf 3219847)) (node (node (lf 5973155849) (lf 1130504670667014152) (lf 5973155849) (lf 5973155849)) (node (lf 2056381) (lf 1153022668803866632) (lf 2056381) (lf 2056381)) (lf 15906676901) (lf 3359063)) (node (node (lf 100617059377319) (lf 1130485979774369812) (lf 100617059377319) (lf 100617059377319)) (node (lf 1468229559387750471) (lf 1153022670682914852) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 139104127393965) (lf 1294366))) (node (node (node (lf 2617368583) (lf 131951865233436) (lf 2617368583) (lf 2617368583)) (node (lf 7449600047) (lf 1130538757541249062) (lf 7449600047) (lf 7449600047)) (lf 135804250415315) (lf 1112522164304265398)) (node (node (lf 12013723795) (lf 7379562416274619760686) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 140753058881640) (lf 65424633159703) (lf 65424633159703)) (lf 6510338079) (lf 3162383)) (node (node (lf 14832345237) (lf 1130538755527983112) (lf 14832345237) (lf 14832345237)) (node (lf 8389107765) (lf 1153049057083326472) (lf 8389107765) (lf 8389107765)) (lf 16577798375) (lf 3228009)) (node (node (lf 2751782949) (lf 1130533258775068692) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 9076861025044543668262) (lf 14564270277) (lf 14564270277)) (lf 140203907735727) (lf 105564659515436))) (node (node (node (lf 92368171745412) (lf 8855211866882985787432) (lf 92368171745412) (lf 92368171745412)) (node (lf 7583686701) (lf 140754334187576) (lf 7583686701) (lf 7583686701)) (lf 6510288969) (lf 9445872513900345131196)) (node (node (lf 810733704834072708) (lf 109963377180726) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7010591510958326464662) (lf 8707493781512778776584) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 193520556818520) (lf 3211559)) (node (node (lf 15033680028) (lf 972862741059141644) (lf 15033680028) (lf 15033680028)) (node (lf 4362592287) (lf 972855590743752718) (lf 4362592287) (lf 4362592287)) (lf 128108474212521) (lf 3219847)) (node (node (lf 3825541129) (lf 972862741730230294) (lf 3825541129) (lf 3825541129)) (node (lf 1663115) (lf 972885277557702724) (lf 1663115) (lf 1663115)) (lf 16175194349) (lf 138550143057966)))) (node (node (node (node (lf 80273610948740) (lf 117661166649416) (lf 80273610948740) (lf 80273610948740)) (node (lf 3154485291) (lf 972867689868099620) (lf 3154485291) (lf 3154485291)) (node (lf 1974477) (lf 8781695132953935151192) (lf 1974477) (lf 1974477)) (lf 8389566579)) (node (node (lf 112711552835723) (lf 112161460944936) (lf 112711552835723) (lf 112711552835723)) (node (lf 1089971177462849682) (lf 138004279394374) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1827027) (lf 141304224686273)) (node (node (lf 963870385950048390) (lf 1130480481410842632) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717040857256) (lf 738665110377365512) (lf 101717040857256) (lf 101717040857256)) (lf 7047258149) (lf 3195205)) (node (node (lf 810742502202318980) (lf 137998239318030) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 17248559295) (lf 7969822184643240591382) (lf 17248559295) (lf 17248559295)) (lf 68726792233005) (lf 1277980))) (node (node (node (lf 11074117765) (lf 6198817663272125448220) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 91269867552806) (lf 103915460010125) (lf 103915460010125)) (lf 5973254165) (lf 69826975031351)) (node (node (lf 96217938911371) (lf 7896026213243641315372) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322458773) (lf 1130534362850115672) (lf 134702322458773) (lf 134702322458773)) (lf 761885) (lf 3416479)) (node (node (lf 1269787) (lf 137997836664840) (lf 1269787) (lf 1269787)) (node (lf 2056383) (lf 1153029265873731592) (lf 2056383) (lf 2056383)) (lf 1892455) (lf 3318163)) (node (node (lf 127005875314855) (lf 1130494775867523092) (lf 127005875314855) (lf 127005875314855)) (node (lf 1468229559387742214) (lf 1153040262869221412) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 9298240007368015970476) (lf 95668786282536))) (node (node (node (lf 4765048839) (lf 9371702681051725103134) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971431) (lf 1130511270958104632) (lf 131403384971431) (lf 131403384971431)) (lf 135804116164759) (lf 1040507)) (node (node (lf 1220629) (lf 131953073193006) (lf 1220629) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 1099008061853302892) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 15101321431) (lf 3391773)) (node (node (lf 10551960965571011592206) (lf 698139315498287116) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559221) (lf 9003083039456151584776) (lf 12953559221) (lf 12953559221)) (lf 16577781927) (lf 3195245)) (node (node (lf 3825541159) (lf 1107970730417373204) (lf 3825541159) (lf 3825541159)) (node (lf 119310502109321) (lf 1153029269094957112) (lf 119310502109321) (lf 119310502109321)) (lf 17114718439) (lf 123156845821996))) (node (node (node (lf 109962438189190) (lf 7379481348182792060968) (lf 109962438189190) (lf 109962438189190)) (node (lf 4362444841) (lf 1130522266879852612) (lf 4362444841) (lf 4362444841)) (lf 123709622509769) (lf 2089087)) (node (node (lf 3691241495) (lf 138550679928886) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651826838) (lf 9002650693891923230728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 17248821465) (lf 3162411)) (node (node (lf 15033958556) (lf 1062934733606715404) (lf 15033958556) (lf 15033958556)) (node (lf 4228243487) (lf 1153051256509267982) (lf 4228243487) (lf 4228243487)) (lf 8855486620552901755048) (lf 3441021)) (node (node (lf 101716168335525) (lf 1062934734277804054) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249124504285601153092) (lf 1153040265016705092) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 141303419347177) (lf 131953475846196)))) (node (node (node (node (lf 2483101701) (lf 131955086458956) (lf 2483101701) (lf 2483101701)) (node (lf 15772000427) (lf 1062939682415673380) (lf 15772000427) (lf 15772000427)) (node (lf 15101173961) (lf 1153051261475323992) (lf 15101173961) (lf 15101173961)) (lf 139104664461493)) (node (node (lf 112711552966797) (lf 131952670539816) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325255864341) (lf 138004682096710) (lf 64325255864341) (lf 64325255864341)) (lf 1728715) (lf 1157564759124345024)) (node (node (lf 3825393685) (lf 1130484879457419272) (lf 3825393685) (lf 3825393685)) (node (lf 499763) (lf 6789149491433807593480) (lf 499763) (lf 499763)) (lf 7852564517) (lf 3211591)) (node (node (lf 1026919682631049348) (lf 1062934733740933134) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 5167980613) (lf 140747555258390) (lf 5167980613) (lf 5167980613)) (lf 139104127639725) (lf 94568603549726))) (node (node (node (lf 13221798021) (lf 9371702679952213475356) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763674276) (lf 1044926383417786406) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 12544200349672228290580) (lf 135805995245751)) (node (node (lf 10671480967) (lf 7896125292435443646508) (lf 10671480967) (lf 10671480967)) (node (lf 9002839869819446395028) (lf 1062977065811017832) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16980386013) (lf 3178761)) (node (node (lf 1302683) (lf 1130531058946473992) (lf 1302683) (lf 1302683)) (node (lf 1400987) (lf 1071931485487415304) (lf 1400987) (lf 1400987)) (lf 7047274535) (lf 3490145)) (node (node (lf 127005338427527) (lf 1130511268542185492) (lf 127005338427527) (lf 127005338427527)) (node (lf 40136939708425) (lf 1153052357497307172) (lf 40136939708425) (lf 40136939708425)) (lf 69826572574767) (lf 117659019165736))) (node (node (node (lf 10134610055) (lf 7379481342685233922078) (lf 10134610055) (lf 10134610055)) (node (lf 131403384938639) (lf 1044936279022436408) (lf 131403384938639) (lf 131403384938639)) (lf 1108004270019068054) (lf 2056427)) (node (node (lf 434197) (lf 100067638165556) (lf 434197) (lf 434197)) (node (lf 135802102669479) (lf 140754334613612) (lf 135802102669479) (lf 135802102669479)) (lf 14967038111) (lf 3408159)) (node (node (lf 14966579351) (lf 1130493675819008012) (lf 14966579351) (lf 14966579351)) (node (lf 12685058205) (lf 1153012773467504652) (lf 12685058205) (lf 12685058205)) (lf 13282160193960349040680) (lf 3162479)) (node (node (lf 57728185999399) (lf 1130493676490096662) (lf 57728185999399) (lf 57728185999399)) (node (lf 15638012041) (lf 8560262128882793775160) (lf 15638012041) (lf 15638012041)) (lf 9372026984762366017710) (lf 139649520484396))) (node (node (node (lf 9597722763) (lf 7379517376979811090472) (lf 9597722763) (lf 9597722763)) (node (lf 1369129474180087848) (lf 1130533261996294212) (lf 1369129474180087848) (lf 1369129474180087848)) (lf 123159866687688) (lf 14093884496544365527102)) (node (node (lf 47830836371475) (lf 131954281152576) (lf 47830836371475) (lf 47830836371475)) (node (lf 3825655861) (lf 6124985639985762959368) (lf 3825655861) (lf 3825655861)) (lf 1594336947366314084) (lf 3424565)) (node (node (lf 10773348923201055662084) (lf 1098963530625744908) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 12953575599) (lf 1153003977911222292) (lf 12953575599) (lf 12953575599)) (lf 1925227) (lf 3383707)) (node (node (lf 128105521160359) (lf 1098963531296833558) (lf 128105521160359) (lf 128105521160359)) (node (lf 15906480269) (lf 1153055658179723332) (lf 15906480269) (lf 15906480269)) (lf 1153054011731837160) (lf 109963377180726))))) (node (node (node (node (node (lf 1161938600137375748) (lf 109964048269376) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 128105521160329) (lf 747687708499165220) (lf 128105521160329) (lf 128105521160329)) (node (lf 1958111) (lf 140751984590918) (lf 1958111) (lf 1958111)) (lf 16443662547)) (node (node (lf 42333143932939) (lf 105564391079976) (lf 42333143932939) (lf 42333143932939)) (node (lf 7717969971) (lf 1107993270875504708) (lf 7717969971) (lf 7717969971)) (lf 680011) (lf 9408965512754617893054)) (node (node (lf 100615985488007) (lf 138551887888456) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543145) (lf 8781316786604770230280) (lf 4362543145) (lf 4362543145)) (lf 1990887) (lf 3350935)) (node (node (lf 125905692598437) (lf 738675560569667598) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325175) (lf 1153040261795479572) (lf 17114325175) (lf 17114325175)) (lf 9224444023324234301610) (lf 94568469331996))) (node (node (node (lf 4630683653) (lf 1835104) (lf 4630683653) (lf 4630683653)) (node (lf 3020201997) (lf 1130538757407031332) (lf 3020201997) (lf 3020201997)) (node (lf 1728595) (lf 9076870070726705397868) (lf 1728595) (lf 1728595)) (lf 1135041812513980596)) (node (node (lf 7527046286980775231620) (lf 8855220876281263800364) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 99517816152213) (lf 17181139014) (lf 99517816152213) (lf 99517816152213)) (lf 9224371956932425629850) (lf 3162371)) (node (node (lf 3825377289) (lf 747682759421771784) (lf 3825377289) (lf 3825377289)) (node (lf 1548467) (lf 1153012773199069192) (lf 1548467) (lf 1548467)) (lf 15638241445) (lf 3391821)) (node (node (lf 10847144907794660253702) (lf 1130538755930636302) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1026932878649892996) (lf 8560036937906308562980) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 139104127590605) (lf 112160789856286))) (node (node (node (lf 2617319431) (lf 98966515908636) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 1130534359494672422) (lf 1433647) (lf 1433647)) (lf 65426915254295) (lf 1144050111280365782)) (node (node (lf 10134659219) (lf 7896026214343152943150) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508519) (lf 1130537662458789992) (lf 65424767508519) (lf 65424767508519)) (lf 1135030266232406172) (lf 3178765)) (node (node (lf 10478164998020038606868) (lf 1098963530357309448) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575901) (lf 8707836055084459556872) (lf 4362575901) (lf 4362575901)) (lf 7986798631) (lf 3309923)) (node (node (lf 1035927981128999046) (lf 1044920335634071572) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 48933166948361) (lf 972868784883286054) (lf 48933166948361) (lf 48933166948361)) (lf 16175194343) (lf 95669054717996))) (node (node (node (lf 9740205152082650513412) (lf 7084324435803647606824) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071961176664227982) (lf 1130534360702631992) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 729175) (lf 141304224719085)) (node (node (lf 85771907383428) (lf 117659824472116) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015642742935) (lf 1130538762775740532) (lf 105015642742935) (lf 105015642742935)) (lf 1585320401457348696) (lf 3309861)) (node (node (lf 15101075615) (lf 882790748511567884) (lf 15101075615) (lf 15101075615)) (node (lf 1564735) (lf 1153012773601722382) (lf 1564735) (lf 1564735)) (lf 132506789404841) (lf 3309943)) (node (node (lf 31338833158153) (lf 1130511268676403222) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772262603) (lf 9076861034940148318264) (lf 15772262603) (lf 15772262603)) (lf 7584194665) (lf 117659421818926)))) (node (node (node (node (lf 1138823) (lf 1572928) (lf 1138823) (lf 1138823)) (node (lf 8560118005452542083208) (lf 1130511269615927332) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130856783528078) (lf 140753461166150) (lf 130856783528078) (lf 130856783528078)) (lf 16309182643)) (node (node (lf 9887797121270128132100) (lf 109962437656616) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12282388627) (lf 118757658394694) (lf 12282388627) (lf 12282388627)) (lf 1810635) (lf 141304358904001)) (node (node (lf 819742003734659206) (lf 138554572243056) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115288703145) (lf 675614715594063880) (lf 106115288703145) (lf 106115288703145)) (lf 7315726437) (lf 3522881)) (node (node (lf 99517413499013) (lf 1130504671069667342) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 747680006213517334) (lf 1581121) (lf 1581121)) (lf 68727060930605) (lf 105563585773596))) (node (node (node (lf 11074084997) (lf 2064508) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 1130504672680280102) (lf 95119232770189) (lf 95119232770189)) (node (lf 16309182611) (lf 1153056760375722092) (lf 16309182611) (lf 16309182611)) (lf 69826975260727)) (node (node (lf 1215988393071165446) (lf 8855247897879028072492) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 101716973625493) (lf 1062968269717995608) (lf 101716973625493) (lf 101716973625493)) (lf 6510321693) (lf 3293443)) (node (node (lf 1261056275651919880) (lf 882790748243132424) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1564851) (lf 882780298453483528) (lf 1564851) (lf 1564851)) (lf 16443547845) (lf 3490135)) (node (node (lf 96218610196615) (lf 738675560972320788) (lf 96218610196615) (lf 96218610196615)) (node (lf 1468220762355195910) (lf 972867685371658276) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 9298240007368016167116) (lf 138549069316126))) (node (node (node (lf 4764852231) (lf 6346436652957855711262) (lf 4764852231) (lf 4764852231)) (node (lf 7449468943) (lf 140748629696550) (lf 7449468943) (lf 7449468943)) (lf 119311441748119) (lf 1144050110474928310)) (node (node (lf 14161207443) (lf 7896071250339426730030) (lf 14161207443) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 140754334580840) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 8523604055) (lf 3211535)) (node (node (lf 14832345229) (lf 140747891343368) (lf 14832345229) (lf 14832345229)) (node (lf 4094009373) (lf 9003074032256896827400) (lf 4094009373) (lf 4094009373)) (lf 15638257831) (lf 3309929)) (node (node (lf 31338833174565) (lf 1071941933398343700) (lf 31338833174565) (lf 31338833174565)) (node (lf 15638012101) (lf 1153051258119880742) (lf 15638012101) (lf 15638012101)) (lf 16175194287) (lf 109962706092076))) (node (node (node (lf 109960357789828) (lf 94569274638376) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362461225) (lf 107762541969476) (lf 4362461225) (lf 4362461225)) (lf 794713) (lf 9445872513900345000124)) (node (node (lf 98966516703364) (lf 8855401025763917086774) (lf 98966516703364) (lf 98966516703364)) (node (lf 9076653869361651925158) (lf 5460875831733246869512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 193520556802136) (lf 3227943)) (node (node (lf 123158188507292) (lf 1130522263121756172) (lf 123158188507292) (lf 123158188507292)) (node (lf 8523358271) (lf 140747018387470) (lf 8523358271) (lf 8523358271)) (lf 132506789159081) (lf 3375485)) (node (node (lf 7046897705) (lf 1130522263792844822) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 1044942872669372484) (lf 1679437) (lf 1679437)) (lf 141303419363561) (lf 139649654702126)))) (node (node (node (node (lf 1089541) (lf 131954818023496) (lf 1089541) (lf 1089541)) (node (lf 10994736874783114616842) (lf 1130522264732368932) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1843401) (lf 1153049062452035672) (lf 1843401) (lf 1843401)) (lf 8389566517)) (node (node (lf 95118293049477) (lf 117659019165736) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 129752774836294) (lf 1482805) (lf 1482805)) (lf 1827019) (lf 141304224555201)) (node (node (lf 963870386419851398) (lf 698136016694919176) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105565532897448) (lf 7969732104954111623176) (lf 105565532897448) (lf 105565532897448)) (lf 7315693637) (lf 3227973)) (node (node (lf 1026919682631073957) (lf 1130522263255973902) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 17248559289) (lf 9076626829067826954262) (lf 17248559289) (lf 17248559289)) (lf 110016382146554406048989228) (lf 138548935098396))) (node (node (node (lf 13221601413) (lf 6715371533333206204444) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884133) (lf 137999849930790) (lf 130304812884133) (lf 130304812884133)) (lf 7852466197) (lf 13798700558169410289718)) (node (node (lf 10671480971) (lf 100067101294636) (lf 10671480971) (lf 10671480971)) (node (lf 6936804533563976614036) (lf 1130537661385048152) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 8389369933) (lf 3514795)) (node (node (lf 237595) (lf 972862740790706184) (lf 237595) (lf 237595)) (node (lf 1466539) (lf 972852292208869384) (lf 1466539) (lf 1466539)) (lf 7449944167) (lf 3375457)) (node (node (lf 127004935774343) (lf 828747553519894548) (lf 127004935774343) (lf 127004935774343)) (node (lf 1646665) (lf 1153049058962374692) (lf 1646665) (lf 1646665)) (lf 9298226494919463764140) (lf 100066832859176))) (node (node (node (lf 9597689991) (lf 6420241643651337650206) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971407) (lf 101165472202808) (lf 131403384971407) (lf 131403384971407)) (lf 1108007568621101266) (lf 2072827)) (node (node (lf 1946329107) (lf 138550143057966) (lf 1946329107) (lf 1946329107)) (node (lf 101717107957927) (lf 1130537662727225452) (lf 101717107957927) (lf 101717107957927)) (lf 17114603743) (lf 3490077)) (node (node (lf 10551960982613777399830) (lf 698140415009931276) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559213) (lf 1153052355618258952) (lf 12953559213) (lf 12953559213)) (lf 1108016365787996326) (lf 3244397)) (node (node (lf 2751782921) (lf 1130538756333289492) (lf 2751782921) (lf 2751782921)) (node (lf 128106595131529) (lf 972878680487936056) (lf 128106595131529) (lf 128106595131529)) (lf 140203773452463) (lf 131952938975276))) (node (node (node (lf 109962438189188) (lf 9371729708147047514152) (lf 109962438189188) (lf 109962438189188)) (node (lf 7583670313) (lf 1044942876092203076) (lf 7583670313) (lf 7583670313)) (lf 123159866687688) (lf 69826975227999)) (node (node (lf 5838725143) (lf 109964048269376) (lf 5838725143) (lf 5838725143)) (node (lf 9076653868811560468630) (lf 1152999579059339272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 2105569) (lf 3178801)) (node (node (lf 1351717) (lf 1130533258238197772) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 1153056754067488782) (lf 8523341871) (lf 8523341871)) (lf 1049465172316979368) (lf 3506557)) (node (node (lf 92919941079177) (lf 1130533258909286422) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980237) (lf 1153049061109858372) (lf 13758980237) (lf 13758980237)) (lf 16175177961) (lf 1474612)))) (node (node (node (node (lf 4630585349) (lf 1671244) (lf 4630585349) (lf 4630585349)) (node (lf 11745452171) (lf 1130533259848810532) (lf 11745452171) (lf 11745452171)) (node (lf 16174915785) (lf 1153052360986968152) (lf 16174915785) (lf 16174915785)) (lf 138554908754148)) (node (node (lf 774704907278172292) (lf 138549740404776) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64324987297813) (lf 134150821412934) (lf 64324987297813) (lf 64324987297813)) (lf 2056403) (lf 1157564759124213952)) (node (node (lf 5972877333) (lf 698140414741495816) (lf 5972877333) (lf 5972877333)) (node (lf 1007677) (lf 747672309632122888) (lf 1007677) (lf 1007677)) (lf 6778560549) (lf 3227975)) (node (node (lf 1368103) (lf 1130533258372415502) (lf 1368103) (lf 1368103)) (node (lf 11953940561512800755716) (lf 1153040261929697302) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 130307900154029) (lf 95668115193886))) (node (node (node (lf 7231862348606289805445) (lf 6420241642551826022428) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062944631225090188) (lf 1130531060959739942) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 12544308438262711205908) (lf 140204310323415)) (node (node (lf 11745222791) (lf 112161729380396) (lf 11745222791) (lf 11745222791)) (node (lf 9002857884217955877012) (lf 1130533264412213352) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15101304989) (lf 3211529)) (node (node (lf 1269907) (lf 1062934733338279944) (lf 1269907) (lf 1269907)) (node (lf 2056363) (lf 1098953083654291464) (lf 2056363) (lf 2056363)) (lf 7986864231) (lf 3514795)) (node (node (lf 127005875298439) (lf 85222083837972) (lf 127005875298439) (lf 127005875298439)) (node (lf 57730333745223) (lf 7231952430489609371686) (lf 57730333745223) (lf 57730333745223)) (lf 69826438324271) (lf 131952670539816))) (node (node (node (lf 11208351879) (lf 100066161770526) (lf 11208351879) (lf 11208351879)) (node (lf 855780147877691534) (lf 1130531062167699512) (lf 855780147877691534) (lf 855780147877691534)) (lf 1108007568621101206) (lf 2072701)) (node (node (lf 3557007381) (lf 105565196386356) (lf 3557007381) (lf 3557007381)) (node (lf 135802102669463) (lf 1099009161364930670) (lf 135802102669463) (lf 135802102669463)) (lf 2089183) (lf 3490079)) (node (node (lf 12819095695) (lf 747682759690207244) (lf 12819095695) (lf 12819095695)) (node (lf 16980091061) (lf 1153040261258608652) (lf 16980091061) (lf 16980091061)) (lf 108807456308923179341512744) (lf 3285391)) (node (node (lf 57727112241161) (lf 747682760361295894) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906121) (lf 8781623057767711047736) (lf 128107668906121) (lf 128107668906121)) (lf 1974385) (lf 98967723868206))) (node (node (node (lf 13624254603) (lf 7896026211044618059816) (lf 13624254603) (lf 13624254603)) (node (lf 11216124835161132335144) (lf 1071964473856475204) (lf 11216124835161132335144) (lf 11216124835161132335144)) (lf 15034163400) (lf 141304358953199)) (node (node (lf 47832447049751) (lf 117661166649416) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543159) (lf 6789068426640514777096) (lf 4362543159) (lf 4362543159)) (lf 1892581) (lf 3359031)) (node (node (lf 10773348927599102173188) (lf 1107970729880502284) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12953575583) (lf 1153012774004375572) (lf 12953575583) (lf 12953575583)) (lf 7449976939) (lf 3408255)) (node (node (lf 128104447402121) (lf 1130537656955863062) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886822541) (lf 1044953867785797702) (lf 130305886822541) (lf 130305886822541)) (lf 1990771) (lf 131953610063926))))))
set_option maxRecDepth 524288 in
private def p27841 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36e6016806c9b6f357c1d94db5876236ce0588d330e3d125e24e849708ad36c62b9850b044217141324daf805601b237bc6f70dd536b6015806e9b570b140d44d97893a115a3b3c3ff075518de01b8d9689f713ec27c84491a7e0b2439087670c6d36a6187816a9b4f0b7c18b4da59aca357c67f4da38afe165a6d0c2b301d1367e30686489b3b052c0b54d9b859a34fc6bb8d5f9abe1c826ccc5450761365e1ff83a69b2b056c0894d6b9ad61bca6c9c5410b8136462a083b09b1f052c01980a088bf117c3794d8d80920ec26c5c0491ac90ba6304834085c70b8c17483409b1313e467247458eda1d1427e47678e6a1d9a6c3c2b30c4935ce2928d7299ff151c67f4d858b0216ca6c1c2dd038d360622082c3022935366a686670432310c2dc4d7f8a9233926a4cd490b5d35f630286670c3d35ee29283a89af31aa436e4cef84420d0238accef0e2935ce01d8d729aef15240d44ca58a9e32926bac441075d35ce1e983a89ae309240d34d6f858611043264d6d8e42357c0d34d6b8e0e1c8c67e4d698296359e0198cc69acb151422183b28ea31d443794d63801230d26b0c4f508fd357e39a86f09abb154433f8d111ab714242ee44518a1e1582227c451089e129a6accd530ac1355e2b08d558762354e66c87489aa3052c0734d4f8496069a6a6c6671a9716c46a4c5090c3d351e362845f8e0e1c8c1d8445d88ba125422f4d458c0a14bc2854cdd8a5e33726a1c033029634126a0c2cd1a5d1d4638387510ab934fe2a2844907651b0e39a86c285eb016403942f385e60cbc17a4d3d8a4615da69dc04b00f2001a69cc115001a01ba69bc249034e02b469ac6ef1a671d943684d31801a00240874d2f8a7a01440d442c1840e0f7c03a42bd85820c9c15e4d2d89b2115a631c38b18c534ae1e785250ae1045e1a48343068a22ca089c1170022044a314c30711bd188e06380e48b7318a428186228b6b16e428085b49a5314ec2b04d278a660672692c07d013d348e29786209a430e0c1764d1f89fe14042ee4d1d8e0e1d4268dc021045a05f268cc6051a21345e06380ea9a2b01f40614d1380fa028a327c6590cae1a7a325c64b0a0e193a3c0c55503911da61be8c668e031e043b487009a23154433f86489a1f140c1d54d0d8a660eaa685c23d048a086c0504d098c92191c17584589a0f0b7c22c4d0580fa0282681c14102760282680c21b002933960248ce499ff0b1c0d44cfd8a920ec267dc05507651d8e0238055167d1d7e3af876299f30a241a04cf786560cf411d4cf58aa6142a679c70f0d7933c602b8cc88dc7019c3718cef8eda1afa676c74d0df71d9437d4ceb8abe33a60d38ce78e1e1d2237bc76b0ded33961d88ce380ce1c6c3b586bc99c3086412f4cdf94d20a644e9472b8ed21caa66ec3d500620ea266dc3d30ae11dc62a585728d6b1dc435a873909d133663b5871a99af0b1c43e4cd580b201ba330c6530cc1334632d8cd099a71b2c3724cd18c0e129a667c2990a2a3336012817e9997144c1e285609993086404080c2998f031c07340a989c60e3434240a5814a002c0544cc58cb2136c3218682998704e41b880f502ad33061a885950cc91a4639e873f0e1919c632c838109ae1a44341855106b212f43388cbf8b0203ba65ec4d70cb21a4465dc3810d0932e6260867081df195c33786710c0a14a428540e981d200340774077805e14c41588201033501d603b800900e932de01d83a4996b10b422c46ad800e1ab435543f780fe0fdc0514cb388aa129a658c4eb0cfa32be35b8736995b1cec369c7690da532ae1c58686995314941d14ca78a4e07e42ba4ca585b607f40e34ca38bca14dc2b14ca18a2a05f2129c08104a6030a64fc173097e05aa64ec2910681326e14482ee992f056c64b80c2993300ec0754c978026044264ac76b0e9131e609d8c789927031c08a46878cb21a1a648c03d0029323e27f8c8d875610441d44c8b990a1582644c2190475321e2e087490ebb1dac3ae49a1934626842534c8598fe1d2a641c533007a0e9a38cc7350e3132060ad810f0026030a63fc76d0dc531f6064834098f7031c374c039056a03aa359c6b30dd1020e0a0808298f3129c196815098d7061400a46db98d61b6a63bc5bb04c91aee36d86bb0e6e13aa63ac6590392154c2aa868698e715540e34c71819a043a637c0c7021d31b6060826498d71df439b4c698182319e10c826498cb31642754c638cb2137c2ed868498c31c5c365c7650d951d5e3b2875698bf195c3384c5d8eda1c52396c77d0e59316e354873898b31dec39c472f8e7e1cba62bc4c1080131561ab8c448d0319643404c538002144c1cf85610e2a1db43a548cd86de0ddc46646fd8dfa1da43ba4c5184320982627c54d0ae1313610c85ab030e08f22bdc4ff0c9115e62bc84ff0af5312e2768776989302142c48c44988f15443244c458432090261cc65706c616b43394c378ca630da37acc3907211b5638586a98ee61b5210bc6a90dea085a621c18306b608ea620c429089530fe1448c3d84320d6c1a04c3b826e12ec0a34c398ef61c2a61bc4bb0cc530d629783a898671b84387c76b0dd51ae635c870e8e871aa43a184fc8ef71dcc3b847098e121b7e3be86da8daf1e0c39f86de8d6f1df43bd44ef86b608f2276c6b70dad1206277848109d930c62c3833d094d) (q (ReplayFast.packedGroup 6 0x2e246dc81cb19950c960798b610056015c0368ba31836072c1928bb90f520edc7128bcd03fe309428a8c0b00a6111429d83b31cab354c6944e25876e01441928bb91caa081c6128515192e33062058c268f5303cc5b086ab80ae36b2192c2011ca903ce5d18c1b01e62dcc19280571cbd0c966058c1b174603cc5b98325076e014c222845d0f7a0f74612853b0d56354c1d946ab80ae07bc0ec81e517ce2f345dc8d0900ee309c61585e51c490c9660d81cb076e2e8c7318bcd024a2f9c100820717723094010822719421b8470d8c0a81e72e8c60d8079064a0edc07981530f521aac6dc81cb19822f34731c1fb1ca933066608e5d8a92302a355c04b00b6302c5e684450a92092435583b28f5339745d141ab8a9e149c0e381c5033630fc0cc40f3864a0edc5d18c1b1816117422281250f522f9c08f80f31712398c0d58bcd00b607ec6dc4e63805a00840118bb917f20804157853303350c96055808518360c9422e8ba31cc211ac4124e61902a03dc3d243259836117440c8e39064a0cc41c4837f048211ac3e9880b04d61f9a72fc06f005a397608f8b889cb70f6c03a4e598a6606626c0cdbb1b0201645d14e5798fe05fa72ac12517cd394e017806c9ca313c46174e4f886a2e22726c0291c0a05fa725c53d03be069a724c54900aa092c69b4e4784ba39162a981c89a1309746844e43885e18340694de180a63782720c37b073138fe27486a70e7136ce0278d91049e36ca71ec2210a1538ee29d85131aad38e627081609c6f07543684e3581e61ab2719c3971c6313940b94c618a2e01e4011822b011e31841cf4e2f89ca05ba716c54b0a4217a42b94e2b870e0d02714c4e502d9389e02c806c8cd712f43354e258a22156a711c52b075538860288d809c3f052c0744e1d8c0a37aa70dccd919f9386630584309a8b16046a24e178a22158270ac4e1070a0582709c0310a4a0e9a686c2491a19384610580749c1f03dc1da4e038ffa03fc40a4df98516034a6d2c1ff1757016c0384ba78a9a36925d2cba7175607645d24ded89f20e7a2b2c56509f2158a6efc7490ab5376627181609ba70fa40414db79422284c2534da3809a092429e81a69a6b144c2af40b3809a09240d38d350165366e67e8d4d9abe35da69cc04f1a1d34de6b68cfc9a1f33f42a482491ad934360588d35034d2e9e0f781d5174d34262a981c499d714a46a64cdb8aaa3422660c04d1a6d32f602e8d38992f14f46754c818a1e374a618c53d1bf11df62a08dec89f7014c27d476580aa1d923b9c00d1a1d1db601e8d0c8ed70174640474780ba325a39fc65d18611cf60308e028e6b0efc6ec47338086377a398c5e31b451c9e0238db68e4b01546cd46d180aa1b42329c653198119c63388cbc8e23149466d4147826e051a0acc13902b1052609b8148828b04dc0a241578272055a0aac13902a919ee32a867a8cf3195433c46638ca6198a332c6530cc919f632a867c8db31c4436c47078e7e1cf2362c7070d891c8639a87208d4f1dcc35343238ee60c8a382c7730e4d12263be84888dff1df437f46c98eda1b22003c76b000d13f63a384fc89131cc424446a78e6612221f1c72507c50c8e3828322800f1a9c0034d4b8cce14a46a54d91809e36426bbc0551aed362e1e08d8a9a37146468d4cfd80aa33f265cc6571971333e0f48cce9977196465d4ca78a9e329a129c05f04a5034e09f80d28c23196c30846838cb21a0a342c6590d09054609d81508b0f19742c3466f8cae19ba336c6570cd919ae32b866a82c304f40b046738cae19ca61bc353186d31ce0308c729957137c6554ca580c23292662c387198902a632c80a89873130461c4e0d87f60e9a705c33706620bba6acc53b1ab20eb2673c53d19ce06a2122c297028603a211fc23f06520912704c5e10ab5381e03c80b099d707646754c9583f601d2375c53b0dd6325469446378a5618da38dc76b0e360ed261fc383187d380e0638e029c0b0a5c0754def80b607ec6c146f38e0e1bca6e9c1ef1ba536060ee8dee8dd71bac38d81a91b020eca701c2eb022938060168cd49bff0b5c1a04ce99946092c6744dfd80ae01ba6f5c5511bd533ae12585e519d537ee01883d505e9117e29d845e9bf3077467f8ce799ce1582639c2eb18e537de6aa855e9beb12742304df38aaa070a394c7730e5137c666884a7019e10c26f7c53d1b5537b66c882511ad937ae33f86469bd3018417587809afb14a46be4de78a760ec26f2c14b01c9378e05c80149bc311141d94ddf8a7a36da03fc07f094d377628985370bca157a6edc53b1aa9361e302852f1b0d37662888d289b0715546c14dd784660d0268ec6c51a3a157a6eacd1d0d8932ae2ed8caa9ba7179c2af4cb1899632c26e8c38f02d51d563b687549b9f0f942534dcd806201ca6e5c0b10d9b1dac3664da38456145c1f98da29b931bdc1404dc78de61c1c39183b49b8b0edc0374dc3805a01ca3b0c5c10de61c1c3b04dc182b604426dfc441076936f622483b49b7700c403747038efa1c0c1914db783ae35c26d2c6050c8d35ae0e580748ecb11143b24d3b8a4216042f485b28ecb076c2a48db70da30b146bb46cf805a01ba358c0551b491abe02a8d6b19fd1aae38f87650da202b20d5c54900aa01e41248d3b0d621abc35587070e6a1db439186f10d9e0ecc0d580ff0159) (ReplayFast.packedGroup 6 0x1bcc56d8ad900be06ac5dc8e83803a33920d5c03d035539f601d8c349c1b00dc7064e77984e302c2a0800116a21bcc6e5c01f19c906ae0fc81aa9a9f150c6a74d258296349265ecc2700022d445b98043049e32f466c86cd016201e473b8b60997b372c5f38e7b00022d4402186f3184e1af43638067197a2d8403c8e7d1712046c6058ba30a8232946868bcc9cfb32f45b083b700022d4473e8bf9078e3a0660d8e7f89e611fa73ece7b0a4a00ec73c83a717720fbc113808e997b32f46054e7b80022d4400b801d00362ee45c48e798406149c702c2af0335372e0008b511b96007c00d8bf9171235cc7024dcb9b962d840008b51184e010c3798e730d7a336473bcc0b197a3642737c29b1cdd39d629185709b9700045a88c27049e010c379801900f2372c739c00116a2019c096812718362e246b98c0b077a2fe2738c51f073d39be28e817e9cdb0ef41d84e6b8a8239a600c8ce49ccf0f9c2c34e5d85120bc265ec00116a232f41de803717f139560938b889bf7019c67981a68de71bcc6fd8c2500022d440eb81ed03c62f345f38bb9194a00e423e8ba29ca30f642bc4dcb9b961af2702c12d183536ee0e5800116a22b6c56c8527033638145d18dbb1c4b01840d54e0580022d44090811b17ce0abc5c44dfb800207c45a846f380022d4437981e3177132f60008b51076e0ef471246f380022d4465e8be70de636ee0eb8bcc997b00040f68b508de7072c0008b5103e230942938ca503362e8c157847d82362e22079c2ad01e5000600086f3197a11f40e583df184a07645e68d6b80b636ba379cd6b08fb302c65e802b00021bcc5f3847d0a7615246128bcd07be081c5d5447d80021bcc5f3847d0582309223eccbd005600041ed847d07762fe4660c3fb074911f60008cc100b62f3402b8b731b460f6c378872100820ecc2208e5108f9330665e802b00de0f6c0004cbd9b76072c3798be703f62f3465e8ba300a2081c612853d04022ee45b08021044e3284370870f1ae22dcc0d3824b198136ee72d8000997b00041ed8b6100ea1bcc5f381cb0402081c0fd8bb9184a2f3428a853d1b021b843878da316e600041ed8cbd1815355e2208ccd89e611f2379c6f3179a39746ab8ccc9b030084113817c9aaf00046ab8bb90a3a147c6c04d579aae30943798bcd03aa0be400082051caa2e8c17982c5110133366ab8c250de62f340ea82f91b762e8c17982c51b561bb463f8ccd177208144404ccd9aae30943798bcd03aa00046fd8bf919ba35cc6158b89053a33326fdc6f3179a07540148e6702fe05f45c48297044e387c5b04dbb9aae30943798bcd03aa000460580551b762dcc6b886ed18fe37ec5fc8e551772399c0148b8902fe00b40638e049ccf009c14c817e9cab0f7c017820505e937ee6ab8c250de62f340ea800119ba35cc6fd8c2b1712081414e8ccd177136ee6ab8c250002302c1ef86f3179a075465ec05500b201bc00b802f00562ee45b0822702fa1b843878cd91aee0b0c6df8cbc9b5701446d54d579aae302a6c0cbf919ba30aa6abc6f3179a14f40ea800100aa355c5fc8cdd07aa30ac2888dbb1b02015c3878b730e9215742ef8c2f09e210941fd8b6100f234326abc6f3179a015429e81d50a260eec6ab46f380020f6c3794d6d8776014c71d46f39ada07dc5dc86f305322e246e2c05b0d9d1bce3798c2503de371402d806e9adb35b402d8dc31712395414e829918562ee40178e5f8a62066a72ac05b0de630940f780731b8b00c40178bf91caa2ee2379cd6d00b6000456d8ad907be07fc379854f1b862ee469e8b8903c230ac14f887a9adb00046e28d6d184a0f7c0ff854f1a7935b60008dc519ba2fe414b805b03de39546b68bb89cab144c72b8c0a9b8b0a5c02d82f9185637145dc82bd03c214746dc81ff184a39543674e5780520eec0bf8c851a51395600083b707aa302c5fc8d290052393e72b874a9b8b016c6b6c02f03ee01b2676c28119da15923d4c35b18891bce102802f00b606aa11ac5270331012e63f874b0abd000660d8e4f009601646e28c1b0096302c3798001184a2ee402c82350a3e35b211ac001184a08d472a87a91cbd08d60008c2517720a5c11a4e6580aa15246a74235846a0164036806f03fe0f5c5e68bf9005205fc731ce1b0dc1397e02c8e5f1adb35b45fc4e5f886a03ac5c44e5580b235b61eb806e80032ee411a853b077e14547278d6d17ce15843a5874918fe33646678b89018e38140bf80010761393e018802d1c9e2fe26b6c51500b2389c03781fb179a01541df823500b20f4437587a997f2031c72746f39816012c60d86f3184a00bc71387a903ee2f323d4c02f077e08d402c80550f522e24063806f0dd60f442898bf88f5300bc02c843517f20f4403746f3805e012c1028e26846b072c11a8bb9064b00bc713423583ca07340f08c25179a32945f3404b8096302a079c2350329012e5d1832516e6012c0798b610056306c22287a90de62f3402d8da500e230940e581f70a760efc5dc83b30a2a3952379c445009600ac12485491ada309472f87230de635ac6b84e5f888a0ecc1dc8e2597f214947064d6d8a920efc0ec8d6d07651ea65d1844516e6012c1db83dd184a14ec1d987230de61ea45e681d91ae11ea61db8ba3088a2dcc02583dd184a14ec1d987210e9e016c1e88bf9086a))) (q (q (ReplayFast.packedGroup 6 0x3b1217dc8e305f623b2762c38b0d093ade25e8eb69d8710b40694ec186b2317a3bac05f03811cae39587749d7f16f433ec37909a619f275ec4db19753aee1f680829d7314b40cc4e7381aa39ca122c6970cde317c29482450b653ade34b8c5e9ab7141c6ad44b7896e199275ac1af03720c52759c2db00c231ba5d1c60d174531de0558c769d63137c65d4eaf86ca317a756c4b70ca51cae395843e9d5706e469045998b4216642854ea9869a185c331472f8e5e112a349c3630d253a9e2a785709d4b16f433e4ea383060822750c28905753a7e29583a89d3b06cc17647018e0219ea150c34d0542198a349c4bd0d253a562a981c29d0b15440774d098d6e19f2349c6931a113a0e11d852d033539ee333823c9cf3060c15c4e738c260aea6fbc05f002936ee2c686609a13168c62f46fd81b2051a150c6fd0541330619b823c986b18d433d472f8e5e1e0a615c23b184b08742d74c1b81e218ac1784b8f835a097a587c30d0af12c2e293819680a32e3c028805500a62c2a028cb8f163e01445874b8f808a011c0248b8e9817147c6c04bf9805e06625f3c1e11b012f362918b50835715240d340018002102c0d54bb98dc636025d1c0c905292e2602f8e4696e700743718c2e96c315247414b518a9617bc2b941958be215d2079c533079a3832046c05f1a1100060008b5101e62f340ca808d03a22e2401c8bb888fb14f466542458a121892046c24500022d445b98043011a2fe400f80670d7a3364079847d179909160468bf900022d441de8c0a811b06540798bcd00022d445b98043007602345b08b89048a306c6b98c2517462ee400e8be700ce0edc1fd8cb697cf1af43878732974703cc5e6819500762e245b985330752302c1db8d38971306540798bcd00022d440e881db03be2ee45f38e79184909160468b61048a32f4612424580022d441e58245011a2d840ca803b00022d445b9804300ce048c096801d17462f9c7428bb8848b03cc5e6800116a22dcc35e870f048a1ccc6124245811a32f45b0408d971230940ca803b198230d4615851101e62f340008b5103be2dcc03c801900860ea41d2853307de2ee404686bf1bed02360008b5100321b2463f808d048a05fa660c3b701e62f340008b5116e62e24612853d03be3a0435e870f0e4d2e260008b510032065401d80f3179a35cc60d8c0b0a920f0467281d11b762ee20cac00116a22e240ca8cc09cab00d40cc41959712065461280f3179a00045a881df00362dcc0218da30de21b0c6fbcdf700cd06560008b51003603cc5e68b73008606ac2a581951772074460585491ae21bc43618067077a2fe456dc5f11a5511f667e8c0a832b080c29381ab0a9600045a8801b01e62f345b9804303ae302c2a487270aee1bc41db86c300cd03ce0008b51032a309456d8be7194a2e8c23e8195184a2b6c5f3800116a239345dc81e301e5393601c8e7881e706546128adb17ce07f473d80f300022d445b980431c9a1b9c3618067076e15e2726c1ab01e606546128adb17ce3a74615851d1cf636040bf8b61052e387a56dc00116a23a540008b5103da2b6c5dc801d032a30945b980431ce61afc63f812d024e306c5c48d7317f235a428f8d8116c1389628f8e4c95b700045a88195184a2b6c56c81f91d3e389401c8e549d3f000474a8b509d3b148c0fe87709d370d04744c60905290c8e03082db038d096e01c8531056a066a0cacc0b00022d440ca8bf904b6007400c8bb916c20fec3b6425b8a7600045a883c303e233920cac53b00022d441e181f11b9503ce0008b5116e6010c2ef80f3039606541918c0b07863a2412d8c1a9d1300045a880431d321bcc5dc425b84b6072c0008b5100ce00740968e89177130be28a8d808647072c2ef800116a22fe41e4801f04b6019a0cac195035503ce5b981ab01e6065661285ef185d03ce0d5855301e606542e781c484b71b0c3a78564832b00045a880611d2903ce0008b5103e2177c0d5855300862b6c56c8be7032a070c0e3825b04aa302c00880091d322ee4079834105460a54281819a832b2f9c0008b5103e2177c0d585cf03290ab6191870b072103ce0008b5100863a645dc80f3055a2d8274cc53b07863a620cac2d705b206ac2a9800116a2010c0e2800f0012302c1e1853b032a2ee474cc01d0a031454747419595b62b640ca82ad16c203cc74342ad8a7600045a883c31cd106560ca8199055a140411183409d2f16141114e9582422e8a749c5090a021892746c5150a6e17940258d809d03006402180669983049c5f34c27818e0abc07546f38a663a4a2b1c0471a9d06ae7408cc10d861d3c7468c270356309429b86f30ac533060008b51198201246054cc19d1a00045a88cc116c2006437980669d2314cc7484e93879a3a4601e83a89d1f34740334e8d835630940008b511bef0f0c6054cc1835630940008b511bee0edc1e48bf9006e3302745c3ef073d3a260fa8be69bef37dc6054e87845e0d02742c14b018e39de15780e49bef00045a88049184e06ac61285370de639dc01b8bf90a2637dc740c1ab184a17946134e7780022d4461381ab184a14dc3798ce500022d4400e801f17722fe429983fb075532f629283cf1c1906ae0008b51181606ac1db83c11d0106ae6138c0b0de606ac7248bcc835739dc5fc8c27181615040008b51197a) (ReplayFast.packedGroup 6 0x91c6c9892e81bf3bb40178eeb00620cac19e82410666036413087550ec2126c25080df19da07940f08a7714a637bc65282c1150e2794539845b088e1f4a06fc33d06660364776802f1dd6124c2528031080200b42f1857f0eaa098412380170656090424d84a101be256c39887530eba17042a08db681bf178c0e581e503c2037c1f9897112aa0f742a78d3d0a7f10e44be40df8a2e15fc09d88430b2e1d4c3ad875d0d6617040c085350a7e037c0e389b705ba27523b0c943114a00b40f281e1139e2b045328ca513f20b0408f8ab28eab0364776876106560cf412082470ea9364e39887530eba364c49948a5928600bc5104755802e22942f18755122600c401789671dd6256c28b828102fa31fc37c47558bc608ac14086f90eaa31fc3988d1b19db33b401e8031124533b6497802f14192296252849312f2250c115803108023c2c53f4761867a0ccc06c8261048e3bb400b88a51dd61d8428c817d0dca1bec14085df0bce178c56089790a9e2a6c0248bb907820ef4559871114fd229619e833301b20984776832b0482129409f8493028232442008039028204fc6488247002e04f44528ced0bc63754774822b05021be43aa87311376046c09389e514a63c0e16d8d309dd3259c1de89689bab178c03386c10df60a041158ee89ba30f6469e4ced848e25e453f822b07e621a40fc8ac10bce0f2467648a5828204fc64888a4935f043c16d89bf024e295a452c04912d22a6c2f1822b05021be43aa873114dd1d86775895b1442178c14086f90eaa1cc43abca0d0def00ec4d7813f027a049c08d8a0913b6158e16d810e81b33bb4195833d0482036477587610bc61d5c2b18923114a374437b8a069ba303643ab8563114a248c195833d04823bb43b085e31dd6005c0a0813d0f6637440e48dd503fa282477386c10df63c3c7864ed5899a3b52773c017094a126c24984a11dce019c0248db69dcf049c4d7803b141a0ef45084dd5802e248c1098a1905b6276c0228dd500ce0f2408d8a0d007626ba6eac5370a1e178c252849b09261284361874f0abe0f0c6db4dd18a6a153c5088a190092143c1e18e8e9353375403348a59246072c77c81f1038a153c50c45638eae03642b181cb1df2078c0f281c50a9e24ea2b1c56306560cf41208eed01b21d8477585e31a361b9437d8f0f0506050409e80c3071e04ec09e817109ee26a22b1c75706560cf41208eed01b21d84775849309361294250873f002e256c489851903c605f4370870f114a37442b1895e9ba315fc2f1895b0a32005c0f1817d18fe1d2c370832b067237444b8854f03fa258c77387430bfe142c291856b12fa0ae414d88ae9dcf15044b44dd18a6e157c1e18968914b0cac19e8241028204f478188628eaf0cac19e82411dda03643b08eeb0eae256c45281cb03ca07344b88ee712bd229628c85e3002e04ec09e817d0dca1bec77f8953049e374413f475789261294776803108020cac19e824101b21d842f18eeb028204f478388a51a361b943ab86fb0e623c3c06189909e1f093c14048a58062050409e8a0d07e622941278f0d8186261a783c0311e0e3c2c5064f07839600c40f281cd0fa20fcc53b8ee714611d8677584a5092625e451087611e1a250c018840114fe0fcc43481e5039a3c1a786c76103c61eca784c3f310d11d8628c89790396346c37387190ec200c401d8943139e04fc09d813d024e04a408d8a65156627e4279810f061a05ba3b0c979002e129409d8493080229fc1f98843073e1d844a1802d01b6273a3b0c3bd15350366776832b067a0904252813f0276124c0a08c91005e00e4200876114fe25e44a189cf07e608ac4218f09031203644564f0990d2075c0f88f07948a2b04773c54f03891d8624984a5028204fc64884011dda00bc195833d048215fc2f18f071e12244c77381d70ec13c261158f091e170fcc3e84f09845624bc7848a31038a153c53b81f10f653c2612581d710c53c1e2f18039005e050409f8c91002e072c0c48f0704563c2449789bb1e1628c437bc24b0a86011c14086f7034d3c2e0a0813f192207d40938a529e1308ac09d83f30a2e1cc44528843115a1d641258719073e037c4d9891b03f20f244e34f078396178c2bf802f12261d84773cee712bd1d861258543008e1d840d34f05894a126c2074f03849e030c4a94eeb9e063bac4ba4f03844e08ac50e4f019e02093c1248a449e03129424d84930942262412589a09dff050409e80c29dfb33cc0334efb86da0e4277ccef9039a078c4934ef9940e075c4914ef7952e152402a8d710816267277ac3bd19c93bce29d8ce49de304b44b64eef80aa0eec64b4eed827e050400a4eeb8452256a774c141027e0054773c141027e32444b3802f0072244c4aa843912fa14c4093896303ea065a772c0f702a9065e15881969dc702240a4446d88da206237ac4ad0dea1992770c4af0df93b7e081810900291a9e2658655026e12bc3534edd88fe117276dc61b0c3a142a76cc50709fe189276bc52f1cfa0ea404cc09902a13b560ac86db8db613a2769c6b70dbe0de433e81590b7602ac2074df589b237d42074ed186fe0e343514d858bda3612767c3650cdd3b362148467087d3abe2628eae9d97136420742678bb6098e133833104c5194e25586b50ca53b260d682f29d8f33442184ec58b9a)) (q (ReplayFast.packedGroup 6 0x36437bc3bd152d165e29384a5067a0ccc0e581d703da2904530854f038a037c2858587011a36c206cca7b0506287429389cb01b21af466c843915aa2a5c67e8a4103f2065c29fc12714c10a0e0f18c0b0dce1b0c54b8049077a019a0bbc975002e00f4018803b1dd6287449f89cb03c605dc0948aaf023627d41418abd19421b84387813d024e34c453082c305b62a5c6bb8a408507046c4fa813b027a2a5c0938d3114c20b0c65284f3148205bc6bb838f161e1bbc2ef86fb050506060948aae82ef00c449f803d143a078c00b83a102ee1afc35e8c7f19b205f40bc8c2f0a3a0a5c55e8ad507a62a5c5578d8b0c4a181456c4177876e03660338049152d012e776832b067a0904252849301b2165c29f875b02ee00c420081810ea633b453983dd14ee012c5374181892600c401684a5080214fc115818107e61c444e18761137d0606018802d002e33b453989bb045629bc0258a770be2060468d81cb0af1060637086e50d96102c4c88079009e1d54045404b8a32179c0f2853b077e012a0bbc75b1dda03642cb853f002e24dc37b893303020fcc676892f0a3200ec48d817718fe1d2c3ac893b0bce079429d83bf0abd06062cb80d91dda0cac19e82410a7e1d6c37b8933126e08ac00b876119da24bc01d891b02ee1b943658181108701e40474761894a124c1cd83b9080222e237bceed01b2165c29f84a509261d841cd83f308021bda3b0c3b719da24bc28c83cf127624cc2f381e50a76012e0258d1a8def0edc77680d90b2e0cac19e82410a7e08ac20589170dee04ec421892f0076036c48d41818816245a0bbc51902ee08ac68d818103963be40f2829f0aa624ec69e89468eb704ec09e873e8ea708ac785473f89e605b2388c13b01b6210a29fc017122600c4017802d12ce3bac4ad871112e214fc2a583dd0be239d229fc9550a7e259a388c5170bce07946508c7f0e9625a41dd853b0abd165e2cb89690b2e036477680170816254c43689710a961cfc3a983bd0782259c4b685f10e211d4e00b886d12e2012403386bf0d7a31fc387875b0ea607e44af85491ae11d6e4ad85190eb51d4e09f8141192200e44b38955086a10e44b68dd112f91cfe4b8832b067a090419981cb03ae078c0f6895f12b61d4c0e285270e7d1d6e775817d12b5165e06c8eed002e0cac19e82410b2e1d6c3b0886d08162662436c0490bce143c0f883c30a763a3a3b0c0490456005c03c876110da29dc01e803b1432271c0f18d1b0dc21b9400386cb01ae022a436c3bd0ded1d862f3850f03e20f0c29d8d1d1d011d6e00b822b1526179c0f8875b0dda1be414082470ec200ec4df840b1326368c51a811b024e154c0e489e905b6295a3b0c4a509261d823adc50f094a04fc24d84930942050462e8c7f1a3636dc6488a6f0eaf0fcc1e4839e8eab035c00345978b2e078c28c8d810dce1b0c06c8eed002e1d545dc8e810092102c4c947558be20cac3ab81e30a323604370870f0a9608ac19e82410eb60ef41e087551a5629ca3aac5f10a961d543888a828eab01242f881e30a961d5472881fd0e2228c42a48d7110d3102c4c8475589260cac3398177094a0ce415c886905361d544568711080121a63888a528eb70cac115833d04821d6c25284930e221d862008f0b14dd1d6e54f8a8f078e29bc01d8437137d1d5e0f185191b021b94365854b0456005c2918757011e00145dc83b70be215c23abc0170eae0f3c3acc3ef19511d5e1f985190a9617c473a81e3076e2ee42ffc04914dd165e06c822b1dda0cac19e8241094a04fc24981410b2e17fc64880390406100445f83f314a6049c4dd4755915e163445945ff84560cac19e82410bfe152c25284930be222fc69584008bff152c1f98adb1419165e2cb822b00ca0cac19e82410bfe3be43d945ff84560364776832b067a0904252813f0926050464880390a4e10042ff8755032e19cc3ab81d7146226cc21c8a488eaf21a4438858d0be221b23aac22b145a294c0eb8f088bff08ac0f687568b2f08ac06c8eed06560cf412084a5027e124c0a0859703da1d542ff8c910a4e10043abc86916a20fcc54545ff811a17fa3aac0d903f2102c2cb8eed0bff261c03c81ed0456005c77386bf0d92023c1f987568b2f165c0fc81fd1411165e06c854b06560cf41208333011a07142ff85270b2e1cfe2848db08def0fcc63045ff941232944ed85f11ca2048c50a4597811a152c09f81411922149c67a80df131a294c1f98c61076e15da06fc3390942360c37b40d986560cf412084a509360ccc249833909421cfc06c82610eaa072c06f81e303e207b43a9859714422b042ff8a648ea70ce4250895b12e2258c2ffc5270a9e360c3ad459789261294776849b09421cfc19e833301b209843aa81cb01be078c0f881ed0b2e100400b832b048217fc3a983f314dd1d4e11587d08bff17fc53b85170e620fcc1de86b38eb21c641cf45ff8a8208ac2bf854f0d66282452985270a2e1cc428587530bfe1d0a359c54f067212846528d830d66149c3adc50b0def065c30846b3893612842308a0d13b628941f984491179165e01e86f681bf1d540e5833d06660364130849309361294250873f1dda0ce406f8597073633b40f281e1127624ac2a785251b06142c30883cf1a79165e06f8913067a3bb419980d904c21d543b085e30afe) (ReplayFast.packedGroup 6 0xa1a1e9c92b128e146c195833912460ae4113829b17ce22cc37086150e850ab649789470a36250c19e8333124e098477f8917009a0ab449389231df236046198d4e855b251c156892e826b24bc09a894f0cce24bc4a38eed055b00e421c891a850f0cac19c8b0b1dda00e415d42178a9e2a1a09ac9430bee148449185ff07a60fbc2d9857d026a2c3c2fb89230bfe089c1438217129d0a1e24d84a103fa360c1918e511296247c22d8937088e21aa10bc92b12460cac19c8667128e0ae414d88b0826b248c28f82271286244419e813502760ccc09e892704c23be412585431816215c431883f0dc21b9410480870e1e1d0c37d82f904fa085c0d2828706da0d1c15645ff924614d42a789271df224cc1258055181630cc0d343d387a62c3c60543d38a3e008c373871916a20e7a06fc04b0bda0f4c2ff80de96a30edc2b84aa395460f041de8a72954729bc1e38a8e8d83007400c895a8bff14846c2854b082215c206fc04b07a627f40768971127629dc00c80df0bfe286428f8a150d822ee250ac3bd152517fe49d85ed0a5a28542ff86c180922a4a2ffc52d1b0a0fbc06f89fd14ee019c35f8c5d073e13e46728a9281bf16040e581d703c607b451e8a1914ba154c29680df0a150f4e02585ed01da0cf41958225047614b450a85ff154625c41e98aab0d82072c0eb81ed147a29742a98323024627c2360c2250bda14b450a83d300321b04549804916a2019c12386bd08161b3470389988d832aac5648a930c4701246718d8a87a7006454980490c4614d47768553007228f44e381d70236019c4f886bd07a6336422085388c472a4c02480190d822b242a286230396075c51e808d038a266412380791b69188e2a28049027e04f403386bd19b234fc29c862313e11b0654985ed185e1b041c78acd0cfe13c43514c2f8396075c0f68a3d1b062972360c0490032019c5a886c1048e1bec13e4b518032012403386bd0d9a336435f840b13320ebc67e8079015e28f43568de901fa27c2587c1cb0ae52b6e19e83330bba2b66205825e9547152c02585ed06560cf411d852d028204fc63585728bff03b402585ed06560cf411d852d142a244c49d854b0a5a17b42ff8927150f07e42b945ff9266152c29685ed0ae6152452989370396080c49586b1129617fc4a74a538a961d4a50ac141027e32441db8a15135e24ea50ac3b7142a0ef44d78a92942b0edc53b89af8a9615c2076c0ed076e012c4d783c9078626364c68a6e935f03b41db804b12660eec497898d8a562632399c0890f8d0a0e1e483c314dd03b654381f1142a0a0c00c80ed1de600640a0813f192207c409e8a9b14de37743a786c300ce011c0228a53146a26bc4f440ed950e28541418019028204fc648804b0a5a03b40f88581154629bc289840b132601e40218e810d7e1af462e870f0d9a0e7c39980b107de28d412385b30aa631ac0e24aa3950e28545518283828204fc6488967003e0a0a50aca87142a256c00e8283850625a2553c96713fb14ac4fe4a15950e2a8c0f88559094a126c24984a11b6e2dcc74680470086011454d8a35132627a40468e4705b6084a076c5df150e03b402585ed0eb62852551c01905052a2e0248e98942b07c409f814112da2acc54780190a6e3a340248a1500ce32443618a730e9e34d2543c0ed15071d6c49b49d580aa325a4ddc0791b65188e22081108bff17ac2c085510cfe102c2ee8917048e01e40278db48ac7079461740ed827e05040768563122624bc648892303ca30bc63f874b028204fc648892303ca145469489328ac707c42b189670bfe328c53f8a8b0c461af466c8a6f0a76362c39a8539150e2a0c2208e1c90d304a452989ba8c473a0443445ff803207c43a786c30bfe019a2b1c1f100960cf409f832b02760504648823b0ac6256c28a801d13aa1d2c63f817f052e048c094895712aa00ec31149d5828204fc648895b0a2a34a44b445638a5627540a0813f192214ac0f885630d861d3c6518a2113fb0fe46c24563803204fc09e8067025a048c0238a0913b6158c50349d5803207c41138c2f16e63a343728c7f000a0124365874b011e15941f785df0b66160454d40ed81da012a29cc049076503b607681f113aa1b0c3a785391995275607689d503e2007c21a843313fa019c524c04914ad27f603389fd008e04ec5248da1136527f609d813d00ce048c02489bf1d6603a415989fc94a704fc09d803901cd03b64ea8913125603b40e581e5124610d4219891b04b6251a076c5390a2604fc09d8561086a1d2c48d8c7f0866302c4a38923056600e407649d58a2604fc09d81ef13aa158421a874b18fe04b4489891b181610cc49189470072289615a80ec93ab14ec09689328a7314ec29c843313a927962c08cf493ab2a8c5538d7d153d26de29c8560931b0fe41d148bd827e04ec07348b98a560f34452c3f9074d21c627a839702dd1f3e20b81708ec3105c0b64759882215d23aac5050b6d1d4e29085f707b215c21e9c13f027a04420bbc3d30aed036609d80e880973bb4195833d0482012c0bb8a7b01b224fc017802d1dd6272c3a983db086a2aba3a9ca970f9e1c461dc85978eb62aba141c1f11de50366025832b067a0904776817714f6005c4ba8283143a00e406c8abd079207c42cb8ce5152d165e29d8a9681b329ec1418a1d0b2e)))) (q (q (q (ReplayFast.packedGroup 6 0x92c13e854d0ae615c43a981cb076e24dc6a78d5f1bc1158e0b88563039638b22b1c58102e2152c06c85df0a42021c1da891700ba247c02f892712660cf419584930d8e38b4101823b0b6215c41db87251296158c07746c780ba247c02f8927126624ac16287191b35158e33f80bf0bb903660b88087076a245c499805f124e017448f89130012126c19983390942216437782270d8e248c101892b05da0b1406c85e90ac624dc22c844511dd0366493833d0666250c130824b01b2232242cc521124e0cf419981cb1c5a250c130824b04fa208e2a687d38bee15ca377c171010e0ed448b805d123e017c49389330082126c2508245128617a42b1893708b21114411456394a605c2122c24b1b92353a0b8c087076a245c02f8927122605c4125824482e3245c02f893b10b205c4108427d923e249c499849b06660ce4250894b05ee118422482cd118d05c648b885900be249c0ec8041126615240d386ef0df61f4c49f86ed18fe158c491852d001204ec09e8171044a36a40ce4171922e017c49381d9008224cc2a481a70dde1bec13e838f129e04ec09e817090b3017c49381d9008224cc2a481a70dde1bec3e9893f00121b1c14085e5048905c627b8170876b0ed449947d38456179c140448987e21222363c225116513ee09d813d02d90ed65418087114a249c030891f088a118c24d84a108b2244c19e832b076a091c127894309f6090449f822b0fa513ee04380611226010419e832b0bda216427d893b03f208ec49182270d8d13ee0e5858100c2247c2228041077e14ec1d7871d0e4231fc3a785630e6a248c4a3852d03ea33d44958605129613ec2b048598aa616042ee8061123e1114020833909423a5442c83af0e3a31fc08f891b1c5a24ec2b189230a5a096c67a863b0c2121661db83bf11750ed604388a5124e018448f844508c6126c2508459122601e40558041067a0ccc45681af037206f413288590bda02c4699871f076a0ebc29d83b7117724ec2bac5210ae921662228913067a0cac09e8241127e08ac45a80f510b122ce1138eb912451b1e4fe892f0772247c22284630936128422c88bb0d8e34ec1f046c787de0fe449780230772210c36386cb19b21c5c6f683b2915b021c030891f088a118c24d84a108b21f9a452c0870012067c45281cb1df207640ea893b1256149c726819b12360ac421b8946914b021c2a4891300f20104686476587821d92435c13f0276006c3608e7712a9215e2a483b48b6b353c122c40b1285065e08f89b2810f021c0cb804b10ae0cf4195813b0666124c09e816b02da108c20e84f707320804187823b0489065e0cb804b06560cf4043886b005e08ec42b813b0666124c09e816b02da13dc1cc830f0836091612285b490c7229443183bb078a2a3a452ca6f14ee0efc539486390c62a4a435c06f010d21a6295803107a22292431c3b91555215e043813b027a05b441fc41700e91f3e63f874b0ab91d862fa85728eb3129424d8493094225a41138db68e330edc31146e583ae35fa311c5210bd226ba2ffc0670d7e31746c4839e8afb153c2b942ad9442299472689ce81db3bc44b140df8242258a06cc5f5129d035e0338cf31a9d021e07680d9127625c400c80df00960cf409f832b0666050454982ad04c215f42958c9107f2005411d8a190076078c04380d715560f043118ac91afa2b322becac11526150449d801914ee0ef42be45b383da29722bec13f028204f400a8ce503c607b450c8a5d0072271c08d83d39e0627c2156c0ed01b224ec06f8ac112e2050409e82ad14ee0ef44dd80c313310ab62a089710032012c09f81410a5632441fc8a1903c6035c55583c119c9035e1e683a2810f271c50c822703c6012400c832b02760ce456282bf0a3a0a7c6c088ad1082035c3708087000d036606c80df1e090a1e4af8a45146a26ec4c442178032007c4b340d982820cac19e80d90476012c2fb80df02760ccc09e80c304c21d8465340d981b2065e09d813d082605b209ac135032e1f34136880c832f09ac13987d6826b1f1c09a87e881b3012c2fb852101be129419e849b066616cc28280d90ae607f41308eff081d04d613c87e281b30ab40258197026a03640e582870bfd036602585f7055a050409f85210b66005400b8505032e04d406f833d0666036410b803904c215c41db83d91dfe15f435e8cd90dca0f4c4348a728dcb2a7c56f8d91134915f603386e514910f4e21c8433138503661958339055a0ae40258197028204fc00a80d9007d0ab602585f70a4216cc28285b501be0cf4195813b066604f433382ad07a63bfc130857d07321f3a373c54119c91b960338049025a2a3a2ffc1e303da28222bec1fd0ae50f4e02585f70a4216cc282857301be012c19e833304ca17dc2da866707a607f478087ea87a70cac09d8333027a0e640b542ad809617dc29085b30a0a15c20cbc52107f20f3c1d1413581be250c489804b0bee148419e813f0666050409a85b10b6a15f42828015055a0f4c49382610a863bfc48b8079009a34340e581d51df2065c49543d381be012c29085f7122604d42da85b10afa14140a0813f002a0ab449783d3082215d40258ceb129d0f4e1f78023038a3bfc0fc81fd122e248c4958079044e147c5f38cd3011d0ab64978943055a24cc2a083d303fa1d621e9c3d303f2) (ReplayFast.packedGroup 6 0x6403386bd0d9a381a003c08700820394025833d066604f467b86c10b6a019c35f86bd18fe33642f88597048e097c1328061035e001c50c8971133227c45dc822700f21ab427c884f01fa0eca003c0870082039436080670d7a1b3466c8cf70a760ecc37b898712b6276c03c80ad01fa001a37bc0870082039429d804b16e6372c55345f195261d646508a108b2f165c07286c1009616d4779808700ca08340db806100820394360804b0b6a019c35e8cd90d7e31fc50c8971133227c46058bb9137634fc53b851d15822b246a28ac48b6b021c00485b3076e2a4c1e4898c8b670f0c1e083bd155622e453b45979e0a012c2f680e50f6a33dc3d9826d0f7d0c8e0338e8110d509f6632866482e30fe464140e58096072c0b880e50b2e07ac043827d00be0c8a2cbc1f103c62862191c0e5094a126c191840e81cb05c407281cb01b224ec0f581e512450c8e0b881cb04fa154c1e8832303e2078c4f88a190a5a07ac043800903360abc08d89c687a307c42d9417182e2072c290882282e3165c199854f0936152c34383d1039607ac07280d902e216d42fa839709ee1a8a2dac3d101ca072c0f580d90b2e153c2da417183ae05c22cbc1cb0a421f4a0f5c03503d50f4607281cb1df2153c2cb83d1129d165e0728ef90396078c2a78a2907a314843b042358d92022a0f5c52d047206620cbc3fd1a0503960e584a5093603940cb805700b601644ef81d913e238b42074197839636bc04340e581ca06060158009010d03ee2fb8e5081cb072c03a806d07b60f7402d88bd01ca07644e3811f155503960cb8a3880970394025893f07b62abc07d8a7b027e04ec21a89cb005a039a025c13b027a012c39f8aae809708d4072806501f6118c1f08a97009229ec0258a1d00520edc0c08b6100ce1b8c52086bf044a018462e86f7010d06060258a1d03a2079c5208ca514c1012e0c08009006a012a0c0c0e503d62af41ee83d9127e2abc0c08e4d0e25060607281eb157a0f6455783dd030224fa0f5c0e503d624fc1ed8aaf07a22b5407d843314f50f4607281eb127e0f6c557807714c20f4409589ca87a304fc09d8a24846b048c4fa41eb81ca01942ac80fb0eb60f820c0c129139503ee07d89cb00761c4407dc0e507a224fc1e6818081cb03942f88a7b01f608d44ce805700ba07aa11ac597148203ec2f88a7b01ca002419e832b06660ce4055823513ea016449f8a9707860f0455e8aaf197a35cc6b189cb15aa1ff450e8243057e0a7c12f82491dd6228a3fecd73197a0cf419587fd048239623fec33d06560ce410182410576349a11ac23501f61ff43ad8a97155e0efc0928abd040e29823fec93f01ca002408d8711917a272a11ac2350156165c520833d0666097c0eb82490f69165e07d85f114f6039402d806103d72a5c49f89f507860f0455e88a5155d03ee072859700c227d402f899d0e2224fc0f585f114f6010409e853f12ea006474080790f4a1eec35f81b30d5a03ec3fe45978e2224fc2f88a7b01ca14fc4ba80190b2d1c46072849b094201643ad8a9713ea2abc22c8445102907ae0e581eb046b01d449f41eb83d608d455e41eb8be229ec072800903d6287429983a8846b17c453d80e5001232f40e5833d065609040f18235143917c607288b300b6018449f89f50be207c40f181ed157a28744568a608be30394459805b127e007c02f899d152e1c440208009067a0cac09d814100ce1afc35e8c5d18fe33646c88ad1119213e429d839f157a0fbc2f88ca7143a08f40be80a71dd5232607288b3152e1c4402d8dcb127d22ce38880e5116624fc00f8597948224fc54b859703ae01042a4812313ea01744ce8efd0e4d22ce520871101ca0cf424d83330942015c02c875b133a097c54b89f5155e1164124844511a11c4e0968a608e231c4454b40e58096039454b453f806e0fec68140e581ca2af42bb83fb14f60eec2bb83fb14f60fbc0728abd0a7e36b449f453f8a2614ec00f853f073d15de19e832b0276050405080a5006a08f229fc0490e26336473640e58096039449f88b3117503960258cbd14f6007c0728a4103ae2a5c1de8d7e81cb03942a7804b197a29ec54b83bd0f76078c50e85270aed039602580e51396232452081fd0a7d232619e804b065603944e588c9047a28740e580470dee1c4c3878d4f1dee2b42488ce7107de0292464c2030a7d039619e813f065604ec01988c9047a060c07248c98276050404f46f7997a29ec00f813b014a0fbc37b8e70917700ac03848b3867a0cac09d8141040a021c11e802b013d21c609d813d10e11b8e28f80290dc605f2452cd73114922b672688a58236272a42cc4d302b11c6628781df0abd1bbe4fc812315651b1e25d83530cc916d60eb8a4e8ac703fc31a8a00876b11ac07b89ec84fb075c0f88a3c82e307b451640d9810e0ed448b805f124e017448f81710ac609f4101892b058a244c06c893f04560cac19e824106720ccc17687ca84fb021c00483b5122e017c0b8832b067a0364120827d008224fc48989271246346c370870f0b69158e0438009076a245c02f817106560cf406c824104fa24fc489822b1266249c02e891f027a213c11a89231a361b8438780f51aed09f60e582351df103660b88087076a245c499805f124e152402e891f00820cf4199852101b2177c2b1894304c2)) (q (ReplayFast.packedGroup 6 0xb4629d85131a521d2466c82ad88ce14e2143c2d306420b42141c0471c95085e63f8e24838700ec1d541978a1e38220c0c059192505ae6f08d5f1b55046607b80f910bd03f609f814107a503b62948d4881cb199c06fc4f10d35036614f817e81af18b43a240a787f216ba025c05d0231000e3ad8003014e24dc06c804b032e14fc019892f086a246a053c0a703023bb2053c0a70eb6039424d84a100b601a402b805908b20ccc19e825f027a1ed43cd87bd01ee03f2053c75b01ae021c199805b067a015c12f80df014e126c250805908b2012c09e80ed1cc203f64ef8249130503b6434886281bf126c250805908b204f43f287e7076a1e7a053c0d7010e012c31180a681af060406b40c580aa070a058c0550ef902b6014851f02f9029e252849b00ae103a001c04b014e02b4001875b01fa2a8a056c04b0006029c14180b101ca035c043804100ce1af438780ad00be28d46a7840b153502b6058804b0006029c06b896905060394043804100ce1afc35e86cd0e1e264c06280791536353c1278a35015a018471a89e8818b037c31140b18006031400c801b0162085c36089551ae6393407640b18096029c062801d003e02c40b58a0c8163012c053813b028202c2141c01d003e04ec0a080fd042e2834058c3fd01610316053804b032e012c0018287018a102c06fc5210a96160428585e9067a0ccc06f825f0bba104419185ae81bf38b40fc8cf7082234ea062c04901ca019c35e870f0d7e021c00184a50936124c25080df0506018467284f90a8225e44d089f9177201e435680c502420ab2143c04b0006188c02480e500ce1af438785210bee037c7538283850e3c040d540df810e017c37280de82d70ffc68140fd879e3a7a053c04b0006029c2a7832b02760ccc09e85f702da05ac20b84f70aea07f41cc40a7814e00240438035006e005c072813b1462281c51a8049077a019c37186bf044a317448840df8dce2912053c009010e00dc00180e50096067c02380fd1546029c06f8f0105061af43878d4f034e152454d4283802e019a053c5f70012021c2c0854b15b6176c05341c38a9234da07ec04b0006067c00484a509361d4c2a5840f01bf0cf419982611dfd029e290832b092616042f4850b0bba070c2d7809b0b61001e06e80db0f15000e025800700060edc31b82830006001c02583b70c6e285453b400381ca000c0538a3d152603f42a480de81fb000c0538a3d008e001c07e8a7700ca012c2da8a190a5a07ac11c819d04220abc15889c708722b121e9c0350029029e001800701fa29dc00f80e5009604ec0a08a9300920f4c50c8239006a029c1f785fe87a7012407e8a770b6a00cc4e3851f0092007c072804b027a019c09386bf0d7a297463f8cd9087205fc56282970a5218943028ac91a7e0f4a2dac0fd14ee147c00f80e50276050403386e30d7e089462e8e8b014d03f6025808f8a5600dc3b34003800e000c0478017003e007407e45019aaa385a07ec04b027605041fe80a70472388c506408f8096065c02580fd07fa023a07ec03500120394252849b0926128411280fd18fe32842da8db681fb03f435f806681fb050409e8049008e010c51a899304ba030a047c13b0149000e00380e5027e04ec09e808f000616d454d85370bca03f46ee874f0d86019c020804513d2043c16d8a57024e359c4df40fd81ca012c09f814114de00dc00a80fd008214022dac0e51de5000e025813f0282005c001801f003a17ac07e8db31bee16d207ec4a50276126c24984a1028236dc07e8a6e8bd704ec0a08a7f01fa28822dac13b028226444c380fd87fe02c611c80a6811f023c29e800701ca02c454d80d701bf005c67240d7832e012a058c53d008e0394674408f800e0394025813b028228d452285e51516281c11c803507fa029a003c0e50096021c003805f016216d4047895f146a39ac522408f81ca021c003805f0162012c2da80d700ba037c10b8019003625a44ab808f12f225544ea81210a22258c6c3897c81bf021c02080e500ce1af43878e4b0496021c02080e50a7a019c35e870f03520b0c66c833300ba126c54d89f90dde1c941d9812115c61104532864b10e21a1206bc087008225c451e8ac10032035a058c40b000d023e4b8895712be25fc1e18724800f021c02080e50096001c29680df1526264c4b48079003203f474086bf0d7a1b2438786cd1b4628d403089e9015e02c4123824f153616042a98cf5011e06cc2f685810082126c2508d5b064617ac2d784610822380a191c5810656124c0e1c1c30b2e03ba0e1c49b06660ce425086110cce1a0a047c04b0a5a021c2c08cf50aa6002419c84a1033606640e182250bda023c6ad83ef0c7616bc76d861081fb0edc1e4817114dd037e04380410012039407e83c30a761bdc0308e690a760f0c07289531a8e255c19180de8def0f0c043804101ca1bdc00c89531a1e257a37bc53b0786039467245f187de16ce289839e81fb021c020800901ca012c4b88999003216cc03386bd0e1e03f44f88061147a152439340fd809626644b88087001216cc4dd8ac10b020104072801900ce1af43668cd900f2001c29680650656124c0788d3f00c62b242a98cf501fa091c2cb80ef0bda17ae2c085dd0b5e104431d86391c0602ba2cbc5810cfe17ac2ee40fd809600242d9804101ca) (ReplayFast.packedGroup 6 0x9840d8850a99cb14b42d84ce38cba33ba669c25505dd33462e985d90a15330659382628203041c0808014997303043728cb19926018412f4caf8072331a165c37309a61c9c165815692b7196c4ad4c97806600d415e4c9384ca097c2a981c68103020474b4ac9898a3abc5648581015132461ae8c7701c600ac0a84c77929601ba04cc4c306ba0262636cdb91b5e0542632c6050af6187a4d2c38d02162692630c42d094d25fe1ae80e312fd310626c8a7698770aec6178cd10c3d30de3478172986b30bc72a82b693d3134c1bc86df0d6e27a2617c2b70a620aea60dc62b08c12f9e0ae8df09773106423f4a2d87da103a4bac3851459249e1448926890f1b7c435443b857214b44ba43f588e20e7421d848707e92e3e105821300b607221f3c3e70681039e00980e6971301740874b7389ba05825b0c16d06fe0e625a8c3e51be12a8e3468aa31d612c9e2aa8648961f0e04347839896170e0434789be94df152c53746d58daa0e42551c5d115452b8e25a8ad095bf34540048d0495b7041c0808d0095ab12d41a38ad181b6051a566c05700b6097a154c337055208f2564c4a51d0a02a2562c23902a12a1e32b835b098a1d9c75782b3054a375c0a842a386b60a8c5434ac181b63b3255ec35b031e2882559c35b031e2922557c68d07312aae2a985dc954f137c34286830ba224fa551c5d51db52a7e1ad861d0b5219b254dc00f038129762a68a5d0c912a5e048808293db07b40f881d7178524ee1a98c3a925716642c3850a8cfb0de426989ed0cf90f461e8893b03de24aa549c5db195615541f446d786f21b5a547c28905d9252e02c894a9517047c5844a8784620d02541c9831c7129fe49681ef127929ee245848f081d29de1f2840e94e7128c2074a6f8a9a1a1a532ccc91a2a090250aca15164d1dc65368acf03e62542340c5730ee215343404a618a9a1922268c00b018503fe26883790dde03fc4f64a5d8a0615ca276c77709da1c4252bc35b031e038c15b4a5397c62e7c0908b4a947b025c51e4a4f8aa2356c3244a49805608ea522c05d19911b5e10c825f18a202ac2dd86d710b10f3e0c883ce9483003408a4a3d86b6052c048896d056d28e6109820b146b016c3c04a3180b6391236bc6d70cf928b60838e9c945334c47134a2584322802468c389187916862d088d094030e245004a21812e08ea319c4d3198518be31786330e871d0c6ef4a1d80c237d250cc0090381285658d81d3169928461b482ff0721283607c8635050d2826271838d12f9198e1a48662940f190c3434a018b9e31b24fac4c113e927f60c1823e93f3169411f49f587ca10042088e9092ff062415b497d92fe25f44a149f18cce0af24dfc5cb137d1b0619783370d8127b636b815693d31c9c60d815693bf3a444edc48d093a10024e7c67d18ee21624b8c5db12e1272e19782b6938f197410e83409387015c0384969813a25a24dfc4df0d0926ee309885e930702f44c149b38306082a4d7c0bf1bc502ee09f828b187902d605d80b4934b190c178499d86ba0a2c07082bb1c86187a04cc0e30131266603081c49327187c15d499181c2038c00a498d866e09824c4c58104790a9e1ad8337054e08ea4c3c431094d260e05b801492ff37a463a805f064125f65c48c7500c205824b3c33706520cf44b34979866e0ca415c40b5816a00524bac2b9057600e40cc4971871631a22c3c3eb0b0d25b6145801492d3130c0a8493f8c8224fa4b1c1af0176098a1f4c26112c609921f3c3e707d2088a4b3ce3d0681258e02f81c692bf060c106495b851a0d024abc50309fe19324aac341043a142a4a3c35b128d254e0308c74929f004c08a460b8c16142a4a5c0570641251e11e82a30681250e271838d0d0d24fe31d850a926f12940b94933843a399a497c361013a3112493c3850681248e0c18467056d247e07f84d102ad12de2c684b69237062c1094917843e13e2489c2a7048524462e185c70a1523461ad81911193086411e45c58b8a172428548bd83c62ee2459c65519610b461dd82d082d715240b547198a7a1c6237ac3490de922b628f8e56914b0eec71d46e78a5e1b9a451c3771d4914fe264853e832f14dc0cb451d8a2226da06cc51d01b121c60248e6c90d7134477241778a4a05da431c34b0df911f60ee847c90bf0d6c73c484f83ca3a32411c05d1b8120560268d708eb30d3c3ac472789a61c9a377c3730ddd05261a981488b2f15442cb41ab80aa06aa3fec4b31d511f4e0ec8da28f7b014c69f46e589c21b920e1c52f03851df61ac8eb68ecf131476743d787ae384a3b0c03d1a4d175e1c585d7036231423adc4ab09d51d6625c8ee28ea713dc212415989a61dbc36f86b702b21cfe127867c8e4f0de433d471386a612ec354877b028e39cc61b47118966036c1a981468def06b469046ef899e30d2373c3a309863b5a372c38901820582366c4cb09d11b0614583fe8d5b06c42e48c508c471a9463145ff8d4a02a22f5c4c9095e13a22f4c96f12da129a2dac10b1c2915d6266865509d632c439b85bb0dbe1da405581588a8313a4657867a8a7f119462044f987062e3a252c4e3071a1a0a249c5cb0151119e19b8327030608f21ffc26104ca01f46fb43cf86b6330415c4149897605221dac05f0f010cce2d68cb88647060c1094321871a3762169c1f51b05))) (q (q (ReplayFast.packedGroup 6 0x161c23784868f4f155428544878422017c10981891a26021c129895b0316120439c877b19d202ac28581b50aaa2e2422e84870f4e255e4ab879c996f17ec134841917bf139423f846d17bb25f43e04b2b99060e8c65b852f057925f64be81ed03de2d124becb2903e22f7243bca9112de24e45588a2d1559215623684810e6e02ac5ef887710aa132c769885290ef07bc59546bb8a46149c15c426989ca0b4c134841908fe105420485f90bf61014187869f06be0c2c0ba817302b6131435d80c1017a19cc22e82b10f020832134c39704d11c06265865284d3139413446bb8d3e0d7c26286bb001a038474642d58e020b5242ac87712fa2152154c35b05512c761af8edb0ce51506265854093db27b459581d903de2c72595c9ed16460754595498785160cec14689869d1b344c0a84bf986ba25b44c882ba84d305cc06082688d7704ec34f86bb098a3b1c3394487899a3b54274837906e21cdc24388f08d7704ec34f864f098a129a0aac4cd0d76055248fc52d17f11d5627f87548db7133436d81548fcf1f8448f87e69d1712b4255882088e711a423988fe8187002c00480c2900f1eec403826f0fc925561ad89549d0b0c5c15e4e818d521d6231dc3870c76375a5efcbdf17a62f045eb8bdd0a263bba73cc4cd0db6055a738c93f0d0d39b601789c29c5719641448e2a9cd7056c0694e6988e6223a6d3c52f0c3d33ce02e805f151d0b4e169868f147b13940ba4663895a198a3d9c09110ce08bc51e42698f6609a2433c35d02761f364b6834087ef0d741098189081e123c1fb815084d31f8c3e6826910cd324628384ff0c3d30de3cf87a304de1e6a37ac2ff0de928b600c886c92fb0dd476a49579d5a1eba134c2690f71202e0a88015091a034a169c4e505a630da25dc49d081d0b4e16984bb145a369c34789571cd2137c1c6897112fa3a8c26f85cb12860c84735897110151ede18382ff0f6d202e078862b192211bc24087370e5a14fc405499d857618144c9495785a612ec5168da70b96250c344815b19e6255c4ce89829b4f137c1c6897112fa1a3c18b81830bf639a41064a2d89760b4c1ae865902760e342e589430d120a2431d8a2d068202f46d389631325369e16989710d1e0c2c6bec80f19231fac624c26f0f81258e0708d0089770b4c2e5894306ba038c0c7809704760cdc15f8d7d047d0b4e1ae86590b96250c34784df1cf2030437284bb1cd628b44ab82d30b9603043728943071a19646778c4904ca1cf44b383370c0a0aea169c6e51b4e259c6778963051a1814169873d057d12ee2e58e790dca343473689430d1239c464882f91d02200474284ba9ce30a2431d82df1ce128b62e584df14593a163858e738ef639ca3d9c7b30fd533ce4c1828b19e539e673c8e6c9d030d141a487da9cf31fac73bc26b0fb139ce417881f1d5a1f62516c321145a0402738c35d01c6264e6178992992303042e5894306ba137c0718419081e123c2fd81511922312401a82129cdb1a3c4074e6b945a3b7a4a7c00f129d39a620c8c768f6709ac13787b28f9b09a43e64e51827a39440b04e618376176413141c5838a0bca72fc4c501dd396612982e29caf0c34187829489a3015c268806e9cab14c43134e519c860d02025ce4700952e267238b889c9714841054a21830a2882564c3651591390e1728e429c8f004c00880c28c17182c2534e45852a0d02721c0cd1c7b183414a496986c225a271dc06118e11dfe1c1877e9c27384c6dc4e35807208ea716c10b0dc938961a486649c4734ac6d64e15885a034c19d84a69c2700440754e0989fe14b45c74e078016004c0754e03812e0542199c3630665377e0c28dde9bef0d8c1a04df1830e082a6f7c05f1a2937b629685ae9bc70e1c26f8de30ba21a1a6f1c4df0a1624fc2ea86869bbf026c11d4dd98c1e10b414a435386fa0d5c1a9463386f218ca6ebc29105dd37560d6838318a1374632d82930681372e009800d01410a8630b84b301ba0a826e4c6a90df937061a684b69b6b1bf462587fc9b670c0c36a88629b63102c71c4da9830a026c11f4da3805602826d0c28f05e1364e3028648940f0e1c5034d8986f60c341cc4d878d12124a6c2c6051db21922669c5db04c126360d684f904c60cdc669425782aa03c476486f70cfe2632040c2570101360e0d68e0b1d92056c27c4d7f8372097a4f4c23d006a149c0cd49cf8d1e318a3bfc6df0d6e27a419b89ce86a708641a9877f0dba273a6b8c527047d1bf61a584b50df931263728c7319dd12ee1b4839086a70d4c25d86a90ef631226b3c37d1acd273e1bc89ce9acf08646b3491f86e2247a6b3ca930bb63142624c149189219926afc21919730e2465c4d558a4618826a4c37d0731351e01a8e5e9a8b00d401982b69297252c1074a419a5629040514d3f8a2a05fa69ec583081d259e1c48a0119de06c44b34d3b86be10ec3394199998e066269bc2bb00720ae261ac14b186934ae00780090145349e3468c629a430f9420883a918ad3476269837902ad21661bc88589a1f066401782b68e1334c466a463387221c243194d0d89c603042ed8a768127087c0498dd299ef149c29182bc99df03046774cf381c23b0a677c5cf04c5141628485050c99041e0838eaa99db15543264cd38cfe334a675c4db0d0d066615b8c2f033133a61ae813b12b6) (ReplayFast.packedGroup 6 0x72c000870f19fe1dac4d34597834a07dc0008cd9076228da0d2c597039607dc000870f0d620154570898b034a092c67dc40b153906960e581a505861daa4c5c33f0cb60cd432c824704c206942a882c3074e19445388453152210d421989c118f62a82358c1f70002336419f83350d62098451b804f0816262a3a3c4530c8d1ac651b804f13161ac43a3459783ee08040008cd90e1e165c5708a37009e262a570c7d300aa26522cbc6af0396165c1238ae100aa06941638aa495c30cec19a82ef146e056c08986b188820eb22cbc33b066a165a357ca5900aa28ba2cbc2ef0ed500063a4820103ee08140e5800114be28fc54a86af040a07dc0e582010e92000451f8a95018a08145658a9503ee28fc0e5865b0cb2092c5618d9b0586311a1d3c65d0cb614cc2854001867e0cd457083a715b2000223ec4f70d3500061ea800114b228bc2058d39131d0f5629d853d146d000632e8659190200042a885dd0bbe34d453e85971519000670b8c810cb20f543588a8900022b9c23e8ab901ca2baa358c2c7192e144c6cd8a7087ab28dc6748a32874f00bc32e865b0a66142c29a8551074e28bc640886914850e9e1d383d5190233ec3588d0990d22a6267dc86900010f5653589b70a1e33ea1d3c3a714b629ac66e851d14d10e9e6408e1718660f5466e83a707f22b5a570cae119462a72570c53b1946299c5238c811c2e2b4c5708d0910d22a02684c65908fa2ad40728ae499f721a45314c3390d22ac24d1cc33132a262c4ea89a29867336438787d3148e364451b4a0d952a29e41de893c9043144c2888a84903b15240e68815186602b22cac359141905f6114817c80e3016c01781f700e109f62c6827c8b2316444158595103916462c8858f104133a628983bb1a5132d62a585530419325e29e856098d3014c6de4c3b8b7a22ca5ffc3510b1e09f249dc3831ce1119606d893b18b6119245dc3db11752fb61588d4682d7073c0b54bdd97ba2fb45a1404b82b6012a5f9cbf3169604ac5844bf3825a049c5c34bed97e20f1c6034bdf824a2c4a5eecbdd16960ef45fa4bdd87720f0459a4b3180322cc25a2c12917092cde0238b3183ae019a398c54919f51ace1f980230d661cc2232c4650bd52cae02d8dc295b70cc41cc4ac586b219b253fc0f506e239e2506c6970cdd1b0625f815082af24ec6bc8156851b0a3466886c08b37166c73349678d1a3312395c7fd0c2e1caa1fbc3770a810a8e09d82a309220fda495c30d1b05249e1c48c6881cb17e407240d9804a036219ec34b1dc10cae19e80030b120cac12046eb80aa1baa2bac3790ae9201e2698ed284fb12b413e42bf86ba26444b682be8fcf04fc6e843cf8a460f3a0acc36b02b1170e26585c309d11c4e26584cd0f611c066258eac82931aa40a4808506b6090419b871287471f9c3cf415f89ca2ee40af85fb0e020e8a25dc4d908b1125624a84ba82bf11bc20a815f09ca05cc24086951ce61ce23e6cc7308ad1c060af8e328b8f139423f415f8be6057a2abcd5310e111ce285821d12550fde1ad82af1589057e272841908fe0fdc0af83970bf60e8e19185c682bf106420a83f702be2cac2fd8323144a11bc40382698f661f320afc3f709ca0b4c34f85a30832057c270841506b60be4207848f07d60fb42fd87010c3a0ac458e83a3047a0cc471c817504d23b7c56d84730c9612042ab8737033e249a3e6cb31166e2d121fbc5f907ed1c061af86728b87342439b43f78b86057c16984150be617ec4b38211042606241fb83550d2a0dfc0b187cd14020cdc23784810e721aa438087d90e261d6441047cd9c720184270813d081e128c1f583ed04461f321fbc9670b86057c16984e5147a1a7c1af85fb042617cc27084c50ce60ad41fb49678b8610642fd8bde90ef365c20745c788de2f722e1c397147a0d7427282d302c61a7c262867310ee171c2e18eda90ef057c270841506ba0be416984e502c61a7c32784c50ce6187430d82b30562054469585fb083211fc207849d07d60fb458e8877062e08344b3819f0f02115c23784810e6e249e37f8a0c90ef3984111858690ab1314339415f8be6057a3c8c9ed0f811c063c387910f321c043cb4587827a249a204ca7f03da07c452f426981c6025c01f415f882a161c20c815f072e2cac1ca8695095209a41ad82d309ca11fc27d816d081217e42fd840510aa02fc05c82190b422af44ad887690ab0d6c532805f0422215243bc61f17f1161e134835b02be1a541cb841909ca04f427080b7017a058c263847f0bf217ec2028877047e063c65a84730b0d21de1ad8d430142325c1548c3a8f672fb45f983bd17fd057e2728173017a02dc06084e5083209a4169869f0b46193c1ad817502be056c262867310ee264415480970f66260c17c82b101a610b423985fb09021cdc37f8d7d041a0c2c0cf8a0c996f2fb45988b3787762cda5f6c3c307922fb2506c831104a2834400480b8a5a16da243c35d132225b4405426984d2139420c82d3082a17e42fd8cb70422084c02f81891a26121c34a887786be05d40b984c5016e26440a84487880a1024272869f090e11bc43b4cb588120e540b6815b196a2a0a43bc35504260624689821100be13942c3c4c7010e11fc0b680b710ee129c00a896d019610bc4c9448789ca1a7c1aa84a9042211fc1ca816304a6)) (q (ReplayFast.packedGroup 6 0x12406f83d50e461b140d4801912e603cc06243d581be0e9c29a8d8c81bf006c0fc80a7009229e400f80df0353006c0fc88f681bf012435e8cd901be366456540df809235d402840a78036072c32e865b0a760f0c06f853319ea268432e865708a215942ef8ca3014e2b4a06fc3c30a76012400d81f50396037c52a81a91a6a177c6958a6c8353007c4d440df8092072c45280df150a049c09089bd18f6279a0b8c65b0cb21554175865081bf072c1e1853b00921402028c65b0cb21554323401b8002072c69c81a91252006c51983c907aa28dc1688a3b00a2195c32c8d350bbe037c5284051835234e40008929003628cc1e48051039635f452581710e9d080e01c8c2682e31b0c00f8439136a00e415780eb018e27840228066803706a451b81a90396014469c8001125205c451d83c3074e14d419f83350406006400d8961136a0fec0e18a4b0a221cd43a48cd90a72362c6f08441149a27842a882df04c2012c4d142038352072c0288d39000224a40b88a3b078601241d382030cb6195c033886d0d86290c3a783f90e6a1d54525895f1ca905c629983cd1c1a05c44b08a2d14850a0e00081cb074e229449841a99a7200040d48051039614f414187490e1e1f4c48c871919b2117c4a68d41124224d402a8dbf1a851c666bb893488bf117c16182df1a5e248222fc65b0cb2311c49a8e6512890ac632e86570bbe179c0538940850706a40008283126214cc69c853d0396197432b82b108a215944a085df014d0ac60d48001050624c40288d390a7a072c1db82b10aba14446be89488563179c0b88940850700040d48d39039633a449a41a99a7206a414183c3008e117a141c1a90e1e1d2469c805103960a0c1588d7d1042325c1e58a9085631c641588d828e3314f438c8171076e158238cce91076e1c6454c428383521c3c3a48d390a7a01440e58d7d050600f46c188b915321d862f3855c8843007c033428383521c3c3a486f10d861bb462e80471a72197432b8e7f076e29c45988719003e16cc4b58a9907de14b411c85b6835334e40288203191e0edc1e583c907862a443b0818903060c3c5388c830506091c45c87d30352102c4ca41a9884206a23b0ca710ec200f419f832d1a8d360e2888aa0991f01446be8d39191e360c6ca8c8f0e92386c5384d959a72323c6c1874f0d86007c59b4d839042072c64b4d7d8cb6195c6bc42b18a66196c32b82b10c4d35e61588e548e33179c38c4c8f874e00f46474d4d872e193a6a1c2c31b2934e66a68051040628fc0e58a951c9234e46a18ac29a9b01441018001119509162f182449a8f03cc45c824080a3000402882109a87102c4cd4c6982522722501c65b0cb2191c32484410586280a47bc0010396019c465c3b7119503160968aac80a303140288001065a126419a833b093e23f42b3854d0ad20bbc6348d4308ae1ac41cc88ed05fe23da6a1cd430cb223b448488ff0c6a2baa6a1c6570cb21a6c34e816702250bee17d88f698d33a446344d2b8cae196423e4c69834e1ac4570c98f1551280e6a68730934f17ec4a849a1878601246ed498b8cb6195c30f46af825a2a42062ca59018a29541d38001125a072c4c58a5f0ace15342a58a6b0d5e1bc43908d8b14b61ac453640c580020844000892d14b20ef451781cb018a152c4d040c5945e072c06289a19c92299a062c1cb018a17bc53640c58cba19642ee82470189262e000855904211d5e00c850f0ead23c609089f291df0f0c1e48a7091973a4450648c387763a4449847658a1e17842ae4597955a0f0c49c405186760cd417680010396126424f8211034a262c29a85670a961184028894d14d629345018aa50eca2ae43588aea80a3014419a833b05da165c465833f066a098451b8a9d058e230a465c33f066a098432c89a113c2291c1648449119623c42de88ee934333fc16386f10e4231a446189fa8b2f0cfc19a826106760bb451789e314b2299c16684490b2d263e54683bd12a1262e000821111fb149c42dc65d0cb6142a358c6570cb2037a0d3c1a712722a441de8a74834f069c49883c114e1069e1dc83c71269069632d865914c100060e581f7040200040d281a710b61ac246aca5b077e296242dc3b71d22216a357ca2f14ce1abc6a7485b86760cd4176885b0776279c5198a55058a28cc19f865b066a196462382611502230e12588ca90b70f5419d833505da296451b89eb14e23884289870f0e92157432d85e51552344454e46b1834e06940008499093e118435883b719991ac61db8e910765165e12588c68353195c32c869d0352230c46a826b11f91086210864f0bf9069e0d3800087670ecc1dd83bf14e90ece54883c514e10ec67488a708353179457241a5800206940d3c3b7005e33520d2c20503ee28fc1008a5f13e60b1419a833f039600bc00083b7152a0cec17686d11bfa097c4cd82490932058442d86f10e42152402a8e0e800308140d28a95034a081400081f71c3628fa0d2c00119b21c3c10081cb034a069c0d48cfd13d506a629e8dab19fa29620d3c1f7034a000466c89e107aa28dc02983b0834b07dc1ea81cb00021c3c0d285970fa6069c0d482470d6233640e5870f1a9e06a416181a7048e1f4c251865b0932124432c849f076619442a8876b13410ece22083b30ed62652358c2c304021ac43b5898e8d63) (ReplayFast.packedGroup 6 0x151405383c90562156c3a48cd90f7a0e9c20443c994da144c05385f30812299c4ea83db00e228ba027c5df0a8a029c0008d350e9233643de804f13c60654438892c811b1064449404f814e15142ef8d350e9233643de851305620e9c027887112a1013e2a285df014e34d43a58c5d0e9e1b0c3a48cd90f7a144c158804f074e17e404683c8874f00040ca83a68793029c69a874b0a26000432d832d0cae0cec4a086b3075a24544a480350a62096c4c9819a811b15142ef85571a69013e000804f0bf217cc56989fb032a25143ab812712f635a44e8404f814e00045728a0514a206540468951009e108206bca5501ae2a321d8c3db00e1035e0798a7914ea062c2a280a7000219642fc85f314fa2a04287857f190207bc3a5874919b21ef44f38195126214e406b88a0875b15fc3008744874f069c4f042b180aa30c20c5cd2b0315014e0178a750a2615140538077156e156c3a48cd908721ef44e28c2713dd013e000804900a6013c4cb8919130a065601783db05e9062e0c5854501e6029c5678ae5151a144c0ca8add0bce156c3a48cd90816379c02789aa832b144c05380010cba195c0f5852d0b5e33944c083ef044a008c1cf87170d96210c20589aa831706542f280f3031613fc6958abb014e00041588d7d120622741ed8770856303cc0538001120622741ed877103f20a0e5748a8d087227620fcc0391c09069e01783db1755065607981951559062e32e865b0316142a0cac6b1159d062e296818b0bc603cc2f28abe831703cc298852d0a1a1514053800103162afc53e8ad70ab61d2466c84390f7a36444e689f7133e031c02e88231ca6110429c8940831715fc079818b0a6214342a280a70d62195c4878acf15d218543a1418b8a8a03cc0538aad14ea144c42d852d0a622ac455b85e10afe18043a140f383160f6407985270002197432d8499066a196419d849f032a18ac22b898b034e29d455b8439138a393452d81ed1142225c31a850b1102153c17741a783160f640ca80f30932127c31584570002110c0d381f9086604a452a8e4d137907e600080f3032a12640c583d9093e18ac22b85271316110c0d38a8514d2393421a89d2834f07b444b419583160f640798527014e262c0fc81950cba196c0d341f98cb6126432c849f1512153466d819d1465069e2a6850a833b075c5014195957210cc573418b81e6062c0008527018a029c19f8335032a329c13087e50cb2206c2de8816832b000429380c5014e197419f865b066a17ec0ca850b0a9e09840c48a50832b17ec47e854f03ae29420c5c0010a4e0314079818b0bf62b920c5c0a70002329c52381d70f750626125887481e7000407983dd1cda12640008527018a29ca079c0011262269c07989490af20f64219893881e7149c4c540e58cba195c2fb85ae818b152c0ca40a7818a029c1db8e91034e13cc57086570cb217ec34d40c5818a029c46540df91de24d41dd8930818b029c1db80c5118624d2062c3b707920f0c1d840a7876e000403a404b84b631a2021ca75104229f40728a8c80370b1c44040018086012c00d81f9000224d454a83cb07922a443798a708087012c00d81f503f2072c06280df14b22a5414180430a5a14c40c6818b15322a8407984391a2e2702021c0df003607e40258a950a2607d452c80c5003e072c15883a7033a06241d683f9153a37743a5874f18ba1b0c2d9806702420fbc020804313d6029c4ca815b1a290fe632e865b19e90f562f98aa8875b2a6432e865b12d61acc67a8a9c833b0ac41d3804b1532037c00d81f9152a144c32e865b033a142c01a855312d61acc54e43a78036012c0fa8a59018a0cfc19682410242049c4f5839b9ad22702158c01b03f2012c54a81f514b2031406f801f0002197432b82b10e9631742d9812107de049c4f585b713820c8c0c28d1685630a0c025801b03f22a540e585648507012c00d81f9152a196c2f385e515322a740d4c52d13c903ce2b2874b18ba10e43ab8121135a387c4ac40df81be012c53840df818a012c00d81f514b21bcc35740c58096000449a40a7867e0cd468982648097006c0fc80010396029c49e853b018a012c49c80df0e9233640798931074e15544a68443075903ce00080a7009624e4079853108662522079c001014e006c0fc893d0a76072c0258939086a247401c839b07c2144c07980c501be1d2466c8de1124201843a58c5d0cba196c32c895103522504141890519ea142c4a281b50aaa15fc475862f12990a0e49c893d0a76072c06f874919b237844908435123a031c28985f3128a36443598919122a01f400a41a98bf2197432b8ce50b5e08e41f78915004616ca079c1cb0002029c00d81f9127a031406f874919b214ec32e86570bbe179c4a0852d0b5e0ac41f7893118a6379a06fcd2919d2159428682b11261012e062801b03f20004053893d0a7607d449681cb0cb2012c390874f1902385c4a0894901ca2542025c65b0cba037c000801b014e07e449e80c50de624c407989210a2606a428581b1036a154c4a28d91009624620d4c1cb08823562079c0c5003607e400080a7127a014c6f340df803607e400080a7127a1bcc49884ff0a6206340c589490872247414180531a2e2482062c01b03f20004053893d076e230a053c01b03f2000405388cb003607e405381f514be))))) (q (q (q (ReplayFast.packedGroup 6 0x24d4017819b008607bc52c8077055e011655084391381010e00081eb12d6008c0468a95008a2a740538ddd0e9631742d983ef008617e455440458002001449a891f044a07ac4b58023011a2a5405386570cb217b402183ef0b661c5c3658843132a39b420e869b1551001600081eb12d6008c0468a950a5a029c32d81f1000a377454e85ed008627941f78a370b661c5459b4005800207ac4b58023014e1d2c3a78c5d0d921b0c0278067044a0014022808b13d6050c06d8caf1381023600081eb12d614b4053865d0cae03942fb83ef19ca0894046893501ae28dc2088ca681af075c0238b370d7e1af4364870f1086353c67d8994811b00041ee857880a7075c0238dfa809f029c0008eb9009e005c2f8404f8cba195c405404b80b601b2021c65d0cae37b200fc1df009614ec021801f014e208402785610e9233646f089e701ae0ab4498404f8096010c00f82d10a76029c219894901ae332c4ff874919b23782025c01f01e629e402980f314f2007c000825b086a2722021c01f01e60004021804f127a012c079804f14f2007c029c433158d013e021804f03e224c2027c0f30086196c32b84091af2007c021843303e22522021c1df003e03cc021804f00a6035c4f94053824a297a027c04f1392035c08f89f28087007c0218a85086a274c02781ef14d1013e000804e8087007c231849f0932014c04680f1088a1164021801f03b20494517408d80a600bc000808d1c4e27840ee89e2811b00bc00f8001011a035c02784351359035e01780011c4d023671389e680a7016c017800100d9010e32b890d0c2e10cc21b88e7055e26f200fc0a70002007c0298043011a035c53a8a5b03de296c55c85110a76385c3a4870f19b210e419289c51272060451d8c731ada27ba0c0c0551c42339c39889ef058611040c040d7811a010c05380d707b6062c0ca89510a76385c3a48cd9064a2a320cac18b01ae0f6c02980f30ee1062e06b83db00860234029801f01e6029c00084f10a22195c32c869b0c9e177c20f838f081214ec2af874d0df6195c32c889b112a228444f84ad0996194c1fb827e81af023400f80a70cae196406b84f112022424483853b095a132c27387370e721adc3bd867b0cf20c6c1bb86650bc215fc643819681af023402980f314da035c0ee877103aa294206bc08d0086014c54684f30a2214ec309801f014e000432b865906761584448889311161d2425683f70a82336443a837306f20a0c192887d10a200e44a8810700dd02c60008e5a811b007c0798acb155a014c000865b066a196419d808d09fe191c324845313e60bb405881a7127902c60908a5e811b007c0798acb00a62ab4021865d0cb6035c3d38a5f014e000451f808d1cb624f2046c1db1406154456180b1133604844f98453018e208a021c0f30cb6195c0218203158d010e32c808d0a26143c021408d80a6000404687490e1e336416e81df14d22a140c58325129206544ff86d1034e292a192c53b10e1023604682dd83be2ada046c53b00a6196c32b808d040714c430f41df8a62262a0eac001034d02360538a69011a062e0f981dd12920ec4525408d8abe177c3588ae880a7014c00f808d03162baa046c08d00a5067632d86590aaa0b74324408d811a062e2788d4c811b35f4046828281af0c9453c408d81e6029c00081f9055e13fc18a82dd1cb6023449e819d147d02364a88a5103be280a029c01f0002196c24c8659093e29d455c8d7d156e10e44e281f909fe191c6838648809f00bc1578e12803f03cc0c585df009e023400f8aad00a60f8200fc08d009e062c2ef854501e6029c6be83db01ae007c49e89490a26156c3a48cd908721ef448e82031241007e0c5804f011a035c2a280f3014e00040ea81f9055e1434296801f075a1d2c3a48c5d19b21ef410180e913ee1d5c0a58958803f00040fc852d0a1a0abc00f80a7157e080c4f987bd0e3a31741cf83f301d2052c4b941d58316013c04680d71afa03cc0ea8ac7064b10e44e441d58092151405385131bb60eb206bc0a71afa03cc53c88210a8a177c2ad874919b20f6c49885390882108c23c408d809e062c2ef854501e6029c000808d1afa035c53c88210ab61d2466c87bd13ce0654158893081af35f42a280a70002035c0ca81d50a26080c1928949075a1d2466c83a6875b177c05381f10abd0e9e2a282b0864b144c2ef85450872156c3a48cd9123a0ac66ab853883ab03cc06b8d7d158e10e410189c881af1264315849f08c23332046c04f0316177c31580f3014e000424c849f155a115c0298939011a27bc22481f11111023653a818b0bbe03cc556804f00a624e4053800103e21264315849f08ae151432c8d35112622243a486350e1e35dc43e82db1475013e0c585df0a8a03cc053800101ae013c5568a5b0a260ac42ad8a3b0e9233643de89ef011a223c0f9807112710236000832507c1013e079804f031602342f98ace811b013c07980010316035c0ea82c9032a24f40538ac3159e17e455f8517011a19dc2bf84f114be195c20c83a70a8a18b427e872110e10e9e448888b095a139c39c87290afe145c2a285390e3a1d141d68603024e10fa164ca5f0c56126419a833b093e27cc23082f108920b2443f408d8cb202320eac0f314be000420481d5034e28fa027c0d7031603cc02785130bbe) (q (ReplayFast.packedGroup 6 0x126419a833b093e2814230844900e6294417b8725059a0eec5468869047a2b7411488b480e72aa402081fb00b6222403983bb00622a320d5c00103ca28aa0b5c0011456009432d865702fe036414b8d2315d104460188cd480830444567804102d62544536800114562aa428a81e7003a0f0c69488ed05fa393a088c04102220694575411194da180c020816b0002197432d832d0676180415c88e311ba0b1c528854f0a162aa4292898e80832aa40d5816b14da0004515865d067e196c196833b00822b3c2a7850b0a46149429086bb15d2263c56e823d053608a4455404194da05ac4a885b70a760004515851502d625441e1804114da079c00e8d29025a049c3a587491576276463f8cd9018e05fc29c82970882044423b816501d106ae1618a6d000228ac0b5895103ce007419a86590676294417782ed155235dc3768c7f1cde04b45748abb0b66114c0bf8ba70a2a2b3a020ca6d000228ac0b5895103ce007419a86590676010416181ab037e2944176810d155235dc3768c7f1cde2ba45d385b31a7e2b3a0dfc04114da0004515816b12a2079c00e865d0cb606cc0df8aa90a16094456783c31de509465368001145605ac4a881e7065a0cec29185250d762ba44c7829b10f106ae19a833b05de0184178404194da05ac4a8804100c216da020caa914a215240208aeb14da0004515816b12a2079c00e865b0cb204b455d855d15d239bc370870f035636ac502805d08a626ac32882510aa22b922aec6570cb23192020ca51008229b40008a2b02d625440f3801d058e33fc3768c7f1cde2ba4554855d1b3516de0908a048abb358c4c7416b94da0004515833f09320cd419d849f03c205ac02b805b00b226ac12f8a51155228141768249058a16dc57584610892231a0b5ca6d02d6157430185f1000228ac0f0832d0676180415c860503fe21ea302c65b066a196419d82ef05da15343a346018cb6195c3004603800228ac32d8657052e0a6c6aa8ae88be315740008a2b14da078432d86570be21806291861e8be306945758a6d00020cb419d82b910f607fc52882c711b916ce0008a2b0cae0a5c14d85b915d115765678aa90a7629b40008a2b0a2a07842d98c7f0e96157467485e7151a21a456e45b3800228ac66786cf13b105ae0b58a510cb6126432c849f0b66336c22b45b395762aa42d985f102e22bac2fcc44311fd17c655d8a6d024a28122d9c65d0cb60efc1dc8acf151a153c292850a82d72aec0008a2b14da07842d98a05155238dc0b586ed18fe17c22d9ca6d157616cc37887210dda31fc0008a2b03c22aa467e85f1800228ac1df83b9159e2a3465e88691302346c56e45b78002196c32c887314c228e22d9c0011456078455485491aee06ac40a82c3048e1dac4d54595866a0cec31582ef19ad078e0e580011456078c0e68951165629420a2c0db028901f6120823d00fa31aa2c7c21909f20e0c1a086f7000601742c48565810e08f20a0c38304320a2461f80bb02820cac6a2801519e635fa2afc38119d5156e19b8329056d155e43d8303110d021e07e80868a6718146eb451985f21dfa16cc34305b1145e27184ec85ab0a1416a44b786f612da289c3091935143e26588a28a030ddc61d43f987020fe227ec37d18a110de50a843703e22eda276c68d1975139e1a78ae2896f0c2472e445f872e084a228cba503c207940e68bc2887f0124371441d867e107221bc1e3039a0794591424586aa0912211c3731165108670d86e10329107e3468332883b000411e40df81be28321fdc001067e0cb411e43f986b22aba1eac12716f50f261a484b681ef11a407b8e7887631a441c843ad85a626fa1d3ce810e710e7e1c78a3c87371aa4571432593960e6216ec3630b4619b216cc30307210abe0758150855b1a542d18ec08507168c464427f86ca0542122c3091c81080e233885e83e70d2450841eb85120c241bd82ec83bf1d640eecc5b090107661bb85c283ab0dbc2a041a78002287c55f8ad3109e25da0cdc4d508b1065e1be8ce082fb14640be4195845202b20c5c229103906061c3898c81e71d7c30c40e78f660f041e583c717dd039626d84a681af0ee41df8b32818b0f1459c40b1995a04c2053c4ed0d8d0236380875881171ce4354871080ef0dbc1c8404f85b237fa022c0e71b1d010e28a855e807b0d442c784ad0cc9008e1158244803f12f42ca4001800200f42998c8c803737844f1400583b207bc5174001803e001400d8a950002149c49a83dd018a010c54e401b800a007c5388a95003639346be80448037007c00083350676296447e854d0a9e2a9451b82ef03b6006a002c01f14e2001400f8001126a02c454884351382096c2198aa0800b008c00f8a9d000a01dc6be804f154210cc5484077803e2a740328559014e000452c81f300ee0f841ea888c80ef2a74027c3d50d622aa2002c5e70009010e01785bb0002128c24c89c3081d008e00285bb0a1e007c0538a710d6625ac0118ddd0e92010c49a804f00022fb4550843913820abc70f404f94b204844f581df154210e41cd4043803e29c4002850f014e000402188bb1522013c21a825b1381013e5388aa1087236e44e0404380ae016c4d14023803e0014053850f14e21acc4b5800103b207c451b8d6b1269001600f800114e22a640f5852d12d6008c0468a95000a) (ReplayFast.packedGroup 6 0x3784476844306e60b52021c00106760cb406c82b900e6010c5318ad70536238a021c00106760cb406c82b900a6145400280fb003601cc0bd81a502ee14ec694803b0e961d2463f8cd91a363784021896513c6031c6f24043853604b44ff8043129105ee000833b065a036415c80730452107445540fb803601cc02980d90002128c24c8491093e285c52d851503d22a44694874b18fe333c4e28e7d156e06ac737817b004217a431b80fa803701cc02980d9003629d40008a1714b607a428a865b0cae2a444568d29052e06ac3a58c7f015a189c29480fb84522ac200dc073000a014c06c80fb0a2a006c52a8a7103d214ec694874b0e9231fc66c8ccf1bc204b44de89e7126200b4021c06100dd006e0218a5903ca14ec28a82d11a5210d4496874b0e9226e40df8cd90035010e28a865b0932196424f81e90866073402182d11542078401485150cb6195c63f80ad02fe0a5c313852904522a62021c657126a252402188ac839b07a428a865b0932196424f81cd03a607863a589b719b62a920e9c435138206fc09289ea839b016c0f484350866195c45682970d9e16e44e941bf818e00b410b40fb8002128c24c8491093e283c6db8001141607bc1688435124a37144d8407380a60ecc01180d900a6001446a81cd0c2600042888073142e07a40d58559152214ec2cb8c3301f631fc3a5876081f72a442ac85970002285c07d817a80e723540e6861300020cec19682b90a220f2c1df8a13037e24d40f48869153201cc54e85370eca1d2c63f822902f501ce0008a130be601cc11485e7115d073646a81d303c207341df81e703c634241d941e7877e197432d83b315422a742978cf483c707341df80010a6e0ecc5508a131cfa07a44e08765190a333a0e6c1d303c22adc1d98001142e07a428a865d0cb614bc73e8cf50a1627146198ab50a6a333c2f087ce800b014c0e6800503a6078649c83bf1269074e1e583c31521001606c8053000a156400081cd041e223a0e6c0d90002014c2ac8e10837f06ac1df81a48357296c14d8ab6834b2a8414d8a58833b00ec6bd41898cba195c29085ae82f30bfc3194177800205dc5058a23053a26c20bbccdf05360a7c4dc405380a6008c32b86590bf611f206fc001144e0a644eb405381b20004196833b00a6037c105805b02ee05e415b8dad1392000450d833f09460cb424c8491093e25cc11d8c79044e036c420417980a6000406f8dc5041505de029800101be082c02d8a1b14be0a6436789c881bf01d4029c0011436297c0f0832d0676084c02982b9158e0a6c43c80df0002286c03988650452089c0bb40538002286c49e801d0426297c0f08a9500a601240c4817914f2147c09388bd139225cc0ce8acb1ad20b220cecc7311e106260008a1b14be078419f8335147e16545658a030aa20624561405380a6037a0bcc0010cb60cb432b833b1cfa14bc15b862082ef25cc31b8abe81b30364011416b805a054207dc001142e08a461983b281b30e5c27b864e80a7196c32b8da6808300040298041143d014e114822712ed0066125801900a501ce000833f065a08ec31b841c80870a5c2dc404184562572011c02300822aec0f189d901b210d4546404180862b3c0208023000228ac0e68a5100e611ea06cc0230396010c5678001145603640bb854f039a294206cc043159e008c0e5852503c627640008a2b0cba196c55d850b0a9e29440e8895100620bd408f8a04804705ac0218acf1552010424c849f03a6008c2a6819d034a06ac52882df0a92116406c817701f5008e0e9816b00862b3c55480410932127c5758545037e01cc22b8a5101b2008c07dc2c1131d008e02a81770a962b9407d8cbd15ba008c4c040d9955201540b58043159e01040008a2b040e25444c7801d0a4a35cc70689d91302089c06c871b0dc103660008a2b0cb6195c06c817915d20a5c31041bf83a605ac44b8043159e2aa4020820712a20f040df41d380862b3c554844103562bac22181bf88f62aea0d5c65b0cb21534323416b80862b3c020816b14a207f4447416b9552010c567865d0cb605ac572854b0a16000451585250a422a342108adc831309840c4416b9c922aa2039c499093e32940ce846080872aa40008a2b0a2a010c55d83bf00e62bac22181ab1ab101ce020819d14a22aa40398ae500862aec1df8001145614544ea40739552010c55d865b0932196424f807314a2336c554804315760efc24c849f15d6115c2fc4073877e0004515851503a601540398aeb136e354c6b24073800228ac0e983bf0aa2280a021caa90a76000451585150ab2010432d8659035601cc0ce8a51008625440b583bb151a21a456e85e7037e311c16187511aed06fe0008a2b15ba08a419f832d047a294419a8ae504c217f412588a682d70104039819d14a206ac0008a2b0a2a2aa4501855113aa2b92021c04100e6067452881ab155214ec0008a2b003a0f0c50184ff0aa22b9415880011456197432b871d0e4231fc3a78ca1008608942ef85e10b622b72039caa900e625441e18001145606ac28a89a11a510446294861e80e72bac0d5804100e632545548a5100b206ac0008a2b022205ac5468dad1302398c605416b80b20004515851519ba2ba428e86eb0e96031c63f816b13b1044655483bb02222a32039caeb15520004515833f065a))) (q (q (ReplayFast.packedGroup 6 0x133e1f68a9689730c3c191404392b6010a1a6c34d04f906060d6818084af06b41868181830202ac12b40318306310c0a58030864f166419342ad898a0ab225ac4c118720f942d684a70c0e276c2978c8d001a10c2165c3571c560c2449f819112f1033606682ca89671a3456444b18d122b22165c061022904e61bc865502721b7c35b82cb0e05126e0b4869a874f0e9c3ad4499868e2842249c643096d1216184800e88fb34dc08044778c8603f221ac4df086911ce21689828887137476f816086cb111c2b9408f86ca110c373808f0461111e291852105b5110e01d8e7d1d3e0b6a047c08f05b5070e26281c2886b1a0c34385cb0d4910ce216810301c237e2210c4a508a6301a14ec4df00e5070e26f829c806f0d942628037046200ec0e183ab0a560b6a20ec68b18c5102634b833283f712e40fd4177871605da1fac3491df50f4e2c686c687a30d5467c43cf829638d407543b3816a0582193c219064e0a3c11e83d318890a1636f86b705090ec62d186891d5d009623787fd004a1ddc24283a58e0e014a1aec2fd05fe237a0e7c1cf19fd0116019804483bb1c4423781dc80e70e041ac84c100e5076e2238443172507460ed8b2903a22ea20edc1cf03b62c5a124cb93172e110c5ca41a38b0234f2026c249009a068a0f2c1e5191607940bf42e985d219ba00cc54300310b4e169849286a703ac118434b81e2306a13fc38b04fd0b9e17382e10681019e1478ec2803b007435e806685b70d9442a42d7801a002408a40d385b60b5c069432d9706046c59440df8002037a0a2c4b50289036609e88d081af0f0406b4047808e0362192c3571a9103f61c580fc8027003400942f786f6144a17ac59f12650b7e0008a2a85ab0d7461a42d1929e2902166c38b15250b264888472858f0ce44c342c18a423822158c13b150d0aa629083ce854f0e1c55342a189b60734341429f89b60a761ac838100e71a3403984ec84b730e42d6809d12d2096c11f429b876213a20bbc68b02ed0a6632b8df6851b0e2c1a042858e7e2162141c363050509fe26b868484a316f433e4041861601020b8c34702e108de5a58b9f02362e1a029c46f00a508c6262827e8457093c1258b6684530a1415041fb869636ca0f7c6a318bd079e1c1821904ca04ec1b08341051e0a440cf81418122025c00a40ff830a082207ec5cd0d0d01060d68c9a804716443e887d70b1a1f6a007c00f0656008c1be80bb04320d5419c8d4507fe0e6402082bb056e060c5e680fd159a05041e88c2f0bb634642dd813b0936128409e80ff03ce22820f4c49b0942115c27a84fa83cf346409e88530b76126c250867d06a603c423081e90ac6079c44141e99132079e30d8cd081ff20f441a88370cfa03fc07884611071044613289e504bd003e088804106fa0d541cc81e7001e08e44f8400f86fa0d540f38111004630fc61e821909de119c1548673006a30e4262800e83cf04441be8023187a08640f384ef032200d4146400f9a0a003c64941e78082044411c82bd0a520df410c835512b6187a088c023187e0df461e821906aa310c11d818f022225b405c8c92834f16b434d411186aa086411d837d0f5214b44ad8cd10ed2017c27e40418432008c1aa837d00820a9c195834080db035c597404186fa008c01980bb1aa1008e1aa833b0cae196c00082b90046044420e402386aa0df41cc84f706aa0cec00082b7067e195c32c837d0732010401182650be61a6a020c3550676000415b82b90cb6195c020802d0c3e1aec2948409042607ba020c37d06aa0cec00082b7000a0edc15c865b0932195c0fd801101c2031c0b6861f02c2143429786bb0a520104114825d034e01b448d83db03d2079a036c06d081221ba114c20b08a221ba0fdc3550676000415c865b0cae07ec30f4217816a09920fdc37d06aa0cec00082b9067e128c35d8529008207ec56680150172020a0fdc0010812084c43741ef808221ba0f4c46f0fa9079e4b78a750d662ad2007c00f001202820f1c2210b35078625883f483a7176c3b4407380e61a0a009c01300222fe20e6c63f0c72142a0dfc3e506ca16b461c809d08221b9c62b41ab8b5a24ba0d4c4cb09521ad43fe41a586de0b620cfc21904be31140d4823a82f7086404880b91d7505de26b84bd0d0601cc34241718daa2b8a07dc5d50ba2142a06fc231046e0d0206cc1d71a9d01ce2a88cbf18bd014e25484e8808719347158646806f00dc04783ab0a5e19ca018c3550649008e0198d24800b008c6b08004804b12cc395401b80620e92002c02500360014029855901b2072c204805b1b99009600280fb004a127c2518001093212446db804300e6037c315845711fd037e00280fb004a127c2518001093212446db804300a601cc32e865b144e1554285850d1ab1010e000844108861114513817113b9009606c8053000a006c03980010cba196c19684990cb20cec24f8515008614bc73e850b056e14d42aa856108ae1d2c63f80df10f22394470817f036a009446d863513ad037e029851501b20014039865b0cba006c021852f0a1639f42aa80fb01be05dc2218d5882ef296414c89c081bf037c535404380a6145406c800501f6006c039819f0002197432d832d0932196419d849f0572010c295850b0a6a15542b084570e9223fc447890911c6336426781b5034a) (ReplayFast.packedGroup 6 0x37419080bd08de071401d84bb085a05020e2c1bf038900ee06e845d0c860d8427284bb091a10b40a8803b076e10920aac241047e00e4680401789ca05cc06e801708a6139432c813b071a250c21a84c50806113a071c05d18dd005e00b83b702aa031c23780dd09ca08d43218173007708941c68971041e2824071802d007200ec189822917822ea45e98bd71652074421f4235802e055406380dd09ca05cc696842b071a083c4a1843501c603ec2238602802f055423780dd1c02031c2728173071a25c4085820f1412005c071803900760c4c1148bc117a62f5c594854903a23bd20aac0dd09ca0c64262815508321a9411a8453126d08d606e84e5063212340aa8d2d0c860edc262846f028608943528623180e0cd46f48c9f029e1dac2198bcb071a083c5af8b7119fa005c03c82350e3905562728319091e25a425480f101ba136c18e85cb081e02ac0aa815b0f590c76272842486330d842488150859f18e431f852f047d0aae0e6852f05b614c411f42838b3a3a4c16d420f899e2a0a0e2c4e50d4a12941c684db0cb204ec261809d12d2071410783e51965007666c801c838b10cc04c85fd15050376418846f09ca05cc40784a90d9a1d0435c81d50c56139406e856305563b6414182cf100216d408585b3017a0c640e242cf86de0d741c883430fed0aae40784a90d9a1d0435c87370dfe07541b785c309ca037421982cf100216d41c28983017a025c15542cf8b7618ac1b784e505fe0e4418e89270fd609bc2de824b09da1f0441482cf08fe168c07882fb1be913b62de84191051122e0f9880483231ff43d040dd81ba06442728e8b091616d40b9448b88de20c426584e90e821ae44078473905e07cc400418f905e185c3fb40dd81ba0d840c7848a81bb171c23980dd091512462f981728917139434f84a908de009419a81730216124422e447381ba0d840c7c473031d0eae27f854d07560f82239c09701561394254846f091605cc22e8433016a18020c7c4e502e613740ad843308b212340a880e31305037605584e508c612a406e80970916063c0b984a909ba13b4239846089db009423184918c560754407448b81e217cc36d87ac831f139406e809709210376254836109ca063c276815102e61234245815b004a16dc40884010fe500963fd80dd004906a641781a90fed13b627281730c321b942764025906600943fd44ed89ca05cc26e8619031e0644254846306c213b431584610c0a00e420c84a9047e162424087390ef617e4712882e8bf3204c40688110fe62024265834c831f0644254846306c213942fc815102e61234245815b086611840c786018c5613b22fcc0e101c613944c181728b3f0cdc48944ed906207541fb87e2832306fc272819102e511b62d5859f0a150d9e2fc8014866b0c4c5f1822986ba20020c8c969032218542da84e508220274261813b095211b41148335018e17f401c84ed0c010cd626e816106ce170c2dd8a76845308a441941918c2a16d426e8969013a130c1b0813b0132038425485fd02c20cd41b3819107ca104453b84a708da0ea42dd89db0b86162440988330dea201230ac1bf09ca18540b9461f8c7a142a30ac41109ca25a430c8615013a130c09d869f08fe083a30cc15b02e518564b484e502e602640708982848716b461c86e9048512460b9843313050ece144864512a9063e1b08151092208c409d8265076616c461f818f0c2a08fa0c8c331032208ea1e6c3db079a00fa30ac0ed1d0918460848edf1a02020a155c13b0462038c2b18d0105560a622f9c0910be50bee17d89828c0b123421682ae8c07326401683e087670e241d9443797c62e640918b2c88030374012420f841e0bee21684ba841f137430183e5130632640168039080210442d5859f000a11745ee860b0a9a19142aa831305f610dc1078e6917c5180e1f28411000a129c215842d193210042d5859f0a1629dc2a8845c8c030f9426e810302b603ac64c8411005a100400285ab089e129c53b8bdd085616ec66888cd095222ca276c4ed0d4117f6084815b1dbe17e66808dd28be7025c76f45b1843216c22f8c02d046117a60758015012208c22d9c4c50cae137409d85b3085a101620284a68bc310ac30845b789761184231862b03a916ce2b18e931db213141b089830b66168c35180ee8b67158c26e815b1306168c3518eaf0b52189421584608b47168c04b8185047d16c61b08a20850708641c4813b0ac60a0c14c8e8902061b922cdc4950975165e2158d2c8b2b3aec00a428386c204ec10c838306e20a0c35187671d5e16462d486248507168c14182db0a6218922b1c76705b6168c3514303860611bc14d45619a020d0217ec23b047e14846124229900a1fec17e8228899f260c0848edf1a02133a2aec30f16c115662ad8e7b057914ee0c18c43047e199c4bc453987260c3c74d453780220024075411b82362e1229ac13b04320f3c0648298819b033412f452f8b521674285451f8616060c144851f0b0d14ae09e830b03060a24715851f8ab625d452b896285c70b8c3068cec8a3b1a3c76245158cb20f9465584df1c32129a289c4ad09d6316475643718cb632720abc37101ea036c0ab44ef89e62d2a145c4f709e62fd2132c21906c20e2409e85a112b62af42e28265042e038405d828b093e39aa276c09d13f1)) (q (ReplayFast.packedGroup 6 0x79e0cb81b903cd00d610c83570069053e0cb8eb5029d069e2d281a6881b16242bb4291872e003c27d816d0522106434d837d04320d5c32b8299098a14d411880970cba0c9e26c837d04320d5c24784a70c6602fc20689af064e13f2319c4d90ed2065c2ec8e3b1b3e1182148c17b072e003c1be821906ae00141a086770d36173c3b484fd017e0a4423f8632864f1f9c33c4291852206ec1934677801e19da33ccc71164e118233bc35706fa086400283410a6a11fc11880970c66197614789af028206e40cb463389b212442478e4308b118be32182f681cb19640724611891a29ec6ae8d2c8c0f14bc12046059c72040c22183ed0c21180e2908d708b23136c503457b8a0615ea2b1c5b51432110a29dc7810392154c6fa445189b23b742128d5d14ed0ece0c28a488757123c25d435380de0bb4541842d07b612ea176c185005608ec11f8337134a0bb434d81b50b52125a18cc05700de0614015823f05820c6451a8edc8633180c6278edc85f7197476e42a99c8e14cc68a8cc90a0e310c72240bd8856192202ec4fb072a0d5c15482fb02da06fc02e80bd0d350bee17d806705510bee15484fb072a0d5c23f82fb018605b402e835285f7042c18c869b0b5a36a417d42a988220aa2172c53b055311fc33b40bd8186190c3178def05e5017672380c300ba291468a8a6506e214b411d8c4301be17a41728de30d35019e27d810b02c613741ca80bd00fa2a0c21680670976118407486b10c7a0c8c15483b280fb042c26e839506ae00340c2845f041215a42b6849700fa0dc429789e5140e1a6a01fc3ab0d6213647238563007e345402f8607041215a42b6822f08a20d0471e8460807f181411884610d360ed431f82110ada00fa1d5c4bb08ba0ed41d582110c66082229dc76b0a7500fe34d85a3030611442308e3d007d14ee26e8597072a2a0c21684bb08c20ed41ec821086a711fc33b81631c8e0c6434d85910a760d4a2c8cd150b22017c322828c8cef1dac22e865d876a08442a6828c8cb7190c34d464f805600240c28c75047e392c2d1464d80120614299845f0a9e082230fca6f051917e600580ff1a6113b62d68da9187216d41ca809502da25a429d8283047e3b6427681870c3d165e00481850c6d125e19b821d0c3e0bc20d9c5b502da13ec1ab84d9092e1ac41ec845f04220c8c0c28187036a06cc17381050c0a18bc230869b0c7a0a0c28544978b6a05b427d83950bf215a42b685970d36195c24b821d07a20a0a24bc5dd0a163b2c31e84968b2f136450386430b2e03ea2fcc5f908bd191e1ab80610392141c76c85530ac229ec63880df0ce5189e26c8c7500c206dc22884611aba07341f58eca8107136427d839506ae1a6c32c8c750416060c0c38083045e0d043138c70810713641ab80830346181410e81cd08ad18de22f82090ad20722319c56d03061142310c163089a08c22acc45d0976357424a40ff81fe110a1a3c1830ab107a626d839506ae117c1088323030e31d41a381b703d2188204dc41108fd025604d809481ff282407f462f89b6190c23084b70c09025604a809d0b65189e728848f08ad020e1ca83570b6605b410d808309ba310c2518e51092d04162da816d0282052c08280668a6707241464071847e19cc0c380710a6618922c0c2c10b0216bc34685dc851b08441468208870b08041c2823e8bc3061c106455f86ae08fc11d85ab066e0d1c2f080fb0abd02862168d01091d01fe26380a11a0601fa311cb89097508f665c816c806b315401a823c8c431144230461993d20902250c4a108a1185e5f98b2d168a2f8a08dc11b173118567168d5e8c0f017c02b82108c070614105460184320d5c7418c548bff1f9c28545fd9ca608ea2b0c35706fe38e408182950ac117e6208876d07c117ce0ad816c8b970e5c00b45c79c7a3a1a2dbc16d072a2dca09fc13f18f916ce0b683950885168e615823e8b3b060c4bc8c4283831dd474a81c11be628720ebcb4b03ae2f2a0d1c52d0482068c2d745919a2a017422e41f9847614b40fc45639c8e030c0754531959a36ba296c2410a5a08ea276c0eb07623682267cd5b0bba11b40a644919a5a123e24f8dd9068111de00a8141010511462158dd9138e142a173c1051a020b9a227c56b1be1113629b8c6e888f02a4252863901f5022e0458052887f136c7624403838a26ba1d8c10d020a053a1c2c02b1a150d9e1ad8922868f19fc1a3435d89822c721a3c2f503990cd626d84768633190c22e42cf93be08fa155c363091a10ac337859118bd0a362938570806b00d468242358dfa1e52107c7990ff636d441941d186920d1c3cb41c5827e31820c9c6250c0e115a00bc0171479053e1b380950029053610e824081bb196410c828c802f13940b9801701ba0ec41c683ad016f20bc20087f6802f139400b8172807f271c0e6403b823a2f8a00bc0dd002e071431f8639064202f426d8361027600ec0a5814f02823b0c70a833707d600fc0e6852f05b614c411e403b81ba005c0e2863f0c720c8405b80bd0076121c01f8283055500fe06e84e5002e0e343528db1015100ee06e84e5002e00ec0e28643064202f44b88781089a18e426d8659027600fc0a68039094e103416785fe807f139423f82310d4a02a407d8193074200fc1ef806b062e11443e041c5871a36c44a1403b802e) (ReplayFast.packedGroup 6 0x17740e2860880bb139400b803109b20d5c1c086830d0a18fc2e88e5f016d015e017831d0666005c27280b700630d5c018855c808b05040a58ec2807f1eac3cf85010f6100be0178411007d00be017803f002e13940228057018637f4186805c80af0d5c1bd830d02b6017402b82ed00dd01160178045002e13941cb876b06310116002802f007e005c1ab84e5072e0e54326804500be0ed42998eed0a9e0aa425c84dd02b602842304045872a0e5c0228209051a1a6c0c18ed9187100be01f8411007e005c272802f00e20c340da808309da1a6a041c5b509f602540b683e509860394215846d059d01c6017803f00e228c4620407180e200bc01f801709ca31041ab8553012a133a038c017072a172c017803f09ca136c4a98c7503d206dc2b880950c0500be01f801706ae1394017837b061a16d40418151012a05b43228643099e130c0d3869b05ea2c740384083841208440c38185189e0ec4179406790561ebc75f8832808b136c022402f89b2172c01f801706ae13940438083005e060c0338a770aa23354230848d085a025415785b680cf139400b803f0b96019c1f28357012a133c7654067810e020c0178c7700cd020e26c820b010639d461c869b1cea02542af408789b2084414680838a9629da022c61f042100fe00b835709ca011401f837b061a020c18e80bd036a017c1298a651a2a17fc043852d06e2279429785910d3502f672380c3017a015c6788d150a5a310c0b680ff0bd21a6a05ec14d041208440c381830ad203fc285869b017a0a0c56f4083802e0d5c01f830d06f61394041831d00d601a427d8105034606d40fb823b047e0cdc19f82e7092e0bc42d4865a83470d5c186837b00d20414035814d0366061c0d1864505de382c1478594834713640a680bd0a1608740d141b3841608fc17e85690a5d054670582f3076633520a6c63d1bad03fe26c8a070c7603ea041c017007e1394041831c817b02f431e850b0a5e053205ecdd71c16181a041c30d036500fe022801706ae020c723803f00be094c5328d150bfe07240438c430a0e0a541ca80de807f0114041801706ae00fc02b8cf11a2a17fc0438c43063a2e241ed8395075500fe02280830b96005c27282090422060c18e856907b22e2401f862308ba0e0405e403f9712030c1ab84fb007e05b2041c5cb008a03fc0418a3103ee07fc51a8b8f09fe05440e2c4d907b621da0a8c05b002e0d5c272806f005600b40b682310b45020e07f831d0b96011400b84e500d201ac1ab839509f605b404183db07ba082c0008183014234b425d86211c860d0411782310d35020e034806b0d1a0f6c1ee80830ab103fe18e84d90b96011400b835709ca0e542cb80ff09f605b469581510ab214ec1ec8011036e117c25c80eb030e189c250869b08c2171c11841518b2e0e5426c806112a618dc34d81830c8d03fe00b85cb063a165c1ca804506ae139410482110002061c0c1856909420f6427d816d0c2215646968d171c863a1c0a8407d8d1a02da033c70908a1011600b835709ca0dfc02280ff061a042c03e806700ae0d4a033c01701fe0c3402284e500ce109203ec0ff0216005c186804506fe04f41ab84e500120bb403e842481ff011400b837f09ba04f41ab84e50b96058c0ad80ff1a0a0a8c15f8241047614b4621848f0002037c0e28669080907162d785090b060a5426381c4857f015c03783371a0210b47618461097603a41da83df13650a8e2728017008a172c17240ff81fe01ac18c40ff8b2e0bea03fc1850d3628243278208808b005c27280ff09ba058c2da8397054616cc1bf8161020604f41ab807f0d1a0a6430283ed1d96356c022834705290a8e1ab83b3057d01fe1bf84dd02c2058c1cb85b5027a0d5c34d865906820a8c2d9860507da3b2c2ea858108ce123c03f42a3876617e207fc01706fe13740b0810902060e5c2da835709ca087468080ff0d1a0a8a15fc5970c990a8e0c282bf1bd2072455582a30a9e117a15fc185041201ac21240ff89ba058408181091a02086c2da869b0c9e03fa151c49508ae0f6c3a940bb864a0df410c83570b4217841518abd0b8a32241ff80bb083200120fcc7690b920df410c835703e2067c2cc831503eb0fec4a341f186e2256c18a41978d5a08640fa81af191223240a087e70b3106264b4809d03f1053e6ef814f018205b44b4809d1912000409f89ae829f0c3c1ab82191bbe31341be8769032e053c2a981f50fce1694285404984322b34024404f86ae08642bb837d0682013c31984fd0a5a3342024c2190a6217f200ec3fb031225445678aa905be07c4024801d075d03b605f80b9064a0df410c85e105462af407682be8c6705b404b814110ce0a3c18a432784320df40608657098a0c9c14c46258cae3abc26286328c4301a41ed8c6f097500c61878adb0061182675785a90ece0d5c6c48ebd0cee0f643128d850c1237d4310823304720d041c982128cef3abc1ab859b1a5a19dc6f48e431cbe037c2b48393042119de2cd8d2d1bd2397c2b4820c8cbb02f422e463385d214ba2ffccc91a2a08ea1c2c05706ae29940b183848bc30fec1ab894707310a861c082a08b4b08744c44447888e28242f0420186ae0804035823b066218140b6457786f60dc229ac219189a377c0d885ff135d067e1be83570ed2065c0cf81b90209)))) (q (q (q (ReplayFast.packedGroup 6 0x1cdc36f8cc311e5023626d851c810b03d4401405d898a0a7a018c81f029a023400b803100ba02143f6414d811a005c454408d80ba00c4046801701fe0214085c26d1055021628984cd0f5a058c04240ff802e1f62076c82b1d5a1f5a052c8d71d5a22a2044c4810e721aa4044408d814a0174018808c814b11bc02e8b0b002e00c438987d90ca620ba046c163002e0212044c7590ca61e5a042c7d9105e02343ca4079870218bc1848e5d0baa2662018c46f00ba00c434a80ff095603b403c81631d5e139423f80370bda17dc60f8c17049e09345b88ed509a232dc3d2407981fe139423f805d00f203fc01880ed002e029434a84ab09ca2d7c04483f706ee170c31585bb010a17cc76e40ed89021ce439487050e6e0174018869501fe01e427280ed02c61d9c3098eaf0b1211fc01b8bf5021604140f088d281db0174018869501fe139400b80ed014a11fc5af410b873a217207fc419006100fe0828736806300c425580ff099613ac39b810500f200fa082c6b70dbe13644038d1d0e4e12741a54031895603fc26584eb0e721aa400b805d02c600c400b805d02c612ac07f84cb09d61ce435485010f261d643eb40ff80f21fbc03c8017015d00c6018878881df1e643ee846f03bd03b6399878881131e6404487dc815f1f74136882c80f3017403c8b0b063901e603c805d053e1314714407980ba0a7c26289671412005c052846f076e136c34683810d0632ec2058db108a6054c220842117962d7c5b880550e6201e438f8d33015d030e1b08188817b340423b40bb86c2147a05bc35b0a5502c61ad859e81430dec1e8409585c238ea048c0171049021e10c84f880830e0c020408589b221da03ec389042d017602e87ea80bf1c34383846f0901017640780171ced013e0408586809302140a240318eb21f1a017c9910461007667b8572803300ac2f84017802e0064017835706fa0e6410c84e5003a01246c480308093139400b801906ae0df40178399003a08641ab8049031208f2024c37d04320d5c0a74031831218540b6401d802e006401784e506ae0df41cc801d0062362427d81f9144a02e405f8419000a013a018c019005e007400b84e509f60d5c1be83990432173c51284fd02da065c1f4850701760c5200ec017003200bc272803109f60df41ab821906e2067c1cc8d890092110471680b9017e013c00283b7003900c600b8019005e139427d835706fa0e6401880c102da017415880ec80bb005c00c802f09ca03040b680ab18c613ec1ab837d0732086418a85b1064e26bc74588310fce1eb436b8379164e3b542318490806300bc00c8c63002e139427d835706fa08643b485d900ba17844ad852f00610176017801918c6005c1ab821906fa139427d87690bb201740b6862500633a2c018883080bb005c1ab8019005e0df41cc8c6305f2058c37284a901e220c42378007099602c427440318032005c3b485bb08462002001c003081a0caa017c01700320864018800f06120c3c6b38cb90952017c0174031802e0064272803100ba0a4202fc5750f5901762378031002e00640b18e2d124e12a441885bb0902108c39c87f11b921e32018c07d002d009653f880480330244043801709ca0094018824508de006425487eb005e1eb402e81c11daa170c055822a8033005c00c809106fe13940128031048a017c23787c10832025202ec37300b9025623f807503ad009604380170032139405b816d055a11bc2548713004a028427487370e721dec1428094816f13940488087002e006426e816308de02dc155841908fe02f40858458817b139400b80190122058c2378087016e0b7420c847f055613746c28456816f06a4107405f8eea017a048c091003202dc20c8074816f02dc0af8018805f00bc3d840a18fda10043ef409583221eba048c095002e006434a835709ca0e5c0b680b7012217d44fe814b06cd02460c1816d0646082c02d85ff012232445c78289020a0adc621821b132102460c183230142082c02d8bf90122167205bc019002e1a5405b4095803213945dc80170d2a0e5c05b818302be025402d841900de0286016855b1565025600b869502c602dc0af8397012a113c2fa8567059210ac4fe83670056331c25d4095872e082c0c180b6810f005c5858018810720a4417834d0fed01c63ff8a7f0f55006600c882904e21faa02fc5b51536158a00cc0190f8101761bb87e080af16f40ec402f900a11bc53f401980be139400b802f00ba00c402b80e9000e02dc199831d076e0aac26c83571b121dac25d8461076a293c6c2866d07b60f64106823916fe2e2c584801916b1017e2728017005e0d5c02e8b610062015c0b680b70702136434285d10d06073431c863f06ae362420f852f070a19b4291844680bb015c00b8357005e36240b18b8909ca00c426c80b705560a0c262876708c23b640774057802e0d5c01784e500ba2d841c9805d002e1394017816d09b20584081835709f6015c0188b6100be362407480b70cae0aac0388ecb14f60fb462f866f088614e40c28d8504660f34696407189b20584081810906ae356c2b08e57030a01ac4e38cb50bb9017e20884d906ae362432c83810d061a142e882a102da15b472884470436368c100405d805e017400b802f02761394018805706ae362405b865705560a0c3b38ed91b26) (ReplayFast.packedGroup 6 0x4c02f846909922c2c25584e90e721dec044878700ee1f6a035c0130042007401584e500be11a4035868d08f201c40898119173d01c6346824480d712ac23484c909d21ce43bd895700260d5458584ab08d2132427487390ef61cdc36f80f70636008c07681550cca05243ed830900d609dc3e1406b870206046a4402181fe203c009802b104a070c2648b0b0105007606c806b101e004c015801d02c612ac4128469099213a439b86df00420e8c007830f1acd008601f87ac803b004c71489710056004c5858e29027a2094234838106b60a5c2728a09003a1a3428b8a9f0aba12942a88aa301f62b14021831d08f21a0430680df04660edc5e58c1716be30845da85110a7a00840f2401d8056004c5858e290956209423484c909d21cec36987390ef61cdc37f835b09ca03bc07c801d0aba12940b7862b060201c4143401d904a03bc07c8a0909c60e041ad801d061e060c03f8d0b04160b0453785af0b0214144a1401d89c60e040b78301026204cc06a8065072e27b4537801c82df1f0c3df83d30f0903be3c6880307a61ffa038c1a10fd501ae40780d9002601ac02f80ef030e058c23484ab139e05bc0384187827608641ab83810d1a0fe418a85d70c4905be25584c908d213a439c877b02921e846e087ae829311a426484ab01ee29fc18d827d100503be00989711c5101ae015806b104a12ac0b1814881b3004c32c84e501de0a240c38485187e036409d816e830f03bc0098659095600ac0c3818d104a1f8c01f87a301761ee40c48271101906360c380ef002600ac0c684ab08d2132427487390e6e212c39486a901f90636144835b070e2124467818911f2077447d8e2f027a271c0c68271110a217c76d8641036a326a0c6c30b04e222120c4c3870759061e077835b00260c2402f8b0f030e06243098163038612ac23484c909d21ce43bd81550f5636ec3d74189870e19641ad828902760d0410d89c70612295c1658bf9096e018464d4187802603bc02f81870d1a2a7c153418786120d6c0098289095611a426484e90e722c3c3bd81870f121e5c3c9858d04e219844dd8784830f12ac23484c909d21ce439486a901fa1cda0aac4c9095603dc01f831b0fda09f43f440ef802612ac015815501fe203c32c81e7104a02ac264846909d21cdc36f886b01dd01ae009802b00d620920aac0ff101e12ac0b1802b104a05263d6803f0fd503fe00984ab00562094264846909d21ce4354806b0f1e218c3f9406b88d2139407f868d00d503fe25584c908d213a439c877b0d5203fc3c587f907a62c2c3fa40ff867a1e5207ec13708522b8c0a280db01f902361c78e30802720c40c3808d0956004c02f846903aa18d440084ab08d2075431587d904d609d43f580410f81004e04684ab0056004c412846903aa01f631a88008027004c0c3808d00562094255805d0cae01f409d8c3f0f5a1fac05d8c4880fb12ac23486cd0e721aa456a87948027132c04684ab005601f4009882508d2075431a880301fe1ffa009c08d030e12ac0158825073e20bc23486cd0e721dec0ea862b00ba0dbc2658189002501f60c3808d06de132c255802b104a11a40ea86cd0c6a1ce43bd807d10060d2433186650536184c2c482f904061eda03ec825095611a40ea86310c5a01742ef8149031a004c3d782650fd9004e14484690d9a1ce43bd836f0b8616ec0ea862b00ba0d6c26583490cc60a6c30982f9060e055442f80131a6e0ae411787b500fa1e6a0c6c4ab0d9a1ce43bd81d50c560dbc265882f0313091c144835b071e0d2433186650536184c2c482f902aa217c15c83fb045e161c61b414989561b3439c836f0996052441784ab0d9a1ce41b784cb06920a6c183818882930a24137882f0ef60d2433186650536184c2c482f910be05243c2415586b60d2433186650536184c2c482f91d42004c12081550662382c0308e5c83131dec11284ab06921994140858b0b261d1437c4187811a12ac015882508d21b343a086b9034a1fda0b5c289061625fc08086f682bf04fc075408d901e023441840fd887a0c7c244408d81fa0232084c6350e5d040e479850f0fc103f6015882509560174077c1630f59023602f84ab099611a427487390f2a1ca43548469095610a406d81450d4e0fc421e40358ed213f401a81bb0a5d01ae23c80e9000e2e1a02fc02b104901761bc80f6807f0dd407b403188de00fc240402b903e017401884e500be01ac02e802b006101ae26e86e51956176c0608ecb020604242298455084a0fac1f68015039a01ac3e6826680d70e84035856d07c101de1e987d68057137407e863f0c72173419a843f011a139437282d3018205d4189840f14f617ec1f583ed140233bc2858edf065231cc0c68213005605aa02fc0ef002e12ac0af80770fba20141a2836905fe017c1c84077899613ac3a086b90fb20d1403b816185fe2002077c0ef00ba058c40740ef802e1f6407784ab099613ac39c86a90eb21e520afc05d1c5a00c207fc34904f903d61878d4880bb1eb40af84e502e6133425584eb0e6e1b7c66184db002e00c428e80f501fe0e9c289816100ba259c3c641618716200c13b8cc504ae1f0a07ac7390ef603d44b380ec82bf057c0b087ac830b36e46874161807e20c20afc7130eb5054675688f4829f23a475688b0829b155c182862881eb)) (q (ReplayFast.packedGroup 6 0x212036c26900da039c06b80c48043222443e80211125012610c80c280170124005409d803e2c7203ccc93066e087c16a8486805700ac009403f80b6394c6498db90ab500ae20a802a806b0264433402b852e005c0608297002e01e401a809d007e318c015409d922e05aa015c013007e00ac220846f09ca11e43258c23052e005c03c80350dca057455d8b710396054c09e84c307ca129c067811500c2301c5e58545016501e603c8297002e1b9401a803f0056110414b801709ca11e4237801302c602640498e2702022d2c18b8be303da1f0201ac0351479024609e8be6806b0a5c00b80c100260a5c00b8389007e0d541cc813d006a08640fa85ab12b6044201ac0910056132423784a909d21ce4354877b006902460098297002e1b941aa813d0cae00fc260866f005611040ae8b50807f00fc00940838106178c2f28c12810730642f38c14805f00bc4b682d4807f0a5c00b84e5007e3434351403f852e005c372815b007d017e32c86570d3500fe14b80170dca017c14b80170056110401f830f06aa0a2449581ad09f2098c10f8e1d08f900fe0158441052e005c02f830f02c6003c1aa838905ae253c663809f007e343415d8d4b056e13944fa869a80bf0e5c14b80170dca00ac23784810e721ca414b8017001e110423784e508f20d541c4816300be0a240418107033206144be8d370f0a184c2548ac080bf0b5c0cc803f866e0332015c825015e017c0158824806b027427387d8805702940158163052e005c0548067012211bc240803f0e721aa43ec8277006900fe24087390d5212a401f883a8153029414b801709ca343434d40a5852e005c26e813d00f20216260865707ca310425385d90ba610ac03dc35d0b4e142a03cc2970182005a039c65d08b1019e1aa80f4807f036c41d8147069e21ba015c297002e1394412802b02ea0e242198099016a024c221402587aa2c4200bc0170fd60024012403d8cb2137c6e740258f5a12a401f4017904a01ec05287eb001202bc23784a9007a1394039802b09f6005c1ba84cd1daa13a473c873701e2104435b800500ce02a40588025042a0d4409c810280e711bc254802b0cae139427d803d06ea133473c8ed509d203c439b80a90d6e009475f8828807b005c01584e502da01e426d8073002e133404284ad08de13a439c877b016200f441440b194fe1f2a042c46f09520dd40428e7880f71fac004807b015f1054015407b802e1e74136886080f304ec1aa8381051201ec18484c30132124c3218591021a01e42e885d501ca1044215806f0a161aec48d40a98156028425b81eb0c7a310468f858519e90296718800980121faa046c63511b9013e3078294801300243fb40498236049c0908b7c80172c4c596811d1611002600580490012058c271801300e620bc04884650f29002e02480090016058c34682d3009e20ac13687da809f0b4c02787d88017012400482d302c60d5427180a9094a17440468309001600ac03987d90216013e0278794811b01240048355071a0e62027c34f10520234571400b8aa20e3409e800a806b20ac38887928013012401a801705a613940ba801309c60e3432c813d07ca00242618969086a129c0708e1880930124027880f02c61e5204bc4cb00a61cdc35b8096813b1e4c3cb803d0f0d025e287884c80f7128c1f340498026105404e807b08de025c412846f095e17ac39c86a900920d3c5684049813a11bc2f587390d52138409e86570fba012425a4097904a17ac39c86a90e2220ca03dc3e509c20fbc2578137027a19542658377012e029432f8657098211bc25385c307ee13a421385bf0b7a1ce471f86a90e5202bc31680db028a3b3421e807b0a3603cc1f140af81222302052c377099612bc41284690b8613a42de87390d521c44487409d802e02bc00b84af06ee025c23785c30b7a1f5a04bc4cb095e0d3c23784e907361ce2045c4cb01150236625803c809f013c3f5403585a604d2004c009098a0d7c32b813d0b5a30e4199809d12d2096c01a861b0c3a3b4407080b105660ad405d84e312aa090c5048a6f12963402027c013082a013a044c3a50e19020e18482890d7615cc2be854d05ed00d61af81ee803f199c21d4003803e1df4294869706b212f432b837d04320c94001829905d205a4152852f19a213f401a81b1052a00346e5860080ff116422e842b1a223302038c3630b52148c339406d84d2039c036402188d2132c1b986350042120c2a0404389520172010c6ef01f20422009c013103d0076139882a8027008400e838f002600ac03880431b0e01fc09a86e51956030413382eb0e7a0b44118407f802601c44b880431b0e007403bc7eb009f09cc4144043803a0e3c00984e50086013c3528c630269013e021801d071e004c038838d09ca10d4255802b104a11a426484e90e821ae439c877b05a6045c508814f05b20dac0528cef0dca0bac0a8804e808700740098071095600ac010882508d2132427487410d7225c402187ea80e3023400e406b86162a3a027c8c503e622da021c47306d60b6413787c1016e1fda010c39f0039002e02180810446253c19040098016002404b802e803b203c010801d00261964255835500d6017c264846909d21cdc39c872d0d521ca403884b30d1a145c252862b01fa14fc07880f90642013c3c6407182c6) (ReplayFast.packedGroup 6 0x2eb40e581950dc21d7404c81ff165a01945ed4099978a024c5f5840b0131027615e818e81370fcc11688be81332f6c5e28bad03162daa046c06b0119025e2798bca8123017c5e4408d89e60232035c09100d601ec5f840919686017c59a408d89de0a2c043c065180d011e3678dad0d81009e013803f89ee0012013c005004e081c2928b3517e215b403585250516009e01384f3007e009a019cbb3032a3032013c56d004e019403d81fd040e149c29085030396021c5e38baf032a1b8438780471806301c2058b6d009a205416185471a223012013c1fd040e149c29085030396009c58a8b1f1676025c0ca402783fa081c2b6805f004e023473f8b20804f009c10385270ada1b840198e7f162d00ce10385210ada14340e58029015a06540bf8d81044a2d1c14b8aed08fe00cc2098e07014502360e5856d040e017c3878549102a01546a78cd9011e110423d809115e5009e0fe82070a4e1484291856d039602640138439011a2cfc5928b4f02fa062c3b186e115ea1c3c6a7840b16a902665808afd15f62c1402a802902fa062c3708aef0e1e353c2058b06812f1b84387875d01262cf42058af1009a20541618547168234445a140938bc615fc12585430b8102462058b48811f015442b407780ee203a043c0871676017c5a3408d9762019458c408b89aa1f340cd408996a630340328bfa810f01ec0328c00810b0194596408384320e0c61f815e8103052c012407d96962d340338b4280bb152402e4035849200d45eb844917c100d6222803480f70f1c40c4079878a2062039c46b103101b61e1881880d70f0440c4067877e2062032c3bd1031018e1dd881880bf0ee440c405387962062007c339001d01462388818804b014c028802480bb01546e340579032115c627806c80a70094196811f02462bfa028c11d024a0484581404f80da2062024c39d1031001e2dc80e9000e063c5c6403b973e00ec5c3404382c2203a020c3611c0500fe2b6847e807b1634053403583b62f62018c42d01d500960188025025a04ac57c4031961a2e540948b78805f021c2058dd4800b0014413401d89361a7200bc5f50c31004e00e87ec801301f44184005800a00f4004808b00690026237803d006a005c0188e29095e132c27487370e5a0024060802f104a004c25784cb09d21ce43548c410b76170c18d8ae2805f004c265802f00121fe422086e501e2138406083e5027a0df432b84c106b20244253866f084e033c218839708963864307808d06820bbc12a8494807b00bc00b8846806b00fc017c46f095200bc26584e9002e1ce43548234806328f400bc013082a11bc01a800900620e2401e8005002e1fec3fa836f0952170c2dd80c104f2319c3e44031806200f4002803f802e1fea01ec035005e132c0204035901e058c017803189961eb4254805300ba1cdc0828824801300c40218035099600f4004803f0f11010e0188163006a132c01e80090fc6010604481a4806b00d401ec013082a00bc2658031001200f40b18097007f0cf4354873900a500f60178377099600c400484a908de00f402b880c807b0d0c1814031806210540094031802e1c4c01887ab0f3e1ec445183a50f0500d600b88d8806300bc01a8031104900d6021802f9062005e00b8035007a002200bc01709ca05d40098035005e005c25881bf1a1a04d201ace31002f00d400b803d9a1a004a01ac0171a4e00f400b8035002500f601e87ad099a20bc5ff87d8807b2c2c414403584320d5c1c0865909be074c65585db017e13f417a8535059a24ec72c85ab0ac9005e00b829d0025005e01780170fed00be200882e805713642cd85d900e5003e028800e802f0a5c00b402181a2013a00fc3cf01d1003e19b82e2800b00ac2728173000a0a5c00b8013005613940078397001e019c024816c800b004c20a8013052e005c0028c6309ca00ac0b684c3000a05cc1cb83f906aa13ec14b8017003e137c1f28cab007a145416380cb1339007e272802b02da026426180050cb20a5c00b84db0bb6026c53b4005805613940b98021048a139434d84c1000a017c010830905120f94015846f08f20a5c00b837d06aa05b427d80990142087c00f81ad008201ac078802f015633cc0408bf90cce2e9c041886109521b6a017c297002e06b41be804109ca13ec144835519c6098c7308deb0a06101c305401f8132130400f8d3b05aa18746904021800a11bc27284790056044c0108b9f02322092010c4e5005605b404c839709f61a6c02f8297002e0df4010803500561394002846f022620940b683970d360a5c00b837d06aa00bc055846f09021cdc36f886b0f5900be04c802b052e005c049826304be17642e983371db62fe415d80d500c60194240873b0da60464097402189ca1a6c26080050056044c2378479052e005c1be835502da0e5c04c802f00f201ec01f81bd06ca25f42088021011e01b2017c0b9017e00ba03dc26304be17642e98337013900d60d781b100f6024c01a8bf904423b6a002c297002e00ac272808502da130c04c809b0822001203dc37d06aa094c12e81b112b6078c03d409b89b20f94201408598820d540428297002e0df41cc806709ca13ec122846f013e09540f88cb1188e026c22e409f852e005c042806709ca104423f807503ae1f02042c4e50d360a5c00b84fb09b2))) (q (q (ReplayFast.packedGroup 6 0xf243bc86b906920e3c021839080370024044881f105220cc1e487790d7209ec13c82730f8a1f743f7802f091500060178c3f00021e12009c013100600bc3e1400584f21f62001c0050005006601387ac802f006400e808f002d0066047801f00ea081c010801b003200ea010c01f00ea081c102802d1bfa369400e801f0036023c0108019824a0062010cc0700222ed45e58b71103a062c1128227004200945af401d803a007e047801f003600a4091807c80532d2c60b806d180d007e014801e80370224034802b00622e8403c80531736006c589403180620f741eb8b9b011e2e7c02f8b9c8063023c0348b13173e01ec6548b9a8057023c5cf4029833a00d2012c3fd1c4500660378019003b022400d40198032017c01f8bda803301d40e580731722047c5c0802d0d9e37f402d8b6917a22efc2a4805d1029005e00b8c07003a2fc200bc019002e2fd2003c0071061008e3e08307101d001e3ca8007105d00866068bfb00be307200fc06b17ea021c5a5401d80f2302200cc06300be305a00bc06717ed001620480048007000c0024015883a0012008c28b0009003e3388004801b1a5c002400b82ce0012004c41b0009000600284bf0276059410c836100ca005c0048001001631b400686c10282003c1c1828f0682127c069814d000a26e4496812914b613d4536400f800a0c4408984f301010036002800900ca05941b082191b3a08ec01c8084801714dc002801700b60184032800903720c441b081650d82002c0074001800a002400b806506c2059425f80010d820104025800d0372018418884f3001d00360028141085a13cc045400180020d8410c801e8003002400b836102760034008842d0192031c00a81c7010600040228c88802b001426a855508c10026002841b0011003e6ce80248013001400b81b1035e06b42d8806506c208640b2813b04520c4c00780150032127424f834104b202f421680cf085e19440044019800a0594032800f002e06b418981b10b620064325857b003a11d41d4805509e200ca00ec005002e0d8400781ad02ca01940d78019164e192c26a857b08b231bc08789690ee6105c02380568033001418982290032044c26a808f08ad006600c8004802b00140078017035a01941898229036206bc1b0821902ca0cbc19d8021012a007409f817b00290076002836102ca1b040a082930c92006600484d509e6116a004c0091049003e0028017035a0d840b2813b01ba008404a8cab001e176c13f84f50975005e002808d00ca0c4c047802b02ca005c30b844d0099005e00e808d00ca0c4c01583610432006400b87908033001404680650626023c015801906c2059409d869d09ae03740118025174632aa011c0210226390c22b401d811a0194189808f0056006410c8211004615bc0148617009e0072014c08d00ca0c4c01585b1011e345c0374023800a0194015808f011a08a418980590422008c10485b102ca01bc08980e309aa3a44018805704c617bc014406f800a13dc0264059800a0234047802b00ca0c4c27b8616809b294c21b812d17bd00d611b803515162c4a01ac12902462df2005c4f5001500ae047802a806708a4019402b800a01342d8802b00b2105c037402b806a12ec01a8219011a013c02685b1085a26bc0154035811a019410c804f062600d2027c38b19a500d60028065011a059401a404d907e001201ac22900690066027808d011e013400c805900de01a620b8004809b00140b2836102ee01c404884d5003201346fe819b00fe0aaa026c01900d2001402685e88123001403a8a2908ea02440cd4071800a0194189822906c205dc0b288250226192c004404f811e00140468065062608a40d5836102ee059425f8035009e024c03885b10412025c00284d506c2345c360823905b636140c94097800a01340758024806b2094089864b0069024e002869309aa013c52e8457012313dc155404f806e013a004c00902322e5a047c4f30009013e1f0804e811b0e0c10c8ad904c102262098004810b08647418c4480cb05a400240558af2008c2b840158b6206bc00a404d885a066a003c007009a0154002404d89a6055c4004007809a20a4002869902860914003405582ce1eb2026c03d103d00ce5f28bd500c62f6a014cbdb010a2f52013c1650009008e04c856d007e149c29285210a46072c0118bfb185a2eec0148e6f0dc21c3c0138b75081602246068c2903fe39945e740278396022460681ff179e152440a4023807e00142b68525011a00cc011803f0132001429085230cd615b42938027039607fc0328055032a062c3708c110e1e01341628b9d1c020272032c091012d01565d9805f013d00ce011856b007e026400284130ada148429381cb011e242c1f980330dc21c3c3ae8055081601940ff86ab16ba024c5b140658ada00fc292808d000900ce019819500ca2d945ad86ab1635023e01f85270046072c2f1808f0dda31fc0ca8b6508162ef2047c023007e026400284130ada149c2f18055081602845de86ab0c06026c5b14055807e149c2b681cb16de2d94032819515ee1b840ff8cd916ce01540e7808f16ed008e2b5803f000a148c2908525004e2ff433584130046080c0c7408f89fe140c6bb8d6f011d0286607806516ad027e2798bb4813315b401f80270a4e14942908bd517d2) (ReplayFast.packedGroup 3 0x20bc0328795103e00f44144005901e00060048001071e0014418801500ed00160048829000a0004044881f002600dc034804900a20042009c0090f2a00041b1836f0cae0e3c044881f03f605c43fb82f90046010c144858f00ed000600488290112207c0008ad50db21de41e486a90e1609e424c827b00261f6a000c001001220a4044881f0f2e0f243bc86b903a209ec13c8a1104e61e14422878d005e1e22000c0090112207c41480010036009c417834907921dbc3bc86b90f5a05640bc83f50fd614644004001905e00041b680188003002432c813b071e20a400e827904f61f640008076803b00244148089103e)) (q (ReplayFast.packedGroup 1 0x203c044800b00ca001433a80070f5a1e540348009000a0034044881f1052005c0788d1d04a21b7435487590fb2000c3f54005906200240448005001e) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27841 : (runProg 6 (evenMask 217) (s27841,get4 s27841 0) p27841).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h60 h64 h72 h76 h80 h99 h103 h104 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have u42 := (R (R (R (R (R Z4886 u8 8) u60 60) u72 72) u106 106) u124 124)
  have good : Claims4 f s27841 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1029,Z6286,Z1029,Z1029⟩,⟨Z1975,(R Z7777 u99 99),Z1975,Z1975⟩,(R u49 Z2895 49)⟩,⟨⟨(R u65 Z232 65),(R (R Z5360 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z6556,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,(R u45 Z2297 45),Z3259⟩,⟨⟨Z550,(R (R Z5780 u60 60) u124 124),Z550,Z550⟩,⟨(R u12 Z1421 12),(R Z6755 u99 99),(R u12 Z1421 12),(R u12 Z1421 12)⟩,(R u113 Z2507 113),Z3575⟩,⟨⟨(R Z908 u17 17),(R Z6100 u64 64),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1583 93),Z7238,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2708 113),Z3883⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4874 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),Z6386,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z2070 104),(R Z7831 u64 64),(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z295 u72 72),(R (R Z5416 u60 60) u124 124),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1330,(R Z6592 u99 99),Z1330,Z1330⟩,(R u109 Z2324 109),Z3314⟩,⟨⟨(R u12 Z573 12),Z5968,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1473 29),Z6811,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2549 113),Z3649⟩,⟨⟨Z941,Z6154,Z941,Z941⟩,⟨Z1754,(R Z7387 u64 64),Z1754,Z1754⟩,Z2773,(R (R Z4771 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z5089,Z88,Z88⟩,⟨(R Z1145 u88 88),Z6430,(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2189,Z3043⟩,⟨⟨(R u103 Z346 103),Z5495,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1359,Z6658,Z1359,Z1359⟩,(R u109 Z2363 109),Z3353⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6012,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),(R Z6854 u99 99),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2587 49),Z3764⟩,⟨⟨(R Z983 u81 81),(R Z6200 u99 99),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1827,Z7581,Z1827,Z1827⟩,(R Z2810 u39 39),(R (R (R (R Z4796 u8 8) u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5307 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1196 u88 88),Z6514,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R Z2241 u99 99),(R Z3179 u64 64)⟩,⟨⟨Z491,Z5611,Z491,Z491⟩,⟨Z1400,Z6692,Z1400,Z1400⟩,(R u109 (R u103 Z2423 103) 109),Z3488⟩,⟨⟨Z776,Z6052,Z776,Z776⟩,⟨(R u93 Z1534 93),Z7029,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R Z2652 u60 60),Z3825⟩,⟨⟨(R u24 Z1000 24),Z6244,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1868 u99 99),Z7716,(R Z1868 u99 99),(R Z1868 u99 99)⟩,Z2841,(R (R Z4814 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4850 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1036 u88 88),Z6358,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 (R u103 Z2012 103) 104),(R (R Z7786 u64 64) u99 99),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,(R u113 Z2928 113)⟩,⟨⟨Z267,Z5376,Z267,Z267⟩,⟨(R u93 Z1281 93),Z6564,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u45 Z2312 45),Z3292⟩,⟨⟨Z556,(R (R Z5787 u60 60) u124 124),Z556,Z556⟩,⟨Z1440,(R Z6763 u64 64),Z1440,Z1440⟩,(R u113 Z2515 113),Z3614⟩,⟨⟨Z923,Z6118,Z923,Z923⟩,⟨(R u93 Z1593 93),Z7285,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2734,(R (R Z4754 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z4898 u8 8) u60 60) u72 72) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1108 24),(R Z6398 u64 64),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u45 (R u42 Z2084 42) 45),(R Z7845 u64 64),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R Z299 u72 72),(R (R Z5428 u60 60) u124 124),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1342,(R (R Z6600 u64 64) u99 99),Z1342,Z1342⟩,(R u45 (R u42 Z2330 42) 45),Z3318⟩,⟨⟨(R u12 Z580 12),Z5980,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1486 93),Z6832,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2553 113),Z3708⟩,⟨⟨(R Z960 u17 17),(R Z6166 u64 64),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R (R Z1762 u97 97) u106 106),Z7515,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,Z2778,(R (R Z4778 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5142,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1154 24),Z6438,(R u24 Z1154 24),(R u24 Z1154 24)⟩,Z2209,(R Z3047 u124 124)⟩,⟨⟨(R u65 Z440 65),Z5528,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1370,Z6666,Z1370,Z1370⟩,(R u45 Z2383 45),Z3373⟩,⟨⟨(R Z695 u16 16),Z6020,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1504 29),Z6865,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2591 49),Z3793⟩,⟨⟨(R Z988 u81 81),Z6212,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1834,(R (R Z7604 u64 64) u99 99),Z1834,Z1834⟩,Z2820,(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨Z177,Z5318,Z177,Z177⟩,⟨(R u24 Z1202 24),Z6524,(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u12 Z2249 12),Z3198⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5650 u60 60) u124 124),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1404,(R Z6708 u64 64),Z1404,Z1404⟩,(R (R Z2458 u16 16) u64 64),Z3496⟩,⟨⟨(R u80 Z819 80),(R Z6066 u99 99),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1554 29),Z7118,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2664,Z3861⟩,⟨⟨Z1004,(R Z6258 u99 99),Z1004,Z1004⟩,⟨(R u109 Z1906 109),(R Z7726 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2867,(R (R Z4822 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4857 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1040 u88 88),(R Z6366 u99 99),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z7795 u64 64) u99 99),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,Z2942⟩,⟨⟨Z281,Z5380,Z281,Z281⟩,⟨(R u93 Z1293 93),(R Z6576 u99 99),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2316 109),Z3300⟩,⟨⟨(R Z560 u76 76),Z5875,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R Z1460 u76 76),Z6772,(R Z1460 u76 76),(R Z1460 u76 76)⟩,(R u49 Z2524 49),Z3620⟩,⟨⟨Z927,Z6130,Z927,Z927⟩,⟨(R (R Z1629 u16 16) u64 64),Z7343,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2750,(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,Z6410,Z1128,Z1128⟩,(R (R Z2133 u97 97) u106 106),Z3016⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z5440 u60 60) u124 124),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1348,Z6636,Z1348,Z1348⟩,(R u45 (R u42 Z2334 42) 45),Z3327⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5992,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1490 93),Z6841,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2557 113),Z3733⟩,⟨⟨Z969,Z6180,Z969,Z969⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z7536 u99 99),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,Z2782,(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5198,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1167,(R Z6448 u64 64),Z1167,Z1167⟩,Z2222,Z3051⟩,⟨⟨(R u65 Z452 65),Z5545,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1384,Z6674,Z1384,Z1384⟩,(R u45 Z2395 45),Z3385⟩,⟨⟨Z722,(R Z6028 u64 64),Z722,Z722⟩,⟨(R u29 Z1509 29),Z6876,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2612 113),Z3800⟩,⟨⟨Z992,Z6220,Z992,Z992⟩,⟨(R u104 Z1857 104),(R Z7688 u99 99),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u103 Z2827 103),(R (R Z4804 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5325,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u24 Z1208 24),(R Z6536 u99 99),(R u24 Z1208 24),(R u24 Z1208 24)⟩,(R u42 (R u12 Z2257 12) 42),Z3208⟩,⟨⟨Z512,Z5697,Z512,Z512⟩,⟨Z1409,(R Z6739 u99 99),Z1409,Z1409⟩,(R u104 Z2478 104),Z3505⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z6078,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1565 29),(R Z7157 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R Z2675 u124 124),Z3874⟩,⟨⟨(R u24 Z1008 24),Z6270,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1931,(R (R Z7740 u64 64) u99 99),Z1931,Z1931⟩,(R u104 Z2872 104),(R (R Z4826 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),Z6378,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 (R u103 Z2062 103) 104),Z7823,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,(R Z2968 u60 60)⟩,⟨⟨Z291,Z5406,Z291,Z291⟩,⟨Z1321,(R Z6584 u99 99),Z1321,Z1321⟩,(R u109 Z2320 109),Z3310⟩,⟨⟨Z564,Z5960,Z564,Z564⟩,⟨(R (R Z1465 u76 76) u124 124),Z6803,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,(R u49 Z2529 49),Z3639⟩,⟨⟨(R Z932 u81 81),Z6146,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1654 u88 88),(R Z7352 u64 64),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2764,(R (R Z4767 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5082,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,Z6422,Z1140,Z1140⟩,(R u42 Z2156 42),Z3037⟩,⟨⟨(R u103 Z342 103),Z5464,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1355,Z6648,Z1355,Z1355⟩,(R u45 Z2338 45),Z3339⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6004,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1494 93),(R Z6850 u99 99),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2577 49),Z3759⟩,⟨⟨Z979,Z6192,Z979,Z979⟩,⟨Z1820,Z7559,Z1820,Z1820⟩,Z2786,(R (R Z4788 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5216,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1191,(R Z6500 u99 99),Z1191,Z1191⟩,(R Z2237 u99 99),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u12 Z471 12),(R (R Z5585 u60 60) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1391,Z6682,Z1391,Z1391⟩,(R u109 (R u103 Z2419 103) 109),Z3458⟩,⟨⟨(R Z748 u16 16),Z6040,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1530 93),(R Z6916 u64 64),(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2628,Z3816⟩,⟨⟨(R u24 Z996 24),(R Z6232 u64 64),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u104 Z1861 104),(R Z7703 u99 99),(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R u103 Z2832 103),(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5342,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1216 24),Z6548,(R u24 Z1216 24),(R u24 Z1216 24)⟩,(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z3232 u64 64)⟩,⟨⟨(R u12 Z522 12),Z5739,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1413,Z6748,Z1413,Z1413⟩,(R u49 Z2490 49),Z3546⟩,⟨⟨(R Z904 u17 17),Z6086,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u29 Z1569 29),Z7177,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R Z2679 u124 124),Z3879⟩,⟨⟨Z1019,Z6278,Z1019,Z1019⟩,⟨(R u104 Z1962 104),Z7761,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u104 Z2880 104),(R (R Z4836 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4847 u8 8) u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1030,Z6288,Z1030,Z1030⟩,⟨(R u104 (R u103 Z2006 103) 104),(R Z7778 u99 99),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,(R u49 Z2907 49)⟩,⟨⟨Z244,Z5361,Z244,Z244⟩,⟨(R u24 (R Z1227 u8 8) 24),Z6558,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,(R u45 Z2298 45),Z3260⟩,⟨⟨Z551,(R (R Z5783 u60 60) u124 124),Z551,Z551⟩,⟨(R u12 Z1425 12),Z6757,(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u113 Z2508 113),Z3589⟩,⟨⟨Z920,Z6106,Z920,Z920⟩,⟨(R u93 Z1590 93),Z7241,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2713 113),Z3885⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4890 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1091 u81 81),Z6392,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u104 Z2073 104),(R Z7832 u64 64),(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R (R Z2995 u106 106) u124 124)⟩,⟨⟨(R Z296 u72 72),Z5418,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1335,(R Z6594 u99 99),Z1335,Z1335⟩,(R u109 Z2325 109),(R Z3315 u124 124)⟩,⟨⟨(R u12 Z574 12),Z5974,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1483 29),Z6812,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2550 113),Z3651⟩,⟨⟨(R Z957 u17 17),Z6156,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z1759 u97 97) u106 106),Z7390,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,Z2775,(R (R Z4773 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5093,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1146,Z6432,Z1146,Z1146⟩,Z2197,Z3044⟩,⟨⟨(R Z347 u72 72),(R (R Z5503 u60 60) u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1360,Z6660,Z1360,Z1360⟩,(R u109 Z2364 109),Z3357⟩,⟨⟨Z671,Z6014,Z671,Z671⟩,⟨(R u29 Z1501 29),(R (R Z6855 u64 64) u99 99),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2588 49),Z3765⟩,⟨⟨(R Z984 u81 81),Z6206,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1828,Z7582,Z1828,Z1828⟩,(R u103 Z2816 103),(R (R Z4797 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z139 u99 99),Z5313,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R Z1197 u88 88),Z6516,(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2242,(R Z3181 u64 64)⟩,⟨⟨Z502,(R (R Z5614 u60 60) u124 124),Z502,Z502⟩,⟨Z1401,Z6694,Z1401,Z1401⟩,(R u109 Z2424 109),Z3489⟩,⟨⟨(R u80 Z806 80),Z6058,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1535 93),(R Z7033 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R Z2653 u60 60),Z3847⟩,⟨⟨(R u24 Z1001 24),Z6252,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z1894 u33 33) u39 39),(R Z7717 u64 64),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,(R u24 Z2844 24),(R (R Z4815 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4853 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1037 u88 88),Z6360,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z7789 u99 99),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z268 u8 8),Z5377,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1286 93),(R Z6566 u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2313 109),Z3293⟩,⟨⟨Z557,(R (R Z5811 u60 60) u124 124),Z557,Z557⟩,⟨Z1441,Z6766,Z1441,Z1441⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3615⟩,⟨⟨Z924,Z6120,Z924,Z924⟩,⟨(R u93 Z1594 93),(R Z7289 u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2742,(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4899 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1111 24),(R Z6400 u64 64),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z2121 109),Z7846,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2999⟩,⟨⟨Z300,Z5433,Z300,Z300⟩,⟨Z1343,Z6630,Z1343,Z1343⟩,(R u45 Z2331 45),Z3319⟩,⟨⟨(R u12 Z581 12),Z5986,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1487 93),Z6833,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2554 113),Z3710⟩,⟨⟨(R Z962 u17 17),(R Z6168 u64 64),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R (R Z1763 u97 97) u106 106),Z7516,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,Z2779,(R (R Z4780 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5145 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1155 24),Z6440,(R u24 Z1155 24),(R u24 Z1155 24)⟩,Z2212,(R Z3048 u124 124)⟩,⟨⟨(R u65 Z441 65),(R (R Z5529 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1376,Z6668,Z1376,Z1376⟩,(R u45 Z2385 45),Z3375⟩,⟨⟨(R u80 Z708 80),Z6022,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1506 29),(R Z6868 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2602 113),Z3794⟩,⟨⟨Z989,Z6214,Z989,Z989⟩,⟨Z1838,(R Z7617 u64 64),Z1838,Z1838⟩,(R u103 Z2821 103),(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨Z183,Z5321,Z183,Z183⟩,⟨(R u24 Z1203 24),Z6528,(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u12 Z2251 12),Z3205⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5668,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1406,(R Z6712 u64 64),Z1406,Z1406⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3498⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z6068 u99 99),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1555 29),(R Z7127 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2667,Z3866⟩,⟨⟨Z1005,(R Z6260 u99 99),Z1005,Z1005⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7729 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2868,(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4858 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1041 u88 88),(R Z6368 u99 99),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z7818,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,Z2946⟩,⟨⟨Z282,Z5381,Z282,Z282⟩,⟨(R u93 Z1299 93),(R Z6578 u99 99),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2317 109),Z3304⟩,⟨⟨(R Z561 u76 76),Z5954,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z6778 u64 64),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u49 Z2525 49),Z3632⟩,⟨⟨Z928,(R Z6134 u99 99),Z928,Z928⟩,⟨(R u80 Z1638 80),(R Z7344 u99 99),(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2751,(R (R Z4764 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4903 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1131,Z6412,Z1131,Z1131⟩,(R u42 Z2150 42),Z3017⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z5441,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1349,Z6638,Z1349,Z1349⟩,(R u45 (R u42 Z2335 42) 45),Z3328⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z5994 u99 99),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1491 93),Z6842,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2558 113),Z3735⟩,⟨⟨Z970,Z6182,Z970,Z970⟩,⟨(R Z1789 u33 33),(R (R Z7538 u64 64) u99 99),(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2783,(R (R Z4784 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5205 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1186,Z6494,Z1186,Z1186⟩,Z2225,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z455,Z5550,Z455,Z455⟩,⟨Z1385,Z6676,Z1385,Z1385⟩,(R u45 Z2398 45),Z3434⟩,⟨⟨Z724,Z6030,Z724,Z724⟩,⟨(R u29 Z1510 29),(R Z6877 u64 64),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2614 113),Z3810⟩,⟨⟨Z993,Z6224,Z993,Z993⟩,⟨Z1858,Z7690,Z1858,Z1858⟩,(R u103 Z2829 103),(R (R Z4807 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z5328,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 Z1210 24),Z6542,(R u24 Z1210 24),(R u24 Z1210 24)⟩,(R u12 Z2260 12),Z3209⟩,⟨⟨(R u12 Z513 12),(R (R Z5702 u60 60) u124 124),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1410,Z6741,Z1410,Z1410⟩,(R u104 (R u80 Z2479 80) 104),Z3506⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z6080,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1566 29),Z7165,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R Z2676 u124 124),Z3875⟩,⟨⟨Z1009,Z6272,Z1009,Z1009⟩,⟨Z1943,Z7748,Z1943,Z1943⟩,(R u104 Z2874 104),(R (R Z4827 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4867 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1076 93),Z6380,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z7825,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,Z2979⟩,⟨⟨Z292,(R (R Z5409 u60 60) u124 124),Z292,Z292⟩,⟨Z1322,(R Z6586 u99 99),Z1322,Z1322⟩,(R u109 Z2321 109),(R Z3311 u124 124)⟩,⟨⟨(R u12 Z567 12),Z5962,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1468 29),(R Z6805 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2530 49),Z3642⟩,⟨⟨(R Z933 u81 81),Z6148,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1712,(R Z7361 u64 64),Z1712,Z1712⟩,Z2768,(R (R Z4768 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5085 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1142 u88 88),Z6424,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u42 Z2157 42),Z3038⟩,⟨⟨Z343,Z5467,Z343,Z343⟩,⟨Z1356,(R Z6652 u64 64),Z1356,Z1356⟩,(R u45 Z2339 45),Z3341⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6006,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1495 93),(R Z6851 u99 99),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2578 49),Z3760⟩,⟨⟨Z980,Z6194,Z980,Z980⟩,⟨Z1821,(R Z7560 u64 64),Z1821,Z1821⟩,Z2787,(R (R Z4789 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5223,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1192,Z6508,Z1192,Z1192⟩,Z2238,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u42 (R u12 Z472 12) 42),Z5588,(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,⟨Z1394,Z6684,Z1394,Z1394⟩,(R u109 Z2420 109),Z3460⟩,⟨⟨(R u80 Z755 80),Z6046,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1531 93),(R Z6958 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R Z2649 u60 60),Z3817⟩,⟨⟨Z997,Z6238,Z997,Z997⟩,⟨(R u104 Z1862 104),(R (R Z7704 u64 64) u99 99),(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u103 Z2833 103),(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5349 u60 60) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1219 24),Z6550,(R u24 Z1219 24),(R u24 Z1219 24)⟩,(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z3234 u64 64)⟩,⟨⟨Z524,Z5741,Z524,Z524⟩,⟨Z1414,Z6750,Z1414,Z1414⟩,(R u49 Z2492 49),Z3547⟩,⟨⟨(R Z905 u17 17),Z6088,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u93 Z1580 93),Z7181,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2680 u124 124),Z3880⟩,⟨⟨Z1023,Z6280,Z1023,Z1023⟩,⟨(R u104 Z1963 104),(R Z7762 u64 64),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u104 Z2883 104),(R (R Z4837 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4848 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1031,(R Z6292 u64 64),Z1031,Z1031⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z7780 u99 99),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,(R u113 Z2921 113)⟩,⟨⟨Z247,Z5367,Z247,Z247⟩,⟨(R u29 Z1255 29),Z6560,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2302 45),Z3261⟩,⟨⟨Z554,Z5785,Z554,Z554⟩,⟨(R u12 Z1427 12),Z6759,(R u12 Z1427 12),(R u12 Z1427 12)⟩,(R u113 Z2511 113),Z3591⟩,⟨⟨Z921,Z6108,Z921,Z921⟩,⟨(R u93 Z1591 93),(R Z7247 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2720 113),(R (R Z4752 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,Z6394,Z1095,Z1095⟩,⟨(R u104 (R Z2082 u72 72) 104),Z7835,(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R Z297 u72 72),Z5422,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1337,(R Z6596 u99 99),Z1337,Z1337⟩,(R u109 Z2326 109),(R Z3316 u124 124)⟩,⟨⟨(R u12 Z575 12),Z5976,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1484 93),Z6815,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2551 113),Z3666⟩,⟨⟨(R Z958 u17 17),Z6158,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R (R Z1760 u97 97) u106 106),Z7490,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,Z2776,(R (R Z4774 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5099 u60 60) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1147 u88 88),Z6434,(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2198,Z3045⟩,⟨⟨(R u1 Z408 1),(R (R Z5506 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,Z6662,Z1368,Z1368⟩,(R u109 Z2365 109),Z3359⟩,⟨⟨(R Z693 u16 16),Z6016,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1502 29),Z6863,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2589 49),Z3767⟩,⟨⟨(R Z985 u81 81),Z6208,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1832,(R Z7587 u64 64),Z1832,Z1832⟩,Z2817,(R (R Z4798 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5314,Z141,Z141⟩,⟨(R Z1198 u88 88),Z6518,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u42 Z2243 42),(R Z3182 u64 64)⟩,⟨⟨(R Z506 u76 76),Z5616,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1402,(R Z6700 u64 64),Z1402,Z1402⟩,Z2435,Z3491⟩,⟨⟨(R u80 Z807 80),Z6060,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1536 93),(R Z7094 u64 64),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R Z2654 u60 60),Z3854⟩,⟨⟨(R u24 Z1002 24),Z6254,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7722 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u24 Z2847 24),(R (R Z4816 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4855 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1038 u88 88),Z6362,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z2019 103),(R (R Z7790 u64 64) u99 99),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z269 u8 8),Z5378,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1287 93),(R Z6568 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2314 109),Z3294⟩,⟨⟨Z558,(R (R Z5860 u60 60) u124 124),Z558,Z558⟩,⟨Z1444,Z6768,Z1444,Z1444⟩,Z2522,Z3618⟩,⟨⟨Z925,Z6126,Z925,Z925⟩,⟨(R u93 Z1595 93),(R Z7291 u64 64),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2748,(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4900 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,Z6406,Z1114,Z1114⟩,⟨(R u109 Z2122 109),(R Z7847 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3011⟩,⟨⟨(R Z321 u8 8),Z5434,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1344,Z6632,Z1344,Z1344⟩,(R u45 Z2332 45),Z3320⟩,⟨⟨(R u12 Z585 12),Z5988,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1488 93),(R Z6838 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2555 113),Z3716⟩,⟨⟨Z967,Z6172,Z967,Z967⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z7521 u64 64),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,Z2780,(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5187 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1157 24),Z6444,(R u24 Z1157 24),(R u24 Z1157 24)⟩,Z2218,(R Z3049 u124 124)⟩,⟨⟨(R u65 Z446 65),Z5532,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1380,(R Z6670 u64 64),Z1380,Z1380⟩,(R u45 Z2386 45),Z3382⟩,⟨⟨(R u80 Z710 80),Z6024,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1507 29),(R Z6873 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2603 113),Z3795⟩,⟨⟨(R u24 Z990 24),Z6216,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u104 Z1855 104),Z7625,(R u104 Z1855 104),(R u104 Z1855 104)⟩,Z2822,(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z5323,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u24 Z1205 24),(R Z6532 u64 64),(R u24 Z1205 24),(R u24 Z1205 24)⟩,(R u42 Z2253 42),Z3206⟩,⟨⟨(R Z510 u106 106),(R (R Z5669 u60 60) u124 124),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1407,Z6726,Z1407,Z1407⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3500⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z6074,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1556 29),(R Z7138 u99 99),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2670,Z3868⟩,⟨⟨(R u24 Z1006 24),Z6266,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7734 u99 99),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u104 Z2869 104),(R (R Z4824 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4862 u8 8) u72 72),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u29 Z1044 29),Z6374,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z7819,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,(R u42 Z2952 42)⟩,⟨⟨Z283,(R (R Z5387 u60 60) u124 124),Z283,Z283⟩,⟨(R Z1304 u81 81),(R Z6580 u99 99),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u109 Z2318 109),Z3305⟩,⟨⟨(R Z562 u76 76),Z5956,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z6797 u99 99),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,(R u49 Z2526 49),Z3633⟩,⟨⟨(R Z930 u81 81),(R Z6136 u99 99),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u80 Z1642 80),Z7346,(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2754,(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5057,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1138,(R Z6414 u99 99),Z1138,Z1138⟩,(R u42 Z2151 42),Z3018⟩,⟨⟨Z340,Z5448,Z340,Z340⟩,⟨Z1353,Z6640,Z1353,Z1353⟩,(R u45 (R u42 Z2336 42) 45),Z3331⟩,⟨⟨Z618,(R Z5996 u99 99),Z618,Z618⟩,⟨(R u93 Z1492 93),(R Z6847 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2575,Z3756⟩,⟨⟨Z971,Z6184,Z971,Z971⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z7551 u64 64),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,Z2784,(R (R Z4785 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5207,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1187,Z6496,Z1187,Z1187⟩,Z2231,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z459,(R (R Z5581 u60 60) u124 124),Z459,Z459⟩,⟨Z1386,Z6678,Z1386,Z1386⟩,(R u109 Z2409 109),Z3452⟩,⟨⟨(R Z746 u16 16),Z6034,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1527 93),Z6878,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2616 113),Z3811⟩,⟨⟨(R u24 Z994 24),Z6226,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1859,(R Z7696 u64 64),Z1859,Z1859⟩,(R u103 Z2830 103),(R (R Z4808 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z5330,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u24 Z1212 24),Z6544,(R u24 Z1212 24),(R u24 Z1212 24)⟩,Z2273,Z3211⟩,⟨⟨(R u12 Z518 12),(R (R Z5705 u60 60) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1411,Z6745,Z1411,Z1411⟩,(R u80 Z2480 80),Z3517⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z6082,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1567 29),(R Z7166 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2677,Z3876⟩,⟨⟨Z1017,Z6274,Z1017,Z1017⟩,⟨(R Z1945 u40 40),(R Z7753 u64 64),(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z2877,(R (R Z4834 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4872 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),Z6382,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z2067 104),(R Z7826 u64 64),(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z2990⟩,⟨⟨Z293,(R (R Z5412 u60 60) u124 124),Z293,Z293⟩,⟨Z1323,(R Z6588 u99 99),Z1323,Z1323⟩,(R u109 Z2322 109),(R Z3312 u124 124)⟩,⟨⟨(R u12 Z568 12),Z5964,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1469 29),Z6807,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2531 49),Z3644⟩,⟨⟨(R Z934 u81 81),Z6150,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u42 Z1723 42),(R (R Z7369 u64 64) u99 99),(R u42 Z1723 42),(R u42 Z1723 42)⟩,Z2769,(R (R Z4769 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5087,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1143 u88 88),Z6426,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u42 Z2158 42),Z3041⟩,⟨⟨(R u103 Z344 103),Z5475,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1357,Z6654,Z1357,Z1357⟩,(R u109 Z2358 109),Z3351⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6008,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1496 93),(R Z6852 u99 99),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2579 49),Z3762⟩,⟨⟨Z981,Z6196,Z981,Z981⟩,⟨Z1822,(R Z7563 u64 64),Z1822,Z1822⟩,Z2796,(R (R Z4793 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5225,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1193,Z6510,Z1193,Z1193⟩,(R Z2239 u99 99),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u42 (R u12 Z475 12) 42),(R (R Z5595 u60 60) u124 124),(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨Z1395,(R Z6688 u64 64),Z1395,Z1395⟩,(R u109 Z2421 109),Z3462⟩,⟨⟨(R u80 Z757 80),Z6048,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1532 93),(R Z6970 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R Z2650 u60 60),Z3818⟩,⟨⟨Z998,Z6240,Z998,Z998⟩,⟨(R u104 Z1863 104),Z7712,(R u104 Z1863 104),(R u104 Z1863 104)⟩,Z2835,(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5353,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z6552,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,(R (R Z2293 u76 76) u124 124),(R Z3235 u64 64)⟩,⟨⟨Z525,(R (R Z5747 u60 60) u124 124),Z525,Z525⟩,⟨(R u12 Z1416 12),Z6751,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3566⟩,⟨⟨(R Z906 u17 17),Z6090,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1581 93),(R Z7187 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2681,Z3881⟩,⟨⟨Z1024,Z6282,Z1024,Z1024⟩,⟨(R u104 Z1966 104),(R Z7767 u64 64),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R Z2888 u88 88),(R (R Z4839 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4849 u8 8) u72 72),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1035,Z6350,Z1035,Z1035⟩,⟨(R u104 (R u103 Z2011 103) 104),(R (R Z7781 u64 64) u99 99),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,(R u113 Z2927 113)⟩,⟨⟨Z256,(R (R Z5370 u60 60) u124 124),Z256,Z256⟩,⟨(R u29 Z1267 29),Z6562,(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u45 Z2306 45),Z3263⟩,⟨⟨Z555,(R (R Z5786 u60 60) u124 124),Z555,Z555⟩,⟨(R u12 Z1430 12),Z6760,(R u12 Z1430 12),(R u12 Z1430 12)⟩,(R u113 Z2512 113),Z3613⟩,⟨⟨Z922,Z6114,Z922,Z922⟩,⟨(R u93 Z1592 93),(R Z7277 u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2731,(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1107 24),Z6396,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2083,Z7844,Z2083,Z2083⟩,(R Z2997 u106 106)⟩,⟨⟨Z298,Z5427,Z298,Z298⟩,⟨Z1341,(R (R Z6598 u64 64) u99 99),Z1341,Z1341⟩,(R u109 Z2328 109),Z3317⟩,⟨⟨(R u12 Z579 12),Z5978,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1485 93),(R Z6817 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2552 113),Z3672⟩,⟨⟨(R Z959 u17 17),Z6164,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R Z1761 u97 97),Z7495,(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2777,(R (R Z4775 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5124 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,Z6436,Z1148,Z1148⟩,Z2199,(R Z3046 u124 124)⟩,⟨⟨(R u65 Z434 65),Z5526,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,Z6664,Z1369,Z1369⟩,(R Z2381 u106 106),Z3372⟩,⟨⟨(R Z694 u16 16),Z6018,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1503 29),Z6864,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2590 49),Z3773⟩,⟨⟨(R Z986 u81 81),Z6210,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1833,(R Z7598 u99 99),Z1833,Z1833⟩,(R u103 Z2819 103),(R (R Z4799 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5316,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1199 u88 88),Z6520,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u42 (R u12 Z2246 12) 42),Z3195⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5640 u60 60) u124 124),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1403,Z6704,Z1403,Z1403⟩,(R (R Z2456 u40 40) u64 64),Z3495⟩,⟨⟨(R u80 Z813 80),Z6062,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1553,(R Z7106 u64 64),Z1553,Z1553⟩,Z2661,Z3856⟩,⟨⟨Z1003,Z6256,Z1003,Z1003⟩,⟨(R u109 Z1905 109),Z7725,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u24 Z2853 24),(R (R Z4820 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1039,Z6364,Z1039,Z1039⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R Z7793 u64 64) u99 99),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z270 u8 8),(R (R Z5379 u60 60) u124 124),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1292 93),(R Z6574 u99 99),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2315 109),Z3299⟩,⟨⟨(R Z559 u76 76),(R (R Z5869 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1450,(R Z6770 u99 99),Z1450,Z1450⟩,(R u49 Z2523 49),Z3619⟩,⟨⟨Z926,Z6128,Z926,Z926⟩,⟨Z1606,(R Z7323 u99 99),Z1606,Z1606⟩,Z2749,(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1127,Z6408,Z1127,Z1127⟩,⟨(R u109 Z2128 109),(R Z7848 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3012⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z5439,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1347,Z6634,Z1347,Z1347⟩,(R u45 Z2333 45),Z3325⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5990,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1489 93),(R Z6839 u99 99),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2556 113),Z3722⟩,⟨⟨Z968,Z6178,Z968,Z968⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z7532 u99 99),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,Z2781,(R (R Z4782 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5193,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1158 24),(R Z6446 u64 64),(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z2219,(R Z3050 u124 124)⟩,⟨⟨(R u65 Z447 65),Z5536,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,(R Z6672 u64 64),Z1381,Z1381⟩,(R u45 Z2394 45),Z3384⟩,⟨⟨(R u80 Z712 80),(R Z6026 u64 64),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1508 29),Z6875,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2605 113),Z3799⟩,⟨⟨Z991,Z6218,Z991,Z991⟩,⟨(R u104 Z1856 104),(R Z7626 u64 64),(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u103 Z2823 103),(R (R Z4803 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z5324 u60 60) u124 124),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u24 Z1206 24),(R Z6534 u99 99),(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R u42 (R u12 Z2255 12) 42),Z3207⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z5694,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1408,Z6731,Z1408,Z1408⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3501⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z6076,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1557 29),(R (R Z7144 u64 64) u99 99),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2673,Z3873⟩,⟨⟨(R u24 Z1007 24),Z6268,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1924,(R Z7735 u99 99),Z1924,Z1924⟩,Z2871,(R (R Z4825 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4864 u8 8) u72 72),Z35,Z35⟩,⟨(R Z1065 u17 17),Z6376,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R u104 (R u103 Z2061 103) 104),(R Z7822 u64 64),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,(R u42 Z2965 42)⟩,⟨⟨Z290,(R (R Z5405 u60 60) u124 124),Z290,Z290⟩,⟨Z1307,(R Z6582 u99 99),Z1307,Z1307⟩,(R u109 Z2319 109),Z3306⟩,⟨⟨(R Z563 u76 76),Z5958,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R Z1464 u76 76) u124 124),Z6799,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,(R u49 Z2528 49),Z3635⟩,⟨⟨(R Z931 u81 81),Z6144,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u80 Z1651 80),Z7351,(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z2757,(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5076,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1139,(R Z6416 u99 99),Z1139,Z1139⟩,(R u42 Z2152 42),(R Z3023 u60 60)⟩,⟨⟨(R u103 Z341 103),(R (R Z5451 u60 60) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1354,Z6644,Z1354,Z1354⟩,(R u45 Z2337 45),Z3337⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6002,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1493 93),(R Z6849 u99 99),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2576 49),Z3758⟩,⟨⟨Z972,Z6190,Z972,Z972⟩,⟨Z1818,(R Z7556 u64 64),Z1818,Z1818⟩,Z2785,(R (R Z4787 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5208,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1190,(R Z6498 u99 99),Z1190,Z1190⟩,(R Z2236 u99 99),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u12 Z460 12),(R (R Z5584 u60 60) u124 124),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1388,Z6680,Z1388,Z1388⟩,(R u109 Z2411 109),Z3456⟩,⟨⟨(R Z747 u16 16),Z6038,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1528 93),(R Z6880 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R Z2626 u99 99),Z3813⟩,⟨⟨(R u24 Z995 24),Z6228,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1860,(R Z7698 u99 99),Z1860,Z1860⟩,Z2831,(R (R Z4809 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z5339,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u24 Z1214 24),Z6546,(R u24 Z1214 24),(R u24 Z1214 24)⟩,(R (R Z2290 u76 76) u106 106),Z3228⟩,⟨⟨(R u12 Z519 12),(R (R Z5714 u60 60) u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1412,(R Z6747 u64 64),Z1412,Z1412⟩,(R u104 (R u80 Z2481 80) 104),Z3545⟩,⟨⟨Z883,Z6084,Z883,Z883⟩,⟨(R u29 Z1568 29),(R Z7172 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R Z2678 u124 124),Z3878⟩,⟨⟨Z1018,Z6276,Z1018,Z1018⟩,⟨(R u104 Z1954 104),(R Z7758 u64 64),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u104 Z2878 104),(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1082 93),Z6384,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z2068 104),(R Z7829 u64 64),(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R (R Z2993 u106 106) u124 124)⟩,⟨⟨(R Z294 u72 72),(R (R Z5415 u60 60) u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1327,(R Z6590 u99 99),Z1327,Z1327⟩,(R u109 Z2323 109),(R Z3313 u124 124)⟩,⟨⟨(R u12 Z569 12),Z5966,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1472 29),(R Z6809 u99 99),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u49 Z2532 49),Z3645⟩,⟨⟨Z936,Z6152,Z936,Z936⟩,⟨(R Z1735 u33 33),(R Z7382 u64 64),(R Z1735 u33 33),(R Z1735 u33 33)⟩,Z2770,(R (R Z4770 u8 8) u72 72)⟩⟩,⟨⟨⟨Z87,Z5088,Z87,Z87⟩,⟨(R Z1144 u88 88),Z6428,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u42 Z2159 42),Z3042⟩,⟨⟨(R u103 Z345 103),(R (R Z5478 u60 60) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1358,Z6656,Z1358,Z1358⟩,(R u109 Z2359 109),Z3352⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6010,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),(R Z6853 u99 99),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2586 49),Z3763⟩,⟨⟨Z982,(R Z6198 u99 99),Z982,Z982⟩,⟨Z1826,Z7578,Z1826,Z1826⟩,Z2802,(R (R Z4795 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5255 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1195 u88 88),Z6512,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R Z2240 u99 99),Z3158⟩,⟨⟨(R u42 Z478 42),(R (R Z5605 u60 60) u124 124),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1396,Z6690,Z1396,Z1396⟩,(R u109 (R u103 Z2422 103) 109),Z3465⟩,⟨⟨(R u80 Z758 80),Z6050,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1533 93),(R Z7021 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2651,Z3823⟩,⟨⟨Z999,Z6242,Z999,Z999⟩,⟨Z1864,Z7714,Z1864,Z1864⟩,Z2840,(R (R Z4813 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5357,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1223 24),Z6554,(R u24 Z1223 24),(R u24 Z1223 24)⟩,(R (R (R Z2294 u76 76) u106 106) u124 124),Z3242⟩,⟨⟨Z531,(R (R Z5776 u60 60) u124 124),Z531,Z531⟩,⟨(R u12 Z1419 12),Z6753,(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u113 Z2506 113),Z3572⟩,⟨⟨(R Z907 u17 17),Z6094,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1582 93),(R Z7226 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2682 49),Z3882⟩,⟨⟨Z1025,Z6284,Z1025,Z1025⟩,⟨Z1969,(R Z7776 u99 99),Z1969,Z1969⟩,Z2893,(R (R Z4845 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27841 ok27841)
