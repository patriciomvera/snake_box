import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s31142 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 9002947946860493013028) (lf 57349)) (node (lf 88859811120685952352403462) (lf 7895990175650529263644) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98530627489893313900199942) (lf 9298276011418640646208) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1621361843598295112) (lf 1130534361642156102) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 13355901063) (lf 123156241842192) (lf 13355901063) (lf 13355901063)) (node (lf 7010555477762724118670) (lf 9150593953745941037086) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 990906280788394124) (lf 1130512367248523272) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 2007157) (lf 6789194527430081380360) (lf 2007157) (lf 2007157))) (node (node (lf 10035389090457605750792) (lf 98966985883700) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 93694038668630720082395158) (lf 136354475212896) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 991319) (lf 1130494775867523092) (lf 991319) (lf 991319)) (node (lf 991289) (lf 6051198666989325418510) (lf 991289) (lf 991289))) (node (node (lf 253979) (lf 12214255632) (lf 253979) (lf 253979)) (node (lf 4094074925) (lf 7379517383576880857140) (lf 4094074925) (lf 4094074925)) (node (lf 843811) (lf 936839992360697894) (lf 843811) (lf 843811)) (node (lf 3162391) (lf 7305739396888977145876) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335431) (lf 3260777) (lf 7674728341350577111096) (lf 1335431)) (node (lf 8633859947400709554314) (lf 9298275991627431346204) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436416071) (lf 1008916276150272072) (lf 5436416071) (lf 5436416071)) (node (lf 1941613) (lf 1130534363923857512) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 810737553727979550) (lf 13624270987) (lf 13624270987)) (node (lf 11879702701) (lf 11543756844) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632502259728) (lf 698140415009931276) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 136905641205973) (lf 7674737322161552801800) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 46732801187861) (lf 1116999922857476160) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 864785694911365164) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827027) (lf 1071941933398343700) (lf 1827027) (lf 1827027)) (node (lf 2072827) (lf 6789140487533087719438) (lf 2072827) (lf 2072827))) (node (node (lf 10551960965571011592206) (lf 1135002771930857488) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9298023808193998979228) (lf 8265105214304626065460) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7315726437) (lf 891809493645049904) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 6789194535126662774806) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3211639) (lf 8560226107782356140102) (lf 2483200005)) (node (lf 97318390243469) (lf 7379472335485979164702) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614661) (lf 9298167936022699835476) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127590573) (lf 5239505895649074839560) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11611119757) (lf 12215148598) (lf 11611119757) (lf 11611119757)) (node (lf 31339638464533) (lf 123157516910646) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852433429) (lf 1130533258238197772) (lf 7852433429) (lf 7852433429)) (node (lf 113039213253971786519593046) (lf 6051198665889813790732) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 5838659603) (lf 1008923977362178134) (lf 5838659603) (lf 5838659603)) (node (lf 136902151184567) (lf 7084360467899201519662) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843421) (lf 936833944711200790) (lf 1843421) (lf 1843421)) (node (lf 8523849793) (lf 9076590795872761413646) (lf 8523849793) (lf 8523849793))) (node (node (lf 15033680028) (lf 954873077803057168) (lf 15033680028) (lf 15033680028)) (node (lf 12819292319) (lf 9150485880549023481910) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 891813891691561016) (lf 15906676901) (lf 15906676901)) (node (lf 3506479) (lf 7231871364596804927524) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617319431) (lf 3506559) (lf 2617319431) (lf 2617319431)) (node (lf 25841409253391) (lf 819742002056183838) (lf 25841409253391) (lf 25841409253391)) (node (lf 1925323) (lf 698136016694919176) (lf 1925323) (lf 1925323)) (node (lf 15906513073) (lf 8707502788712033533960) (lf 15906513073) (lf 15906513073))) (node (node (lf 95668115988618) (lf 810742501865848876) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702591025301) (lf 138551887888456) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426780905495) (lf 1130504671069667342) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147509) (lf 7305649320498383061004) (lf 8121147509) (lf 8121147509))) (node (node (lf 963870385950048390) (lf 711654505045000208) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564851) (lf 1135002771931119662) (lf 1564851) (lf 1564851)) (node (lf 6375989279) (lf 936838892849070116) (lf 6375989279) (lf 6375989279)) (node (lf 3514795) (lf 6125057704176870785044) (lf 3514795) (lf 3514795))) (node (node (lf 10773348923200854310916) (lf 6715326497336932417564) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663171) (lf 9298059838636526469184) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 1130531062973005892) (lf 16577798375) (lf 16577798375)) (node (lf 3522875) (lf 7674674287159932289060) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548869) (lf 3293521) (lf 9076861023945032040484) (lf 548869)) (node (lf 819750800901554310) (lf 8264952078723155656732) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023060679) (lf 1117002666804363336) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712016101) (lf 1130538759688732742) (lf 16712016101) (lf 16712016101))) (node (node (lf 1140924423) (lf 734173611149213724) (lf 1140924423) (lf 1140924423)) (node (lf 8781505959783715618958) (lf 1116979577463177246) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1062970472298741900) (lf 1130531058946473992) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 68727329169461) (lf 7231952413996934955016) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10134659219) (lf 1116991674574110772) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 16644030584) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 991317) (lf 828743703551475732) (lf 991317) (lf 991317)) (node (lf 136905775456441) (lf 9002677718788222386190) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269899) (lf 14227767312) (lf 1269899) (lf 1269899)) (node (lf 8389107757) (lf 7822284277342989189172) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 1062940781927301158) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 9002947938064399990804) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3178861) (lf 9076689898154307928120) (lf 1597579)) (node (lf 24741897609229) (lf 95668115193886) (lf 24741897609229) (lf 24741897609229)) (node (lf 4899528713) (lf 1135023662652096590) (lf 4899528713) (lf 4899528713)) (node (lf 1639378441399468076) (lf 1071986464089030764) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 24740957888523) (lf 89620801503262) (lf 24740957888523) (lf 24740957888523)) (node (lf 1466419) (lf 11677581358) (lf 1466419) (lf 1466419)) (node (lf 1843409) (lf 1130494775330652172) (lf 1843409) (lf 1843409)) (node (lf 139104664330421) (lf 9002902895471056437256) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99516339626117) (lf 107215269642304) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558581) (lf 94566456344620) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728715) (lf 1107970730417373204) (lf 1728715) (lf 1728715)) (node (lf 8389566573) (lf 8560027918612425900046) (lf 8389566573) (lf 8389566573))) (node (node (lf 10671546511) (lf 954862082686615568) (lf 10671546511) (lf 10671546511)) (node (lf 4362592287) (lf 1008905281033994292) (lf 4362592287) (lf 4362592287)) (node (lf 7852630117) (lf 1044931880975925296) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 7231952421693516349462) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3342711) (lf 9076861061328427384936) (lf 10000343173)) (node (lf 103915460010125) (lf 7379481342685233922078) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912455614601) (lf 9150593984532266614870) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503516619794991923246) (lf 6789032397843495747592) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 43432789811215) (lf 14228414548) (lf 43432789811215) (lf 43432789811215)) (node (lf 93089501971846011145191444) (lf 12885540928) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470204565) (lf 1130537656284774412) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775440087) (lf 6051207673089068548108) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 30238650327059) (lf 1117015863829921888) (lf 30238650327059) (lf 30238650327059)) (node (lf 136351858475188) (lf 7379517380278345973806) (lf 136351858475188) (lf 136351858475188)) (node (lf 16980353237) (lf 1062934734277804054) (lf 16980353237) (lf 16980353237)) (node (lf 8389599329) (lf 9076626824669780443150) (lf 8389599329) (lf 8389599329))) (node (node (lf 15033958556) (lf 117653516173328) (lf 15033958556) (lf 15033958556)) (node (lf 11806208975238779568176) (lf 1008906378532208694) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892455) (lf 1044936279022436408) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 8707610890496253411364) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4764852231) (lf 1335312) (lf 4764852231) (lf 4764852231)) (node (lf 91276186993368266130636814) (lf 9298059819944828796958) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15906463941) (lf 698140414741495816) (lf 15906463941) (lf 15906463941)) (node (lf 1071986469257216176) (lf 6493920521460625080328) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 26939175854093) (lf 1008900885470511148) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002857885867424759972) (lf 16643981390) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951430) (lf 936833944174329870) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 991351) (lf 9002749775282748817420) (lf 991351) (lf 991351))) (node (node (lf 3825393685) (lf 900805692213133328) (lf 3825393685) (lf 3825393685)) (node (lf 1466539) (lf 9298113871936450363438) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 1062939682415673380) (lf 14967038111) (lf 14967038111)) (node (lf 3293449) (lf 7305649324896429572116) (lf 3293449) (lf 3293449))) (node (node (lf 125906229502117) (lf 95667980976156) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953868501719538221060) (lf 1135012667535769664) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040911047) (lf 1130534361507938372) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 7305793448880598712356) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 7231952435987167510576) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 864776898818342940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035937878814244998) (lf 9150539933640156676168) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925227) (lf 1071971070926241872) (lf 1925227) (lf 1925227))) (node (node (lf 109960357789828) (lf 864780749122306076) (lf 109960357789828) (lf 109960357789828)) (node (lf 26941189365777) (lf 105564659515436) (lf 26941189365777) (lf 26941189365777)) (node (lf 61028331806735) (lf 1130534357481406472) (lf 61028331806735) (lf 61028331806735)) (node (lf 112434676557187076642734132) (lf 9076626821371245559816) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14161207443) (lf 963870386754863158) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 7379508371979579588652) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449786155080) (lf 891797948303196180) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 136905708437688) (lf 6789077437138304417806) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10478164998020038606860) (lf 16912449552) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559197) (lf 864790092957876276) (lf 12953559197) (lf 12953559197)) (node (lf 1990887) (lf 1098969578946330662) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 6789140491931134230550) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3244399) (lf 9076843020541638803512) (lf 1089541)) (node (lf 33538124849165) (lf 109961766567966) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535120437257) (lf 117656200593486) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127639725) (lf 1108015258624950299) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9887580933094851559428) (lf 1134996726899245086) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16308936883) (lf 138550143057966) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 1130504670935449612) (lf 14295916691) (lf 14295916691)) (node (lf 9150688575524852891828) (lf 9076861008551869251592) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 810733704834072708) (lf 109964250038344) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524816023607) (lf 9150548925446248644652) (lf 66524816023607) (lf 66524816023607)) (node (lf 1663131) (lf 792718756635082774) (lf 1663131) (lf 1663131)) (node (lf 1139548161054703804) (lf 9076536752677232869390) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14966579343) (lf 900819985864507408) (lf 14966579343) (lf 14966579343)) (node (lf 8523341879) (lf 7822284278442500816950) (lf 8523341879) (lf 8523341879)) (node (lf 7852564517) (lf 1071953478740197424) (lf 7852564517) (lf 7852564517)) (node (lf 3326247) (lf 9076626829067826954262) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3375485) (lf 11074117765) (lf 11074117765)) (node (lf 8707655931444491223180) (lf 9297942726354516951070) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595131529) (lf 9298276029010826690656) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960233) (lf 5534662808028219293704) (lf 16040960233) (lf 16040960233))) (node (node (lf 81605370651179753903570950) (lf 16644333688) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 101716973740181) (lf 136352327729216) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098995421161226388) (lf 698140415144149006) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 135805189939383) (lf 7305586270103599759372) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118208171532435) (lf 123156242088032) (lf 118208171532435) (lf 118208171532435)) (node (lf 516147) (lf 9298023799943902789678) (lf 516147) (lf 516147)) (node (lf 16980353181) (lf 1107970730551590934) (lf 16980353181) (lf 16980353181)) (node (lf 3162371) (lf 9076689875064563744782) (lf 3162371) (lf 3162371))) (node (node (lf 1368227) (lf 1135023662652096528) (lf 1368227) (lf 1368227)) (node (lf 12953559225) (lf 954863185017077814) (lf 12953559225) (lf 12953559225)) (node (lf 7047274535) (lf 1071957876786708536) (lf 7047274535) (lf 7047274535)) (node (lf 3359031) (lf 7305703376888051138596) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9597689991) (lf 98966985670672) (lf 9597689991) (lf 9597689991)) (node (lf 97318524477583) (lf 1134993975838097438) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027366541) (lf 1130494775062216712) (lf 14027366541) (lf 14027366541)) (node (lf 1990771) (lf 6493929528659879837704) (lf 1990771) (lf 1990771))) (node (node (lf 44533509398543) (lf 810743601377476654) (lf 44533509398543) (lf 44533509398543)) (node (lf 9002857885867424645268) (lf 123159530176596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553853078) (lf 1071941932995690510) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147449) (lf 7674638245168773726220) (lf 8121147449) (lf 8121147449))) (node (node (lf 466967) (lf 819741997224149008) (lf 466967) (lf 466967)) (node (lf 2056363) (lf 963865986225324078) (lf 2056363) (lf 2056363)) (node (lf 15101305041) (lf 1107975678689460260) (lf 15101305041) (lf 15101305041)) (node (lf 3244301) (lf 9002749779680795328532) (lf 3244301) (lf 3244301))) (node (node (lf 1026915284114751620) (lf 109961632350236) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369576645) (lf 9298113881832055013440) (lf 15369576645) (lf 15369576645)) (node (lf 15503777959) (lf 1130538759554515012) (lf 15503777959) (lf 15503777959)) (node (lf 3260741) (lf 7674737337554715590692) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3228003) (lf 7674737344151785357360) (lf 1335429)) (node (lf 11611234443) (lf 8265105201110486532124) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453701) (lf 9298122893429356281928) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726059) (lf 1130538760359821392) (lf 15906726059) (lf 15906726059))) (node (node (lf 1138699) (lf 1134996726765027356) (lf 1138699) (lf 1138699)) (node (lf 1369121227842879504) (lf 117659287601196) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53331750412305) (lf 1130538755527983112) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104664576213) (lf 8707745983091911983112) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46731190509587) (lf 100066497904694) (lf 46731190509587) (lf 46731190509587)) (node (lf 135801968320663) (lf 7896026213243641315372) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 1044920335634071572) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 8781325797102559870990) (lf 2056315) (lf 2056315))) (node (node (lf 12684861581) (lf 94566456066064) (lf 12684861581) (lf 12684861581)) (node (lf 16980091061) (lf 900818889976905780) (lf 16980091061) (lf 16980091061)) (node (lf 1925283) (lf 828759098861748272) (lf 1925283) (lf 1925283)) (node (lf 3440927) (lf 8560027923010472411158) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3178869) (lf 7674737355146901635140) (lf 4630585349)) (node (lf 97318390292645) (lf 136350046027806) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047094345) (lf 138546921832526) (lf 7047094345) (lf 7047094345)) (node (lf 15906676909) (lf 1130537662861443182) (lf 15906676909) (lf 15906676909))) (node (node (lf 11610988683) (lf 11678277678) (lf 11610988683) (lf 11610988683)) (node (lf 8929043885775664726162) (lf 136351522422836) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 936833944040112140) (lf 1744981) (lf 1744981)) (node (lf 69827109511255) (lf 6789041407241773760524) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7822230220957683957892) (lf 1117009266760155220) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120639541) (lf 1008900882987483180) (lf 8120639541) (lf 8120639541)) (node (lf 8389369941) (lf 882790749182656534) (lf 8389369941) (lf 8389369941)) (node (lf 8523800687) (lf 9076545759876487626766) (lf 8523800687) (lf 8523800687))) (node (node (lf 15100797085) (lf 954868679756480528) (lf 15100797085) (lf 15100797085)) (node (lf 12953575607) (lf 900819986267308086) (lf 12953575607) (lf 12953575607)) (node (lf 15638241477) (lf 1107982275759226928) (lf 15638241477) (lf 15638241477)) (node (lf 3506477) (lf 9076734915458884042774) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (node (lf 26941189349415) (lf 819741998834958366) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560226109437932765320) (lf 137997836312584) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040927409) (lf 6789041405042750504968) (lf 16040927409) (lf 16040927409))) (node (node (lf 96217938911367) (lf 1335422) (lf 96217938911367) (lf 96217938911367)) (node (lf 103916265447573) (lf 116561655005256) (lf 103916265447573) (lf 103916265447573)) (node (lf 7986667591) (lf 1130494775464869902) (lf 7986667591) (lf 7986667591)) (node (lf 9150697582724241866934) (lf 6125057699778824273932) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 118209782210711) (lf 136350381621368) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548467) (lf 9298059828740921819182) (lf 1548467) (lf 1548467)) (node (lf 6376054863) (lf 828752501791981604) (lf 6376054863) (lf 6376054863)) (node (lf 3293443) (lf 6789077440436839301140) (lf 3293443) (lf 3293443))) (node (node (lf 29140078338053) (lf 136347898544144) (lf 29140078338053) (lf 29140078338053)) (node (lf 565315) (lf 9298167919530025418806) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 891820488761327684) (lf 7986798663) (lf 7986798663)) (node (lf 3391803) (lf 8781442902787499622436) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134610055) (lf 109955995164688) (lf 10134610055) (lf 10134610055)) (node (lf 131403384971407) (lf 9298113863140357341214) (lf 131403384971407) (lf 131403384971407)) (node (lf 15906611397) (lf 1130504670667014152) (lf 15906611397) (lf 15906611397)) (node (lf 16577880275) (lf 7231862342004387381256) (lf 16577880275) (lf 16577880275))) (node (node (lf 44533509398537) (lf 1116988376039227438) (lf 44533509398537) (lf 44533509398537)) (node (lf 65424767508519) (lf 123159664394326) (lf 65424767508519) (lf 65424767508519)) (node (lf 712789) (lf 698140415546802196) (lf 712789) (lf 712789)) (node (lf 66528306077753) (lf 8560181039900245147660) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 466953) (lf 86869874556944) (lf 466953) (lf 466953)) (node (lf 4362575925) (lf 9298276001523035996206) (lf 4362575925) (lf 4362575925)) (node (lf 942181) (lf 882796796832153638) (lf 942181) (lf 942181)) (node (lf 3375377) (lf 7674638249566820237332) (lf 3375377) (lf 3375377))) (node (node (lf 10846928735012479320070) (lf 136349911810076) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670170696942895236) (lf 963875881829974080) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1621361843598311524) (lf 1130531063107223622) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3211591) (lf 9002902910864219226148) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90117) (lf 3178833) (lf 9076734923155465437220) (lf 90117)) (node (lf 100617059360903) (lf 783712105525526556) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217785703672605851654) (lf 1116998269160849472) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016103) (lf 1098987171132375110) (lf 16712016103) (lf 16712016103))) (node (node (lf 13356032135) (lf 136350381572112) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959783715651750) (lf 9298167906335885885470) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062963874826322060) (lf 936833943771676680) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 68727597867093) (lf 7231916385199915925512) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10035389090457605734408) (lf 954862087988478004) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 93696104730989123407855654) (lf 138553498501216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510256201) (lf 792718756500865044) (lf 6510256201) (lf 6510256201)) (node (lf 8121032761) (lf 6493920524759159963662) (lf 8121032761) (lf 8121032761))) (node (node (lf 1286299) (lf 12885426192) (lf 1286299) (lf 1286299)) (node (lf 4094074909) (lf 8264961099116549947444) (lf 4094074909) (lf 4094074909)) (node (lf 106994141370981130044981282) (lf 1130517866820010022) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277079) (lf 7674674278363839266836) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597575) (lf 3309929) (lf 9076680890955053170744) (lf 1597575)) (node (lf 1417261) (lf 1116978477951549468) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 9298276015816687157320) (lf 57729796874311) (lf 57729796874311)) (node (lf 13429788191944845590572) (lf 1130537662458789992) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7453250302387237781643) (lf 864780749256523806) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953460911) (lf 100067235512366) (lf 12953460911) (lf 12953460911)) (node (lf 1513262256791027728) (lf 738675560435449868) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 136905641205941) (lf 8560181037701221892104) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 99516339626131) (lf 1135012670153392192) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651826838) (lf 7822320301741961707564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827019) (lf 1130534358286712852) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 7231862345302922264590) (lf 2056435) (lf 2056435))) (node (node (lf 10551960982613777399830) (lf 95665967710224) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564735) (lf 963869284760207412) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 1130512369932877872) (lf 7852597349) (lf 7852597349)) (node (lf 3227941) (lf 7305703369191469744150) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 9076734941847163109446) (lf 4630683653)) (node (lf 130304007577765) (lf 7895981169550786134046) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147973) (lf 9298276022413756923988) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980484269) (lf 5460866824533992112136) (lf 16980484269) (lf 16980484269))) (node (node (lf 774704907278172292) (lf 12886237248) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325255864357) (lf 136351656640566) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 1071941932861472780) (lf 64327135043605) (lf 64327135043605)) (node (lf 113038991888536552793096246) (lf 6493920523659648335884) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 3691241495) (lf 1117010366271782998) (lf 3691241495) (lf 3691241495)) (node (lf 136902151184565) (lf 8264952088618760306734) (lf 136902151184565) (lf 136902151184565)) (node (lf 16980386013) (lf 1130517865746268182) (lf 16980386013) (lf 16980386013)) (node (lf 8523817057) (lf 7674674275065304383502) (lf 8523817057) (lf 8523817057))) (node (node (lf 123158188507292) (lf 963880277192015888) (lf 123158188507292) (lf 123158188507292)) (node (lf 12819226783) (lf 9298059833138968330294) (lf 12819226783) (lf 12819226783)) (node (lf 16443547845) (lf 1130512370469748792) (lf 16443547845) (lf 16443547845)) (node (lf 3178801) (lf 7305658340891777351716) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4764803079) (lf 3539327) (lf 4764803079) (lf 4764803079)) (node (lf 61026049810471) (lf 7822320294045380313118) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663115) (lf 1130481580922486792) (lf 1663115) (lf 1663115)) (node (lf 15638077617) (lf 8781289765007005958152) (lf 15638077617) (lf 15638077617))) (node (node (lf 95668115988614) (lf 819749701120606252) (lf 95668115988614) (lf 95668115988614)) (node (lf 103915996881045) (lf 13422805064) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 882790748645785614) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440393833) (lf 7674584201973245181964) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 963870386419851398) (lf 10469212176) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564843) (lf 95665967972398) (lf 1564843) (lf 1564843)) (node (lf 8523603999) (lf 1130517866685792292) (lf 8523603999) (lf 8523603999)) (node (lf 3178761) (lf 6493992585651732906004) (lf 3178761) (lf 3178761))) (node (node (lf 10773348927598900822020) (lf 711654508266242076) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1728707) (lf 900825487046672448) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 1062957274601717828) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 8560118002699601379364) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 90119) (lf 3211609) (lf 9076870031144286797860) (lf 90119)) (node (lf 1035927981531652258) (lf 7379517370382741323804) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 118210990497927) (lf 1135017065582280776) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241481) (lf 1044949473161969744) (lf 15638241481) (lf 15638241481))) (node (node (lf 4899086345) (lf 10940022812) (lf 4899086345) (lf 4899086345)) (node (lf 8781505959233624260750) (lf 1134993975972691998) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523139655) (lf 1062934733338279944) (lf 44535523139655) (lf 44535523139655)) (node (lf 112434676557187077582389300) (lf 7305739390291907379208) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12013707411) (lf 1135006073083625524) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 16912466044) (lf 101717107957927) (lf 101717107957927)) (node (lf 794697) (lf 1130504671472320532) (lf 794697) (lf 794697)) (node (lf 136905641238713) (lf 6051207674188580175886) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1286173) (lf 14362001424) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 8265006135112823734324) (lf 8389107741) (lf 8389107741)) (node (lf 1876163) (lf 1130533259983028262) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 9076861015148939018260) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3195245) (lf 8560226100085774745656) (lf 1335443)) (node (lf 26941055082509) (lf 98966650126366) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259986953) (lf 116556688949326) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980484331) (lf 1130534364192292972) (lf 16980484331) (lf 16980484331))) (node (node (lf 15944059559941) (lf 954852741804097566) (lf 15944059559941) (lf 15944059559941)) (node (lf 3691421747) (lf 116559910174766) (lf 3691421747) (lf 3691421747)) (node (lf 15101206729) (lf 792718755963994124) (lf 15101206729) (lf 15101206729)) (node (lf 9298276040563618513108) (lf 9076689871766028861448) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 117108525670533) (lf 109964249645128) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825655861) (lf 7896161321232462676012) (lf 3825655861) (lf 3825655861)) (node (lf 2056403) (lf 738675561106538518) (lf 2056403) (lf 2056403)) (node (lf 8389500989) (lf 8707601871202370748430) (lf 8389500989) (lf 8389500989))) (node (node (lf 12819095703) (lf 1116991671687872528) (lf 12819095703) (lf 12819095703)) (node (lf 8523358271) (lf 1116991672091082804) (lf 8523358271) (lf 8523358271)) (node (lf 7315693637) (lf 1130531061630828592) (lf 7315693637) (lf 7315693637)) (node (lf 3211559) (lf 7305739397988488773654) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 9076897090125446414440) (lf 11074084997)) (node (lf 130303739076749) (lf 783713201815928862) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 9298167937122211463254) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943791) (lf 7305541231908302716936) (lf 16040943791) (lf 16040943791))) (node (node (lf 43433863553039) (lf 14228676692) (lf 43433863553039) (lf 43433863553039)) (node (lf 93091568025198314593337380) (lf 116561118134336) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364932) (lf 1107970729880502284) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905775440055) (lf 6124994649384040972300) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 47830836371475) (lf 1117015865977405536) (lf 47830836371475) (lf 47830836371475)) (node (lf 136352328261814) (lf 7896026214343152943150) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832803997) (lf 1071941933532561430) (lf 14832803997) (lf 14832803997)) (node (lf 8389599297) (lf 7674737325460087685134) (lf 8389599297) (lf 8389599297))) (node (node (lf 303139) (lf 138546787237904) (lf 303139) (lf 303139)) (node (lf 106115691389105) (lf 8265096208204882935862) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449944167) (lf 1130531062167699512) (lf 7449944167) (lf 7449944167)) (node (lf 3375413) (lf 8781397866791225835556) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617434119) (lf 1597456) (lf 2617434119) (lf 2617434119)) (node (lf 91277957943850287122169870) (lf 900806795349000222) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13624713357) (lf 1130485978969063432) (lf 13624713357) (lf 13624713357)) (node (lf 130857723101360) (lf 6789068426640514777096) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 44531361898509) (lf 1116987276527599660) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424759956) (lf 16912449614) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999917328870719638) (lf 1130517865209397262) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147449) (lf 7305658327697637818380) (lf 8121147449) (lf 8121147449))) (node (node (lf 188437) (lf 954848888546885648) (lf 188437) (lf 188437)) (node (lf 1466523) (lf 954858786970566702) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 1130533259848810532) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 7674584206371291693076) (lf 3326217) (lf 3326217))) (node (node (lf 125905692565637) (lf 98966515908636) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940559313576148996) (lf 105561572622400) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911015) (lf 1098986071620747332) (lf 16040911015) (lf 16040911015)) (node (lf 3178821) (lf 7674728330355460833316) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 7305739412282139934768) (lf 1106053)) (node (lf 1400875) (lf 7822320292945868685340) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 9298113886230101524552) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 1130534362313244752) (lf 7449976939) (lf 7449976939))) (node (node (lf 109960357789828) (lf 900809546141335580) (lf 109960357789828) (lf 109960357789828)) (node (lf 35737416622097) (lf 109962706092076) (lf 35737416622097) (lf 35737416622097)) (node (lf 61028197523471) (lf 1098963530357309448) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104933028083) (lf 7305793433487435923464) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7748434236364146507923) (lf 1008906383028650038) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 7896017206044386557996) (lf 135802102669479) (lf 135802102669479)) (node (lf 778333) (lf 1130512368053829652) (lf 778333) (lf 778333)) (node (lf 1121531563521933496) (lf 7305586271203111387150) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 85837127663780156267462668) (lf 1032208) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980123837) (lf 7822320306140008218676) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 1130537658029604902) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 7231862349700968775702) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3285391) (lf 9076861034940148318264) (lf 872488965)) (node (lf 59926403915789) (lf 10603839518) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028805) (lf 123153758814286) (lf 7047028805) (lf 7047028805)) (node (lf 15906726061) (lf 1108015261108060268) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887652990688889487364) (lf 89620801896478) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282388627) (lf 11677974574) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 882790748511567884) (lf 16309215443) (lf 16309215443)) (node (lf 9298262528114529304756) (lf 5534662810227242549260) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 954848892909928580) (lf 963886881576763476) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120639543) (lf 963864886713696300) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956932425629850) (lf 1130500273559961622) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1139548161054572732) (lf 6494001589552452780046) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14966841503) (lf 1116992771199516688) (lf 14966841503) (lf 14966841503)) (node (lf 4228243487) (lf 7896071254737473241142) (lf 4228243487) (lf 4228243487)) (node (lf 6778560549) (lf 1130534360165761072) (lf 6778560549) (lf 6778560549)) (node (lf 3375405) (lf 8560172038198548529174) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486540) (lf 783713205037154334) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035209) (lf 1117015861346893920) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960209) (lf 6051171642093026263048) (lf 16040960209) (lf 16040960209))) (node (node (lf 81605370723237347941498886) (lf 16644595832) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 134702591025331) (lf 138551351017536) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002017000365523092) (lf 738675560569667598) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1117028513516142806) (lf 7674521151578461880332) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 118209782145171) (lf 123158389571680) (lf 118209782145171) (lf 118209782145171)) (node (lf 417835) (lf 864786794422992942) (lf 417835) (lf 417835)) (node (lf 1826911) (lf 747687708499165220) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 9076861011850404134926) (lf 3187075) (lf 3187075))) (node (node (lf 1400995) (lf 116556688949264) (lf 1400995) (lf 1400995)) (node (lf 12953559217) (lf 8265105215404137693238) (lf 12953559217) (lf 12953559217)) (node (lf 7986864231) (lf 1130534360702631992) (lf 7986864231) (lf 7986864231)) (node (lf 3408183) (lf 7674638258362913259556) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10134560903) (lf 100066497314832) (lf 10134560903) (lf 10134560903)) (node (lf 131403519221927) (lf 86869874950174) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906611409) (lf 792718755695558664) (lf 15906611409) (lf 15906611409)) (node (lf 7986913395) (lf 6789077433839769534472) (lf 7986913395) (lf 7986913395))) (node (node (lf 26939175837705) (lf 819750800632234030) (lf 26939175837705) (lf 26939175837705)) (node (lf 1499191) (lf 136353669906516) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1130534357884059662) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131113) (lf 7674674273965792755724) (lf 8121131113) (lf 8121131113))) (node (node (lf 3825377289) (lf 900806791724777488) (lf 3825377289) (lf 3825377289)) (node (lf 2056347) (lf 9150593962542034059310) (lf 2056347) (lf 2056347)) (node (lf 123709958095056) (lf 792724804284579878) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162383) (lf 6789149498030877360148) (lf 3162383) (lf 3162383))) (node (node (lf 1026919682161262724) (lf 116558702215196) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13490495621) (lf 954868682575216704) (lf 13490495621) (lf 13490495621)) (node (lf 9076870068535266164902) (lf 936857584546742342) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293509) (lf 8560181053094384680996) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 9076689893756261417008) (lf 1597573)) (node (lf 15772000427) (lf 9150593952646429409308) (lf 15772000427) (lf 15772000427)) (node (lf 4899528773) (lf 963880279876485192) (lf 4899528773) (lf 4899528773)) (node (lf 16040943819) (lf 1062977065811017832) (lf 16040943819) (lf 16040943819))) (node (node (lf 1006739467) (lf 89620667678748) (lf 1006739467) (lf 1006739467)) (node (lf 1369129474381430800) (lf 123156845821996) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1513262256791076936) (lf 698136016963354636) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 139104933028069) (lf 8781532959386884407304) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3557007381) (lf 954868685058244672) (lf 3557007381) (lf 3557007381)) (node (lf 7010591510958326464662) (lf 8264961094718503436332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810635) (lf 1130531059751780372) (lf 1810635) (lf 1810635)) (node (lf 1024123) (lf 9076473702282449567758) (lf 1024123) (lf 1024123))) (node (node (lf 8117414155484147122316) (lf 900815587817930768) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 8265096207105371308084) (lf 12684992669) (lf 12684992669)) (node (lf 1990819) (lf 1130504673351368752) (lf 1990819) (lf 1990819)) (node (lf 3473695) (lf 8707601875600417259542) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409392645) (lf 3195253) (lf 8560181070686570725444) (lf 1409392645)) (node (lf 97318390292621) (lf 138549069316126) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436416009) (lf 8265105231896812109908) (lf 5436416009) (lf 5436416009)) (node (lf 2072813) (lf 1108016360619688046) (lf 2072813) (lf 2072813))) (node (node (lf 95118293049477) (lf 13087653934) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 138550545711156) (lf 1482805) (lf 1482805)) (node (lf 64327135158293) (lf 1044920335097200652) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827109511223) (lf 7305550241306580729868) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 954862087519248516) (lf 1117009268907638868) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8120705081) (lf 9298276000423524368428) (lf 8120705081) (lf 8120705081)) (node (lf 6241820701) (lf 1130511268676403222) (lf 6241820701) (lf 6241820701)) (node (lf 115457101795695841518534718) (lf 6789194530728616263694) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15101075615) (lf 1008911876090232848) (lf 15101075615) (lf 15101075615)) (node (lf 12953575599) (lf 7822320307239519846454) (lf 12953575599) (lf 12953575599)) (node (lf 15638241445) (lf 1130538758212337712) (lf 15638241445) (lf 15638241445)) (node (lf 3359023) (lf 9076861016248450646038) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 26941189316623) (lf 8264961087021922041886) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044945627757707400) (lf 129752774959212) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040730801) (lf 7305550239107557474312) (lf 16040730801) (lf 16040730801))) (node (node (lf 783713206178758790) (lf 1032259) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702859493557) (lf 117661166649416) (lf 134702859493557) (lf 134702859493557)) (node (lf 5839052823) (lf 792718756098211854) (lf 5839052823) (lf 5839052823)) (node (lf 1117028512710705334) (lf 6493992581253686394892) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 819742003734659206) (lf 136352529105016) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548459) (lf 954858784151945262) (lf 1548459) (lf 1548459)) (node (lf 8523604055) (lf 882795697320525860) (lf 8523604055) (lf 8523604055)) (node (lf 3326211) (lf 7305586274501646270484) (lf 3326211) (lf 3326211))) (node (node (lf 55528894341157) (lf 138546921832464) (lf 55528894341157) (lf 55528894341157)) (node (lf 581699) (lf 1008906380545622070) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 1130512371275055172) (lf 7986798631) (lf 7986798631)) (node (lf 3440955) (lf 9002803831672416895012) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208351879) (lf 109964249595920) (lf 11208351879) (lf 11208351879)) (node (lf 131404458746023) (lf 8265105202209998159902) (lf 131404458746023) (lf 131404458746023)) (node (lf 15906414733) (lf 882790748243132424) (lf 15906414733) (lf 15906414733)) (node (lf 16577880243) (lf 7305649318299359805448) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035244958226898321416) (lf 1135002774548742190) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 65424767508503) (lf 136353804124246) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510272585) (lf 1130485979774369812) (lf 6510272585) (lf 6510272585)) (node (lf 8121131065) (lf 9076689873965052117004) (lf 8121131065) (lf 8121131065))) (node (node (lf 1261038683465875464) (lf 11543085072) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362575917) (lf 1116988373556199470) (lf 4362575917) (lf 4362575917)) (node (lf 827459) (lf 1130511269750145062) (lf 827459) (lf 827459)) (node (lf 3408145) (lf 8560081965106489327636) (lf 3408145) (lf 3408145))) (node (node (lf 10847144912193109418018) (lf 138548935098396) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1630279) (lf 9150593972437638709312) (lf 1630279) (lf 1630279)) (node (lf 1621353597059760200) (lf 1062958374113345606) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3227975) (lf 8560226089090658467876) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 8781695104366632828964) (lf 155653)) (node (lf 127005875364007) (lf 7084360458003596869660) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 1135012667670364224) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257865) (lf 1130537660177088582) (lf 15638257865) (lf 15638257865))) (node (node (lf 7305658333200028598407) (lf 138549404860432) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8781442908838841073806) (lf 1008893186406088734) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1062970472298791052) (lf 1130517864806744072) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 68727597867061) (lf 7305703361494888349704) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1204243) (lf 963869287243235380) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 15033417824) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794709) (lf 1130500273425743892) (lf 794709) (lf 794709)) (node (lf 136905775554793) (lf 6789068429939049660430) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1302683) (lf 13422362640) (lf 1302683) (lf 1302683)) (node (lf 8389107765) (lf 9150404814656219037748) (lf 8389107765) (lf 8389107765)) (node (lf 1892581) (lf 1044926383417786406) (lf 1892581) (lf 1892581)) (node (lf 3408153) (lf 9002839851673342902292) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1204363) (lf 3342697) (lf 7674737348549831868472) (lf 1204363)) (node (lf 26941055131685) (lf 1134992876461064220) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453641) (lf 1117002667207360584) (lf 44535120453641) (lf 44535120453641)) (node (lf 1639370194860933164) (lf 1108013062084804712) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1155085) (lf 900809546275553310) (lf 1155085) (lf 1155085)) (node (lf 12953460909) (lf 105564793733166) (lf 12953460909) (lf 12953460909)) (node (lf 15101206729) (lf 1130493675819008012) (lf 15101206729) (lf 15101206729)) (node (lf 136905641074869) (lf 8707754990291166740488) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117108525670547) (lf 1135014321366990912) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 9298059827641410191404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 1098963531162615828) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 7305649321597894688782) (lf 2056427) (lf 2056427))) (node (node (lf 10551960982613777399822) (lf 864790088797028368) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592311) (lf 9150593965840568942644) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 936845489918836784) (lf 7047258181) (lf 7047258181)) (node (lf 3309861) (lf 7674638250666331865110) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3277175) (lf 9076861042636729712710) (lf 4630814725)) (node (lf 103915728511117) (lf 8264916051025648255006) (lf 103915728511117) (lf 103915728511117)) (node (lf 110514274869385) (lf 1117009264277127252) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 5534653800828964536328) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 13423108168) (lf 1171471) (lf 1171471)) (node (lf 33538661720085) (lf 12214845494) (lf 33538661720085) (lf 33538661720085)) (node (lf 117112149942421) (lf 1130534357749841932) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775538391) (lf 6789068428839538032652) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 5838725143) (lf 1135024764781297750) (lf 5838725143) (lf 5838725143)) (node (lf 105565532897460) (lf 9297969756748374245422) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101304989) (lf 1044920335768289302) (lf 15101304989) (lf 15101304989)) (node (lf 8523817025) (lf 8707691943194918322190) (lf 8523817025) (lf 8523817025))) (node (node (lf 123158188507292) (lf 1008916274136809488) (lf 123158188507292) (lf 123158188507292)) (node (lf 1581121) (lf 900819989488533558) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 936849887965347896) (lf 16443547813) (lf 16443547813)) (node (lf 3211569) (lf 7674593222366639472676) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1543626759) (lf 109962102112323) (lf 1543626759) (lf 1543626759)) (node (lf 34637770711055) (lf 7896107270340352737310) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027415749) (lf 698139315229851656) (lf 14027415749) (lf 14027415749)) (node (lf 130857723298000) (lf 9002650693891923230728) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 783713206178758790) (lf 900814494413422636) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322458773) (lf 14362001486) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976533143) (lf 891797947900542990) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147509) (lf 8560027917512914272268) (lf 8121147509) (lf 8121147509))) (node (node (lf 7896026205551422750854) (lf 810733698323546128) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564827) (lf 8265096203806836424750) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 1044925283906158628) (lf 15101321431) (lf 15101321431)) (node (lf 3211529) (lf 6789140490831622602772) (lf 3211529) (lf 3211529))) (node (node (lf 88255274414894044026257412) (lf 711654511487467548) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1613893) (lf 963875879145553984) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 1130533261996294212) (lf 15638257831) (lf 15638257831)) (node (lf 3375425) (lf 8707691955289546227748) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548871) (lf 3277145) (lf 8781541983078813581350) (lf 548871)) (node (lf 1035923583015338118) (lf 9150449837458353291292) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035945575462789314) (lf 109959619133512) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16712016073) (lf 1130531063778312272) (lf 16712016073) (lf 16712016073))) (node (node (lf 9740205138888510980100) (lf 783715955829489692) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450033) (lf 95669054717996) (lf 1450033) (lf 1450033)) (node (lf 61028331806791) (lf 1130533257969762312) (lf 61028331806791) (lf 61028331806791)) (node (lf 112434676557187077582258228) (lf 7674674271766769500168) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14161191059) (lf 98966986276916) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 783720901618548780) (lf 105015777091751) (lf 105015777091751)) (node (lf 991329) (lf 882790749048438804) (lf 991329) (lf 991329)) (node (lf 136905708437736) (lf 6124994650483552600078) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10478020865789331144716) (lf 15033171984) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559221) (lf 9150449850652492824628) (lf 12953559221) (lf 12953559221)) (node (lf 1876131) (lf 1071947981182058534) (lf 1876131) (lf 1876131)) (node (lf 3440925) (lf 6125057705276382412822) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3244397) (lf 9076734934150581715000) (lf 1597587)) (node (lf 59926672416805) (lf 100066161770526) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436416069) (lf 1008923970718318670) (lf 5436416069) (lf 5436416069)) (node (lf 1941739) (lf 1099008061853302892) (lf 1941739) (lf 1941739))) (node (node (lf 24740957921293) (lf 1008895937332641822) (lf 24740957921293) (lf 24740957921293)) (node (lf 12282405043) (lf 123156980039726) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 1130500272888872972) (lf 14430150867) (lf 14430150867)) (node (lf 9298276040563618513076) (lf 8560226073697495678984) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 117110136348821) (lf 963880284506996808) (lf 117110136348821) (lf 117110136348821)) (node (lf 66524279136309) (lf 8265096202707324796972) (lf 66524279136309) (lf 66524279136309)) (node (lf 1728667) (lf 747682760361295894) (lf 1728667) (lf 1728667)) (node (lf 114852565098911132447113276) (lf 8781388847497343172622) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14966579351) (lf 1135006070465789968) (lf 14966579351) (lf 14966579351)) (node (lf 4228309039) (lf 1135006070600597556) (lf 4228309039) (lf 4228309039)) (node (lf 7315693605) (lf 1062946279485440048) (lf 7315693605) (lf 7315693605)) (node (lf 3227943) (lf 7674674279463350894614) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 9076870070726705397868) (lf 13221568645)) (node (lf 6936768500368374268044) (lf 7895990176750040891422) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035269) (lf 1008923972731666518) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911023) (lf 7674476113383164837896) (lf 16040911023) (lf 16040911023))) (node (node (lf 43433863667727) (lf 15033720928) (lf 43433863667727) (lf 43433863667727)) (node (lf 93091568025198314593337364) (lf 117660629778496) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 990909030104334484) (lf 1130538755796418572) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775308983) (lf 6493929530858903093260) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47832447049751) (lf 1135030262339436640) (lf 47832447049751) (lf 47832447049751)) (node (lf 136352328261812) (lf 8264961095818015064110) (lf 136352328261812) (lf 136352328261812)) (node (lf 2072797) (lf 1098963531296833558) (lf 2072797) (lf 2072797)) (node (lf 8389402689) (lf 8560181040999756775438) (lf 8389402689) (lf 8389402689))) (node (node (lf 319523) (lf 8456355856) (lf 319523) (lf 319523)) (node (lf 12953575609) (lf 9150539923744552026166) (lf 12953575609) (lf 12953575609)) (node (lf 7986815079) (lf 1062950677531951160) (lf 7986815079) (lf 7986815079)) (node (lf 3391797) (lf 6789194542823244169252) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764917767) (lf 94568939094032) (lf 4764917767) (lf 4764917767)) (node (lf 97318524510375) (lf 963857187447881758) (lf 97318524510375) (lf 97318524510375)) (node (lf 15906463885) (lf 738675560167014408) (lf 15906463885) (lf 15906463885)) (node (lf 130857454665904) (lf 7674512142180183867400) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 26939175854089) (lf 1135001675037114412) (lf 26939175854089) (lf 26939175854089)) (node (lf 9002839869819446395028) (lf 1032270) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951382) (lf 1044920335231418382) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147497) (lf 6789194529629104635916) (lf 8121147497) (lf 8121147497))) (node (node (lf 3825393673) (lf 85770362912784) (lf 3825393673) (lf 3825393673)) (node (lf 2056371) (lf 8265105211006091182126) (lf 2056371) (lf 2056371)) (node (lf 794705) (lf 1071946881670430756) (lf 794705) (lf 794705)) (node (lf 3178765) (lf 8560027921910960783380) (lf 3178765) (lf 3178765))) (node (node (lf 810742502000967812) (lf 100066027552796) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115941660810297348) (lf 7896161332227578953792) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781959) (lf 1130537660042870852) (lf 16577781959) (lf 16577781959)) (node (lf 3195205) (lf 8560172045895129923620) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 7674674293757002055728) (lf 1138821)) (node (lf 3154485291) (lf 8265096193911231774748) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575395639430) (lf 954873080621727816) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 109412288176133265261412394) (lf 1130537660848177232) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13422895238) (lf 1008895937198424092) (lf 13422895238) (lf 13422895238)) (node (lf 35737416605713) (lf 11543363628) (lf 35737416605713) (lf 35737416605713)) (node (lf 1712209) (lf 1130537656016338952) (lf 1712209) (lf 1712209)) (node (lf 136905641320661) (lf 7674728314962298044424) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1220629) (lf 1116992774085738550) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 8264952087519248678956) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608356753915930) (lf 936833944576983060) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905708339384) (lf 7674521152677973508110) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10537312397) (lf 94563234840592) (lf 10537312397) (lf 10537312397)) (node (lf 12685058221) (lf 8265042163909842763828) (lf 12685058221) (lf 12685058221)) (node (lf 1892515) (lf 1107976778201088038) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 7305649325995941199894) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3309935) (lf 9076870042139403075640) (lf 1409359877)) (node (lf 90671650296583557193433100) (lf 117658348077086) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 4899512329) (lf 1135043453861691470) (lf 4899512329) (lf 4899512329)) (node (lf 16980484325) (lf 1108015258960576620) (lf 16980484325) (lf 16980484325))) (node (node (lf 95118293049483) (lf 11544059948) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308953267) (lf 116560312827956) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 891797947766325260) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040562678857908) (lf 6051171644292049518604) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 954862087519248530) (lf 1008922875703066708) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362543157) (lf 9150593961442522431532) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 828747553654112278) (lf 1810525) (lf 1810525)) (node (lf 1139548160517701820) (lf 6789149494732342476814) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 8191210140077751713934) (lf 1135007169977434128) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 9150449851752004452406) (lf 8523341871) (lf 8523341871)) (node (lf 15906709733) (lf 1098975076504469552) (lf 15906709733) (lf 15906709733)) (node (lf 3391789) (lf 7674737329858134196246) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488437388) (lf 7379508364282998194206) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1044949476249747652) (lf 1135030259856408672) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040960177) (lf 6124958618387998687240) (lf 16040960177) (lf 16040960177))) (node (node (lf 81605370723245044590043142) (lf 16912769148) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 99517816152213) (lf 12885934144) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653250196) (lf 1130493675953225742) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1117028513516142774) (lf 8559964867118130970636) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 100615985488007) (lf 1135043456478969976) (lf 100615985488007) (lf 100615985488007)) (node (lf 94905178124558540946620442) (lf 900815588220796974) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523620447) (lf 792723704772952100) (lf 8523620447) (lf 8523620447)) (node (lf 3195139) (lf 6051207677487115059220) (lf 3195139) (lf 3195139))) (node (node (lf 1466531) (lf 1117015860944044048) (lf 1466531) (lf 1466531)) (node (lf 12953526449) (lf 963870384271835190) (lf 12953526449) (lf 12953526449)) (node (lf 7449927751) (lf 1130537659237564472) (lf 7449927751) (lf 7449927751)) (node (lf 3424567) (lf 8560081973902582349860) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208302727) (lf 105564055535632) (lf 11208302727) (lf 11208302727)) (node (lf 131403519221903) (lf 8265096195010743402526) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832771213) (lf 1130500272620437512) (lf 14832771213) (lf 14832771213)) (node (lf 16577896691) (lf 7674521149379438624776) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361882121) (lf 864786796906020910) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772796967) (lf 138552693194836) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839167561) (lf 1130537656418992142) (lf 5839167561) (lf 5839167561)) (node (lf 991349) (lf 9076626823570268815372) (lf 991349) (lf 991349))) (node (node (lf 172041) (lf 963857187447488528) (lf 172041) (lf 172041)) (node (lf 9224227824150015983770) (lf 9298167915131978907694) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843877) (lf 1130500274633703462) (lf 843877) (lf 843877)) (node (lf 3211535) (lf 6789194534027151147028) (lf 3211535) (lf 3211535))) (node (node (lf 8412526040113556504708) (lf 117658213859356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369674949) (lf 8265105220901695832128) (lf 15369674949) (lf 15369674949)) (node (lf 1908841) (lf 1130517868967493702) (lf 1908841) (lf 1908841)) (node (lf 3342661) (lf 8707755005684329529380) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 9076861030542101807152) (lf 1138823)) (node (lf 11745452171) (lf 9298167905236374257692) (lf 11745452171) (lf 11745452171)) (node (lf 57729259987013) (lf 9150593976835685220424) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 1130533264412213352) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597722763) (lf 10940039198) (lf 9597722763) (lf 9597722763)) (node (lf 1369129474381414416) (lf 136350985551916) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 12396644407632502259728) (lf 698139315498287116) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 139104933028053) (lf 9002893888271801679880) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5704491029) (lf 1008911880586788928) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651925158) (lf 819749698637578284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056413) (lf 1062934734143586324) (lf 2056413) (lf 2056413)) (node (lf 1040507) (lf 6125057700878335901710) (lf 1040507) (lf 1040507))) (node (node (lf 1302559) (lf 95662746484752) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 9150539922645040398388) (lf 16980091053) (lf 16980091053)) (node (lf 8929278100447367282850) (lf 882802294390292528) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 6789149499130388987926) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483134469) (lf 3228021) (lf 8560226106682844512324) (lf 2483134469)) (node (lf 95119232770189) (lf 10604232734) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874249) (lf 9150548947436481200212) (lf 57729796874249) (lf 57729796874249)) (node (lf 16980484269) (lf 1130538762373087342) (lf 16980484269) (lf 16980484269))) (node (node (lf 10537246853) (lf 12080930868) (lf 10537246853) (lf 10537246853)) (node (lf 31339638579237) (lf 12080627764) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852433477) (lf 1130531059214909452) (lf 7852433477) (lf 7852433477)) (node (lf 66528440148023) (lf 7674485122781442850828) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1237015) (lf 1135023665269669972) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 1116987274044571692) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369885) (lf 891797948437413910) (lf 8389369885) (lf 8389369885)) (node (lf 8523849849) (lf 7305703364793423233038) (lf 8523849849) (lf 8523849849))) (node (node (lf 15101075613) (lf 105561572507664) (lf 15101075613) (lf 15101075613)) (node (lf 12953575583) (lf 7896107283534492270646) (lf 12953575583) (lf 12953575583)) (node (lf 16443613413) (lf 882806692436803640) (lf 16443613413) (lf 16443613413)) (node (lf 3408175) (lf 6494001601647080685604) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060967) (lf 9150404802561591132190) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044949476249747592) (lf 698134917183275016) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906709713) (lf 7674485120582419595272) (lf 15906709713) (lf 15906709713))) (node (node (lf 86871016292486) (lf 1597566) (lf 86871016292486) (lf 86871016292486)) (node (lf 101716973625493) (lf 123158724870216) (lf 101716973625493) (lf 101716973625493)) (node (lf 7986667543) (lf 1130500273023090702) (lf 7986667543) (lf 7986667543)) (node (lf 1112522164304265398) (lf 6789140486433576091660) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 963857191810515078) (lf 138549404876924) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548443) (lf 963865983540903982) (lf 1548443) (lf 1548443)) (node (lf 6376054815) (lf 891802896575283236) (lf 6376054815) (lf 6376054815)) (node (lf 3350935) (lf 7674521155976508391444) (lf 3350935) (lf 3350935))) (node (node (lf 10773132750418740527108) (lf 86871887822876) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1614019) (lf 7822320312737077985344) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 936856485035114564) (lf 6912794663) (lf 6912794663)) (node (lf 3473723) (lf 9076590807967389319204) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355835527) (lf 10939383824) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 9150548917749667250206) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906611341) (lf 1130511267736879112) (lf 15906611341) (lf 15906611341)) (node (lf 16309182643) (lf 7674584199774221926408) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389073414974177288) (lf 95668451393582) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 65424633258023) (lf 138552827412566) (lf 65424633258023) (lf 65424633258023)) (node (lf 794711) (lf 738675560972320788) (lf 794711) (lf 794711)) (node (lf 991337) (lf 9076861010750892507148) (lf 991337) (lf 991337))) (node (node (lf 1269787) (lf 11677319184) (lf 1269787) (lf 1269787)) (node (lf 4362575901) (lf 1135002772065714222) (lf 4362575901) (lf 4362575901)) (node (lf 827427) (lf 891803996086911014) (lf 827427) (lf 827427)) (node (lf 3457297) (lf 8707655917696434176020) (lf 3457297) (lf 3457297))) (node (node (lf 10847144907794593103878) (lf 10470015004) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 47834058006599) (lf 9298167925027583557696) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196222757368004680) (lf 1130533262130511942) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3260743) (lf 8707800041680603316260) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 9003074047650059616292) (lf 286725)) (node (lf 127005338427527) (lf 7379508363183486566428) (lf 127005338427527) (lf 127005338427527)) (node (lf 98531217821735768159698950) (lf 963880277192065096) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835915977) (lf 1107994370387132486) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1122313) (lf 10939777040) (lf 1122313) (lf 1122313)) (node (lf 8781505959783715651726) (lf 9298275992726942973982) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1062970471896088716) (lf 1044920334828765192) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 66528305913909) (lf 7674638242969750470664) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1543675923) (lf 1008905283517022260) (lf 1543675923) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 138555109113976) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 696393) (lf 828747553519894548) (lf 696393) (lf 696393)) (node (lf 136905775554745) (lf 7674512145478718750734) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269907) (lf 638992) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 864790089736650804) (lf 4094009373) (lf 4094009373)) (node (lf 1925349) (lf 1130531060959739942) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 8560172037099036901396) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335435) (lf 3457387) (lf 8560181064089500958776) (lf 1335435)) (node (lf 26941055131661) (lf 94568603549726) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047028807) (lf 1135017065716875336) (lf 7047028807) (lf 7047028807)) (node (lf 1639378441399517228) (lf 1130538761970434152) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 24740152582155) (lf 900827138461597726) (lf 24740152582155) (lf 24740152582155)) (node (lf 105564995961004) (lf 109962840309806) (lf 105564995961004) (lf 105564995961004)) (node (lf 1712329) (lf 747682759690207244) (lf 1712329) (lf 1712329)) (node (lf 139104664461525) (lf 8781541966586139164680) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136283283) (lf 105564056043584) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515577) (lf 1008900880974069804) (lf 1515577) (lf 1515577)) (node (lf 1826971) (lf 1130537656821645332) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 7674584203072756809742) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572064459407374) (lf 900818886352863248) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592303) (lf 9298167918430513791028) (lf 4362592303) (lf 4362592303)) (node (lf 7047258149) (lf 1130517867491098672) (lf 7047258149) (lf 7047258149)) (node (lf 3326245) (lf 9076590800270807924758) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3309943) (lf 9076861048134287851600) (lf 9463472261)) (node (lf 130304007577741) (lf 9297933719155262193694) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035271) (lf 1135023662786642004) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826438094895) (lf 6493884492663606050824) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 25840603766799) (lf 13423370312) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987297813) (lf 109964048269376) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330671253) (lf 1098963530625744908) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775538359) (lf 7674512144379207122956) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 5838921751) (lf 117660831432790) (lf 5838921751) (lf 5838921751)) (node (lf 1116998273120780468) (lf 810743598894448686) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1810645) (lf 1130531059885998102) (lf 1810645) (lf 1810645)) (node (lf 8523620417) (lf 8781478919489890746382) (lf 8523620417) (lf 8523620417))) (node (node (lf 15033958558) (lf 1135017065582231568) (lf 15033958558) (lf 15033958558)) (node (lf 4362543153) (lf 963870381587415094) (lf 4362543153) (lf 4362543153)) (node (lf 15369543845) (lf 1130517868027969592) (lf 15369543845) (lf 15369543845)) (node (lf 3244337) (lf 8560036937906308562980) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617368583) (lf 89620666875920) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 8265042151815214858270) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027415693) (lf 1130484879457419272) (lf 14027415693) (lf 14027415693)) (node (lf 130857723297968) (lf 5534689829625983565832) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 9346855575561) (lf 954857689941966892) (lf 9346855575561) (lf 9346855575561)) (node (lf 6936804533563976614036) (lf 15033172046) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 1130512367651176462) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147497) (lf 8781388846397831544844) (lf 8121147497) (lf 8121147497))) (node (node (lf 1543675913) (lf 819740897712504848) (lf 1543675913) (lf 1543675913)) (node (lf 2056383) (lf 9150539919346505515054) (lf 2056383) (lf 2056383)) (node (lf 15101321375) (lf 1130531060825522212) (lf 15101321375) (lf 15101321375)) (node (lf 3227913) (lf 7231862348601457147924) (lf 3227913) (lf 3227913))) (node (node (lf 99517413499013) (lf 94568469331996) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940565910847266882) (lf 1116998268757852224) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16577847527) (lf 1071964473856475204) (lf 16577847527) (lf 16577847527)) (node (lf 3408193) (lf 9076626836764408348708) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548875) (lf 3473755) (lf 9076861025044543668262) (lf 548875)) (node (lf 1035927981061849222) (lf 9298023790048298139676) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 963880284776317062) (lf 8265096218100487585864) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1117020816129425608) (lf 1062963871671484496) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9195012228) (lf 819744752848519196) (lf 9195012228) (lf 9195012228)) (node (lf 35737416622125) (lf 98967589650476) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535523106831) (lf 1071941932593037320) (lf 44535523106831) (lf 44535523106831)) (node (lf 112434528969722038816768052) (lf 8560117987306438590472) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12013723795) (lf 900819991971561526) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 7084360466799689891884) (lf 105015777091735) (lf 105015777091735)) (node (lf 991305) (lf 1130511268542185492) (lf 991305) (lf 991305)) (node (lf 1121531563521933496) (lf 6493929531958414721038) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10478164998020038606868) (lf 16643981328) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559213) (lf 9298023803242437673012) (lf 12953559213) (lf 12953559213)) (node (lf 1925351) (lf 1130534359494672422) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 6493992586751244533782) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7158066364012550996100) (lf 3309933) (lf 9003056044246666379320) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 105563719991326) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874309) (lf 1117010363385823310) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726061) (lf 1130537662727225452) (lf 15906726061) (lf 15906726061))) (node (node (lf 80999653353768227677749252) (lf 1116982328389730334) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170899) (lf 136351119769646) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 828747552983023628) (lf 16309199059) (lf 16309199059)) (node (lf 9298276040563618382004) (lf 8781587002582412951560) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 117110136283269) (lf 1135017070347386952) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543159) (lf 8265105209906579554348) (lf 4362543159) (lf 4362543159)) (node (lf 2056395) (lf 1130494776001740822) (lf 2056395) (lf 2056395)) (node (lf 1139548161054703836) (lf 9002749776382260445198) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12819095695) (lf 98964502642704) (lf 12819095695) (lf 12819095695)) (node (lf 4228309023) (lf 7379562420672666271798) (lf 4228309023) (lf 4228309023)) (node (lf 7852564549) (lf 1130533260654116912) (lf 7852564549) (lf 7852564549)) (node (lf 3309863) (lf 8781478923887937257494) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 9076897092324469669996) (lf 10000375941)) (node (lf 8707709976289488486564) (lf 8264925058224903012382) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455598217) (lf 1117010363788755030) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407344877742) (lf 8781280757807751200776) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 81604190059559036492267526) (lf 15033983072) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 101716973740197) (lf 123158187999296) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269653364884) (lf 698139315632504846) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 135805995245751) (lf 7231799293808627335180) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 84023517546408279781031942) (lf 1135030264486920288) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 499763) (lf 9150449847353957941294) (lf 499763) (lf 499763)) (node (lf 1810589) (lf 1130537656955863062) (lf 1810589) (lf 1810589)) (node (lf 8120967233) (lf 8781541969884674048014) (lf 8120967233) (lf 8120967233))) (node (node (lf 1351843) (lf 1117009263874179088) (lf 1351843) (lf 1351843)) (node (lf 12953575601) (lf 9298113876334496874550) (lf 12953575601) (lf 12953575601)) (node (lf 7047274567) (lf 1130533261190987832) (lf 7047274567) (lf 7047274567)) (node (lf 3424565) (lf 7231916400593078714404) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4765048839) (lf 95668450738192) (lf 4765048839) (lf 4765048839)) (node (lf 105015240155303) (lf 1008893184392675358) (lf 105015240155303) (lf 105015240155303)) (node (lf 15906513093) (lf 747682759421771784) (lf 15906513093) (lf 15906513093)) (node (lf 129757943038128) (lf 9002677715489687502856) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 44531361898505) (lf 94568939765804) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857884217955877012) (lf 117661971955796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108003719927611542) (lf 1062934733740933134) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 66528440295481) (lf 7305703363693911605260) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 188425) (lf 10603446288) (lf 188425) (lf 188425)) (node (lf 1400987) (lf 9150548926545760272430) (lf 1400987) (lf 1400987)) (node (lf 15101321425) (lf 1098968479434702884) (lf 15101321425) (lf 15101321425)) (node (lf 3195149) (lf 8707601874500905631764) (lf 3195149) (lf 3195149))) (node (node (lf 1026919682631049378) (lf 105563585773596) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14295834821) (lf 8265096213702441074752) (lf 14295834821) (lf 14295834821)) (node (lf 16577781927) (lf 1107993270875504708) (lf 16577781927) (lf 16577781927)) (node (lf 3227973) (lf 8781532974780047196196) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3195235) (lf 9076626843361478115376) (lf 1204357)) (node (lf 11745468587) (lf 9150539909450900865052) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 8265105225299742343240) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 1107999867945271376) (lf 16040960235) (lf 16040960235))) (node (node (lf 13422895236) (lf 1116982328255512604) (lf 13422895236) (lf 13422895236)) (node (lf 1369129474381430828) (lf 116559775957036) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 44535523123217) (lf 1107970729612066824) (lf 44535523123217) (lf 44535523123217)) (node (lf 136905641320629) (lf 8560172030501967134728) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1946329107) (lf 1135007172595253302) (lf 1946329107) (lf 1946329107)) (node (lf 100617327796375) (lf 7379517379178834346028) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827037) (lf 1130517865612050452) (lf 1827037) (lf 1827037)) (node (lf 136905574121656) (lf 8559964868217642598414) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 12684861589) (lf 963864884028997648) (lf 12684861589) (lf 12684861589)) (node (lf 12685058205) (lf 9298059832039456702516) (lf 12685058205) (lf 12685058205)) (node (lf 1990891) (lf 1130538757541249062) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 7674584207470803320854) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 9076897063737167347768) (lf 2483101701)) (node (lf 90673421238059478307651596) (lf 123155906297886) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259970569) (lf 136347898544206) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941733) (lf 1130538762238869612) (lf 1941733) (lf 1941733))) (node (node (lf 10537246859) (lf 13087637548) (lf 10537246859) (lf 10537246859)) (node (lf 16308920467) (lf 123157382692916) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 1130512367516958732) (lf 16309182611) (lf 16309182611)) (node (lf 2023543) (lf 6493893502061884063756) (lf 2023543) (lf 2023543))) (node (node (lf 954862087049461892) (lf 1008922877850550356) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023605) (lf 9298167914032467279916) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510321693) (lf 1130504671606538262) (lf 6510321693) (lf 6510321693)) (node (lf 9335178535360133824700) (lf 7305658328797149446158) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12953313437) (lf 100064014286864) (lf 12953313437) (lf 12953313437)) (node (lf 8523341855) (lf 864791192469504054) (lf 8523341855) (lf 8523341855)) (node (lf 16443580645) (lf 1130537658700693552) (lf 16443580645) (lf 16443580645)) (node (lf 3457325) (lf 8560226081394077073430) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3473789) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 7379517371482252951582) (lf 1433647) (lf 1433647)) (node (lf 936859236700815496) (lf 1135043453995942008) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040927441) (lf 6493893499862860808200) (lf 16040927441) (lf 16040927441))) (node (node (lf 96217938911371) (lf 16913031292) (lf 96217938911371) (lf 96217938911371)) (node (lf 103916265447589) (lf 13422411848) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 747682759824424974) (lf 1761367) (lf 1761367)) (node (lf 1117028513516011702) (lf 9076473701182937939980) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 118208171532423) (lf 1135043458626453624) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564861) (lf 7896107279136445759534) (lf 1564861) (lf 1564861)) (node (lf 6510338079) (lf 1130500274499485732) (lf 6510338079) (lf 6510338079)) (node (lf 3219847) (lf 6493929535256949604372) (lf 3219847) (lf 3219847))) (node (node (lf 1351717) (lf 1135043453861691408) (lf 1351717) (lf 1351717)) (node (lf 869299194305118384) (lf 9150593966940080570422) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449927719) (lf 1130538758749208632) (lf 7449927719) (lf 7449927719)) (node (lf 3359035) (lf 8707655926492527198244) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355786375) (lf 109962102112272) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971431) (lf 9150539910550412492830) (lf 131403384971431) (lf 131403384971431)) (node (lf 15906513037) (lf 828747552714588168) (lf 15906513037) (lf 15906513037)) (node (lf 16443662547) (lf 6493992579054663139336) (lf 16443662547) (lf 16443662547))) (node (node (lf 44533509398541) (lf 1008901984982138926) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339772698647) (lf 14228111444) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120885333) (lf 1107970730014720014) (lf 8120885333) (lf 8120885333)) (node (lf 8121131113) (lf 7674737324360576057356) (lf 8121131113) (lf 8121131113))) (node (node (lf 466965) (lf 1134993975837704208) (lf 466965) (lf 466965)) (node (lf 1548349) (lf 1008901982499110958) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 1130504672680280102) (lf 876645) (lf 876645)) (node (lf 3244303) (lf 7231916391796985692180) (lf 3244303) (lf 3244303))) (node (node (lf 1368103) (lf 123155772080156) (lf 1368103) (lf 1368103)) (node (lf 14295801989) (lf 9150548936441364922432) (lf 14295801989) (lf 14295801989)) (node (lf 13282196222757368004680) (lf 1044943975603830854) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3162439) (lf 8781541981979301953572) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3228009) (lf 7305793459875714990136) (lf 1204359)) (node (lf 15772016811) (lf 1008892086894460956) (lf 15772016811) (lf 15772016811)) (node (lf 40136939708425) (lf 9298167929425630068808) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 1071984265065775208) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 783715955963707422) (lf 11476770955) (lf 11476770955)) (node (lf 106114751783085) (lf 138550008840236) (lf 106114751783085) (lf 106114751783085)) (node (lf 1513254010252492816) (lf 1130484879725854732) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 139104933028021) (lf 9076680864566774104072) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5704687637) (lf 1008913531800387648) (lf 5704687637) (lf 5704687637)) (node (lf 9076653869361651925142) (lf 9150449846254446313516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810587) (lf 1130533258775068692) (lf 1810587) (lf 1810587)) (node (lf 1007723) (lf 6493992582353198022670) (lf 1007723) (lf 1007723))) (node (node (lf 10551816850382935736334) (lf 963865983540641808) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980091037) (lf 954862085505450036) (lf 16980091037) (lf 16980091037)) (node (lf 1876069) (lf 1130511270421233712) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 9076545764274534137878) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3277173) (lf 9076861041537218084932) (lf 4630618117)) (node (lf 103915728511141) (lf 6420241643651337650206) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047028745) (lf 9150593983432754987092) (lf 7047028745) (lf 7047028745)) (node (lf 1941677) (lf 1130538762775740532) (lf 1941677) (lf 1941677))) (node (node (lf 11610988677) (lf 12214255651) (lf 11610988677) (lf 11610988677)) (node (lf 29140480991253) (lf 105565330604086) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704818709) (lf 1062934733606715404) (lf 5704818709) (lf 5704818709)) (node (lf 69826975031351) (lf 5534689831825006821388) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 2080563219) (lf 116559172321364) (lf 2080563219) (lf 2080563219)) (node (lf 136901614297269) (lf 1135001672554086444) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101305045) (lf 1130512368188047382) (lf 15101305045) (lf 15101305045)) (node (lf 8523849825) (lf 7674638246268285353998) (lf 8523849825) (lf 8523849825))) (node (node (lf 12886196380) (lf 109956397858832) (lf 12886196380) (lf 12886196380)) (node (lf 12819292335) (lf 8265042165009354391606) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 1130511270958104632) (lf 15906676933) (lf 15906676933)) (node (lf 3457327) (lf 6789149506826970382372) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1543577607) (lf 3473791) (lf 1543577607) (lf 1543577607)) (node (lf 61026184060943) (lf 9297978755151535980574) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044949476249731208) (lf 1130480481410842632) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906709681) (lf 8559928836122088685576) (lf 15906709681) (lf 15906709681))) (node (node (lf 95667109314694) (lf 783720904101576748) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702591025317) (lf 136352864600136) (lf 134702591025317) (lf 134702591025317)) (node (lf 65427317907527) (lf 828747553117241358) (lf 65427317907527) (lf 65427317907527)) (node (lf 2039929) (lf 7231862344203410636812) (lf 2039929) (lf 2039929))) (node (node (lf 963870386419851410) (lf 138551552360572) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056381) (lf 1008901980485697582) (lf 2056381) (lf 2056381)) (node (lf 8523604047) (lf 1130512369127571492) (lf 8523604047) (lf 8523604047)) (node (lf 3482023) (lf 8559964871516177481748) (lf 3482023) (lf 3482023))) (node (node (lf 10773348927599370608674) (lf 6420178592157042720796) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1630403) (lf 8265042170506912530496) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 1044942876092203076) (lf 16040927463) (lf 16040927463)) (node (lf 3506491) (lf 7305739405685070168100) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208417415) (lf 117658683621392) (lf 11208417415) (lf 11208417415)) (node (lf 131404458745999) (lf 963857190132301854) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062970472298791108) (lf 891797947497889800) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 9224480056519836713138) (lf 7674593206973476683784) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389090457605750796) (lf 819754099167117364) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 65424633159703) (lf 14362329174) (lf 65424633159703) (lf 65424633159703)) (node (lf 712777) (lf 747682760227078164) (lf 712777) (lf 712777)) (node (lf 8121032761) (lf 5534689832924518449166) (lf 8121032761) (lf 8121032761))) (node (node (lf 237595) (lf 12080021520) (lf 237595) (lf 237595)) (node (lf 8389140541) (lf 7084369478396991160372) (lf 8389140541) (lf 8389140541)) (node (lf 843843) (lf 1130512369261789222) (lf 843843) (lf 843843)) (node (lf 3490065) (lf 9002803822876323872788) (lf 3490065) (lf 3490065))) (node (node (lf 10847144912192639614982) (lf 7379481341585722294300) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821735768226848834) (lf 1008911878103760960) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1621361843598311496) (lf 1071965573368102982) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3293511) (lf 8781587017975575740452) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p31142 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7342ee81fea1d3179487451b9a3723e5c8de831302da3f828dec5e52377074410751b98bca074418c820ea35f46bc3808fe123723f142f291a6a3733fc48d891a50e023f8436f83152372462c7e951b98e023f8418a85dd039a018c1ed81750a023dac20290a30ffe06a44088f270f5e46de12d81fca36b0f6c0e685dd03fe101417984d70db146be8d191ab1f8a46bc8d851b384ae03928d8cff10bba07340319003233a1ffc3fb8811109a1ebc3b181ff011a0bcc17f8175006200e48b88f971ed63fac0ca8109214643e40b081ad098a13a28d7c709131d46b63ff918903f946ae2f291a9a346469e87491a582de3e5a8d1c1791fc146860ca919f809e43e28cec3db0bb21364202519b84e6439a8ccc6730d85465e3ff88111046465637e85f6a32705d47b54245848a08ec1ba5191828e10128c7d08d0ff146361708136a3170f541a5518990221eba004c7ff001217da8c3c52308fd46162d085fca307179c36e91818b2e193a004c8111045001e03f8fc501023fc42ee80791e4e000c00080070012096c8b481fd033a1ec43f18801080a135c26c815f22ff0c54801517d84ba07f28bdc3d90b5e12f41f651118352057a278c3df088a4442277c4ef0a4213c28bcc083215145de25684eca2eb12fc1f6506187ba41828afc2ff22bd45ce1ea81bea2e300dc0198ee2a2df17642708404864720443b4432186420d84191516d80ca026c00850ff839643fa8afc1cd22bd45ae0e682f903fe44742ff5169839a096c0fe80cf22cf1eb48b2c8430eed458e00b801302b54586009815ca2bf174403581fea2bb19d438386d8881b0f7c206478390661e0a178c07d08210bb6178835905d9422e041908a9083160c3608817109e21028adc16322b31d343a38b0a82c72c0c3a08b0482bf058c00f815ea2af073c02881eca2ab03240658a288d6b042409846af8d6a162435747b7906e1eda8a9c5cf0bf9454610a826aa29f171c0fa514d813a030a8a5c3bf06354526084815ca28f1f8c41241e1839600f411981e0a28b027406d46db8cea1ac236bc6d70b221b6a108c1d10bde08423f0c3550fd21f823eac84b0fa9450e36a86d3063213aa257c4af0cfd45063fc883b909e20ea89fc09d01b944f61688130a233018c88c513b85f207fa89cc0210b3944de2ee840387b6100a81bc6f70e0640da89ac3db00de101241fc833107d44ce1568374a2630d741b7824ca25f015c099512d83a217ac2ce512b81c61d8a887c425221d44a62f580750419449e12d899ca24b44944d6868313514496342868713a11e8604687a1109e1d92891c81f0f8f210c3e351218bf6447e0fe911d81c6206a404c8111011445642687c2a21f443c88a808ca2374424401511987b6100c88bc08d0fee44564268762a1bb007c86e5113842e0a02888c04d07f119e62ce87230cf214ca887c3db039a1ea43fb81ff0d7a1012886c1cb007a169c0f2510b87b20faa1ffc3db07fd442642687f6a20f147c2988480a20b072c0f0510380e60242880c3d90b4a10bc1f550ff8582169c02081e2a1fb169421985fca1f71aa439950f9821204ca87bc54707de120287ac181075e050c0d150f383020ecc06681a4a1e31834253866e8d4f1a9c34c859c8e6b153439a4135826a005c09d50ef839e012c2e282df03e5025e04b801301291d5e00887570ea943b604090ec8f0f212c3c350ed87be139c2f68414a1d7169c0f050e983a20c4410750e783a2179410650e58b9617fa871c3910381438636185790bf9437e0d4815d21bb009406e50db838e15140df50d9856a0dd2389c6a50e25435e156831ca19f06a486780daa1ab015c09b50d380ae43462648136a19f00940ae50cd909a206a865c10902c143261ee81cf00b200ba863c4ad0a65431622187a699e733cc6788532a18742f440e50c1888242d23f9c8110fe542fe0d4815b004a036a405c80b217b213c3d050bb8352038285cc2bb068d42ae22387a78bc642d23aec1a9215509be3ae87a681470624051426d84de09b41ba50b790662032050c0a101b9103e1ef840ea16b0f7c20850b38bd242c62f88282a1530f7c85450afa0fe336a59fcb3d0e922cfa856c3bb07ad42ae06e802502b542a62f88410a14f17bc10750a583a20842851c10902b542860958125005d427e0c581c0a13b085c143509b8a8e133284cc5ed212f0f7c20a509587be17c420a50938a82129424050918fde1dc64218770905b210c416508f8e421cd2846c84f0fd9422e2f8820e8f6b21543da50898fe620443d25087871e41e2842c7ed109e202a841c7cf10961e32840c7ed109e207283fc1850312037283ec217050541ee0e981d506e941e610b8252a0ef1c841ce86430e6d41d600a80dca0e701e406e475f8ebe1df407f478b8fce1dfe42a878a8ec31d843bf47cd90aa1f32838c3e107c614ca43bc87b10ee00ba233c4670a6541be1679068a0db0204208506b855a41a610b839506e9419e0bf853d031d41964df80cd12e5418e1558304a0c3170c1fc48158f3e038e42687a881c3038400e80e28ea71d4c40a858290bf09ac42f87bf906e1efa3ddc85d0f75417e084802ea0bb12b4267485390aa214a82dc07101b941663f2879590ba1e5282bc8610f3b204c3ce485b90ba216a82ac7610f21414e0bf80ad032203fc3bdc78b10aa1dea828c46108fd) (ReplayFast.packedGroup 6 0x1cc03a80711f2e3f1479385dd234e1b0c26d84050ffe20443d781cd07aa0d2c179820104ce462a8d3c5dd0dbe1c2438590032002136c8ce867305fe472a361c0751f8a01c47938fd304b6016c0398f970bba07341ed84db080a1fe43ff884f10221fb43d7820105e60bfc1a490030bc21e047f5816b1ed60b8480084bd0b5e0f9a003cffb011247f47f88e7d23fe3f142ee91a70dbe1c2438590032002470426c86730ffe204442386c30d820bfc39c8f971ffe001c32c8fd2a34f3fec0448ff123fe3f142ee8e7d23fa016c90180791e4e001c7e9920502ea1ffc7b5881107aa211c1a6834b234e0b8417990032002136433986e50d85001e03c8f2700b603b48db87a9109a1d8c003808ca40b3fc48bf918aa36f07348db5203a34a39f2900c6750da547fe73e807f234947f68fd8fe100e605c47cb51fb9fc205e473e51f9832a0fbc099517f8baa124c20147778e52308a04ac2f7237902267fd80891cfa45fc0448e7d1ff63fc41ed91ed012a023c2288017006201247f58f6b097e47e487487771f8a01bc2ee84050ff2213c3f683e8a3f3022473e91f7811e01247b591f182d63e5a8bfc3df0bc6112c20844d583a2422a268c4d10a3213528b6c5790d8544ee037913a8eb71d6c3fd477789ae13648bf81608eb7210c3bb80ce8eab177403781cd07b6026c12d916d0eb61d643aa87e31022213c40087af0eea1014100814d019d47be1ee83f8a3db3f840bb91e8a3d7034c8b287faa3d33dac8f0c049011d470e023808ea37307f414d9115a22a1ea2462c04701211e0622891ea88d721343c040899ff611ac46291b907be178c0bc8fe101121c2c80085af238515f62be857523a30bdc0ff51b9918a15e42ba8ff100c646e436f81791fc21c2438590032002467426c85a90ffe3ff4408884723a1472e3ff91ef0d8546e68dc8ff0a34f0c541a551a387aa08ec0ca81bf069a0d2c1e082d185b20b441ba513ba33a462489d48c581121b7c46291a302f23f84384870b2006400433991a71fe205d40b78f6b1f2e0f548d58ee301ce3c9c0d490df038e436c2728572a357013c0ca90f9037e07240d6c53f035a15ca8d3d19d09b217643ff8811108e1b0439c918aa347018402e91e11f8944ee0e6913a918b02247e980ed01e63c9c771809d23461c2480191ab1fe20f7c8d38fc5039a01842ed91e704ae07f43d5884f0fda472c7f5817502de014c2218f6b1f2e231482f51b58e72097455951ab8112468c38490031fa603cc77180ed1e4e018c8d591b51f8918963098624a3af1ba462751a985c204d28c5c6591ffd022604491b91fe2462c80191a91f8a47c4771917101e6039c7e98f2702de3e5c8eb87ab109e1fb40bc81751fc23dac1ea91ed069a3fac17091e8a3af176c0e681fd23ae07fa8f8cd631ac247c479380ed1fa646940bc81751fc23dac1ea804f032a042411d834b069a44f418791f585b20dd28f9c195037d46a68dc91a91fe147c68d891a4a3c706a406e51e19e4e477e13890e6a3b3164c2ca802ea37346ac8dc8fc4a3af0bcc12b90bea3930f6c17f916f237a46268c487fea373462c80191b91fa6018c8ce81790ffe3f8440883d50f5e0d2c17991bca36b07342ec91b4a37307342ec806301da03cc7938ee3236b46d43ff88110f5e46f40fe82f305fe095c85f8f96a36b0f6c8b78f97236306a489f518ba36205e48c58fe0a3633f4c0768f2723623fc48d1816f1f2e139c18a9110a36346e47e291b51fa601840bc8fe107aa46c41a551b580c203b40798f271dc605e47f091b10bba0f6c03081cd23ce095c0fe87b10fc6200420284db0eba3e5a8d8c5dd07b60bcc18a91bd1f2e1ec426d87e3100210128d7c25701bd11ae7fd91af0af215d48da86df23923ff48eb900323563f1403081791fc21c2c8d8900107be178c23585af0ed63fac3f184431092104c26b91d1a3a21b02234c4690a65475e8ec91b4a39346d42d490010e16468a8e0c063233946d68e091e3236947062ba91b5238215f48eb8fc500c247228ebd1e1238347c48da91e31fe2018c8da857d0aea477c7e281791fc2475c328865f1ffe3f4c12e81fd06961ea41e2884d0f860a6a8dacffd0b563fac1ee91b50bc647028dacff1236a47c62f285e123623f128dac0631ffa16a480091cd0ed61f8c400919d200619d48da51cd811a05e40b78175006245c47f08f971ed6065417086b4a36b15ec2ba876b0ed21f8c40888010f5e10148da84d709b647347e24817909e205c2c151ef9022211a8c5c16f1f2e0c548c551ed8bc6110c8f5c5b90c1d47a68bd9000906b1ffc324881110691ac626482e10d61479e04e80de8477013c0ca809f0476030a8f2c1950265469e2f191a6a39311ac3b488110f5e47240fe51e3a00619447ff87390dd22c2289dc5db227547862f191df83a205e47f091dd8626083a8edc3d900720fb28ecc70923454726328865f23923ffa8ebc3152349475626b91d385e605828e8c7390ca23ffa8e7c6750da9473636c83191f2d46be7fd91af23523f14030846b0eca213c3f687a708863fac8e5c3d900720faa8e4c25d1fa511ae2f183df1ac63584046816f02ea00c401c91711f2e3dac7f584430b720fe420984ad098e11ac2728532a353178c8d451c78efe1e5a8e2c21f06e9470e7f591c1888610428dfc03922f546be8d78ffaa37b)) (q (ReplayFast.packedGroup 6 0x3fae03791368e6b1c8439a4fe18ac243ca089c187022519fe391867e8443074c110420d83a20832105c1d10415066e0c1819a83eb073c0fa41f3839e07ca0f7c1cf03dd07c60e781f084130744104461f8e4a187a399c7210e651cc639087308e5f1c84397441387be104a15cc1d5057107b60e781ec836b06140da47378e421cda3f6c07f0fd93dae03f90e8904301ec8ef46c18a9a41da1f6c06900de3c72003c0071fe21b041f68f6b00e601a44104fc5895a13a2003cfe107da3dac0398007211647b2793c2bb0d69208679387d7011d1b0e3b987ea800f001c1f686c3088a3fac20b8fc50ba23dac039882123d1400621988209fc33dac00387030dda1bdc7f090032002139c2f68f97862a4572406c4b9231907fe2e881cd101a07fa12ac07503a209c4106425184a20d6c12a4f6b87da3dac03a91f69ed73e5c7e2816b1ed601ac36083ed009201dc0474825886620928eac043104946960ca91938262464601280c2a2eb17a485a517180ee42a2894c5cd101a457a360d2150d8144868c784028d830fb400385f50d823e5c039809721bf023c0268454a19b06ac0ad47f78b9e437c86691528d83001c7f884270d8205ac0b887a923923dac7f085a30b4a400c80086b11fd51ea60e685cf07b6454c40d884d0f521fdc8c881fea0d701cc0474813877e41aa361c09707d91b060038ff107da3f1403a86c1082e107436147918f220d5440987de8d833f143609120841f01d40e891290bd609dc13d820ea2430fb47b58ee3809239f603a808e908f0aec09b46c187da3f1403a81d1000e3fc42e79121223e400c73e87ff1022208c42384d91dc61b0273ec3ed223e400c03a80071fe2173c1ed840522de135c7cb83111cf944860bb8fe0a23f01d41fc47b18fc61ec2870c3c3038d437e0e683db0f521fdc0ff91d50809083e107830b06e90fae01f83eaa1a70734872825d223d429e026808ea0eb01c40484fff80e2023c00a80de9ffb073412e91209fa744742fd4d6380e6358a771c31123e11b0610785eb1ffe1ce42fb85790d8139f61f68d6382c2358600b808e95b719d436e4821808643f48408824901b44742fe47ed83a20c64853476980e6437a272d075011d138e0e883130bde082a23cc1d1041e0834185826c82770b640cb813a87f307448ee43ed9cfa001c21f81ac848b020c85a41ad9cfa2b6c7e28061000e2b6c7e285d107f247ec12284d7035a3f4c73e921524423dac90f8f9709c6139c27280812006438417990a307da3fac23c8821104620cc408880d0ed20f540d48f271dc646840ca84b9039215ac28843ed800e0f642d2803921fa2074411884f10221fb43b481a907da3c9c25c91708d631c1c3584adb87f247ec8d28e7c904b0f642d2917487f347ec12284d71cfa001c2fa8ff108ba0f6c2e78063080a1fe43ff884f10221fb441191fd02ea40047b5882522a643f42cf8feb07ba015c1fc482582ea3dac00386df0dda400c3588feb0b4a00e428483ec88f3001c6b18d61230a3ff4234c47908d107160ce81c4848b39f400391fb242a480c12290030b9a464c0848adb0102422c8658fc505e6073403081ff0f621f8c41290d295b7001c12290030bea3fc422e84d915b5464e8c98e7c848b480c90a91fb035a3f4c73e8d631ac20c549108f6b0212432c0af801d0026016c040807903563fc4793921b1dc6065489e8245018548860ba8e7c8f171e2c1e4521f82de39f290cc3db2431486e00385cf243521262e68848a43b073413381fca4270f641f651d1839a07fa8e6c1cd0ba2474285cc3c5217146b60e6917f04ce46b28b8d1a11dc73b8c8b8916981ce02320d6ce7d000e10fc0d684d7239a3fc48fd9213234a3f142e8816f1f2e020427390030dda48740ba8f6b21c20bcc851819d03523c9c076916900060232870c5d1039a07fc3d887e31093209442490e0a43b001c2e8921b8ed61f8c41285fea42f1bf42ff51a5a116469290ac6fd000d4736003843f07b6173c03184050ffe1fdc408884d02f205bc0ba88230ec63f847cb8f6b021247f480082e1239a03cc771804f082b065409841ad800e39f421f81ad23f6484c0b78f970102422c7e285d1082a1ec43f1882502ea3dac08490cb062a400c37690d3a1fa17f47f585a320020b84869508b83a2422a20ac0070ba20f7c90a9217082906b60038e7d0bea3fc422e91fb000e10fc56d84d92006136c7cb831502be13f427c8add035a2b6290cc4db0809485e2f885e91f8a3ffc8bec1cd22f94856003808300fa3f149088f26a427018490981d11f89484e030805f1f8a3e5c845c311211548462e891b6a41f01f484b520d8b4a482e2e585faa3fb168c37991528d6319d42e186b0a3bb17bc8ee514781064252836c76b228e17ea7fdd1470ed510462d085fa800f3fec8fe85e307be001c20b906d082239f23e4c769053220443e4520787be481a836cffb23fa178c1ef8007082e05bc8368f96a413151c267441180ee10421fcc4c907f1481e20b8410a40b0f140df51fda3fa39f400391ff882e025a8fecff10852001a415c84f1055472e0ce815c8ee721343b94831908620c28dcc22f0b56189288ad1150531469e0e691b8a31706a40ae47d7802a478a361cfeb009a0242044c85d0fae0d52003c089000e01dc73e80812349001e044805b1ff63fc41ed91fd000e) (ReplayFast.packedGroup 6 0x3fda404c1430401128604d803f01a202c424e819d031615ac0e040099ac2025c20b8455009a002478e8f291e4a48dc1f6906b1e16136c202880122121ec440d91cd1e42023c00f85f70b460fbc0b58f2f1e020b8486a4009812e358422a804d082e001c0048fc71f86123c03485cf0806442440d91851f9241ac7c684a101d611ec76c44a1a4de3f0a004c0971ac211540268007246e3f940048ff3091e023c00f80731f32136c4e480eb1dca05ac8fc8f6c8013013404b8007011e007c0398009091e3fdc7ca84a101d605ac92944a1882e15b432a8ff510124612004c417000e12840759261001205ac929913709b61ff488490b71036144425c91851ede04cc86a819505c2494477452539dc247e47b440099f2a494c89b85a1001149862b680069edf3dbc23d8ec08943105c00384a1249644da929cec908f63e6a250c417000e3e542b6816b1ed212848fc8ee08943001c04d89c900ce0514068877310061282404c809094549462d185f69fcb358404b8455009a3f947f1808f00e649827f2c0971ac211540268417000e023c0398fe5091e3f7c9288f949fcb025c6b08455009a023c0399237082e001c9298fdf1f2244dc26d9109103627240758edd08f646147f25253882e49c440d9252a4e3019c0719109239a44dc7ca526f89b627226b0c097082e001c03b84451ac23c747e3926d9f96470c76c80eb244b15b47e092251db1358604b844500ee105c0038d611e523c8c2e885a523863ad4923926ba11a20742fb52698bd2425a932c81d211a491c8e18eb4a4c70b84265525f9dca00fc04d80eb07b23fbc92f84b9097e1db47b680b10092062c87c4fef87b203ac04d925f24c9358604b8445082e001c03b91c300ce07346b08fef24c63e64772809b007e499c8f08f6ca4cf0f6408384bf002249963f583e8a4c701dc2e890fd20022074846924723c23b027f7d1e11ece3e4a6b0c0772386019c0e68d6107b23fbc8028ee501d6026c01f925f0fd6200c1f485050939497e3b9801101a2472e08291ca9fdf17442d290fd200207fc40e82f3211a432c92f4d6180ee470c6b08fef02b949860b88f98a4bf491c760525d8e023f328a1c0672285496e40d91c8a3db47b48ee5259a3063cc292bd1dd01c64882928c065239a038c40d9250a4ab05dc7805253882e494638186009f97124484b85e91f95493e0ce80d0a00b124484b85e920093fbe0b0819d05e63fb47e08edf00ce17448e880eb01361eb48b280d10922425c2f48fee8d87034c36183e8a49b05c40b58f64a497446c24f4f6782d63d9a089c127022549262d186f90bf9491e01f9100a3331b7c3848f3105fe4662922c5af2425490e09f80cea48315b424e523fa47e29940a18bbca47f051c0a28a56a45f3e54247922ea47b05ac7b1523b89ba3f7291cc5a90e521a4291bc5d10bba3fca887c25b221d48d62f087090c1d48ce3ff8145080d48c6021917aa2ff01a48bf8f8ca45f3e340338f9522ff45fc7c7522d855e044a8f4c4bf23d148ae2908572a40317843829200a45315d4885518fa31e1012913c07521d5489601f9101093a488e3ee87eea443206c300c6010aea17fa90fc4db1d9115ee0e682f7239a07fc3d5857b0ead3fde248848f1fed41862649060a43701dc20750538dde414a90ac463014548466ae8d5f0a651d668e887590f5d480e034848f1db23f0404d80d10eea459484687fb23f7442c2ba8402a2cf0bcc7928ee11fa23f0c078809b00ce096c8b351f781e203ac76d51f180d244dc3fd916501a2035404d825b1db547b688e91c8a3d347242d28043103a423490951bda37a3faa8efc5cf080547760339210a3ab17440fe48099012208a8e4c5a50bf547062e78403237b446c2505189a31241da8b3c0cf22ce07e28d6c7170cea1c528d2c1771ed1463625f83e8a2ff177412d90fba1f63faa8b7c5a30df218028b5c03b0ead453e3f68f30a28744dc2ee825b21f544f6247848d1e59443e069916703f943ee40087b103f943ae13990d38bd60832867c2f302bd104e2f184128bb7176c887475581d21d5285fc5ef2285414e2e8916a9ffb0e1c829485d809e469242ac5d11ff90fae1ec83ea909f1744869484d8ba217fa425c5d52359211603c90be908701e4867475d80f21d7241bc071011d20ce21391fc904f0174908481980c246da2bec06b0af9204603791c8901f0f6c8b7409580de0252085c10b2279201e0e590ea8fd31c8487d418f82fe063a0cfc181033d06960c081a48e5b1c6c39641df8396077a0f2c1cb03c907760e581dc83c7072c0f1419182fe06420c9c17f032506360bf818c87cf0f641f343e987b20fa20d3c181034d068e0c081a2834306040d04201839a08020fcc1cd03f110161ed840483fb07340fe41fb839a07ea39dc71d0e7510061ed8400880f0f6c20347e3886647523c9c7e90f251dae3f1876a8eb320443ac47ff90221ffa30ac8370c291df641b877c8f9f212c3e7475190aa1d423e8c85d0fa11f7e41988448fbb210c403476f909e1dba008c84d0021185641386148b0720642c14515901e14521aac7df06a91f6e3ed83548fb31f741aa47518fb20d52008c75100211d663ac8010a26f1774037848f080543ce034917ea1d301cc8e1507780de46f2801c42923810bc61ef82f09fe3073c8a744af8e4612ba0f0c5ad03c1))) (q (q (ReplayFast.packedGroup 6 0x3c7404b82471e4a17741f6841709b610143fe88010fbe1ec43ba8f29012a3c847748afb23a20bcc0a1850d069628d40dd8af88eeb025c20b80d51e3a001c00482471e4a17741f68f1f07ce03dc75a90e91e16136c20291091036485a1f3c0d51e3a001c04b82471e4a17741f684170eea3ca42288f23101a44f42b68d610ca23cac2d584a3100a200c846910907ce13dc2024d618eea35847944775882e203489e86fd0bba17fc40d80e3221247440fe919d05e6095c92c4247882e112c03b84451e523c8c2e8926523910356003800901aa3ef40788247091e025c3ba926f1f191dd6078841700e643a46b384510eea3f1a6b3ced900d2123c7e0803f240606748a48f61097e3fbc1f4858122411dd60788069091e173c250d24b080503561238069012e105c003913710021ec42ee877504b6080424780f10ff6459406a8143048e01a404b8417000e44dc40087b10bba1dd412d848f01e21fec8b284a1001245fa3bac0971ace114420b8247000e44dc3fc908d00121dd47e78f8f1dba47dc0b58171008e470c7b18fcd003e0654098813305c212e47ed85af07cd3b761238009000e025c20b87751f1e136c764c48f1391359e04b8417048e001c89b88010f621fec8b285dd00d2123c1fd80091ace03c412d80d5040212840a1922e9acf025c20b8247000e44dc884881b10021ec42ee806907f600247ea8775245e47347e68d6723ee3f541fd841708aa3b248c2847b1fad359e04b82471ace001a764c6ed0dee3f747ed86b12479359e20b848f101b15b48de4775a26e1fe40e68069091e0f6c03990e923ee47c476d819d013645240ae8f63020a45aa250c4a101a9091e0048097082e001c1238fbd1f8603c42258077088a3f2c7e391c3244912762d5809b007e08bc05990912215091e00380970012127412384511fd23f4412d80f100ce073420b8775003e004c0398fe51f2a05ac2b68f69101a3b840ca813102660b8425c84a31ff220142d7908d07cd20361ec809b007e20326b0c60d131d1dd624e824708a23fa41ec8fd104b603c403381cd082e470c770809b007e1dd47ca856d09462014401908d0eae1dcc071910b019e15d40a48200901b128c40288030eae1dcc92147759dc200fc04d83d91fa203c43ba8f69097e0fa43f587730022472c0674775a29204240ce916702c1091e20b8ff30dfa091a24ec417089601dc22291c323ee01dc033880d0eea174492b849d23ba443c071809b1036472476f477584b6019c8028fed1dca026c01f80d30eea42348858575221d20367ea8fcf1db6174437e8fd5248e423440e85a50bed12860ce90cf0401091e7e892571fe5002604b8009048e3c742508f2507da20326afc1bf21b6066a406c09709423c942ee8cd519a61b7c20b80070e023c846af84511e463b7478584db080a1fe4846816b1e0201248d1808f1d6a007c4064d5f8dfa3ca2250c44b00ee3ca437690991e61091e04b8417000e359c22584511abe3f0c7e0848f00d23b247c684db08021fe43fd908d0ede45943ee84a11db2011c8e1801d003e05ac7b081950266030c25c824707ce16ac7e44d5f9ace002404b8417000e357c89b87fb0fba123c2b6849a9abf025c22586df000e1c047ef8d5f1ac23d9a6afcd5f1aba03ac77090e923463e540b58f689ecf14044e44d6780123d9c04b8007091e0fec36f8455009a41ac37e8d671aca3e6426d81711fc62724075816b1dca468c7b64f67800e025c20b8f671f8e3f0c03b844524d93d9e0048067039a025c20b80070dfa3fcc03b8445200a470c0478fed1dca497c018804901363e649338f6c893b01dc24e4f2fa446127a24ec491200a425c37685ed0bd2402a004c097082e001c004844b08a212746698cd51e3a3c9479183ed0bba3b7478584db080a1fe43fe908d0fbe05ac7808049011e007c0b88f21101a3ad48d18ee9a3321c2c797480d807e45ec1f4880d1e5d3b76835803100923c0425f83e90fd644247f586592279127604b800908a2112c20b8007093a3f0c7e0848f00d23b247c684db08021fe43fd876f22ca1f742508ed902e205ac7df8f6107aa06540e491f9037d3b2603990e920d63b6400b803101d605740ce9202893b0024764849c894303ac2504ec9800e025c20b8f67226e1ff485b87fb0fba1fe4846848f1f2647940758f710092023c00e801f1d9206540988133018612e412383e70b5616bc7cd900709b61a946174ec99d92487c0b88edd0ada144425c84bd026e0b847744f71800e025c20b91370ff242343fe90b71ece123c7c9918d09b605ac926856d0a2212f47b8870b185d4796003848f012e105c920518d9eaa010c8c64f938ff61f748b287f90ede423403390e920d600c402491e501d63e4a8f2c4a11f2746347604f67812e105c00391370ffa42dc3fd916500ce114491b80eb1dbe011c8e190e9003e3e4c26d856d0a223d9c25c91e4a46f025c2288007091e48dc9378f92a46f01cc874906b1dbe005c04d924f02b9127604b80090896127402390e91f2a470c00f81711fbe0f540b58f69032a04cc0e481bf0a8e159c2b951f98ace3dbe2a08572893b025c004844b08a23fa41ec8067039a105c0038ee101d6026c01f8f6f1ac23e5400389c90ada127440281410ead3f967ca81711fbd3dbe01f8067039a01cc83580491ed212fc7f78d618cb2) (ReplayFast.packedGroup 6 0xdd2032c2d700c93cbe02581f09e5b465c2014f2b807a08ac8824f298b8a07ca100c20110393c9614c91230c013c8e1ca90789e4316ec0f84ee9891e4702409c0450b663c7416080418fea09bc0f14005800a407402090451dd240244098031009a0124023903f1f163bf420d84bf04561b0a1f6c3ed013a3bf278ec4bf24253ba602588129d6b012c8354041808201cc002901d102600c4026804b0092011c81f90091f163bf425f822b1d6a08ac77487a720913ba621986c29d6b105c3614813a0d60102124c06704b617448d34065849207b2020c065208a01dc0208eb480cb204c1fd84ef00ca025a4e4d04712eb11c481f40659f76136c7a98065000a407420b89c92092173c20288010f6225d48db900e92eb105c7dd84db1ea601944e490490b9e10143fc908d00ea25d4823844f207e1f8c8f08f8a92eb3eec26d8f53000a25d480e49c99f76136c7a98005203a114c8238975891e03c44e4481380823bf412ac047106d08e626d8421080901067dd82391ea60954020475b80960242020c07100811b0e2d991052112484a12ac0a50d86095482246c39f7608e47a980710d860fec26d84ef13151b0e20b8005203a03dc82384491dd2114c8f09045207e41247c5806d09b600fc2e7918f104908e67dd8005203a026c0748097082e1b0c0ce823923c20194002901d00ee01d4822900f09b6177412d875b080908e611c8fba8eab17942dd91bb041a07cc40981f08d87025c20b8005203a03a47dd86c3208a13bc26d817112ea40cc0b5813f1f163c743aa8ee3201d3c76024803d007e402481f82dd1db3171c0f946c3814a09562228449090508fe4e1814512e501060488049047100ee1b18252800b47fc020900f244e413403a82551ea608fc822806921e6124c3fc87fb211a45943618efd0136001482380eb01a6095c8739049248e3b6481f40058082403c03a8ee9207e00147c586c31dfa00ec12a8f53244e413411f904521e61fe484688250cc64122774c04d089e024a361c041201e01d48e1457b8b8e07c211fc041201e01d475a823f0892025a11fc041201e489c82680051f1609547a99047092203ac8b88445089640fc8248f2f0fc501068ff80051f1609547a98041209208fc0398f0b207e010c25f809708a6112c82390450d8644da1e5c24103e108fe7dd8005047305ac7c540418ba247fc12a8f5300ce00147c580412012012c11c90330e06400481f85c703e2090477e809b007641ac7dd81070af508e612a8f53000a3e2c8ff80412012012c2e885f500ce38dc71990ef209e1bdc2d1900103fe40fc17985c703e207cc11f8239059e0dd41e5870d069501062e880670082169c77490ff100e40cc11191951036038c0fe825707aa0a9a774c5d11dcf42f476fc81d232920860f190088f07088c120880720110016024800520d63eea100d0bd03c500160248005208a01dc048844508923b7a002c0491cfa403c2ee8821012e105c09d88010f621ff485b808f003e0f5409e83fb09de136c12a8f5300ca00148e8856b012e105c02482f306960d1436f82e10a22413c25c8143097a04cc81f81950372113c77e8ee712e900160248e7d201e17744108097082e04ec3ff882310021ec43fe87830ff21dbc1ea84db04aa3d4c0e381c9033a062c0ca8efd000a0bcc1a583450dbe1834170904924a2413a002c09b00ca053c100800504ae099c153904d0446196c0578ee781d6411a410c171206509560388ee91f1609548248821201e3c2c81f8043097e20dc00a804b201216cc04b8071082e112c9098ee720893c2e0268451012509560388255214e40fa12acee91f160954780c6fd20013ba603891e084ab17242e88255201d3b9e1f687ea9dc3407413a91e69dbf023c02384829d6b470c77e4847808a484c0f184b9108d33562e891ec8913012c04744838906146c244477581c60fb483b802523a518662ee806f04ba123487d43ed8bba01bc07191af03f9091e31f8668841f09f486940d5903a42348804009801201d412380d5212a3c920e2c4b9057604d206ac0d5048e002403a8097082e001c0478031009a011c0248f231d6a3c0407b8f1f21d63cb489e85d5097e0fa43f5910907fe04ec26c914f1e1504ee036921881ab091c0048097082e035479283ed1e1601b426d8775223e3cc440787fd0f0642dc30c8cd519a601d42f5820f23760bcc0b58f0100920b641e8813b032e0d3425c81310dbe1444082856b038a053a3bac24707da3c2c0b88f2087db091c004807507da3dac79091e124a91866003913d1391091e0048075012e105c00383ed089611448e1861901d647dc8f0808f1dc23b7c1238ec1006243cc25f86c38ff242341f446198c32001c24789868c3300241f680752386025c228844b082e001c7f48ee10c321dd48cd8fd1093a19447fa461988a2112c7f4841700ea470c770803f0bca083412b86191f2a019436184bf1dc63da230cc0751ed63f7c8f091a4812b186404a46c381361b0a402c3b907ad200e01f849f100a200c846910923f53b9603490f304be47aa76ec4551db3013473e4d678bde08326b0d08d2215087e10f859c901b42043004775a12a3fda1f6c00900ea025c06a90de87cf442492d424780ea43ac8e18ee681ab002403a9094812b027c110400981aa002478f800707ce03dc75a90e91e16)) (q (ReplayFast.packedGroup 6 0x206c8268479209211d48048ee704e24072773c5a70b963b9c79547d7a09a043423c904908ea40242d3920a8bff00cc02e916888eb11d41918823021a413423c90490b9647242fd85ff207e167c2d1870300b2413c233903288eb3d847dd80051d6211d402d806100ba403c7a984a183520014758817502f23e2c8198311214511d608680051d62041477e803308f24124826808d01ce03cc7a9901d04e2206c37e90e484e33d847dd904d08f241242e580e30eba42ec179827123a2403a235c05505ca3ca2233c2df03e5050602c91ee814f0f6c0e5805f0066207440d8823217a44241918807080a02340a080a70ead0b56836808c821b11e48248005087e3ac2082c47920920014758843f08f2412408290090b4e41342e582d520da043216ac0051d62016c02f805d1f7646c47a9410d9fbe0014758808d08f2412408290090b4e3f7c2509045209a172c0028eb105aa411c07785fb1ea6207440d807d217a038c40381e304460aec42e8f8b02ce05cc0868fbb206645148458f9a85ab11e482481052012169c7ef80051d623d847dd8471207e3dc4020c04f032a468435a84b905760104909414f87aa0722082c0051d6204147b8410d800a3ac40b38fee820b00147588051094241141ef81cf05aa3d4c03e809d005e04247dd805f1fbe0434046876308d6038c0828479209244fc06f8467033a095c26b91d5029e403c17984d488cf01f406f909704ae17c43eb410d80a20f7c0e7807d013a00bc0868e371c66453c823913f036211d423342d580a23f7c8b582d5203945ae0028eb100ba413423c90490b96097c076808d0ece0c8c3e38823053247242fd8223207e168c7f882e5209d0b5671b8e330482065411d885d05c60b547b683751f760f3c0d581bea2cf099c8ea4fdf800a3ac401b8039201240fc2e3847122ce09047ef516788f219a28a7c0051d6203bc07c8f53203a0654120914ca27b08f41ba50e9832a0424853c2dd0261128682684792092172c2508053009e40fc8f48f8a9f37095c3ebd1d5201d12860028eb100c6413423c90490b9612847a9884b21e6124c80787ff10461f5c88c80ed203a3e6c80490058b4e17ea7cdd04d08f241242e58e371c6609040f8826d0b3e171481985fd0df2413a3ebd04d1ea6124c0028eb10fae411c4bac0ef130d1f5e0028eb1007225d2250c0051d62018c82684792092172c3eb8037007200d4804903f1f1606548a684710482411c80e848d01f212823ebc7d7207e429c0028eb100c6413423c90490b96123479691190b3e169c07c900907964072796c5cb091a3cb27c6d08d1dbd1f5e23c90490b4a41342e580051d62442c03187eb211a442440e84050a0243f223cc0051d623e3480e84790fae03cc77e809d02de3eec03c91e28faf00147588f9b208a10a48268f9b208a17540028eb100c63e3480e87d7207e4014807825d0c3207f482387af064611c404680331df940163eb903f209a3e6c82285d5000a3ac423c8f8d1c6e38cc03d9123201243a401b9005208d448e02c8754a1d311342388efd203a4024128822b15253e5602b90608faf41347cd9045000a3ac403184791f1a407401c808d0eca1d8c84680e32132403c3eb8f9320111f5e03d80051d6238dc719875500aa3e2c7ca807b1c6e38cc3eb87549f37001475890e900be01847dd8f9b201d43a67e384791f86411c03e80051d623f948748039218a40fa874cf8d203a413423c807d000a3ac404687650ec642340719099201e43a402a8057201243ee7c9903ea1d338dc71987a7088640fc7c98755201142662eb917c939306548a644799f1a407482680051d623d4c02e825f01da3fcc81990e901c644243b99099201e179487d80d30132026c77e89c9208a020c26a820d061a0a1c10b8479032a013c06144799ea63fcc81980051d6241347c6901d21d2038c84c900f1ed611e287dc4910926411c8228083215543a67f9903321ce00147588f8d203a03b402e87630eda1e7c04690e91dfa026c7e390e91dfa001475890fb224310d481f50fba1ce015c86f9009045602ca874d0e7000a3ac47e08f8b009e437c80490e9207e10ec85350e99f823e2c2d981e3220a0aec111885ca1cf00147588031006e00d48048f8b21bf16ec869c2dd03e5429e23890469393272487950998bae2062848c16d1f75402e04087a69f87178c7e14fcb8bae00cc0738fca9f2716cc8854f8d9f263e327f1c0e3221207f409d825721763eea7c9cf931fc612542414f939f263f8c77e904d000a3ac4331904701ea26142219045200f175401980f5200b123488c4ff988c2187a7fbc2ad063d3f8e3318fe29fe700140bc8eb09fc73f8c7f94ff582e63e2a7f9c0051f323ac27f7c1a91f753fb60d48079227d3fa612b90fa9fcb001421d8eb09fc70f540028eb102ea3e2c0b791ab1f753f7e0028eb1006200dc0f890089faf175c03080ef1f97099c7e4c08d225607f27e3cfc11f1511e623c8fba9f87111c1784fc1800a05d47584fbf82de3eea7cdc0051d623dac7ccc17920653e560b38fba9f270014758843b1f1b198c8234f7182ea3e2a7b6c0051d6205b40b3903305ba3e2a7b4c5f104193d9e7dd8f61800a05bc75849c9800a3ac4212841f13913cc62b581c888f3059c7c5426d80ca09040f891570b0a161c167847904da00741058221061a) (ReplayFast.packedGroup 6 0x3db40f940b180f6083a032c0b1074200147588f5300ba0c5c81f80390216023419188230ec6038c032900f04da46dc8e8901d05e60f6482485a50bfa1b7c20083d5068d100605883a1000a3ac47a9805d062e40fc01c810b011a1d9485e8fc705760b7441043d980ca403c0028eb11ea601741d08317207e00e4085808d0ec6038c13691d105e602c43b290bd211a3f1c13d83d920120d242d982bb03c509b605883a1000a3ac47a9805d062e40fc01c810b011a1d9485e908d1f8e019480785750ba2412413d900903c60aec136834907b3001475880390e1645ec827426d800a3ac418b903f00720e847a9805d02160234032900f0ba241243b180e3020a0bcc0fc825b048b196480e423b8ba21c0c87e41c5848a40ca058d033038a0e840028eb11ea6017418b903f0072042c04687650ede3f1c0c581951dfa026c05841c5874200147588f5300ba0c5c81f8039021602343b290bd211a3f1c11d8055201216cc90981c503c508ee1d080051d623d4c02e8317207e00e4085808d0eca42f48468fc7047605b47dd810921f209b425c900924260b942d7904e84770e840028eb11ea6017418b903f0072042c046876301c61d948468fc700ca403c09a86b509723eec2be921282173d4c0028eb101da407408583d51f31042e7a980051d62039c77e8fc701da407411d8195009e38dc71981bf1fe640cc0858f670d6a06ac8fa43a1800a3ac418b912084cb169c01b85d100ba1d943b190bd01c6201c0f1882723aa4744155838104c2099404487b3046d0c5e1d08efd1ea600147588471208e03bc7f2831707423bf47e38057000a3ac47a9805d011a05bc0bc80371f7640cc8749008862f019480780051d623d4c02e87630646038c41184652092174421f83d923a20c5c200903288cb1d8c88483a11dfa01948078f53000a3ac423890471fca44dc82284430f4e02047df43d98646208c032900f000a3ac42e8843f23290e867e3805700ca403c7a980051d620e8482485d107b2418482785a3087e1bdc2ff8ffb0bf90f66032900f000a3ac41d090490ba23d4c20b85ff0ec6038c02e91d10646208c20083d920651006032900f0ba23f1c02b82f70e063eec2fe81090b4e168c804904f05ca43421ecc065201e00147588f53074241242e885ff0646208c18b919487433d4c0028eb101ce00cc032900f074241142ee842907b21134823848f22310f667e385b9020a029402b91ef098e0d342dc8fc700ae47bc26280051d620e8482284291ea6039c032900f0a4611942749047091e46f427e8c06874316e47e381050bbe015c22191ef098a0e8429187a7081a020427643a19f8e16e402b844323de131c08280a5069b195c2424337806a10d478e41dd8582077218bc59f0b4e168c804904f00b2119a0a0c5c702810b8e2b684a284f7015486f426d8b66211a086c5a71e5501960028eb11ea6043480e80ed020a17ac03290490cae411c136820d0c960b8c8048317207e09ec77e8251061708ac4bd427b87ba04142dc912d1c6e38cc7f990330bd609b48dd830b041a09ec13b837504ae439c0028eb101da074402e80531fca02343b387c70fba0a6414d8223078a066419b84af0d4e0b6c1d043378b7247bc221849f091e411218bc0051d623fcc81990e701da0174218830d811a1d948468f9285c738dc719875522460144241426d9fe640cc7b58fbb000a3ac4076805d0106411424780051d621094873808d0ec6442426d840080cb001475880ed020a17ac02e8065061a083412b826d201200dc2d387d7208a42d420b808d0eca1d9c19190bd0f8e208c0f1829b066e1802136c0051d6209b402a8ff484db04142f5820d04f646ec19380051d6209b41ac831f02e63e2c0cb82e30d690c360028eb100fe4242136c1050bd600147588e371c6609ec13b837502da3eec03f8317237501960028eb101da04142f5805d1c6e38cc8198065041613548dd827b04ee411400f801300fe1f5c7dd900908f20dd416782b90b1207ca032d033000a3ac407681050bd6017471b8e3306220c341858fbb04da095c13b820306ea0194018834d2012014402c80551dfa40fc7c5809b07b210dc2d28107011a1d941918757104616042fd434d8062001475885a70fae411485a84170699019681980051d6203b402e8479208a42d420b8065201200dc2d3834d811a1d943b38323217a1f1c41181e30536180415d83c50dbe0d32032c0051d6203b403282d71dfa07b42ff82230f9111e60028eb100ba1f5c804806508f23bf23ebc5cf08561f5a136c3111f760c2c18681050bd60014758805d041a00740098083208a10ac2e7826d20121f5e01b84a18b4e0b52136ce371c6609b423c8efd00ca44f223cc5cf000a3ac421585ff08eb1d8c138d109027509b60f681f105ae161c1108374821b04140028eb1021a41248cd807f1f7d09167dd800502da3ac2086c1050bd63d4c0028eb104e2043420b842b048a4112086c105000a3ac402e85ff1dfa09b48048037011a03bc086426d820a09cc2f580051d6238dc7198051041a09b403f9091206509c608282730bd600147588f5300ba1d8c884820d0106411421585cf0806123c086c65b208d04163eb8f611f7604340828efd000a3ac441183230bfe3d4c03c827100c212848074271800a3ac40828efd021a208c19185ff1ea6)))) (q (q (q (ReplayFast.packedGroup 6 0xc446e051718b4214c40c385270a3e14b40c4908d217a078490890c91bb210dc885516b8a62147c2f490b50882121a417cce5105e35f28b4c5310a3e12128a7c429087637ca1a6c6230a62147c1a6514b878e2a4289ec189030a20be13e80e48fe720bc3f9910aa24742f43e250fba1f601640268c6ca1f731ec0258d5a8c470dbc1b2862321cf41fc14350df8622458a82fc187030a05cc0b38d591a562666188815a8c47417c311835d06de094c82a90e7209e06240c290fb1519188e86f912306ba0dbc129905520be439c8278189030a07843d187c72242188c06d8c608c47437c1ae836f04a6415482f90e70c26413c2d681e10f4620b43e3862301e60a74079904f06ba0dbc12987411331437e1ae836f04a6415482f90e7209e0d741b782530312061486f8a8ca247147c29890e920a9448612f80e9053143ee12f80db19a5439e82785310a3e439c64790e9809a121a873ccc301e625ea86fc25f01ca326a827d0df209e32fa86fc22b045e35a2868d0d104be096c6c650d18a62149c28f852d19ae0974679505783120614072505586ba0dbc1298531030e147c0c490551b5a32ac82f8d550466415c243505f8a62061c28f81892192121a82ad05521a2417a826c48f209943461178189030e08b465190c920c14246895808ca0bf417c830c51f0a62121a82fc35d06de094c0c3818920af0f7445a802ea0ab0d741b78253030e062465f9055005e073c6b4822b116941561ae836f04a641546c48cbf031206141ee83df1bc637ec01f85dd00de417c6b4822b0b66441482b879ea0bf162c0f8505781c646dc0fe91b319dd415629881870a3e06240e8802f07ba121a827c22d1945413683f8c9aa09305140d047e98a920e643f450478c5a18dc2ce50458ad21b340ac84ec8c371c9430d853289a3074c0e88280825f04bc35284d0a07f05440ab802ea06712b4266428985ca0a2280ec21d050d403e22f84570bc6425a804c19b1f2a120a802c0bd03353fd61c380ad03213fce20c84311d153fbe2a5869d1fcb0e7c3994f6d8aa23db2144c5c503e90a16144836305093f8e0668fdf8c8e09aa7e3c543211d217e323885f0e753f0e2f7820a9f831a241664fbf8726423a7ddc51909d93e6e03d82089f3317040f84f8b862201fc85141a78e76415c0d34f718f7209aa0f7c5c103dd1ee63ce87c083271ee482a81929edb0e7c84742cb86a608941654f6786a20b327b0c69f0e653d4e101914a9e5718e4317859c8f530e743d44efd8a461212773c5bf23dd3b8629484849d631f543cc47a98a861ea271bc5eb041538d603d82869c63158406681a6908f0934410c5c103e51f6625684ea8f9301ec01747a98c7a423a3d0c5ed08191e1608d818e8f0712b4265475586c6093a2bec2ab011111e623c817a898b17140f744798efe1e121f6c05503d90f663be879a874316cc795423180f2417a0e2c5dd03f9042e79580f30f4104160a3907680cb00dc07987a10219001603280c5020a19140028eb11c6238d4058900f00c2042c80480370742071403e83d9011a1d943b190bd01c60fb423c91e71dfa131482485d10b4e201c8ea91d103c608c411482ab075a131e13587bf0fb113160828065038a0e840028eb10162403c030810b201200dc1ec808d0eca423418b844321f511e61d080051d62041403280b1201e01840859009006e0f640468765217a071418b84791dfa3cac08685b32092110c81f447987da01940e2807d23cd11962e8900487db0e840028eb1020a0194058900f00c2042c804803707b202343b180e30eca42340e2831704ae47540fe90490aea110c885903e87b3041403280b1201e07141f690471f8641242e883d887db019403e8105000a3ac407a80f91dc23bf20e2d045038a0fb48248479020a0194058900f0bba0e84232881b2329119608280650162403c2ee83a1000a3ac40308fe2848b00dc0308400838b41140e2810500ca02c480785dd07420014758810b201200dc030904708ba11940828005048a3ac223cc1c5020a0014758810b201216cc2d3903f209211348238479048b03e412244798216402408280650162403c2ee83a1000a3ac401b806108cb02347f18762838b0e8408280051d62071482483ed208e196480e80f9130910060468d610ec90fb632b8104838b041403280b1201e17740e2904708020f6608590090b4e0e840028eb1006e041403280b1201e018432d85fb203a207440d90bd01c6441414891d4838b0e8403283d900f2071408590090b4e0414058900f0bba0014758803700c21f5c2fd80f501f2207477e901d217a0f543c18275054d0f6608590090b4e041403280b1201e17741d080051d6201841ec90470fae17ec07a83ed103510061d0898487b3042c80485a7020a0194058900f0bba0e840028eb100c2196c3eb85fb203a206c07983ec8743019408280051d62105c18b842920890c5e03e9174821704140028eb102160c5c20b9175208a10ac21290490cae411a18bcfc11f1611ac82780051d62041403280b1201e0c5c82485a30ba2015437b85fd103a42348df903f0b8e07cc16e8f98862f01540028eb121be3e62136c4c32489042e0028eb1020a0194058900f00c2004c03e8079208a3eec08590490856059c7b68f8b03e611ac2cf904f041f1bcc3d4410b80ca01e47dd80130b76) (ReplayFast.packedGroup 6 0xe840c4818707be0744017805721cd0e8603581390f4a104c7058c87197606240c383df0f56074401780311bbe0e846b280551a3243140c4818707be074401780311976382c1d08d6500aa346484581731b9143160b38d44874310c41d044138f561e94293852d218a466c84583f909da403c20951a3886a10ec6ee519b8f4a0d741b283d70a3e149c2b98183030a070a8ccc1791a0d46563e383c7053946368648480a257147c2405117811a44ac84c4cdf80ae34523d5c7a50a62147c3d58480933305d467f43a1874221268448f928f5743143d2813900d60dbc0c3835d031232ec6438e0b1b0a03cc3d58ddf21920c2e126830b1ac91eae03080f3006610c404687650ec64234071910b0aea20640fe899919d91e9609c806b222e45a465d8e1f190e00cc0798849231a1e946c2806121321eac3d790bd0646023420b8cdf19da465482a805700aa377c1d08d648f4b0f7c0c3818903a217c4017805700aa377c6b283a10f4a0c8c24e9195a40e17fa8c6c13922d2321c873c1751a31212609c9169222e0dbc1b28df721ce21228bfd0df1a89212609c9169190e445c70f806b197606240c2842910920394676516b994e36346be884919ad415e1419056a25300cc01c8cb2841b0a1c1064815902a07f288bc653022d42c621484351bb13e2e01b803319453b960319117200535360ae831e8f4712f44654139822e04e43d18d4d08de105c8ba8d59887e31fc20e8c7a9a9b04e421f843919051e8e09c843f1a9a04e420b806b18ba323c636822b021a1e8c3e3912118c2337c2138c7e9a9b04e40c38189219210fc2198c7a99bf0dbc1b28189030a039485882f09333095c82b48e59bb21f5c6ad48a581f203cc65c4893994632d43ebc0630fad219603788549093026c074875989263b920fdc3f3005d04e60358187031204e40fd8c5d18f64324636810d217a207437e860083f701ac37e81fb19661804079803310460c8c046817902de018c0308dbd1a7237648458d7883f701ac0c38183031243240fd8ca30b4e00dc300881d217a078c15d816f02ea328464e81ff80ae1ad20fdc1fb021a42f40ff41fb81e606240c390c903f600cc0c38185011a05e40b780611ab234ac4cc8d52827301ac37e8138866f018c2024139827207ee19188230c0104e609c81fb101a00e42d281890fc6484c8bd84b9066e32bc2ff816f19be478c69a43378eb203cc046833700c2060c6c891a919fd0cde19b8759830632748d48cc6866f060c0c280f3011a05bc03183371f1604d41708d4c866f34448458cf8841f061c0c18055026504e60fd8c5d18ee04e42e685d1192e0fe46374139807e16940c381830bfa400440e8c65211a42f4909917b074212e46498c6d05c2015409c41fb8b4a061c0c181fb0bfa400440e908d217a05e462e8c65007e0e84909917b18da12e4649805505ca04e20fdc1fb03ff207430041fb8ba2173c0c38189211a42f43f1817918ba31fc6378c6507420744636805507be00ba035c06b06ba060c1b2818507ae06fa035c3371b52045c0c3818500d605740ad82f306220c546b98db903f6465485286ed03fe45f4030881d18e642348b541fb8a5a149c27483df1b721bb42e884d7030e06240c29199005e073c6aa85a703fe212403387b119b646cc0fd406b830e0624698918d041e0f74035802f03a235ca107d17f0153061c0c1851f0a5a04cc931813080d734c403583371b52174408b918d233232ac1b7818706ba06241ee90c9005e09346aa803d0b4e44a46dc80a902de05ac6398d03088a1ac46d0820f1b6902a603581cd03060614432889311ca2294054813f02861d628ccc4330872465e6ce846f1b49465621f843318e601346ce51298dda44a28c6cd3122e201248bfc16b1a0545c68b88d30a2fb173437685fca2e305bc639516b809a01246ce87e31a0542962d285a71b3a01646aa43378a62061c28f8189066e429401783dd090245a632e8116a1d31a7439950a59956073c1ae836f049a060c45a888b015a21a282ac1870312476219bc1170cba42948834117a0aa045c19b8d9d214b0134639805720db05d468142d582e6366208bd0550a62147c08b82d5090d1f1683f8cee8d8701540f0462383c2322a16ac04d1916015c0f0c1751a39045e82a85310a3e43a408b905505aa08bc018833721f607843d18771069a41fc630434d813603a405943378a62147c1f2848685ab14c428f90e918b9045e31190550062045c19b8cb50bd21f1465d85a120da413c651834d05aa42f485a881d082e11043008cb30a121b0a836c05502ea32723e2c117066e32d482a8031030e06248558cb901f20d348648cb30f3f16ac218910b0b5b1fbc171c7dd05c50d3608b8cb901f241540188183030a413c65185ad05aa1e8c3e3920505390cde08b905520fe326c214803101da018c0468765211a42f419b8ca30b5a0b5219bc1870312432402a8cb3193a16ac19b42d5a09e441465141178c46415401880f3069a45a43e2811705aa127683f8cec85ab018c2d0842b0b9e0b5208bc06307b603cc1178031013641b424e8ddf00b2015c6b28d19039607843cf87a300221dc408b80ae893b03cc20f849ca0db168421585cf20da17fa3e2c03122d603cc1178df722e21eac3e2829904ae418402b8d1120ae33948ee8d7d02ce05cc2f590a51a7a)) (q (ReplayFast.packedGroup 6 0x3da6030808c9dd31254298851f014a1212764c16f1a91385e875807f02da35222bfcf6b0bca149c29680830afd353684580830be215fe1fc84ed212d05260e6877301c607f40fc80cf0afe052400844a1887a17442504cdf8ac60692659d15b159d325e6d28e1121323602649c16f1a95323e6d2848d1b4131766d4842b1b412d2e4cb8a998922123c6ff4a9781063da2549c7e7079128064c989910e82260a4cec99d1402039c0758c82940331740778cb8933b318464d80f519d1265e29885270a3e14b46748cf3091a33924cac4231dd126260c2896f0a620dbc29383650a3e14b4143898712fa033466d8ce919e64344246808319c922de39e89929127060c0c281c090d7224c65d410d821a448c14c484d884a401a3ffc651191d0c2e12e9115213104fe035813f18c202ac62e830b04ae2122185cc6118e601ec637805b00fa31fc2ee81fd0f5a1f1c3ff8c8b00260c2a424c18501c104fe62e8c73015601ac009813f18fe020c637825b1092321c8ee87ad0f8e1ffc645830b86160a62424cc7300d604fc63f808301020d94062836f050231bc12d886b18d23174009835d10920c2c546884d049921ae6348c6f06ca0dac63b831b05ee2a8a426c27b02d63192424cc7300d604fc63f808318de096c1b280c506de0a0462e835d04a6322c1178a8c8fff08bc14c476d944e033454a430b84461ffa09fc3fb015601ac293852d027e31bc03f8c6909d6136c1858ec919050c2e035813f18de01fc63485270a5a0fec275830b09b6317463980ab06de0d741298c8b045e265a185c06b00fe3174639805b00261db418587ff84563e64636430b98d2136c185476d80d601fc63484db18ba31cc02d8223061711bc63d803f08360d343b6877122121fbc9148404827f0fec062806b03ee021463985dd18ba026c055805b236e443c3d780e3091e124c3ff881b1906323c09f8405233a135c64b85e70cae321c4198c931f2e31dc37f884c827f109c32b8c86815702ac09f830b01d203b462e430b827e01ac1858c5d193601e40b78ca0880f061c0c180351f16429c64e430b827e02ac035805b01ee03cc6418c6100fa01ec03c8c7f18de31a42ee84db080e20043d8830a880f31bc2ee836f06ca0614202842701c2321c32b8282861706140fe825701c104fe055806b00e601dc038830b027e32d40748ce4861732840748cd0827f060c0c281bf06ca0d7426d83d700d6149c0c18185038201d4009851f0ae60c2c09f816b19fd04fe0358013030606140df81c10a3e149c2b9830b015601c4039852d00ee13ac1b2836f00ea0a0409f816b199d0c2e054844f012d04fe0c38183030a03a412d8a4d02d6050c64e8b4b067a04c2055c06b00b60dbc0c1852706ca14b40c28cab0616336c0738c7300e601d403b8d311ae60a046d084eb039a177426d80ab149a032c53640ab87b6026c06480c7080e28043fc813f01561d5a185c07100f245c20eec16f1a6101ae08b83a108de01aa09cc143015a3282072c1390866039209ccdd9084e377a072c41b1bed01ae1ae836f01ca0c2c025824d027201ac43580490062077464e8d0d021a10cc42441dd8a5a147c02484cd0b4e012c0188183116e07743f184bf0fea27cc137811b03c522de0c18a97023a279a435c0490096021c0c1851f0a5a43ec6518cfd099a12fc54b89f3015a2622185c08f01c904e618588b7197601ac1b7835d039e00641268d65045604e2185c8b7197601ac83f8ced01d222dc65d80e500d60dbc0c3835d031221ac017804b061522de8b483a0914b37642468de683bb0774659480f8a62149c28f852d196a08ac90847a599da096c6c24413830e06241ee804d005d0e8629381830a3e06142b981c083f70dbc1b2905683bb08ac6ad4139830e062445a88b7005d0396035836f06ca06240c287a5074207ec6418df3114a2a4c708813905063604072825d19d2124c4ce41398f4a07ec64183a1132a01ac4528cb90272104c1b7835d101e0934003822b1be607440c385270a5a062445b802f03ba3dac1fc84f31a82385c2708a9883bb001c6f980631b8a453c115808d02161d942d990bd1bba077466f480f80d61e9409c83a1082607ec6418df3114a26542f28a931c2217540318187031243246ee91bb083e02343b19109066e135c4078d4d0fda04ec6a04d4d830e0d941b581851a99203e7b583f91a82203c70b4995830e06247c590c9225107ee3d28531030e147c0c481fb132a4634636499583f60d741b781d7049a3174035822b01ee0e8463f8a93191e12344ca4a9380d6045c09c87a50742194420941fb8f4a0e848a7806b0f4a229409c83a1082607ec65a8063030e06245498ca3219244a4659808d0eca42348858575209a4462549c063022e00dc04687670fba466c3288cc283f71e94862912b06ba0dbc0eb824d030e062445a88b7152607ec883512b80d61e9409c83a10826045c29885270a3e14b48959211200e4692895c189030e432429887a52255466e246849ea18b01ac11587a5022e04e41d08413218a401c8cd91a58ca235b28cdc531030e147c0c4918ca1cf41fc67950c5845614c40c3851f031246346ae47ab9ada374413d8d20882714c40c3851f031232ec209822b231a3592209ccbb190e382c6fb88a500c61094019808d0eca1dbc1a6849c874304e43d58413190e) (ReplayFast.packedGroup 6 0x16cc0228119082e060c0c281751a3a05bc0bc8d491b9a06fc040804107aa045a107c4170119010e021804b0d86322a021c11902fa383c0218e1b08a6322c107827b07ed083e08c80431c3605f470784530c45010e053851f0a5a0b94265820f02fa383c08c841319160b9471686f7014e378c25e852d0a3e132c2248dfb0b9e16940e78417030e0d741b58189030a34740218f1d0fd6442409d8d4900e600bc2c5893b03e60bac19f815a85cb104c64590ef1b9a0b940bb8d1c85cb061c0c182e50261104e0e781870312104c6fd83df005e020476444678b8a119a209c119010e17d405383fb08b507e601c8400814f05f470787b102fa383c08c844f191607840538d6900b205f47078119089e322c0c3818302f204c416e8dcc814f07e468e805702fa383c08c844f191600cc0fc8d1d089a386c2d384411bf6173c20b8183082638b4419881d014e42f46a48f2703c5104e0fc8d1d030e060c264813283f305f47078119089e05d4645411983f204642098d4900e60204251441382de104a3d8c471197d128e6fd8429191507e608c87b100f633bc2518c8b03f2378c0be8e0f08e232fc07389848f63128c64581190f6233bc03c8ec88f6336242518c8b030a07e46f1811900b605f470787b11a9202046fd85dd08e232fc01980e70bfe44644b98763019a038c0fe47b18f6236220a4c1490ec51ec62518c8b03f2378c08c805b02fa383c0c28471197e00cc07385ff01361d8c83281488947061408c805b0a4e14b42514413812e322a0fcc1190f6201d46458039082636b403d8cef01da07e402d808d0eca423491481190f62020c6fd807b19de07e42098dad00ea322c076803900b602343b1910900fe04ec6a447b1882607e408c87b1191600e44048dad1b12322c3e28dfa9013104c6d68d890f62322c0fc811906de0d9403e8cef0502096c076899a8f8b016c2ee816f1a9201e467780ed212220623d8cd89082636b40fc811906de149c1b2852d00e201dc0398cef050237ec6a484eb04b6136c5ab4413830a07e408c805b0a4e14b42098c8b094701c403a807700e633bc6c48dfb1a9213ac2ee84db0276270c5328801018e1ec4404441384ca0fde0bc8dcc84cb06140c1917283f307e421a8c8a83f3046403b841b1bf50466132906103f2322c08c809083f31f140c4818707ba046401781d11b12099465f81f91c360dbc1b280c501ce21dc2158dfb22ea38a4145826710dd04661328cbf0312061c8648d6903f2386c0c1804d00ae322c68e83f720fe33bc21f805d01ce026c01e81cb0bfe21e44b489c10eca04643ab426583f2386c0be8e0f08e2378c1328dfb22ea38a42098031008e013c6458d1d086e20942e5817d1c1e11c46f185a51f19104e0fc8e1b02fa383c1328dfb22ea38a42e583df08e2378c2d281870306062482a80c3214e00bc17882231b12073c6778d6900ce099c022881484cb07e470d817d1c1e11c46f185a50306062413284130946030c11182411ad222a6022887d9f261fd413791048947011c0278622882705f4707841d08e2378a132c1f91c3605f470784711bc610740be8e0f08e2378c6d681f91c3609944628c8a84cb169401c910b0072018c3fa876b011a03b43e241f982fa383c0fc90ab1bf641fc67784930cae38a20fcc17d1c1e07e464590ab1bf6104c132806a882705f43318e0e84cb11c46f1841f15ad07e6298851f118a3c2c243417d83f2025c0be41f99fd233bc0fc8dfb091e149c0be904d0a5a099420980731a9209ce27584db15c9099620b8fe919de07e46fd848f00d205f482684511c36173c20188010f6206140e8887d1152362406381fc83f341347748cbf00a605f4222807720aa42d20becc8b087641341ee8ee9197e014c13990a71b12322c0fc8fe919de017407789751ad200dc62d817d011a3f5c1328e290cb2386a139c1f91fd233bc64580ef12ea35a401b8dfb091e10942518dcd223217542ee85d91c523624719827309c5128e6458dfb084a3fa4677848f03f203bc4ba8d69006e44642ea85dd1c52385c6c441f9991610ec7748cbf209a014c0c1836f12ea35a46d68fe919de0174077803707ba316c0be8365011a1d943b18767217a038c3e387dd20ae37ec25190a71b120a048ee91b704b6386c2ba81f905360a6422181e305560dec1d2822513fe022429b87890321429e0c3818903a2020c017505792ea35a401b8fe919de03bc02e808d0ece1f74247849ea09b125428f853108fd3fa68268fe8902b20548824fe9a0fe01ec6c490571b5a06147f4827501c13fa66fd85dd00de41fc0388c8b084a0614714848d1fd20382826cee9197e125482b8dad209a06240c2807d0542036a82bc9751dd232fc24a836f06ba0a34127904d8a62060c28f81890186014c23f4975892a14c40c3851f0312415c7748cbf00a2060c0c489751a9241348874975a1d637ec4ba8d891dd232fc1b78365214e33bc24790fb1b5a0a040789126a1f701440c1818921f5443e6d690fb8482030a853c071214d41368758dfb209a25d46c48079228633ba875c0811a9201dc853c16f1915413682690a700ee10846fd50a79dd232fc02881cf030e0624864802f07be378c20c8dfa92eb429c03d8075010633bc6458dfb091e25d2862c3c71591429e0c484950a3e14c40c39057a19211fa826c43b1915))) (q (q (ReplayFast.packedGroup 6 0x16d4111824b0fea09140d645b582960b921d0c47501f216d43b2808d00b60e822dac0f9211a174c88085b48ba711ec02145b58086060c0c4857f91ca138e12580c288eb010c0098053009e014423a908d029637641728d5b01f21f5a23ac3a1030e06143b287f9011a03b423a85cf080a135c83f815d199e059c6684475a0fe33921d0c189030a018c030805d105d035606a8da086d711dc23d8da52202367212fc0430446092c4038d5481ab010c06980430306062406a8477018611ec6d28223049636748808d550fea0916137880681ab014c6ce85cf008611dc6d280d523910196008804300ca09146d08db100c6097c144c183031218fc061425f8086429479684771b49091602180f9048a11dc708424580860b94067c039241a16946b0881c80cb00440c38183030a01940678289048a37fc12f920d0b4a2074411908d0646484c04684b900b6017c69e815b062237040b9919f1a21097e12f8042848b010c03185cf223202343b28323211a208c1b5814b04890dae021848d241a0b9623b847b1bb90a260e88043030e06240008031000600e401a824504be1d640e5807b005e0f744728d0d04960a246f584770b463cb46ee425f88f63762122c47b1bcd072e23d8ce2819f01940088043019e034c27140cf80f641fa032c36f06ca0a0c0328061019e36846d8884b1092336a069c03908f63672067c06506de0d941418011008611dc0678dff0a62149c28f852d030a38448a180e119e5033e2e880610086097484c88550f5a15dc2d288310c9211dc23d88a51bb9019600880431afa1f5c08b8d52802301ac055805b06d6004403d807900ca0b9406980cf194e35f469680330b9e11d404640cf80d6004403d806506d60b940698079039644a40198035195632d465080cf19863274432816d0b4632bc3588cc6839701ac03c805b015602343b180e323aa072c12e81dc839701ac03c8c9281a701ac02d80ab1b5232ec6c28e1f0066445a032c04300d6004403c807b06d6016c055865301a6072c0328429015626141b5808708b9072e03580210046411c02140d38086194c2f380d31bee32d46be8d3d1be6381c019843d2122457a069c0cf0066034c2148d851a8a204471240d3885602343b183232212208c30080d31a5a35042ed8d5081a7172409d40cf997632846538ccb08562042032cdf7196a35f469e8df3006610f404687630646038c411915f0c02381c37986751c0500461b5806b00b602ac021801100ca37dc6d08ce5196a026c0e585ff0ec61dcc06780d304be09146ff40cf9b42010c03580130156091406741cb887a072c6f940cf996a33940218dff153237cc06781cb886e11bc6ec40cf84be010c2e085ff0ece1f1c067829880cb0dac035805b002602ac032842b0b9e072c03f83a10066023488c8763221215fc09d8cd08aff01ac03f8043091e124c2bf8d410ca6352a2bfc5cf02750e862e7842b1936328423a8ca1074205b465741cb885601ac02d8043039600cc6558c9b194e212c8a18cc30ca632e20e5c08700d602142e7842b00b602ac0c2808d0ec6038c884840509ae072c2bf8cd6839710ac2e7806b00b602ac04687632212101426b80e3010e02140c281cb1ae615fe86790768397173c2159119091e010c8ee916b0ca636020a5c5a5221501966768cbb00d602ac0088043002610a402d85c100ca033e11181f080cb026c019808d0eca1dbc059401186d601ac02d80ab06de0d940c291311f160b9404687650ec642f4884857f07b6019412b8281040601fc0088da91aca32ec6768d450396042c115809b0eae15d4513814b080900461ed80ab00d6016c7c5808d0ec61dcc88485cf080a16d46698ca31a56026c067814b029a22fc00845b581561f5a2bfcdf71b42203c4038d5c85cb10a421f8df680cb3e2c898836b0156061417284e300ca10a44078ce50eda2a32032c0ab06d63e2c17285310a4e01ac02d851f0a5a02343b1910912fa0194279921080cb02ac7c584e3226201ac02d80ab030a21ac032822b0eda33b2279ccd321e635b2271cc5d1b42336c6d48db10b96128e24991188827194c02144078bae42640fe826719b50fde6c28d8d241a35e20a4cce91a8232e46c083a10066026c12d8148874302342ff840686d701ac03e80ab06d636a41d082e513110e86655806b00fa336c0418d7300b6010c1d08fcb05ca36c21d0c43708de36721b5c06b06ca01f41b78083050202ac17290d112f90b9602182458ca60e82121cd8104b633a20f0d16b1ae5045e028811682fb0dbc1b284e31c6a0fe208cc5270ca236c47b58d31039617940e885b506d614b46dc857f0232174c39c8da109e636d433f83db09c219cc2d886e11082251c308859c823336e47b58d310a4e14b438586511b6213b426e873923ad029e02c80a6822f170412581f0814f090c7cc4043823205f47078117191611246fd84531c36173c0538de3008635a42d98417030e06140f087eb211a442440e813b22fa454c6a48e330e0601cc6e6831502b5078608c81171916029c6f180431ad216cc0228417030e060c9098f1d097234740248132822f3b2408c8117014e37ec6f180431ad216cc022841703c209147728d890fda38ca0f0c1e119de01e483f41e181ce32fc0538de3008635a42d980450232105c02081e0822f029c6f180431ad2) (ReplayFast.packedGroup 6 0x1d8c3b380e30fba026a0d6d10700d6016c05580370022110c65a8033011a0b8c3b3409b80b637fc84c849f1afa01ec5a540378022026c0198035006e3e2c64e827b02f232ba01bc043013600dc01c81ad08f6356a0d6c04300ca041e0c1818909c5026e021809b08ee07ec04d806307f601040218107022e06b4082808d0ec6442427981e1132e2d2c8798e1083c3018c0468765211a010c88c85d508f63e4c6f341ad830a042e03d913e820f0dbc1b28185050603840ee83fb020a44644cb8b4b035a3602082c0f904d9034e01191388137010c008865100c602ac046876301c61d9403583db0082004429885270a3e14b408280d300fe07842ba85810baa330c6798d4b0216026c3ab810702da1eaa0f0c063011a1d8c8849119080a078426d8d4a83c3124c26d8cd0820b018c055808d0ec64424071806b00f601e40ee8405020a426426d8d2c820b018c055808d0ec64424035807b03ba101403c80e31b1a04146a541dd8baa17746c640d387f6078486881c480830044021804103b902a602181830312030c111824b1aaa16cc43e40418086034c08c8da500ca01046d080a900c6060c0c485d5191e401c2018cab0ff211ec061908d1b3a092c7c98d5481a700cc0698caa83bb19446d841198086197400840a9883e10948cb4041808202040ee404187be01940218187031201ac01780d308f6367421a81dd1b3a073c6aa85b300d602a46cc88130082340a054c0a920d90196009806b00a601946ce8435002601ac02780651a0601446aa80110086083408c82d4841b0194009806b00620044021865d1ae636943288db11fae0e8466d411987f20462032c01300220dbc1b280650bca07ec1068013074201aa0fdc0110ca2010a032c21100ca010c0088651002601ac0298d791afa107c0188d8d03f6175466b80ed09450846032801300d6014c02181f700c242c4108865303f6434412f876301c642640fe85dd1bfd097e009806b009e00c412f808c8423004c035805300ca42c402180110ca207dc018801303f606b46728ce90c3233c20d6c06103ee03b4046876301c6442484c8c97226e37fa032c01300d6004402180650cba0184028804f00a600c48d181ad02ea33f468a80f9061901960ba806482fb047c08e896481ab14b400980430a4e0352032c011002601ac0328043009e149c29681791a0e03567b5865102fa13b484a4065802601ac02789988023019421f80650022010c23d84351bbd019603282111b0a01840088da90086035408b8d64848b073c028802e842301940088da9030a08441ef90a70106013c68c829b02e609146e4805f22fd0a6e076849c848b01940088da90ba6377c10883df214e01446b281f98b6607e2108c043030606246fb82111aca092c02880c28423018c06ac5d31bbe16cc01c8043080203e423b8e0a80cb004402180d500ca00e417241ad82ea3432032c01101aa091406a80650022010c10881ad00b601f423b8da5063236020d6c21101aa010c0d686531b02018414d841320fe0c6667480ed2122209a14dc0430ca636920d6c2110b4a0f9406a8011035a3694137c477008506b683f90d1035a017413780ed011909be3b1832301c6208c8ea83f6835b335c0d6806110a9097e0ba825e84db03b4674425f9a0603b46674211802201941ef90a7009e0354021817508ee34520d6c5310a4e147c29690e681ab019400880d5035a004c029804f00a2097c1b5847504da44f418c85a508ca48348e486011ada34842e686df02e638ec6e883130422095c3f187ef0fea1f1c137829b2172078a232c013030a2074411908d217a0c8c909808d00be119467c90df23311196232905e863306146ad8d0d0b4e379c2e585fb103a42f487f81671b7a437c69c426d8026014c1b58051009e0f7c021826d1ab6343467185a700ba02343b28323217a208c0f185fb058e17342e58deb1bde12846f3426d80260dac028804f04da06143fa908d0ed6207404691c900ba017c2e68cd119ee0c648b1426d8b4a484c136881d0a121802136c5a5242642f413688230646023402e8cd308ca333a136d0bd0b4a484c25c8043239218042e686df04da33f469481e305761a1c69285bd0db509b68e485cd241a42f42d2921307be010c13684651ada35c46b784a18c2e19d42de912c88eb004406a81ad0026014c1b58051009e35546ce90a51a060e8466d805d011a1d9484690bd2426119608f81e28743061489f436b830a03e4077913f19b5097e0d6801304be03e407790ae84bf00440d6804f01aa097c04680611331097e00881ad00a2013c029801901aa0194191882304be0dac03084a086d70c8c4118765211a0f7c0218d7907ee33fc30b85e904da47246c885cd0b7a365433a859c84bf356c6a981cb8b4a17442fd41ad81aa01941ef80110086061c0c490a708f6097c0d683a1011a1d943b1908d01c60dac8808d5b1af2073c413802f00fa072a1d0c1870312016c030802f039e354a0d6c01101aa097c03283df214e0e840d6425f8086060c0c480f90186097c844836a835b06b404643a1808611ec3b28323211a208c88084651af106b60c3818900b621a401740d58022010c01c803708f6045c6ad40658022010c0c1818900ca03540d680310072091407c847b0afd09161728042835b021c0218183031211d41d084770186)) (q (ReplayFast.packedGroup 6 0x1e9242ac0c10fe91d7e3af879a860710ac815426386a6098c181484b87660692424c187055e41a206bc0d901ad210609490049063075c17345b5818e0ecc2da482f8f6e1e3a413c4a70c7e1992412c4a7048d1fae3f58796903313e461f48158f761e22409c3ef090520460528242901f0fc4361421f86d20d6c1b7821e81af035c0174809856219fa403c2e905d601540f84803855e00ba3ffcfe107663dc23fac54f03351fae3bf84f28fbb1b0c009804d212e11723ebc29515351ebe14187af050d1f2623084630441087e83d821f06e91f160288f208f6301448a647af80f646ea3d6c60d0cd91eae15883748f4b031c0d24785829a067a3b9c37520f6086c2ce45ff872a17fa3b6d06b06491d968aa8ae68eb301348354757a0b20f2238fc02502c11b6e1498aac8d87117c22a8077212d192603a82088c87085c1ca801120de0932311c0c1039118561f7847e8c2303242b081a48bff093c2edc2cf06e91756096819a8ba7086c7fc45b58aba06922c0c39b0182094a2bfc0c70286067a2bdc21b0c3d15d63a58c52879701441e5451f829a15740d144f38a7a3fd2271c59d0946081418e44a38d8e1b2c2ce44a184d61eec3f2449f872a0a840f4849d842e093a249c64b0c9a167220ec54f2011106620c880283c310740f0413f887e04fa020c423008111d6078899488cb1744208441388523b92165c381059509be2a5826e880f172c8c240438b46010a200c55d20910fe61c18784847301b411c43f780f2462a1f3c06122cd0f9638f861484970e6412542438716090a072c07701c90e860228f92838b01bc0e2436b886a46fa18cc5bb03e50c36376903683f317040fc430980b215ea183c3931f8d0bd62a88fe485cb01647f8412b8256066a171c539023a0e2c0c742d58d8e1b2c823429b8a8212a42b9428986f60a541e4427382de3e92137c12d0d4a133a136c1a507b2040212fc55d028a068a125c69f0e6109161418287013a1f22121c53d032108fe3218734842315ac0e3420d8c8a19aa0fdc2f504d107e6028824b03e907862e780390b4a07848a985090a02463c90941e18072207440d908d2212484c0eec4f9066d06b61848351060d052603091d4827f1694083d1bf0dee49aa072c4491189035603990ca815305140a38a5c8137143c2868501182d0196557829315a101760c381890489010e2e686e30bf901060378f2c806f3f4c0fe401180860dbc1b28011008204fc639805d18c20194641809b08f631ec21680d518de0a0412d80a9006e2d52054c4910ffd00de0088041015231fc021836500ba0dbc06a828118e63184637825b01ca061401b8081081631a4525814516b900de1b2836f050200da072cc7318c231bc12d836506de0a0409f847b18f6147c296804f18ca133425f8b5a81ab004402080651906026c09f8043015231fc23d8c7b085a0f7c8538117009e31b4632881301aa31da054c04100220194641805d18c231cc09f81870a4e14b40c483fb091e10848a18c6f03a202a463d83dd00a600bc03f827318d102a6641842107f60f9422b8ad681370104008806519060174630813f0086321c21c809b18fe123c03485cf08f6100c1f38c7a8137004402080651906321c21c8c7300ba318409f804307be026c8538c6f19aa11ec63d409b9906321c21c8c73027e004c0298c7b08be33548548c6e80cb0044020826f027d01760088041027e010c23b80110082017403e8c7f00f231a426d85270a5a13ac28f8c830ae615b457c405d802201041d0813e8083010c0d68041051201aa020c05d082e06b402185270a5a01dc03a807100e613ac03280ab0082041c23d80a9001101961b2836f050206144be896f131605140728d3080bb010c1b7852706ca14b40f0806b015601dc03a807100e60a04275805d00ca05246d48da11a62026c26d89c28293078403580ab06ca01d41b780710502019402e80770a4e14b403984eb008606143d2809b047e0396696825b19a1026e072846f0872026a032c0770a4e14b403984eb133613fc4cf405d83c201ac021865100ca0d9403a836f00e20a0403b8da11ae6077402e406580d601c41b2807506de0a048688064815306240c180c30446010c08380a9029216cc45441e180860a240d6c013008e01aa0a4cdd91bba35e48a18ce2815335546ce804501510466037884a8137090c6d24065815625f202ecda100de36c40c2807100e6336c2038d310926099c3d79233149500de0c38189117222ec0174011808600dc00890b108de453a020c477015500460088043008201ac055807d0ca204644c44041806e010c23d826f234500de02180110cba00dc0208043030a026c0328df301f2045c6ae85d31bb207e402d805d227e3392032c09b035a0e841ef8065214e0524030805d19ad05261ef8065214e01040c48187035a00bc0e7809b0022010c23d8651029106b604d8011008611ec1ef8065214e010402d807d0ca2045c0a4c105035a05246ee8c97007242420d6cd6d03f2379a0a4c14921321eb43d787dd0646127c04684910072338a0a4cd5303f235e204dc065008200dc03580ab0136016c0118df3214e020403e8d41029205b46e2409b80d6008c055804100ca010c008836f06ca06b404d90a700fa0a044cd865121a1026e035805b015600dc0208011008632d43288033011a) (q (ReplayFast.packedGroup 6 0xf0404a837491cb316c62e80e701de3bc22a8c509187502562a883991eda0bd404a8c76918b034c437885110be23141a5486f90a20e6439080d302c60f34449885f0aa23db417a82e105a6333c0cd485f82c621445568c9707322a6c10a89f7160a32bc3dd8cc715cd21062a7839710811ede62a88e517f915d63db857490a32b9442881b71965215e8f091c30335214606981c706863182418c1f7063505661e081588f83060c2a79070825b1a942a5812c85db0b9c2e282ea81a70bb41cb887d01a51d8604081608aeb15d45ff40d3960a034c3b0915b17f91ede3a08ad68f670e5c052819510611d86069841d8e822b3a1b0c3550f49034e176839710fa034a096c12d20b90d563ce835481a71d841768397036e034c65383610302058c3d982a9055a2ab410a8ca1083a2c0c3cb871b07121d423d9c2e90b82201a1b0c3610ec11d962af885e8ec30bb40db8a3686c32ab417681b71942329c0698163192e32ac3cb879b0efa031c10a818105da0e5c0b18b030e360e243a882a905d20bac184819510de120a0d2c7990f0e05ea07fc8610e75034e07f862105da2ab40db8ca7052208540698a83150a0e240d288510f76331c53741a58d021cb429c873d14ea1a9454040d385da0e5c0db8681155a03fc3108ca7034a02942ea80c7042a0a4465085bd06c20ab41dc8cab0f361efc13481f7063a31cc33a86ab0d9a1b2c2a7862d0336034c8a443619942107458187970712214c396853915e106960638215052232845818389046e1ecc3db879510ae0694289872c84d71f241ba40ff85da0e5c07f80a5155a06dc6508cc3194e08541358a83150a1d94537855f198e217c3e086b70e7a1d8454083610aff183438a426b81fe329c556821519860bb40528c61018e0e5c0db8ca10afe0ab41dc8cab0f361df43df826904d607dc322831d0e0a1994437c4950202129c4c4457f818e10743cd877d0f7e09ac32283610c1a129c332441d8f4a15fc5ed4361931221bc20e40ff98c20d8414682ed155a06dc0b18ca11536085451b80c719561e6c3be87bf01f603fc1358989092a1914306866486c30bb41cb83d706c2318417681630d46330c8788397012e26247238195017a32e2667c09506e9330e0b18c9699770f5c1de81c085db0bb41cc8cc3196b1534399482f905e08da651c1f706390bb64fb81c919ae0bb250ec07902b50bb6556838d02fe330c0b18cb5166e28741c38291042a328c15482ed19762cdc10a83ad01121c7462a42ed870e1e243d9818d05da08d2651c38705d20bac0eb8115194532d6556838d19860e2c66780ad05220854279878f0f6e08d40eb82e9055a32d2667c163199d335e556838d1986058c0e083bd07ae0a3466b82ad05d20bac40381d7022a182438786b70d9a336c1c380ad042a328e651818c99b7058c59b8b39165e0e2c83383b50ab61e2442d873b0c8e2c9a66bc38d155a07041de83d7051a330c5818cb582fe1c6c1c58ca7015a085427987890f1e1edc11a81d705d20aa465a808885db04541764cd580a64532669c569036933463068716999f2cd439e8b3899974514009914c998f0ed40658fde99872b94354869f197f2c042848af099770ab45ec4ae593ee2ab46538ae51606085414884f30f121eec5738b05076a3f7a572cae5155932e60f882e6996b0eb41da8bda995f1ecc1c380ad046e1cd6310873499571e945824ca782c62a6a651c82f046907ee3cb879b0ea21efc0fd4c698f2631a25adc0ad16b532861d983b51509287659b80ad1439327638a86aa993714ac28e84cc98c331845814c97955a0a4454d4c938bde1c3a643c53b190d323e3028668991720b440f4c87823a063a641c0e71d011b6e36d8ace8eab1d541eb4c7785c2066a5a5c3bb053e0f5a0b1c163072a08fa4bad1e10092007c09941639696058c1dd90e085fb0e2c83342fb9e6a0bec786416382c62b3c5a583cd16960ee417e8e371f863e6c104807f07720ef45608765146e2c140a18f1b0e723c6217ecb4b07720bf4560472b89661b1434b880885fb2d2c1de8c7707460d845818aad0eca28dc58287a50302158c3cb879d10c2050c07082fd1e6a3c344ba81791ca90bf638d8c8304ba096439d82f905fa3c447a3875112ea1cac72c8f4501f2194c7a14c839e763c3c4ba81791cad31de1e78b4a97a72f5c35c8bd298e70ab418d4c6f82863c3a5a5c163159e2c0c5a58c6d86863182634c8590e593186580873d16092d2e0b18acf16960e541eb4c5d9cae3adc07a8f3e98b7395c72380eb1d0d305e3bf824281470dd429780a296b7090c3bd80fa88f30e2c23c906696af39943948e6096970a946594ae581962b9a4bac39500e625d40474ad78e7a2fea4bac1e712e92a66039816094bb08141414a4b850e0a042f589ff80ea46ea4e1c4170bf9267e1e19068893f18e424f41598d9a056418f499982860c124cbc50f0a0e30fa2eac54b0ba926562b190f49313022c56e41ad828e1afc0d64627822a189a4bac04905cd25a61978ac092cb0abc1744629873221f2313c0a5031915de31485770c4d20c64188234928f179c36e48e58e8a3142462c69f05e922fe05287f4917718fc12848a98c7a3db2452c7950c2121f631d873490f318fc12742ed83ae0bb2401c1d5100521de28b8efc90df1254080486b8e4a086c1ba47a58ac6) (ReplayFast.packedGroup 6 0x13ec28189329b030ea412f4d7d80fe4522425c0c7109535e647280ed01d203c47264d7381f203dc7204d71803a004c06148b7931e22dc4c84d6f8be216726b6c7ed09d135a60309052954b073c55245d5872e1752089c4b1022514de29b8ffc954b074c1274a2f945e2a944b74807900e164435545b78b6e16ec1744d658d761afc5fb4bed8a0a13f45f642af9c923a0407b8e8c82270abc0894d618b823cba3b9c3950ee5176e03b875a85af0b5c2ed4d5b86d20d6c1774c118a1a14142858c10954b0a54513428f851e2a946b08a90851f356c1474d618522260a4c0c32f1301357627e8c3d8a1a141461e428f851e25f26adc29505262a32139c2731d0d1c7e00e871e851f0a3c4bd46a18d2a1a82639c54918e534f61d9825e933326641558cf30fa533f63438caa99d31a046744c41875e33f2356c5c50d592e9e69e8c41174d34f63428d3c9aa317143594d4b89b63cf20fac2e503ea170423f432995822adc1948ace868f0c541a341218d12048473744e580e213926a4c0150026037234dc6410d361cc26a2c6fd1fa925a61d789689a8315242654cb98b7a1aca42ac39b10a91e96024812ba0d63e3a05dc54b073602ec095455b8762156a368c3b50f49131608d8cb888e71b4427743ed8ad245da0f7c4c503de455c17283ed08e534f63418b9a9a734784024801f026d34c61d88563028606960d281a29a5b1b340ae4cb3877232ca694c393195d34961bc82cc9a43473c33a8bd29a3b1adc3864d0d8d8a343268ac4b30a65344636286c91e55343636490468cf317b433c4d03932a1aec67ec7990faa266267bc3af076e2f6a679c21507021d422c0c63f0b012666155832b133133c61c2872c99df0aac1aa4ced8b224602674c1150599328e19582cc855302ec0cd42698f2e1e6c3a887bf0552328c1344cab870632ac0c74ce5a38e16d2418c0270042036a1a9c353055220c41344ce3804a007c06f430586560c12620c687188115f61d6857c99bf420c1fc4cdb86ea075c1548cd78706046c4cbc99707f1333e0b38e8097fb0e0c0c7908317f919f633e84b50571330e15a831c896f12dc33f4adb8e2a2b6c38b4cbf86560b2262ec4710999156e2ad8c5c84c7098c39d4cb9823e285211fc39d047d32ce1a083d6995f15248744cab82422472650c39310f9325e2a4873299270e4c3994c838bc61672639c69d0e5d1f6e3e787da98db013c8c942bd844a022211ac353057a08d23c8c3890e3605fc3c884f28e1f1a043874c69842e41e4630c24f1897014418c44af856a1a542574c1f8c4243c223cc11b08f1204e2538812981f04a429490f697ff3bb442e8f7497fb04847e04bd98a7a0fe20c7c3830a7604840c7451f875e147a5e9c5850d5929d602c8ed8932f1e343e782c892d305342ae83051d62068a48fc2a32159247684182cc917f005c00f808e8d431a842ce47c18a7a0e2c63482428f67094c127869180a23ca2346c05521f115e62bc8bd317b515e62bc8c530d7a31322bcc6bb0d7e312217ac6910af21a32051ceed19063cea04ac7b301460bd434f809516021d145824095812a2b3a3d9c09503911ebe2b183b703451aa61cc86a90a921cda268c3b719bd025604a83bb01460e6415183d706861fa465f44738a8e121c29484d2883b038c20b9220874b265c607850918390dee4b48ace856332543948c8c840f102422e41ad843a02dc90a40a3996602541518b0301461074582419f85060a1410e905a82c70f640cf40a3960631b40514155895a04a61f7909a814702540b18c6114ea06b4094894d129e071c1bd80a28253318453a81ad012a058c10381c7074a028e15882ad02aa0efc1cb818305d604a409181950146162c40340a3805e035c10e80a2874b0ac4239837b855a0e5c1df818317fe316c2ba42b1877e074426881a918e5081e53a8ace82ab05547a941ad992e29d4630809502c60dec1548369040e2cdc5ec8bfd074a071c19782890fca1f44158828103ee31540d68301189604f466942b1812a06c4157836d03aa21043e080d6840f0dec53a82070f5e15d404a82b11956025415881d5194e124a3d7c20714ea0dec1b48c970aea025414187b30f5d081e53a8575012a0dec53a82b10d4624741bd809506d229d40e38c9718c20a1c45f8473012a081c2c787ae917f0abc0ea891f1082035a3d9c60319250dee64b8a7518c20e5c0c1809502c632844a6894f166e2f645fe83a506f60a540e3832f1b360a241ba87e704261ed43d985d51dda310445f81290246035c79d80eb202a129c2838c1e994329d465085749957162c48e4ca182c631846508397100e329e3048716994329d404a86a30d2e329c48ec91d1942124a48ec91d0e822542653cc6114ea071c04a8397192e060c5ff82071943247c239c74112a5081e63b86970d460e5c2ce86030cce19b423b84731082066c09180d7203a0a14103802e992f29d4870809498ef074c0e8828282170a1c085828285db0b9c17681f098c329d40e44c5d8d7e1cea62dc2ad0d461a5c2714bff8e4a4712572c4ad0a8e0fbc2654ad7918a01fc1404a75812a29be1c690ac93130ebc30847ab8e461eaa462c287050221be2f591ba90bf0e647b048518a8e431a3dbd223093515d62ba87b681a7470c023801d0185025643781c710a2217c0c1816307321c8406988c5055a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x343a3a9c47f0da614941fd85a90a561adc274860d0b761aac26c87a320061fe4846800d1bda37543a9827b097e349a3d1c6f115f51d4e01c83e88da716a4306800d0ea60fec39185250a5637c42f090bf0da635ea3a9c52b0a3a16ec35584cb07f6003439287230a4a073c3a985e1217e16743d186d31b251d4e2d4852b0a3a16ec35584cb039e38fc25e86050e4a1c8c2ce86f512751aae391872108d6326c35546eb9c7211ac69145ab9a3e11ac71745a98b76003439287230e42073c261cae3118e2b842ce873d0c062b7a23fc65d098611fc64644c388a6025a23fcc7d0b5616ec00687250e46147439081cf0cc6195c63a8c910fe6317c625847f193217842ce84c308d6480438290330d55130e3908c95056224bc30686f512ad11fe63e800d0a3a1c84295873908fe09ec16f84d318ce325415884c3188d11fe63a835f06ce31e41eb86eb078e2f8c3068c02801f14bc28e8481022e11fa006d1ff001a37cc00791ff001a16a4312c471016516a62d48c81087637d22d4c42908423212059c52f0a3a02cc18484810cba121a059c3710a5e0d7c28e863f090a198c129400f801e47fc0068c89085237e2007c00d23fe10fc2138c80801b105c00785db0019003e6828c83087e37842c180a708ce387400785a90166388a2c1cc83039e171c21b8d871c060c22233c52f0a3a029c6e08484801f10fc6418d051bc210442f48e210a4a0f7c0e7851d0e4a14bc1b985c70cf2389c21b8d870b920c241118417028229d423784711c3a32f430980b31c461b9400740b388d637ea007c033039a12e415d86730d1e022c41c883d0ea61dc400780b280b31b7c37786e31b7e37646f6400d9a0a320c6448c7d061200342d0863f191900366418c89001a10e4642400d80b2341463e84110a4a0f7c0e7851d0e4a14bc1b985c70cf2326421b8c710b92320c6448625105220ac071881d001a47442fc86bb11b501660e78d0518fa171c21b8c71039a10442f48c910a4a0f7c28e87250a5e0dcc33c8c990b9201646418c89087232142378625191a20b430985830ce63254235846718f205dc6334625882217a46488309044611bc3128c8c9a0b10cc682480d992231c41b883670506203463a4d05990610d464484170bb5320e0e785bb1905203612e8aa28ddb196c70344378e4a1c8c1ef8d6e85cb0f7c21b87250a5e0dcc292851d039e0b946cb86790b8a364c1b586f710190b9621b85a500721c8c39085cd0dda45f4800881d1a02423416e8d0522f612e46a88d92813303e421e84110bd2363c29283dd039e171c28e87250a5e0dcc33c8d9700b21bb4872881d0ede05bc0ba8d2f1a02042404082dd02624324172818b032a02641118ca9006602ba6ecc7230e42382a6dbc6f721f933762e383dd0e4a14bc1b985250a3a073c2fd85a319ba381421e86790c021bb471f4d338dee37b2682c5a5086e476a2fdcd05087a17ea682c7250a5e0dcc292851d1bea385433c8e190dc617e266ec5a10b4638bc2378e14820f17446cf80390b4a13240838db68d5b1bdc2fe44c98b4a1c8c39082df0b8a1acc35684b90dbe484c8408dd8866f0cdc6d191fd1b6e171c391872105be1acc26481751a090cde208881b22120cdc6d985e90bce368c8018dba866f0f9c66e881b2212171c1ee85d100c24744179814904ae1c9429783730a4a14740e788451a66457c0a38dbb066e19e46d14e178bf63fec7b44e118ec60c8c88488231b7a180426b86df0dad383e2e887230e421d8c1919109104636f430085fb0dbe1af42d18e3f1c170b7c3564e078e4a0dc41b385e9062e0a043274e03844610440308dab0bd238847018cbd08e2383407c830a9c0710442f48e21044601846d580f3061537ee0ba8d1a8da71c8c36986d509ae0bcc6fd4dffa1ba0fda6fdd1891b79320e392872307be320a6fbc7250a5e0dcc292851d1be2376c1ef86788fef00cc01a8c9e8eeb01e43fb442b8856018440d9109080a135c32d8dd302321dd46704df39be631f42148dda9be7106c21a8c808f871bb43818dd6838b0a643e187c701c6207c0e285f90b46364a6f7cd8300de37d2208c7250e46073c1ee85c70b39072e2088d77039636fa208c3df0e4a14bc39183730a4a14740e784110cf216742e485e91bde37a46f886ef21c937be2d2920d0bfa1bbc71e4deb9c5648346f244118b82171420885d122de364a208c411249238ba6f3c5cf0ba235fa3dbc5a50b4637b23adc4a502810e863db83a080eb01d43ad4de382de3b326efc16f1d6537761a1891e8b5f12f42d7868e9bb317442fe4dd185ba455a01bc5d1006d03fe2b183b51fc2191c3ce80fe9b9b18fc33543998732150c7b0469185be1a426e4c2f301c641da6e2c6cd02b5370612083089b7b177489a47f3807e1fcc8dc41e5a03e10d47454045808a07926dcce8908363a2a6dace79083639ea6d8c5290a36132a6d6c54709951d561c787549b5314fc3c14da58a82461c2b94da187261cc26cec5450335366629f905c83470bf48e381a29b2b0fe48e3825e98e718ec63947858bc61032303c60708a9078603181e088eb01a423a469b873a1a6a25bc3af0f090ade15b84b69b230dbc008862106ba094a3fbc06f0fed1dd603c8774848b31dc1224d8d8d9a13a26c4c50b0a0a2b626c2c2e91f2a0b9a499c025026506461c3819089f7) (ReplayFast.packedGroup 6 0xb740578e39020e363c2e8813e820f13541898e3d0b9a04fa057c7250bd2193c12b814b001a0b9401bc061006d01d61ef800f0e4a1c8c0e780af0b9216742e28107211a01d2083c00d103a1804067c6f70e063752057c00b0b4200347c68074812712ac23f407586d6072a02fc00f019e01d402f809318ea05e46cd4093801e033c02f80750b96002c04980af211a041c0e5c1791b7e37543f1846b1a15041e007800b019e017c2e58075012602bc846810706d636fa083c6810bea1c8437c87290e2e2c1a057c5cb0b42003476f4093801616840068c791dbe31f400585a10c420034846883b07d6317c12083cb22ae171415d8c950e0612f415882f480bf024c03a85cb0016168400680af103a206c84680e3020e0b740a5805f18fa32541f5923118be072c633405f85ba423400585a1001a017c1f38d7b1b260fac9188ca91a02072e1208dd080bf002c846805f05ba16840068267069a072c0a4434d9af633641f5807d23ce32a202fc00d04ae052402f8d7a84cf16846c9826704ae052216ec7230e421714235883c84cf37b467a83eb00fa479c66441cb8e421ca4585864715d5041e0068c750296041c6ba40af8016168400685f70dbe3764005800d015e1bcc71f84650fe6364a057c6df1bb217d42d4409380ea07746ed80af190101d600585a103ba00340728ddb1b4601d46e18703080e2074846883b07d61f8c65b8d13048211ac8ab8e05057612f491c40758016077400690ef00b2381484686f7103a101a025c04b0c8a00341b8852506ce01d483a80931afe339c145807304ce2d544cd81b5019229220a5c5250a563532067c5f5001e002c322828d0c42199a058c25704ba2a5c63840af801a033a02fc039029501660ee8ddb001a147429590ef1c0a48c468984cb05b9002e0ee80591bb637f408b8cb70cba37e43308da300be38040058c811ac2088c025800d241a207c3e39121106e339a02fc00b190235841118117196e00fc32e8df90cc2368c006814b0fde42343b8881d069a339c0588de72391002e08b8cb70cba37e43308da3001a03cc005920d0ca63802005c5a5022e32dc01f800d103a208c846876f0646072c909808d044612e4005805f015e34fc0c5811d0d1a344a02cc00d0e4a1c8c0e783df190601646f08e1d022e17043308cbd086e16746d5803f1b0e17242f48e2104ba07c414bc0e5191107c607980611f9101661ef87250e461474390852b039e01642f4859d0b8217146f28e2f02a612ac0f5c4cb097a2bd457b873f15e1054e8bc86ec80b301643308de51c56172c0728c8d0072379400681531c5e11ac3558d1f0dbe40020a9d17b210236da072c4490bb5016602c815301ca36bc14b90810395039600680e51c56045c6b08cc51922129c079898481cb00342e5920d103a42340e581eb007200fc64680e5198107ae0e5800d03d607c42e2917b1c5d07ae02581ea839700347cc8031029501660ee800d06e20d9c0e78de51bd2367c2e084371bee35ec141805904ba213c5538061089231f20a9c3df001a1c9429783730a4a14740e781531bd6483408b85c1198a10dc33c803f1b1e072c71e84c9008638e214bc00d241a36ca0a9cc8307be0034392852f06e6149428e81cf02a636cc6d781170b8232b421b8679007e35d46dd86e70e722c2438684c90e29054e40e908d001a054c7158117198a00fc3f1917b0dd507ae64687e3027e16aa0a9c5cb07be1c941b8852f0e460dcc1af85250a3a073c0a985ed0cf23cac2e282531c5e039409f8c8c82a7207c3e3822306e20d9c390815305061bfc6cb825d15662ac43a0829682a70f7c1b8872306be14941b3852b039e2a5c2f884d5010610dc79581eb212e094c122815309d91bfe1b883670506320c00691b50dfe1ce45718b0908921c541728c708dff1b7c6c386f30dfe364c6ec8d76883301a424780eb083107760ee800e8bfb01a424791de8987465440f447f87ae20a2138c7250e461c84261860d0c0a167446b88dd0e7a234a0f0c6191c550776006882d0b9e077423586ab0dbe09c40f090fd2002206c63391090096173c497427183ba11ac687827102d634ea138c1dd08d6343c75a817518f9077641685cf08fe0fec00687b704e234cc2fe881b221204ec69d87a31d6a077463e47a38a561474265800d0f462b62138c52b0a3a132c41685cf08fe0fec00681e104e2231c56c845b00960b7446d88330dee206c8009109125f04ec8358cfa91b7173c7808d26918f12f425f8c9505ba349a138c82d03c2173c00688c7097a375464a87031d6a43f46a782711035231e416852b0a3a132c23f83fb001a2b6422d8eb507f6149429584eb15de136c69b87030e2e2bca416c47f07f60034292851d0a56378441684cb1c4612f456c845b1d6a13ac6a384db15dd20b623f8de107f6003439187210b8a11ac64d8d1b0d6612fc16f8ad9105a116a355c5c50d5520f616f8c9b0d6520e625e8729182520b64168eb51a8d20b60b88dca90572c24583873f09562c02414d15b0ea51dde3908dcf0de61dda3f9c7230bde0c4c36a42dd80960b7445f81368f473ad422d47538ea62b521e3c3d7078e2b1a3a9cacf0e7e2b4a370cc8d0cc231d2369c05521a516a637386e11c4511fe2d486d308fe183429283fb0a561adc27484d920061fe484687a30ea60dac0ba8dbf04f6)) (q (ReplayFast.packedGroup 6 0xc24237837106be11c41298097051a05e402140a7812e01d46ea87170eed0236312800a80eb372c02cc1791911010e00584110b920c24111800d0dc2325439485a10d5a322c2bb400f801602c4007808d008617d453a805900ea04fc36b4075801602c420885ed092a179c02185f500ea0c2408380e5014e091a083c00b08221b2c5748aed0e421cf457540e59bfa123471540598016104405885ef0bce17b4007804300ea003402c80e5014e1c0c6e740e58e06366c6bb8dc30c32374a02cc00b082202c43648059011902c6021800f0f8602340058a750bea1c4c02cc00d07de2b7a007c08d001e002c2e3851d0a5643bc02c4099888a486a046c0430bea125400583090b8e0f7439287230282119c0468093a25a2092046c4950016119c0a080430bea0c24412800b0b8e003c27884110bce010c2fa80750b920c2400687230e4202348778c9c811b023431f8e2e811b168c37b85f70c7e206c6fe8d8b000a4424037919c809719cc8ce91410d1d010e007807500160c2402184510389010e04b800f80ea002c2e3804301261b4c058804b001e320c2c180a71c39003e00584110b9200346fe8df91a26045c05385df0bca00d465b8da31c02003c6bf404b8162002c2e380930da629d416f804300ea125420885c90612088c1ee800d0e4a1c8c0e7808d1bfa38146898117014e168c01a8cb70396368c02585fb1afe207c89687c71c020a64890816704ae339c69f83111f35023624a800b08ce073c00585c7086e02c4049808d013235d2046c00b082229d405881cf0b8e10dc0e5852507ba1474392852f06e619e404982df008601d424a85c9001a01840a5808d0646208c66e40b1801629d404982df008601d41848223082200346468c81192a045c0538c830bd2317c63a8c89192203dc37b80b11e49024e021800b0822171c1ee87250a5e0dcc29283670a3a0db40e781530126320463c84370cf217a4638831d19320be4406409382a6010c0058309044610442e383dd001a1c9439181cb012617942f8912d0bde37e46d18dc31c02382437784c321c9024e0a981cb0086002c18482230822024c2c18df91b4635fc2ef806106163802049c153008601d400584110b9200340728117012632dc6d18dc31afe00cc0f8806120a6097470485e71c01024e2fa81cb001610442e483090446171c1ee800d0e4a14bc1b9852506ce14741b681cf0cf217a418e8107012607346cd8dd3001e35da0e6c1cd1aea365c3778601103e1f1c4c0829c839b01848298dbb061638f20a9c0750016029c64680e582f2373a021c4950016119c24a872500160f7439185c7008644b420885e50cd9010e03a800b08220034021815301ca36bc6d581170bbe32b44268db281cb003400584110086054c03a830901ca177c0e2c63f1c390396072807500160c2400686190c7e38aa0a9c37106ce31d46388c890bbe0a0c648848d04ba18145aa4043801a010c0a98c7518e2186464841538bea0fec00584110be601d4006806301ca07140e5808d0066054c08b81e11b5d072e03a80f901ea36bc08b8cac838b1d8c6e48e1082a732b430c8cc481cb01d46c58d8f022e213465440438bea01d400584110bce010c0728d8b1aea365c08b80f90126104a072c00b00c610442f383fb00ea00340a580e51b5e36ec08b9053195a366c07a9091066d039600680f901ca3da20a5c5f50016171c00680350126045c0028d1f20a61b4c6e740e5801610442f38309044600343b187670646038c88487c7104641dc6de829d0c020cc435e8e0f1bad024e00585c7001a00cc3fb86d3020d010e00584110bce19141ed80750b9229d415d83090446171c0068719191a316463a8c711932045c0e6806f18be414c07b8c7905be1b4c64a8c670ce61b8c02185a3038a207440d82591076205c884868b0d1e36f47f585390976137c24583e50a2901d631080750126002c03a80e5082217240068c830bbe17940a58451012d052e6408c75192231c4309848d04ba20d47f5413f8d4a1c5a072c621092a002c23380e4820f32f46548ccd1ad232c2072c495001610440728c830bd219a2072c00b08220034292852b0126177c2f085e50c0a180c27480e5181226fc6038c0d0d7203e46dd40e586e20d9c1418985154e2b8c07c86471b65024e24a866e80eb1254233800a80b31b4c267404b8ba203e470b400f84ba07c2005c1dd001e0164005804b052e37e2025cc831902114c32b804b1c01002e02c81dd001637e402fc5bb001a073c138400b80b2320c007800b00be0b747118de10a3a1c8429584cb097a1ca457a405f990605e46e54059801e002c0ee800d0e4a0d7c1b387210b42017c02c8ddb1bd203942f4865b18fa054c32784ab04ae20a401b83d7029635ea02cc05f001e01d40ee800d0a3a14ac02c81071c02370c3818601103a42343f18d1308d6381426584bd15b20d7c1b387210cb6024a083c7250e46073c1ef80e5192217a42ce81530b8a041a02cc2dd00b203946488153020f12ac64a851d0e4214ac0f540af95ea1cfc57b405985ba002c2d081dd001a32047028059211a207437b85f70b9a379c88f8e0880eb017c2fa800f00160774006808700ea02bc16e8e050a3a1c84295845b099620e2057c1dd1c02021c2fa800d06be0d9c6e1845b0cb60f1c6d1407580be003c00585a100ea) (ReplayFast.packedGroup 6 0x3d720b4c1691cda05b47c1416982d2059c74641cd89aa0d320a9c095138904ee0a9813b039a3a4a25dc28718ee035a196c14d065a1af41d79062894712d40a884ec893b2a6400b91028937155c42541ff899e07fc26544938846126c88d91de80370274027801a8917163c19f82ad0b2216141fd447f86123584241447180fa103a237c60d0e19119e1f980bd090108c62b28fc48037006c118446580361dca220c01b100510de00d86a08857006c686441580363442208c01b18b5035e00d80d6843f006c10f42458036091216ac01b05a9101e00d8f2a87f7006c27143eb8036124a1f3c01b09450f9600d903e87c7006c82343e1803642821efc01b0d4d0f7600d859c805f006c01743db809e27221e5cd67063e08221e3c109082908be005822f1aae32b41198dae86e744740fe42c7858e327a117c00b06e608bc6b54373845a08ac660422f845e3292086c0e904560432021ce8b1d1e108c746400f8086003a0a7c14f15e213f4577414f8a0a13e457c405d803601740354093802e458200dc01b119e024c0a7836d852e0722025c5a500950cc61dc833086c30cf486b434d87760a7c83e40939942024a123c11b048d0cde1c38c8686630cf47fb4329876e097a189c1810e3a0edc1b040938036024a172c37105c90c2e005824c85eb1d5c6c041eb871a07aa175c0c705223c3a0a7c14f12be1d34494414f8e8e053a172c00b049d052e14f814a85bb0e3414e42c9855a0bb2161c54709a50ac61d98d94853b0d0c1eb42998556335a14bc63b1ed909c610a80cd0ffd099e31e8fbe84971f6c16442479d8a3b0c76082c3045a1cb2120c63d093907c60a18f5883d70cf440241e1871a07820f2c54d10bd0786156833d05d5033e156833d005b0ee418d40298c1a19ba011c0c901f9006e06784a9003621ec2a083df005a008c01485730aa615942b3892d12620374453892b01920edc268879d10c205740a28f151e26123426c873a83bb0a7c84341cb8aca13a20e2c6b30e2d053e39f892482970eec889413f8a86049e2b285728037006c20b81268037006c09f809391ae233c39f88dc80370f741ef801b0852024c0a9865d027e053c0f28701029607144658503119d053e00d83df07ba024c0a9865d027e0f8c0e581c50e121c2c0a784e90a2e1cba0e5c4170b26162c3074153885210fc21a903a8037024c09f81cb0036054c32e850f0297252c281893b0a923efc490874712b5006e0e581c507be0f74049813f0b16006c1f1814f02a61974331814b049607cc38587051b6a36e42748517211e3efc1ce81e108363a640ee8e8283c33a9474281dd845a452a0a9c3df07ba054c0e6c41b084e3a5a0a5c13f039607140a7809307be0f741f1865d04961cbc6d0851709d2052c3848db90652140c46541c58d3a07120e5c13f0a16254c09f850b0396252c4a783dd0126073420d84271d2e197432b8e991d361ca439c8e9d0e0a3a7a0e6c3df07ba3a4c2198ea30cba195c7528ea70e521ce475487051d55072e09f850b129e1cf44a941c587ba0f8c6a0414f89f6250427a8936827f0f741ef8df30126053c20d842918f604fa0a9ce9308663a8a0a7c09307ba0f7c6f9814f18fe04fa0a7c09307ba0f7c6f990b1027f0f841f1813e82970f7c1f18d8c827f15c42b785328127024c1ef83dd02763a4c2108e94827710b420d8ea0812710d404941278046006c048411985423c8a083c1c901cb0e346ee40d581921342067c3df0046006c1ee84ab011e115a059c11505f9024e1ef83dd087610a481c407591aa017e46180598e822362025d247085e49aa021c11f023627ca007cab5023a27aa006c5431925002e3918725001a002c1ee83090b8e1044007804300b201d46e3804b097205042338da700be383404980b309e205e464240b39b0637d46f7913b109e38642f38e128097010c00780751b8e002c208852506ce0db4295804b1c1a320c2f085e509d20c740b881771a8605e468b80d51909012e021800f00ea371c025846b02ee345a025c043001e01d46e3800b082217240068e152492003c021800d0016104453a82bb00b238542d1804b1c26207441d868f0ce638642f685ef1bea360c43284671b4d01d602c800f0086002c53a82bb0822171c184800d05be1b4c70a8d170982119c03a8e0d0b46091c025c5e90bd6179c6fa8def0096386203ac00b14ea0b7c2e386d30a3a14ac26781410c0a104202cc00f0086002c2088a7500ea371c16f8e150dee1b9402c40758de21c0c02cce190bc23832021c00b14ea010c16f805908e202cc03a4059894e0162058c0951319029e36484e8811b1cfc58340598952010c0058a75001a1c840a086a500b101d638086fd1b95016660e8c250e7e308a021c00b0612010c2e386d30a3a14ac267875b10aa11c4237837106be053c12940438016010c0a0844f089a01d400580430282113406787170e4220aa021c00b0822172453a82bb001a12e4021844f089a110402c8c791b9637546e186f70b46018c0258dd70bce17bc6e98d771066213c40d8d9b221210ac09d8d3680b3002c0218441089a113c1af8a7506da0bac0938411001a02342f385ef00b2033c0bc8c951902324463885a302e20464635877518c502360058043089a113c53a87210e2601643e1882a8087002c006846f012e023403a80a70016))) (q (q (ReplayFast.packedGroup 6 0x8360a6806b077a1cfc459414d829a00b403583bb07720ef41d188e912a222b448988f7120e0aac0c0871d19e61e5c4ca41658d0201ac1ab8cb4829b1a040a6800d02ca23bc475874311d105960a6806b07720eec1de83a302ca24244ac88af122a23e438e8181055633cc3cb86d111050596340800d06ae059439985490e862434343893e82cb1a044838687192e24d20a6c68100d60eec1dc83bd07461324166820d029a25744aa890b1162245c47d871d0556060467987d30e860cb412c829d1289053610683b907760ef40a6868509e105361238181058e1c6c166859b0b2a1b5434083a303a20084015890912b223e41558cf30f2e08bc12c829d02ca250c0a686bf096e3e7c12d8fa6853b151c1b38365095a1e0c2b28468841b0ef41dc83bb0746083414e822f04b10b1e48a868511fd0a762cc85950952193c3354247915e1a14450420d92ba255410684a90e860962106c95d12aa242c458891711f61c741c081810ac60aac35d82150fc2218c106873a8243129c30a406b82420f24035822f12921cf44a8406b80d60f24090872112ba25543a1894c845f1d2439f89588243091c14e806b079200640138121037a030c117862109c60b1c443873d11050b1e163890909e31cf448642c7839e13c405687c1058e3292278c8970e7a226a271c7211216221444c80ad0236327a123c06b0e42091c1e4c06b053a00b439088d506ef23641a6c73f11990a76035872111aa2364182806b06be0a72182c73d11a1091e47688eb0e7a23ba035c1d303aa01ac1c983750e6a0042035c06b07a222d41c8838d06ee0064013888b11aa14f406188691fea0d343c98859111614f445e80190056073c098824680d7074c0ea806b06e90b36166895512161a1c49e42cd859a240c3418908859b1a14344893880d7006401080270306030c03542599292241c342894c83670ef41c9907a835f0e3c152863f1549048600c802b037a04c202cc6bf12d100b645e802d00b206f40d98121064e0d0444588d51192096446041218b1a166c0d986b300560064098888b11aa232408d80190042023c344812102f23e12016c02b003201640de8131037606cc182889d005600840dd82cd02ba06f40d784e3005a0f220d7c88510fe219c29e8d95076e221a016c3d507a600b40d784f4879300840dd84e300560b340ae853f037a0f2465984fb0a06149c27885728a070a6c292907a89f70e8c1e681af111e245c488853d1b290f2600c802101220f4401683c909eb244427f890e89e314b462e80aa89c700840dd82cd0b2a006484b808f094a137e1f7845689a712ac3d6402d83a2075401643c982860cac18dcf5902ea39ca182c02b00420b340ae8019004e21c44508905028a037448080c91dfe05d40478e50859b14fc2b284ad060a15cc16684cc860b1594010802b0fb2371411842cd8b2a008486042c5923a0bf2160c129032a43da02cc0591185098e35f830484c31d0444340598366016212cc2ab17f908a629f857280b3016446a41b3852e06ca0f8c4ab0ae506ce0d981c38032009c11f80c28367150c14d84a90c763bf20d7c4cf117a0c6c0158019099e04c416081af036622440e1907b0e42226c44c873f112a06ec48f883110ce222444680c719c1070e15581d1004200ac0e783a3077a0eec0ad8889111a226c0c08143132a1c747ac8f9d1f221e5c16283cf0ea209647d041b3835e226c3a0887d113106be0e982c103aa00ac00c84cf02620c6c08d8d0b06ea0e0c0bf82ab004206cc0f881c3074607447b98d09078606bc47e8f0504c2096c3a88a9283e307c41de892683e3008401581c382b63d640a188b28367046c0158019099e04c418d81d3058207546858375074607447b981cf1eca34241c1817f055616542cd81b303e2070c5fe82fd0e7e1e243c6879501121f3c4ca82cd0d0208a445588ad1b321b74388422983a2098c7b941f1863600ac00c84cf0262046c68481cf1eca07447b981d305820754685837503660e8c1c1817f055632bc0f886810e6614d42a183f90f121e5442d87d1011226541148263877a0f0c0d788f504c23c12114c3a303a23dcc010802b02b6228c4568f590776155417f8263113d07c61c1811b05560b3465587cb12361e541de89951155070e010802b12460ef40ad81f1116106ce1d1838302360aac0e981cf0e821d1c0d987890f961f941fc818d1a4a0f2429a80a50d020a341158733049a23b20d9c741078a0e8c1c1811b02fe0aac3ca8089132a06cc3c6877f0f9e1f9c69283c90d02096411487330a86070c1e188f6845322c41e188fa83670e0c08d83f9031e063429a8229036632bc847863f11cd06ce458894d03660a6a18dc32b099e22f2160c019004200ac0c28183099e04c418d815b09a60b0445081431a6a05dc67c42c1805600840c2831b02b60b0469a816b1a0d0b060e881cf09be0b0469582f71aa5137e67f82f719f1134e0158021030a0c6c0ad80190306133c098888f11fe046c683817119f10c6e1b2818503a2008401581d50635133e00c802b03aa073c17482e70d4a04ca120c2a10481132e0c18721073e41ea264c8eb11c21a1447644c38e8a2362260c5570ac61584619431b863634b418e434d916a02b4445430585560c120b9c5e3241d05b64728d791ae639740798ebc82d305a473a8fad02e6) (ReplayFast.packedGroup 6 0x94c2088796810b06ec4c5853d010a082c29484d10f2e1dfc1fc84f305c60bf45898b2b022a1a9414d85212411021625481bb0a820212105ca4d14da299452184c90196022c5ad4113854a132a042c0e1071e0a9431f84810cd619bc0af85df0c9e103410580970c3a4144042816d049e02fc05c8c4b0282044c017449f815a127a268c4d116e23f84618455594fa1cf453f454d96e21cf45b745378da22bfa29ac535132a03545e3453597aa26246184481871e120225dc5390d1233c2255c0e505460e3c31f821707923184337449f8ef603f2014c4ab005104661e181850c7e0e5410b82a1093e04643d58259017e0d9442484ba8a670cc40de8acc8a53031c0648b5c87b30f6407e451d8c7e030443b451588aa140e2f686c289f70fbc1ef41998542066227ac0c1117513c605285d489430a4c1d3821509420a22245c29f0915138e32686c2899f0a9416e433186622bfa265c63f21e10cc61988af88993290c1488a4c86631cfc57e429d866235f414e44c386ce0aca251c70f0e59126662090f489170d0c5374129824a04a2240c2a51965119e3528ae48883182c33741e18d4a078221bc6c90d8a06ba1bbc56906be06d205ec60d0e2a0ddc87840b7816e02f4017442b9b621202091c4b502a2048c9164423853e07aa20ac56705350df61be83350f160fe2174c2e90ae510463bf8810880f159c1fdc5430ae50e7e43e839f037d0fae03b91c283e315040f843e58ad21f621f1c38d226508f62ba823d07c31d343a783e2847b15d41f283e083a708f40e943e781ae06d21f2c73f0e92300a1f1c74718ad0f86600874318090ace10b83590566093c16c8051005d0f7e30684a708bd0f76195832f17190f4e5d38ba5187e1a2462843cf8e16178418a91ce879318fc0ee415382a62e521e3c3c70236047c50943c7940e04745c9401b8b4e17e200cc01900350e8e00c848a8733006421b4377803210aa1b8c0190829087e00c821e81af006406b42d580320b521b3c019080d08ce00c823286cb00641f5436180320f9a1afc01907c90d4600c83e284e300641f0426180320f7a0d7c01907b900be00c802e82430484294812880bf191c138402d82d605d4738402b8aca425a00cc01911aa017c01681af005501d62b2829a805b00b41518074845f0e6c0e4402d805a0a9403a402d86a2006446a8377054e0f541e98261037600b41af88eb045e1fac44b435f8e7a23621a9c53f03e1098600c888506a6098443a4353803222141ea83d3110e1cfc39e8881110606f4016c4cf00590d4600c88d500ea06f41bb4075803201d21a7c2ab0ea1006600c8868869b13546b6432d8cda185c33741e783ce1102189c5c70da50c1636382b5063d0bae291852121ee189c09442e98ace06fa172c4ad20890b66150907882c3005c0098160843f0cfc10f41c38932070a090c54702410b5e2a78466859b06144cf42cb8a7e049a163c56909450afe1c78b4a853b0ee41b0425d809e0f1a12dc4230bf901162d9804483a30d8c0e8425986be0b92123c6330ba509060058d56832f0b640cb8134846b0d441a94233877e0fea10fc3bf082107ee1a7823483ab0ed43b241d380160b5a0e8c371043d073e15a867e8367142c5704199842e1602013c29103a100861ce8240803308fc00c80270042030c0cc887c804306cc010836c83870a440658536836700840d981cf079e132c0e04021852e070c390801903a600840ea823303f606ec1c98307039e247c4188661079e023c4ce83748467070c11981fb83f6230a119c3d5039d08be4ac88f90da222ba0fdc1fb09862342106c3bf064907ee1cc802c839f074c0e78393049a00aa0d9c1850e4206ca0e8c49b018e1d7a0d3cfbb0ae5059667284f2829b02b40c640db872e3672035cf631d8608cc7be402b805601ac1dd88b9041a22d2015c06b077a0ee40a6802b06ae07540e7834305d20b9c06d869f02ca0eec1d188b5113a236445c88d5042a06042b1871d0712050c87a88691f42031c0fd40db8042428a015c16500d60eec1dc83bd004200ac0d388ef01b622ca0d3c59b00d60ee42ca86d502ca0eec1de83a303a20084015815b045e22742b188b911a21aec0a18f9f04b609740d3422f913a234435d81431f4d0836148886882cb01ac1dc88c0829b23640a6830511b200b41a6814d80d60ef444e814d00d60eec47783b912320ef4010802b01b7056c0a188fd0042009c06d82eb110d05360a6806b0776059410688de82cb00ac03583b900420ef40ad83bb004e036c0b288b510d2031c1488c6e82cb059403583bb0042009c1de80db0772006401581cf11c6245c47f8873042a0a446948381018e0c4c78f8137057e3c0a0b2c02b00d60ee401083bd02b60eec01380db074616542cd86d502ca238c48a88ff10e60a440638339079a3cea0b2c1d1045e031c123829102ca2382123cf331e820bfc787422f8e3a0604441887110da1aec4cc420d87720eec47988f10e3a06041de80210056056c0a1820d0f2e1eba106c3b9077623cc19582ab07020e8c3e6875105960f347d041659a0623aa0a6c06b07760ee41de83a302ca0534476895d121622c448b88fb042a1c741c0818105561d443cb86d1110905360a6806b07760ee41d1871b041a0604117890d11de246447e8385042a0aac3a887970936221a117c73f0299)) (q (ReplayFast.packedGroup 6 0x15de1c1857680471c9c01141e38b4e078a1f1c3b907c5098e1d88262829f005c0a7459d853e29ba1d1c3bf0745163612c85fe84c7051c131458b8236068a2c3cbe30e7e2f822c1cbf30e7e2fc22b1c743141914ee3a78b3c8a6f2f9c3a18bea8a671cac35181ae8407085c10144a1894214ae09681c08a2f268c4bc80cd13991436286899289a3134439f85328a1b1cfc4c844ef90aa03042c64017802e08fc04644ed9d7203cc72c44cd96f61cfc5bc44c38a1a130a046c4cd0e860232266cb090e922c2a123c24709dd13262f4846a898730dc39f8c34896312c43a1873f0a0a310a101c203098601741ba44c3856a081426144b3819628ca1b8c409069b178427742b99e8640540768e8c848f12cc36a4091895a091c0e6809084cf17b48e74247809a012426641cd80e601dc3ec40bb89661b3c0e740178ac615ac05d801703820e3c10b829f1966122c1dd81850a5615a412381130399091e2b483bb02960d340da41cd8eba073427540178176158c1c7856b0b4632ec00b869b0b46158c1c78343048e099c31e86c10a32145c3d986930e1613a410d81af0bd2199a123c6c50991005e2d180bb0ac60e3c2b580171975029e063859c804b0094063858a804b29cc0658a52802f158c2d180bb0ad60d0c05380af038212b4306838f196606142b483bd002e14ec1b88246802f009400b8ce306ed091e15c8666814f158c1a1838f0b4632cc05d856b014e1824301870903820e3c0c28569077a160c2d084ec814f0d0c1c785870b22161429b84ad048e17a405385690381161e31f86670c9e161c10d8253049e02fc0f945a998c2094a1b8c62f06e20e6438644c98d921c1c26445a3854a158a264c4c90e61168680584e8862f0a7c10b838f108e07720e6c317039916760648b608177158c08980ba8b3728f439f8a3a8b332d1439f8b4688d719b4196864e815f1414057431395661cfc55840bb817604b46c440bb8ac60a941c780bb07ae0d8c2c040bb8ac60a9405d8d8885d71c2433740bb8176152c060885509ea0bac23583131b611656282850b182a1cfc60941c5a35a07122c9cb690e7e2daa2c7c1751ef203b4783458d849a1b4c12985c1049914ae295867d06e9162e0648b628b0712cc33e886b035d15be5a88749169d158e2b1856e8aef0aac08d8ca28aeb15ac414457197221cfc5c7456f8ade15ac3a94433887e10cc74a456fa2b2158e4548f30848f18fc12386670c0606ba2aac6a3194d15462f685e108b915361af83ec8a77102405343ed87da0fd636483f48a6f16442c286c90d661c32231d12508c6273a0bec17d12d6046c4d442b999da0ae432743dd8a760f7429b8bb48a770f7419d8335170914de19c8b7e8a6b0ccc55f45338a0a274a294c39b03060dd443582170c9d134628289d088c7275c34489aa87bb0ccc1ee42eb90420baa138c46304e101062d3804085cf0bbc38382e689971c34170871487cf0f0c1f342b9857221aa21bc61b048d0fd62568399086e0fd46d644c7835e12cc33f44b18a1a141462244a1894227643a489da89431cfc3a189d6880f101c54487491515101e39f8743150d053e042805104ce15242b5814e874f01440de83a715f6143457c43a7810a01440de8d29029d0df600f8013026d0de66ae8551189108361b2866a80a302141cf808500a212a420341fb840a0832028c05117ea02144c58095174230b40fd8a7b075218443cb877f189a1d14624829718e628640c78c3a83f730b404a8ba103f62db40108b2f189a0a541d58297143212c46398c3b0a760df20fdc09517420de414983a701960a5c50c817f047e2cbc10a80ad189a1c743238cc7098e12843de87b503f512c63a28c4880a30724028874715fd01460428bf90e862fdc7f78bec80431b04010839d0c760b6402881191e5104a625881288993190431881ae89472fe46b28bb286330c6459944878b0a07ca18ccb310d762c62182c389042a33ba175ca75090d02160428afc850f1c8c86c408580461d0457f40238662262c2998acd13ea0e2c0dd84a9010a0a8c011828705d6155426584f30f121e343ca87cf094614d439e81eb18622e8c182861102360ce47b342eb837612a414382a301ca183487884d305d618dc3c483650f2a46b41a0853514690a1e151838f0c7e085c1e484ab0cde093c05280bf04860c642aa878903d61e5429a40238662021425481bb131627d410582870aaa132c27980ad0f121e3c3ca877d09461cf460d8c310116125c01144a3985e035462743058e7a1a145d142878662021415184a904160eec0dd898b13ea0e2c29e80e505d61e243c9879510b228d429a834119660d641ad84110c12025c143866b0c960d941b083051986024c13e807f02da0c7e8c8815c850f194416a82871bfe0c7a208c66f0c420b5425142eb8a7a0fe42798b1284170a8c1c7863f042e12ac335866f049e19342dd860e810b0cc40dd898b13ea0214175820b0aaa132c2a684f30f121e5429b420b93160bac25481bb04150bae25481bb0716044c14d84110a5213443cb877f09e60b8c1758b2a882329345368a7f1486132410a84f3102a331a042c33113ea06ec4c580850822155426584f30f121e542a680c70da20a445ad808b1835132e598873d1665104625481bb1316082e1c782a50c7e19ac33785df0aaa193c294861d09a2) (ReplayFast.packedGroup 6 0x16a2115c57b035d073e36381ce8407080c39e874515a5080e585874b15a9025600b809483cf005c4dd8095171507560c083850e360aac1aa84b6838711841ac41b3802e2b020acc0170af1055610a81d4829f005c6194123842e0e5410181e70499041e0aa8ce915c903363d3866880ab25dc02a8a50814f029c06640558196031c5384017802e0154091814f020e05643a38c730a0a2e7a0acc0550246053c0838c730a0a2e220a7c62f0ae1048e6508107802e18cc02ac055052e3cc46508054815f03241ec898880ab015405740bd868232cc0ac85e2811b3a84742822d04563a9423b8e4a80ab15ac41484fd010a023402a82a3017a041c39f81b2820f015415185bb017b083434a8ae480ab02f411f80550ae902f60a78297029e015409181070a0a02f2083c1290a16041a094c60d094e13ec1f7812908aa01dc05b90f704e2303a0a7c0551e61048e02a8123029e1d0c3a38b4e829f18c45a9412380aa15ac11e82970986015429d81230386174c3a3853682470cc43a385c680ab01540918ca1062501560a7839105760a9431f88550b0213d412c805506d20d8c1eb827b0cce121c2944123829e06dc65084fd010a048c1c08aa10e7e2a7a1c0c4c319420a441c0873f0b36017c5754381842a130c1488381194228f458581810766126c063871b0f2e33cc1558ac507720d043668268829f119c65084fd029e130c266831288cf328423344cd9942133439f8a9f03862baa266c5c115410d661ac89d8898714342b584b1852e32840e440cd819a2682250c07302b9119e4fe873f13f511062208c030d7a2eda1cec63d0739110626b85f286f335741bc43a598220e921c9c393123d0b6616c8b4287570eac53944078bda483a1facfa509b640621f6cfb909b6410a1f0c5850ba907460e8861e8747014c43b426b8a6209aa166c29515290a2e2db860e84671964145421186ca0ab419f83a304660d440e88ff8817b160c3a682cc802f02f415d80170ad6084407281c687970e1c417819085db024c17641e58d722b12083c5870e9a1d1c61340bd817a15ac0f2810706ef06dc41442cd8e8e311a083c0bd0576005c2b58106843f0e8c3518697043e07441a883651ff109b628c8ee0848f085c27742118c520232106c4a70a2e0d44220820c835b16ac46240bd89fa02f2096c6b907e902f605e81239942023206bc24709d502f615d80170ad601440e483c30246210406b81ad06ed009e2c485850db9005e27e8017010a1fa40f28c3c802f04b410882d9059a32842b580bd0942328400b856b0a5615b42f284c30386009c2788562817b038465084d1194212c41a1856d194212c42ab8595018e0ecc25380bd1e860a340bc826c825b0b341e5812d0e7e28f2096c1e50ad60704096850514f10f2e10882cd1942101a066c0cd018e272a16cc2d90b3232841f042d985b21cfc55942d985b207945584211859a084216cc2d919421332067c3cb019d0b66314856f0e9e119a166c2d90c820b345a38ca10e7e2d12166cca1099a32842b582cd19420fb428285928c830b641f0c3e116822d4c3208743169d19060f2873f16a118e62c88bd28ae32e443a18b8c85b30f8416c857119420b64319cabd0e7e2aea2b8c633047e15c2319c9a5161e2e1c0e18571052e28122eac60b101d110625384408a6b14d456844a38be6128a1acc6bd136d0b6631982d9071a21f41ac81b713f90d6639f835885b318a41f086330baa2b5416c873f0ad608f4096850517e1118635c86bf13650fb62b4818507da1c94230885084d714bc135463387c218e431986290a1918ce32086290e7e070c2b5808d105218cc54f46418c52070c0468ad50c662a8231cc62915da1cfc5754633877a133a233c74d16f10fd636f83190d7a2c721f6c5690d4a0fb4256846707ea1c340ab87a709d118c63a78b7a8c5f1d1c3a78baa8c4f011c8a643e18c5e189c1f044af8d8e12ba313c74d0e8e189c5d6862f878a15ac1b6462783ca456217ac3a905e917f61d98e3084970aac1d6824a8bef3a34747842f1d1110ce2fe84330bed17f6216843908763a5a213cead084e3a8204dc5fd01363122312c109225d00b60168f5702de39a230ec5e7035d186e0b086b48a93004c09843798c360de21cec5490739186e28088188c33085435c81d48b8b171485a4615876a3f8a309cab705562b022ffc6e91fb917f627f8501183917ee3dc915086170c2c28f45f98c1218e4337447188e2103202cc2ab00b10e761ce87370d521eca2fbd03d086a3ab2238c4710b8b17a48bc8284869f0e141a745ab843a00ba2b1c5c50e7e16aa2adc35b07ad02d615083c10736061410b80b48663158c508430b8f3a21842ad42d98ad60b3627e83308567051c0a2897084070e5410b830b059902d605a82870c720d9c1b28a5c816b0a8410b83c10736060c16c824f04b202d410183750502036415945f39aca1ae45da4359836e27ea0acc35902b114ee2f9853b164117ce3a38743163d179659f873f0e862cea2f1d0e31965081610283488a2f193428b45db8016080a2eaca0f0e7e28422e9cc370e9e2faa2e3ca110e9e288a2e2ca250e8628822c5c143075e162a266c4cd0e921d0c5be45c183862bb22ddc50b15c516ae51187491449168e0ce81c08b431b341a0857e8a2f18143364025804a145a277c39b09dd)))) (q (q (q (ReplayFast.packedGroup 6 0x2b82181c50b063a0c444f8833714d22f6452a82fd022a0b8c53181e115be0e8c53541e18a7e1a941a181e120ba025c18143a3866e1cf45344337863a0c444f883a314aa1fa45318337047e29021d1c31d062227c41c1811b031a08fc1d18a4086430c8456f43a3815a25ca18ec50b00ea0c7439380850a161e243ca81bb15c60ca451843218e7a2b8a18ecca115c10c6e342857686230c44136c26d158d0c460de850a84db2b8c3a0826c85d313e4028426d81ca2b82103c63f00b9069e8f783a30535057628c922a827f15940d3410f952e0c8418e8081021e057208ecebb09b63aca072c0e50961005e00b811d0aad039631d8543060e3db407282e882233d5c7ae8f5f1eb611d477f40e58e4e12a41b640ab82222ebc0558ca1178502ae0888baf0c6602ac0de8a0a815704445d789b10c6603945a480ab162e13cc3c487950376295c3688bc4815703945a4863302222ebc4d88bc5027e295c36887970efe1504254863f054a090c335805d014a177c055826d10ee10dc32740e5840e2f040888baf136218cc0728bc517022f643c487950376295c06a8bb8840f1cf45e2413f837618ca088cbc5027e1d140888bc0827f12a431941118c661d045e18c73027e2eec27c8bbc80ff0c4403f81112375054e0c583c705fa2e5a088c49d06363dac188807f03ee081c2f885ef0bd60b0c088856909d2146434385690ae61704230874106d9044609e832702b6044427485530aca1754319866721ea1e643ea83010556054a24ec09721163dac76e431ba28e3dac2cc845d093a0c4403f85ad06da0c6c437868787aa19b22d6cf6b0b32117424e831102be16b42b383fb010916b60af856707f608a40dd84f9182a304c3a08bdc8b330c446b1449d9ed60c4420b849d058511de36f8476819f0ab41dc80ce8ac7143404a867d0b32158c317836d0a7a1a142d642678ad245dc572826707c91a0e317867d8e7a0db2162c383058902ce05981e08ca70d6406484f08bf701f4934447788ee1cf4266431b863617022ddc36d0e4e08f217fc2ff1e2116d679d81a91f410f66454835486db15ac2d5836c86ab0f641aa45ad99be15da2d5cca10ad5167e06380c909a1161603c91488adf06242b8850519fa14aa24dc5790e7a119a18cc2a1213904b6096831884f709ec24d8b068a6f05140a38a588a6b15c419c850483db14f40f644a38e7a12da24dc72704f62bcc3448ab88917166439e859a816b02d40e444638b5a491a220c44102ea05ac72244419d7e05bc72144278bae487202bcda900ae3662211c6af026a05f42318f84883f172c2e785d120190e6e8109025083e3a32154c39b05510ede422816c823b04742d543878ade0a442b6436f8e3a1c6c24d435d8cc2143218dc74108c10c0e0af923f00d50bb67d6816f1d190b0e161843b0872108475142c3884e10fc2149040848b091429a429d884a0c0a0f2c6bd03c9091619d832f158508de2c2880683e7128c2208bf883db0edc6ca41e987720d041c682ad053a0bb47fb4193854615ba0c4c529030f06dc1ac41838b8e06dc29b4139870e064c11b4131837a332a03dc3b3018e17ec2da406b863605e40bb8e6680bb12a4337403785460d741dd83d705460044310836f030e0d741dd806b1b22093c05f82550d220174122807900f601f401b8423091607a434885270a5a0d9427586d7101100de6c880bf002218841b7835d049e061c0c1852d04ae31a453a81f302620b0c2cf800f19fe34646328d59006d01ae15180110c42061c0c1813920fe004c6b881ed026202ac4b1897b12fe046c827806a827306240c2833d068603740c28187143a0a8c0088621030635c40558893060e263c4c8873d0306061451e8aa1132627f409c8ac489df0e3c1528878866b0aac08d8cbe83cf0cd419d833903cd0cd62dd83350b360254277833b0ca519e60a283588b7f16e42df866e8ce715ac334c505098b1cf42984017802e131204dc0170135184e00b861287a7005c1e94153802e054a249c017092502c600b80b08743005c1d04667802e33da1bdc01706f5198600b86da88eb005c23a465d802e293a32dc01716e9195e00b8c508ca7005c4dd4511802e1442320c017169918f600b8b828c67005c5df4631802e2f5a317c01717b518a600b8bca8c3f005c5f745f3802e2d922f2c0171891175600b8a668ba7005c52d45c7802e2a022e0c01717bd16ee00b8bfa8b6f005c58a45ab802e2e6a2cdc0171749166600b8ba88b2b005c58d4593802e2cda2c3c0171489160e00b8b268af7005c5964579802e2cd22bac01715f115c600b8ab68adf005c556456d802e2a6a2b5c0171605158e00b8a1e8aaf005c504453b802e285229bc017143514c600b8b048a57005c5784529802e27da286c0171319142e00b8adc8a0b005c58044fd802e2f22278c01715cd13be00b89d489a3005c5af44cd802e2dca261c017150512de00b8a848937005c62a4487802e314a23bc01716ed119e00b8b3888c3005c610414d870e0532218c7230e4a06ba01dc35700750c36218830d205e1bc482544318d021b9418686fb20610f6600b87d6872b3a0480a80f51dd90e060778f3a86b3005c51b4355802e2b3a198ce81202210c480a4313857203c407c8e5884f709ec57a8685156909ee3418687157509c600b8b01160a1aec560422d8ca2) (ReplayFast.packedGroup 6 0x1084055429d883602aa145c43f015509d621c80aa84e30e0c4cb424f8542093a0b3d0b302cd033e19e80ce80f70a4403d41d5875e0752136c4a707c1099e217846284b30e0c19a406780ce109a127c3bf0bb5090e2188464847b2fac39e8be6846f08dc61b874b187108de3a28741186908ce90d878502e5007e00f8548846301446948084814f352c7874055814e015210fc42d0155084629c853d0a7505a60b482ec83e707cc1088f1b05ee3d22108c2f905fd07ce17d8f3883cf141c05541e180a23efc04241cf89b613647d341c3894a14320d6cfa309ba406a0aac155096628a20aac0c701922aa2045c08b0155020e35f815480d701ac0d6402b8be2020c01541b186260ae41c08e8082e303c4728409b872a026c157406b82e201aa0d6c06b02d605bc735416982f205a20c1c18302d605d473a41839eba05bc73641738866117c055416982e239d20b3d147241e0a020b0c3fd0155056624081518a0a13142d5414b88ee196a09dc501010a1024239412d84b2336c1274119812a15c2081c29116b50336055808b0206125c27840b78a1a06dc0cc8354808745d40664021843e0cfc0ae8555039e0842002c021000a159c2dd4005816e001423d863f008602ac25383c3023206e46b88161201e189c0da4119804216ea05bc00508da11f402180ab030a15a405b86050812079a05bc63703060d42010c00508da11f431f8637008602ac253818503760a8c0108569094e145c0c1820c80430a8c08c4005808602ac2538005016e451c09681b70546008403e814b1ae104b600280b7008602ac25383c30b76159c0f0812d036a17ec0b98664825b0f0c0b080810eba49a418c40b7825a010c055800508160b1c05b813b0376158c282413b8ad20a6c0e4412d808602ac0028569033a139c133829b0a1a0db404a87270a6a08f4309856e804349a46479096800b001415181510042010c05584a703c21b5c122834b00a20f0c06981610392159c0da83db19aa1ec413a812d02d20564270813b1f220e847d441599d163eac0b38f80827713842468fae825b40a48168fe7206a408c24683a0800b054401080430156129c1e1813b0ace06ec0dc86d700a20d2c12280d302c206d406283db229a33540188159025a070c002902d1d221e7c811412d8dae08dc0f98295025a2a720acc5b5199e3dd209dc1510042010c05584a70233143404a85350692143436b85bb02b206dc816901701a604ea010c1190332008415082170692021436b8157035a14d40ac85631f62051c31841ad8542085c0ab80bf0042046402180ab0ace0f9c1a9820d0d5e0ada0abc3c30eba2b5a0a8c1e7008602ac0d884a702a20fcc22b4151815618141e182310eba055c0a8835f237606b410e8232846315a41f384b509d5079e02180ab0362129c0c741b18ad20f0c023906b04aa06d20c1c4311a29058638f81610185010e021818303760d2a0c1c50d008602541a440438086060c0dd8244830714340f381b7012a158c0a9c6310656166a021d1ff0085014e77a80f72059010e0a9805303623dbc021409b81f203cc77940438136054c20b80530a1a02541b68727030608c402186d702b208de816813b81f23a42021c05301b2026c0a9850d0276105c04a836d0e4e060c02181a90b720d34307418381b21e9c17885ed0c720c34282413b882e0cc409d87a705e217dc2f680f904e240b20a9c4a9092a014c062836d0a1a06742dd81b7012a0afc245849b0116158c0c1849f17b1026e15184150b75015e1018b0915a21d04583404380860a740a9902480a7014c02b81bb082e026a02bc05309fe0142029c0530546091402b8983131e1d144c940578786105c029809705460d2c669813d046e015c254824301163a32121c49715d22bb43a28ac8846f0a8c0f0c1b9052e08f209dc39b1fe63a24212901e80af0674286836d016207242b181830c62166c045832b08f1014e029834b069206ec05840538786334c56b821706b6105c04b80530952143404580950a6a3a0448f835480a70f0c6698ad7042e0d6c1b48417012e05440ab81ad0b8a07840dd81b910fa04ec1ee805300ad04ee43e824302760a2c165823684870c246c24231a02a3a04212901280af015c211405382da0c4c029833080af08c4690805683c3105c04b850d0116025429a83131d01063e22e82c3015506362df91ee8277116409d80aa82a710f42129026815702ac13640b38c7e12a46d240ab8a1606ec650831d062227c40598bd901562b7c285850103c102ce0598b9701562b7c39e8b98815702cc18e850b062227c40558153172e090c052818d1622063c114863f10ed063e254850a831b0c444f880ad134d02ae18e831113e20e0c5ec811b031a02ac59280ad138d02ae36f8223031e1204055418f862227c41c1831d023606341fc8513031e2f64181832b075e050c87a81a50f2e1e6401987cd0faa309c2bb833504c616c4882880b0a2102ce65080b3063a0c444f883210486029419b82e3138213cc59184cf054a18fc01d433795be0c8439e831113e20c7419082e318290c86609850b09f2078603a8c18816702cc3f48ae08167078418e831113e202cc19041e18a1601d418889f1063a078408a82fd0fd202ac1818c27071a306435f83370686302c07f891f16b1078628587e903c20cde5718adf0e7a)) (q (ReplayFast.packedGroup 6 0x3f442288fd5009a01240038f8f00da124c2478126808f1ac47ed403f8eb2006604b80690032112c6a2401980d23f4400c85d90bba3f747de911f24b9006604b80491fa201a47e78007008e3b6c01f80191f1e01bc11c40199f9e3b6c01f8069012e0064037c7f9211a1424181401980320124003809705e20be4247848d00de3c7c7ec8fbd04fa42ea023c047025601240b58f63032a470c0988255003e00240588565039901a67e78019012e01a476d83eb1fa2031c09087fd216e0bec25c84bf1ec604c60ca8974824300640248007012e08e41788f8f091e043e7f68f1e818f01a476d83eb1fa2011c2ee8e7d1f7901a67e78019012e00fc0348f1f00e2012c25f91e11ec5012e02582fa80d3012400380a523ee012400380970832099c7e8844b1fa9012e84283028033031c02480191f9a043c7c7807f1f7a135c004806900963f442eb85fb1fb1031e0878f8f012e00647e6804909ae00242228fd1019e4442025c5010092001c04b8fcf018e3b6c0348fd10896012c7ea40c78092135c063410f812e136c7e8844b088a48ec02484d70a05006602484d70012001c04b80691fa2112c22285fb1faa3f3c7ec870302ee172c0258f631db600647c78515247501a602484d7021e0022024c09708923f440908fcd02ee3d8c02484db0f49012604b84531faa04847e6844f1f9e012411d8fbd02ee3b8c7b14049812e114c7ea81211f9a05dc7b1804908923f442e7881b22120be40348127906e3c7a090c09708923f4422981271a8a025c2248fd102623d8c0248e7d1f7a01bc2298fd50b9e0be43fe90b7089e04847e74131812e114c7ea84491fa2113c7e784bf0fc61fc485b8d45024e0bea090c2fb097212f4090412789ae136c09380cf89b2136c0678fdc824f358c7c741219fb60b8469c410f89b61da47c740cf862a3e3a063c2550011020e18782d080f7171c25184c280ab1394525402580aa00944c94055804a143414682a3054a06ec14d896f0a1a15944be897b131605144c382150bfa1ee430a402580f6017c03a8ca1010a015402f81bb051a0514200879b0efa00940af83d50106029409880fb02f23c42041c2a300be06ec02a8ca1010a0514012815f07aa031c08740259942021402a84010f2e1dfc0638025054a0a8c04181271ae2033c0904127810632840428055028a031c02f81bb05460f54087c4a9053603842918f151d663c4407a82b902ee394419a89751dfd020e1dc8ca1010a015420087970efe031c012805f095206ec2a082a50546024c04183d5108641ac4ce8127090a197c0c790ed021d049e29787c907c604864f58a8f09e62aea041c0931ae20c7a02ac05500f7017c0dd82a302a9015602f81bd00be12a42a08ca10242009402f81bb14560a8c1528ca100be06ec070805509ae0e341a1807b1ae2020c0678209145a07cc8c181471e3228a451986471479020e0af809322920b2203dc2a3054a328402f81bb01c2015409384d7051a01ec0af8083015a3acc0a38a2c8107277c4f189e501062782093c2a500be06ec513407b871a017c25481bb0a820a9415183b9055a07a413582d509090156146812700f5009609c8ca1029a021402a802500be0a941518191155e2a740b281bd13f10646650814d0a0202120a6c07500bd04e602f81bb004a0154093ca390e7a28f203dca51148e2a1c545861914e1015602f81bb194228ec06382a500be12a40dd854119420a8c02a807b0243049c042407b80f61002063c1bd00bd009602f81bd0546328402f81bb004a01d40428a3b018e0ca45be40c7854a328402f802500ea021469e807b8f2e1dfc4fd811b029a2a7a012c0c7024201ec10a805f0376009451683ad05561e4402f81bb037a2772063c12100f6085402f8075004a328404280c702ca07540de89ec80f7017c03a802500f63284042855d00be0a8c551858b037a27a203dc05f03760a8c514402580be06ec151807b1452048402f81bd00f604e429e8ff50f121e546508075010a15740dd82a3028a068419480248273328402f8075010a0a8c1948a0280f7017c1a083b902420e1438d8ca100ea021425482a3051a085409c81810766031c12f807b0f2e1e6c134864519e61efc16a8665046a18343828843012e022c5ab413980be06f409081bb051a277410a853d015a06443c487bb147a331c51941219942017c03a808503760a9415181bd13ce0484513853d0561048651f81ed1619017e1528121036e064c14683590ada14c402f84f0824316ac08c838505761c6c0c982a5051a14a42b6839502fe14f410a80ad09e604e43c4878f0c4215f43be81b3019a0e6c090852b09f215d42d0866882430a3429482a50ada02b42d584f30f1e1df4066853d0326085409c862102410e6e636881302690e5608d852886530ca43cb877f037a0a941518ab113d213cc5464131854a0a8c09843818e2e1c54190866c86bf0ae4042434d89a633440148617064215fa19ec4b70cfa171a19bc38b0712279a19ac4a521ed0cc604b818e864319d430e431d9dee136c76943199daa136c77c431389ba3b42188cecd09b63bba186c41724250c0e20b83e885ff105c88542fb882e144217cc41708090bde20b840285e3105c1ff42ed882e1802055c43501550b8e24b80aa858f143c05542c3887602aa15cc4ff01550ade21480aa855f) (ReplayFast.packedGroup 6 0xd9c11540298936164a00dc32b036500560db80b102690006014801b0e4e00041018ad080030d540148001002a2b2a000c35500522b545488001145e006c56480d50f2e1dfc27989ef00ea04a4017402980360a54041401b80360a54019401b80020e7c56940018002006c00ac07505d100061aa8015016a000200dc01b00520394569402980360a54014803381ca2a7a014c0290ace006c00087a915ea00cc00d80290f522c2c3a28b068053006c00a828d06aa14ac2b582170739006e3938829003600042b3802900670b940288353057100a60198aca8037006c56887270405006e3a0874b1611005620a86608003012c00084a503920f64414400180020d741aa8217002a01bc0e34015802a0004063401580020dec1aa835d051a005441b809f0135005610b837b002a004c6a4807f091208bc126400180960a3400080750036023c8e1804d00a600a47ff860d09c6134a014c0750002006c8e1805323c2122404788bf153200d40df90db0552036c1a28028806b0a342b381b506ae0d8c1e1824d051d006e00088bf00ea2a64028804b051a01c403b8035069600fc38485150a8215cc2b381bf0036012407b811d08f60baa00dc28d02aa091c00d403f807e03c4030c3ed09ba13647da403f807e137426c8f12806b0004038804b051a018403a8051048a00d2000c04b000215940f840058aa21c24907818e80030a340258001000a0d2c30684d30bf6063a002c001000a1d740b440358dae00d47a480f12059014e122834b00a21b5c01a8052807f3d4426d8f1a800b12540008063007e012c27d83ef08ae01f404e800501bd00fe01f8063851a125404d837b00960914030c0b7005100fe063804b051a00fc0308244807f012c14680610096125401f807900d2000201fc28d00c600fc284806480f303e424a8001009601e403e80d91ce6063c74581bf09b6030402880290aca0dc406b40c78c460d5205bc60d09a6334438a85f9065a0c82014c04b051a00a4147409f81620d12041c7411541012e025835d038e02dc0e4407f8136048c1a24069813a001600280dc809701d4017c2b900a100a607284d30c1a334428b80290c962b6c8d68533073232e200dca2f01920b345644001851a0004337828d02da11ec0b94001851a012c306801b000203c40178075053601443c285671d42057c26d806c80370a340344001851a00040d8837b005e006c72f828d1cba09d40b680610095006e1468001036200bc72e804b0c1a0b8c8624001805e3974146800100960d14306860301620abc72d8075081900060178e5f031e135403f85d1051a05b402583450dbe0aec33781171ca6006c2d3881d103642f407181e303be000414881fc80ff39540788e7e80df0a341e18157036a292c2b38069816201a2036c1711ce900be146808702f206c407680f919d605b4082808b02ea05bc7838f15234200bc04084de80d30dec1a281b080c71834269818f02e60cb42f485bf19da06ba030c3df08f600a2025c34b048a06c2024cf4b09b63c52023c21d042e030a01fcacb05262aaa01cc14b099900d60f28ac30d7e2c22019c74115ed006600c8e87056e406200cc2af05863a12003c16d0a19000e00182c7000617fc01980191cee05e47e681751ec6000c0038fd508b61bdc0234007803239dc0bc8fcd02de3e3c00383cf1fb500ce00c8e7702de3e3c0ba8f63021205e47e680331fba139c18a876080671ba400140078dea000e00c8e77000605bc7c74003803239dc0ba81791ec63f3400180390065000e00c8e77000e3f440018fcf006a3f5426b84d91fba17843848f971fb60dac3f8883f019e057c36c86710b5e0aec30d81b7068d00e60038fd1006a3f547b58fbd0bba006473b806300063f3c05582f90ff21ff484690b706d60bec7ed84b905c20df2019cd550482006473b802f1db6042401c815b006606a40364039800e3f4401a8fd51ed63ef42ee80191cee018c0018fcf007202ac17980cf062a0be47ee87f90ffa42343ef916d05fd00ce00c8e7700063f3c05580070386115a017c109009e0974017809f05a2020c8664007803239dc0018fcf015600d47ea84470102403c00c8e7702f23f340ba8f6300063f3c05580351faa00e426b804b097212f40cb8fdb0e160b8443e86ae800700d47ea80191cee00fc00180191cee00d47ea844d000e03d4077810f1db5000e01a8fd508863f4422680191cee018c003817502f23d8c7e6810900fe3ef42ee80331002000c3b584b90092083a019c0191cee018c17b82f9091e135c1fb8f1e8007006473b81791f9a00cc7ee831502ea3d8c08480630ff61ff44009165216e1dac17d820f09ae000c0af83f7033a3c7c24780d08067006473b81751ec6104c80184d900661ff476d90b7234212e417d403f856e402c7e8403580d200fc037881b1046038c01a806080df006473b82ed051500fe2e885cd1f7a1fb47ee4035803239dc14583ef006a00cc01f8f6280c30c8c03480191cee0a2c0308fbd07de006473b817502f23d8c7e6810921aa01fc25280b080c3006473b828b07de01840ba814923a2083c7b1825705e6042431290d5032a025425283b680d3006473b828b1f9e01a401c85a521fa420417f406d81ce3c7a034c5f5003239dc145845b0b9a43b47ee4049806600fe8d08eda803300fc04b8019088a))) (q (q (ReplayFast.packedGroup 6 0x5600b81b2800714a405680830232046c00d809500be033400a90f10c1a07e442e847b00063ddc7bd81d903b60bfc84082ec803b020c0db852902320db429e83f90f1a1f3c3c7877d0f121f440bf87270e36005c2b1801b066e025402586310af2121c1558577053202b41d8826307a602242f28225020e0332008c01b012a020c02f801d00460db40088017036e14a4025853d0232046c1fc878d0f9e00a41a4808c805315e418d8594802300441ac40238022025407280230cb6197403c807f09a1008e041805f0046005c2f1402380460db4008801b012a00a42c3807f0b0500a601180110106046415583ad06da08543c8818880470db4041801d0022006c02f85950ba613f410a81b7019614a429e80ad02060f2c60f808a803b006c1c3401180360e1c008836d033a03842cf8083013a025402f8f3f003a008c32084d105b22624171879721e2214c0e08621025212ec2f94023810602741b6801b0766130442587970f361dfc3df856d0106017c27991510a52191400387ad012e395a00ec01106da1c9c01c83b306da1c9c38d81810036025404d84c10052122c182884a8023067401a80230106017c04e80110cde0674070816d0cd6177c2f18781090500460ce803501060ee4070809d0036017c3108011004605b42d183910bc6141404b854f0c5a215c00e807304420a1c09d8350806b020c05a81c0804702940ce859f0036020c02f81c10bc6001c01c8387076603ec27888a50ef1006e00d80170106070424080ba803702441b6808311260e3c02f83c5006a14a40e081190a7a0ef400d863f21e204b404582b90432085c23c8023027a079c2b481b500f6037c314807d07c900d631f80a3010606dc1c7809500be00ec01a86030c121c2438585a906d2086c26340358106017c3378035014100ee041838f012a017c1eb87550076312c1ac809d0cdd028e041805f074e18fc87882b88143061c041409186da020c04a809109160e140e0804b0e4e1c6c02f885509ea06642c0811503ae00e4109809b0496060419e409181060254025836d0e3606dc08c85290ac60e0c5ec817f0a7a121c318878905320ec415581d70112084c2774087802e0db40a7862f00ff01fc021c71b0316046408d838b0a7a2f64155832b058a09c43c4878f0f1a2ff43be878700f6072408c832b023603941de8043092a129c04582b902f6021409e8cd3018a03f4056856c8087017c42d868100860b8c306866d0c8a14c41d8855f1a3a1cea021c05f0fa21a0408c811b031605fc0c280e50142021c05684670af6098c2a380850ad241742568ae5012210ac00f81ff01163214234804307c9028602f82ab18da3de429883b1011208942b640879d8e04d400f91e109f6022c726407b810618fc08c8bd90a7a0cac155811b04e2075c5fe8789071605fc38d83c500be044c27782510572084c10c8217043602fc011857d0a9a17ca003c025014206dc060815f016a02140de8087072213e4295854b000e066c05180cf068201ea003c1bd01160324253800681933fb4060c0d1011603240ca84a70182021c13980f31da5028e0508391036e028c2c2819a81a306f405080b5010a06dc33c404b8096054c199863c819f04940ca83f702d902ee05a8672814306f404a808b0176021c1c881b71a924374253854f014204dc0648fed0335028625683ef0582115c03e80a0814705e405140c98116009425380bc818f05bc76940c181ea03e46f140bd810e060c07c802c817706f40128007094e022a051c087014603b42764007810e001c0ca858f01de03e40ba8f0280f702d40db809d00f502de04e8358816b06f4258406d80da39c2058c61f0ace04f40a381b507822ec2057c2c3055e087c74940ab89f2274204fc32d070102760ce8025006a178c65084a7013a0b1c32b409d833a009401a85e30cd100d60588ca106de1304286802503020db4333809f0f2e1dfc01a809d042615c41a781b2806b14342608667013e1e5c3bf84a701160db40588495006a160c2db859508ce2f64057832b1a6214a4052811507221fd204fc61121ea13f201ac36d0712199c0588ca106de060401a86130ea100d628684a70116125401a822709e202bc0d94035894e1434045819d092a00d204ec63f071e160412988110a51026e341863080f31974320801780f2005c0a8408d815a088c5ff4017802e01e4694856b00f2120403c809b0ada02c400b82e50462143412b8193095e0f04659835b02ce13c410681ef02c2022c04b82e3011a39ea04dc0790ada06dc294850d09e61e3c3c9877d10b20e1c28680ad004a0e2c29e8341019a18342538410802f0db439380690a5208441c580b1002e04d4041802505fa14343c9885901361abc1e98379074a3dfc39680bb094e0564310866f0cd6182c1b28386813700941e280bd004613e4295408380f2071a03fc0690a5101e603481c880e313e428089ce80df073c0d6406983720db439381b906ed019615c81e080c7018c74a82b72071018e055829d1d41014e25387ac80970ce40a940158096014c1de82dd002a129c306866d00c617a41f7860680c71834253832d00a60ef416e8063002b06dc00a80171d85018e1f783990a8e10aa029c5e306b206cc3298eb721ba28740a18ecc8097022c04b8e46806b194c1ac81b302020ebc0a181628067) (ReplayFast.packedGroup 6 0x57c1598025016e02442f3894723060f341e887dd0cf601241ba804704ee3b547658ecd04923aca00fc01113050056072808500361adc00f84a7007200ec2a9806901ca022c00280150e8225e401889b6803f0f140728085000a129c0df805f0106007a00dc00501ca129c00d805f0096020c042803d003f007c27c89d2807b13e44dc401f8e8202aa00dc46f0d02002400284a70116039400f803d078a021400d81be807b0394042803d1305010686d803a807b183407284a70022009405b90f10c8a188401e87c1136a0c2c4bb403d92c20c2c4b3401f80120014072801f010a276c4db8979137a147c0088797182e25b200fc3c50c1a1c54193846f0d020014253808b01ca06fc04289db136e25e486d855d06fe43d417a803b0f2e0a34291885321e2188401e4009800a129c04580e5001200e40348011013600ec04285230aa6260c00a837f003e26dc4bc832f21ea0bd43cb828d10a643c431080310d6e11bc340803d8e5a14e416089d28063126427c89af04de274a00fc0090022001425380391306039404580690136021400dc741002b276c4da8977065e13e402c826f13a1002600480c5022606fa004c009014a001430680e5094e007403d826d0a46017c03a90f702be02640268085037e0acc0128091079a0b740be8d39106e0442004c009094e007400d40098c1a129c0c78173000a039400e8085006a01ec1f783f307e2148c02f81bf0566009404883cd016e0b7402292690bf605f40fa801f04ae3bfc7aa8f5f021a00b2002c01d0062005412b860d01ca129c042805d004e145403d83ef07e6017c002802505420c240248053088a023c73e800900b6018415d803d037e0e5c8f9847b05ce199433d8364807b01ec30686df094e21dc32a803d063a047418c82ed083e206c071910903fa096c775403d807a010405f85a704020bb2030c0e5013a0712020c0eb0082136c7a78f4d00ce3cda029c4a70c1a0054018805d0a2a0fcc013800500920a84184807b00be00940df80e5010a095c36f818f0aa2451c84b8adb22ba1b7402d809d0cf60e5c17791f310ee1954029806101ea03ac7318e551cbe019e2e5837305d9018630686df094e018478a816f1cb901860738e7f1d5e3ab420e806680a7018402980c71c9901866ef8e4080a703bc7228e4f092214da024c407106e063a002c07b00be1834253805d0a2a039404290f100a6027c23d804904f209fc02a8004809305b4030844500920c74078811c809303a407b804880c305b422283f5062203ac053405d894e01dc01a803b0a4601f423785c30c1a1c540728085094e021c34b805d08f6027402980a10bf6018403780f70162136418940b19dae136c77d40a182da111401fc03f00dd0276012834480bb183402e8344810f0d44050407d8c1a1c5423784a70c9a02dc332834500f611ec16d84cb00be357a03bc60d094e05cc22a8077238601ec291807480630074062815e8037057c01a805f0075005630684a70182005400d818f0062011630684a70992014a018c4a7006a00ec02f8025037e0a9c01a851d0075006e253808b01ca11140118035010a00ec02f815f01c200fc037802501610056060846f0176183407286df094e05cc22a807721de021c2e484090bd2021405b80532386023c7ff91e1054e0d146b18031025e002411182bb00fa06fc27c80150036032404e8ece802b16cc00a80448193169c88690c31385021e30684a708aa05cc03b80c108de02ec2359097004a099404d808721b60a9c1a281ab0e561a8c16982428183007406040c580be01ea060d18300a6129c30680b7104e0a9a05dc60d094e1c5401a809b0076009c8c1805f013e02dc058c1bf0a3a0a9a020cf131e323c5c0208f0c813b051c05880bb17a101663a08059135900ce32f86090c0600cc29186030cc6027401940bfa082136c7db4037826a44bc1c689648017002c1c783bb006e0a7c10b810b045a085c14f83bb0b3a19442c6400b81c2352418b838f053e085c126800b03ba18841dd86430b3902ee3a08bce80bb009402e40b7804a19b2019c659014200cc15340b5846e08f45f440b38a022f9a049c09300d502be52f873d14c102b661b85011861018e04b80af00c5028e15c8230814306bc1b281d0813b146c01d409b80e600ea04ac2a70659000e059800281230d3400140218042000a015c02b000502361038002811705740014089834e000a043c13f0005020e114800280bb0174001407f87f6000a03ec0db00050036006800280f70a6c0014079860e000a03ad093000501ce2b2800280bf159c001404b8376000a021c4a9000500ee2b980028073151400140358a82000a014c2cb0005008e0e58002803b01d4001401b9f0e05ac7d9401780ee49a200ad089061900460de8002800f192428b89fe8007143400385050a621cf400180350ad5001e00380830006017c2f181b2800f000c84f800306b213c404a8571075e18443cc87d505e60db438d81810f2e15840418529000e017c00883bb07220f5c1938143034a000c05b82ab023e0d3c180821303ee0154140875d0a5639d427d82e28007006c04a8083002e06dc1b68529003a000c2ca80430b05000e04a8083036e14a408c801d010e0db429e83f90f1a1f3c3c7877d0f1205fc38d80170ac6006c19b8003002a0aac12c83b10579)) (q (ReplayFast.packedGroup 5 0x124009803b02d9000e0008025001e001400f8ca1010a012c0088043030600240098031005a02f40018cd500d9004e00c8005801a00040088005002600740158097006e007c035400f8002012c0068011004a010c0f58135001e0014009801d0056025c049818c801f000401281eb003600040068011001d006e000802503d600640068ca10d5e004409a827b0002012c01280431efe3e2407880f91e12139473740198002328445b400d801a010c01480050145003600c80010086012c0128021072601e400687e90d3218d4315826106920d9428b82050cda48d401f40198002010c01480468003006c14b80210332009c02b80210086001400e809708e20064000804e804f01a401c804300f614842918073004e0014009802b012e00bc0198715007a063a017c0050026010c2c485910b2e46b432f8485011247cc1cc9208804f0a5c02b40218042017c021807f005e009c00282b9003a0142017c057004f012c010c021037e0a5c013800500ad009e010802f004201cc0218040804300746508085004e0084023c08500220ae41f780028043008404285590022009428084f9188a29dc5b38a1718860ed407f86bf028a068c08d8bcd03d62e72004c145001202a2009c0470026010c198401380860074023805302e60164207801301463b9a02cc01d006a0192029c01d2435011e385801d008d013e0728a00808f0ae4023404d9896074c3e24049809e24cc061404780a2003404240458a5a19fa01bc1411f2a00da01fc285077e0a0c1b4821d20e607ea01ec09b0f4100b6016818301ee110201dd0dd1a9204ca011c023010a128401f403185c60086010803b008600c401a83ef013600f46508085008a13e439e8c28808b13dc615403d808600d404d80310dbe00f43a280ac807b02cc5f24021807a010c01886df008a00e4008809b00a200843a280b2804300c45f58a73139a008419d874b1b0230e43ca823f0fca0a2459440458076000e021803500f6000c04d852300ea35c48e1900e807b010c01886df00be012c03f80b480770b1c018cae9000a0074072835e80570014021823300c5009e00282b880430ea41d5401f8096057a00ac3630ab500260a380ae800b001400a8008803703140df4015804a0d048788cd10b7a0242004c009094e020c02f8129037d0026002860d01ca129c00e807b04da148c02f81bf0a3a0b5c004801508de1acc2c882b500360efc00f818f1cfa1db200fc02b212e0204192401b854e11aa00ac6c70d960d840438094801300e401d851d067e0084153809e800b007403d84a7000a005400f80e5010a006c01380090c1a1494293805f1306) (q (ReplayFast.packedGroup 2 0x3734105800b01720a04277822d041a026c12782df059e013436b8044800700d4021809b0002003c0028ca1001a02140388001004a00840018097041a003400783bb000a00444ba804b00aa010c069847f002a0d246ad8677000e067c00b84e5117e1b5c650802280070004012800f0096003400880430006) (ReplayFast.packedGroup 0 0x430042000401283bb006a012c001838f011a0f2410b82bf0956)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31142 : (runProg 6 (evenMask 217) (s31142,get4 s31142 0) p31142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h44 h64 h72 h76 h80 h84 h102 h103 h108 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31142 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,Z7543,(R u1 Z3 1)⟩,⟨Z962,Z5109,Z962,Z962⟩,⟨Z1787,Z5750,Z1787,Z1787⟩,⟨(R (R Z2654 u20 20) u56 56),Z6588,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z129 65),(R Z4030 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1195,Z5304,Z1195,Z1195⟩,⟨(R u102 Z1972 102),Z5996,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2946,Z6818,Z2946,Z2946⟩⟩,⟨⟨(R Z378 u16 16),(R Z4438 u103 103),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1381,(R (R Z5409 u20 20) u84 84),Z1381,Z1381⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6184,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z7039,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4787 u20 20) u72 72) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),Z5588,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2498 49),Z6418,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3422,Z7239,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3797,Z7689,(R u65 Z26 65)⟩,⟨Z1091,Z5190,Z1091,Z1091⟩,⟨(R u44 Z1823 44),(R Z5782 u127 127),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2734,Z6660,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z233 65),Z4202,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u120 Z1231 120),(R (R (R Z5326 u20 20) u84 84) u127 127),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R Z2055 u56 56),Z6038,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2986,Z6848,Z2986,Z2986⟩⟩,⟨⟨Z478,Z4544,Z478,Z478⟩,⟨Z1410,(R Z5463 u127 127),Z1410,Z1410⟩,⟨(R u109 Z2318 109),Z6218,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7084,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4824 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1552,Z5638,Z1552,Z1552⟩,⟨(R u49 Z2523 49),Z6458,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3489,Z7332,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3852,Z7770,(R u1 Z43 1)⟩,⟨Z1133,Z5212,Z1133,Z1133⟩,⟨Z1845,Z5845,Z1845,Z1845⟩,⟨Z2778,Z6713,Z2778,Z2778⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4266 u20 20) u84 84),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1321,(R (R Z5358 u20 20) u84 84),Z1321,Z1321⟩,⟨(R u44 Z2152 44),Z6084,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3020,Z6903,Z3020,Z3020⟩⟩,⟨⟨(R u12 Z516 12),Z4676,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1446,Z5510,Z1446,Z1446⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6262,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u64 Z3268 64),Z7116,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4861 u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1591 93),Z5669,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2555 113),Z6498,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3542,Z7491,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1160,(R Z5257 u127 127),Z1160,Z1160⟩,⟨(R u109 (R u102 Z1905 102) 109),Z5958,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u120 Z2882 120),Z6743,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4318,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1349,(R (R Z5380 u20 20) u84 84),Z1349,Z1349⟩,⟨Z2209,Z6128,Z2209,Z2209⟩,⟨(R u64 Z3053 64),Z6950,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4751 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1489 93),(R Z5564 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2397 45),Z6370,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3337,Z7202,Z3337,Z3337⟩⟩,⟨⟨(R Z906 u20 20),Z5061,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5715,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2603 113),Z6548,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3596,Z7514,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3694,Z7559,(R u1 Z7 1)⟩,⟨(R Z983 u84 84),Z5122,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1799,(R Z5765 u103 103),Z1799,Z1799⟩,⟨(R u120 Z2665 120),Z6596,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u12 Z146 12),Z4122,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1199,(R Z5311 u127 127),Z1199,Z1199⟩,⟨(R u102 Z1976 102),Z6008,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2965,Z6829,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z434 65),Z4458,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1385,(R (R (R Z5416 u20 20) u84 84) u127 127),Z1385,Z1385⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6191,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3087,Z7050,Z3087,Z3087⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4792 u20 20) u72 72) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),Z5601,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),Z6430,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3451,Z7269,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3810,Z7703,(R u65 Z30 65)⟩,⟨Z1101,(R (R Z5194 u20 20) u84 84),Z1101,Z1101⟩,⟨(R u44 Z1827 44),(R Z5821 u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2760 u38 38) u56 56),Z6674,(R (R Z2760 u38 38) u56 56),(R (R Z2760 u38 38) u56 56)⟩⟩,⟨⟨Z255,(R Z4222 u103 103),Z255,Z255⟩,⟨Z1254,(R (R (R Z5332 u20 20) u84 84) u103 103),Z1254,Z1254⟩,⟨(R u120 (R u102 Z2070 102) 120),Z6052,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨Z2991,Z6853,Z2991,Z2991⟩⟩,⟨⟨Z502,(R Z4552 u127 127),Z502,Z502⟩,⟨Z1414,(R (R Z5487 u103 103) u127 127),Z1414,Z1414⟩,⟨(R u109 Z2322 109),Z6226,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3169 64),Z7089,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4831 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1556 29),(R Z5646 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2527 49),Z6470,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3498,Z7343,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3857,Z7835,(R u65 Z63 65)⟩,⟨Z1138,Z5225,Z1138,Z1138⟩,⟨Z1851,Z5854,Z1851,Z1851⟩,⟨(R Z2810 u56 56),Z6720,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z309,(R (R Z4286 u20 20) u84 84),Z309,Z309⟩,⟨Z1328,(R (R (R Z5365 u20 20) u84 84) u103 103),Z1328,Z1328⟩,⟨Z2182,Z6092,Z2182,Z2182⟩,⟨Z3033,Z6918,Z3033,Z3033⟩⟩,⟨⟨Z524,Z4698,Z524,Z524⟩,⟨(R (R Z1463 u76 76) u84 84),Z5522,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2361 109),Z6274,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3276 64),Z7126,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4877 u72 72) u103 103),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R Z1627 u16 16),(R Z5682 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2575,Z6510,Z2575,Z2575⟩,⟨Z3550,Z7496,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z3986 u20 20) u72 72) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1169,Z5275,Z1169,Z1169⟩,⟨(R u102 Z1956 102),Z5966,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u120 Z2889 120),Z6752,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z356,Z4350,Z356,Z356⟩,⟨Z1355,(R (R (R Z5394 u20 20) u84 84) u103 103),Z1355,Z1355⟩,⟨(R Z2236 u108 108),Z6138,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z6956,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4758 u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1493 93),Z5570,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),Z6382,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3357,Z7206,Z3357,Z3357⟩⟩,⟨⟨Z927,(R (R Z5074 u20 20) u84 84),Z927,Z927⟩,⟨(R Z1734 u38 38),(R Z5730 u103 103),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2613 113),Z6556,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3620,Z7522,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,Z7633,(R u1 Z18 1)⟩,⟨Z988,(R Z5147 u127 127),Z988,Z988⟩,⟨(R Z1814 u103 103),Z5771,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2681,Z6614,Z2681,Z2681⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4146,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1204,(R (R Z5316 u20 20) u84 84),Z1204,Z1204⟩,⟨Z1987,Z6016,Z1987,Z1987⟩,⟨Z2972,Z6837,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z447 65),Z4490,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,Z5433,Z1394,Z1394⟩,⟨(R u44 Z2263 44),Z6198,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7057,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4797 u20 20) u72 72) u84 84),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1529 93),(R Z5607 u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2512 113),Z6438,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3456,Z7309,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3821,Z7721,Z35⟩,⟨Z1112,(R (R Z5198 u20 20) u84 84),Z1112,Z1112⟩,⟨Z1831,(R (R Z5827 u103 103) u127 127),Z1831,Z1831⟩,⟨Z2769,Z6681,Z2769,Z2769⟩⟩,⟨⟨(R Z269 u38 38),Z4246,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u93 Z1287 93),(R (R Z5338 u20 20) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),Z6060,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2996,Z6876,Z2996,Z2996⟩⟩,⟨⟨(R Z506 u76 76),(R Z4588 u127 127),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1420,Z5496,Z1420,Z1420⟩,⟨(R u109 Z2326 109),Z6246,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3206 u128 128),Z7093,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4839 u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1566 29),Z5656,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2531 49),Z6478,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3506,Z7351,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1144,Z5233,Z1144,Z1144⟩,⟨Z1860,Z5866,Z1860,Z1860⟩,⟨(R u120 Z2867 120),Z6732,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z322,(R (R Z4302 u20 20) u84 84),Z322,Z322⟩,⟨Z1336,(R (R Z5370 u20 20) u84 84),Z1336,Z1336⟩,⟨(R Z2186 u108 108),Z6106,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3045,Z6923,Z3045,Z3045⟩⟩,⟨⟨Z551,(R Z4706 u127 127),Z551,Z551⟩,⟨(R u29 Z1473 29),Z5540,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2365 109),Z6286,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3317,Z7143,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4887 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1644 80),(R Z5692 u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2579 49),Z6518,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3572,Z7503,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3998 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1180,(R Z5290 u103 103),Z1180,Z1180⟩,⟨(R u102 Z1963 102),Z5980,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2893,Z6767,Z2893,Z2893⟩⟩,⟨⟨Z363,Z4370,Z363,Z363⟩,⟨Z1359,(R (R Z5398 u20 20) u84 84),Z1359,Z1359⟩,⟨(R Z2240 u108 108),Z6154,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u44 Z3062 44),Z6974,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),(R Z4772 u72 72),(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u93 Z1497 93),(R Z5576 u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2476 80),Z6394,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3375,Z7212,Z3375,Z3375⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5078 u20 20) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u102 Z1750 102),Z5736,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2617 113),Z6564,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3637,Z7531,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3769,Z7652,(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),Z5178,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1819,Z5777,Z1819,Z1819⟩,⟨(R u113 Z2714 113),Z6624,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z194,Z4182,Z194,Z194⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z5321 u20 20) u84 84),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2039,Z6024,Z2039,Z2039⟩,⟨Z2978,Z6843,Z2978,Z2978⟩⟩,⟨⟨Z466,(R Z4510 u127 127),Z466,Z466⟩,⟨Z1406,Z5448,Z1406,Z1406⟩,⟨(R u109 Z2314 109),Z6210,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3105,Z7064,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4812 u72 72) u127 127),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1533 93),(R Z5616 u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2517 113),Z6450,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3463,Z7314,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3842,Z7733,(R u1 Z39 1)⟩,⟨Z1122,(R (R Z5205 u20 20) u84 84),Z1122,Z1122⟩,⟨(R u44 Z1835 44),(R (R Z5837 u103 103) u127 127),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u120 Z2773 120),Z6692,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4258 u20 20) u84 84),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1304,(R (R Z5349 u20 20) u84 84),Z1304,Z1304⟩,⟨Z2136,Z6070,Z2136,Z2136⟩,⟨Z3005,Z6890,Z3005,Z3005⟩⟩,⟨⟨Z510,Z4662,Z510,Z510⟩,⟨(R u12 Z1429 12),(R Z5502 u127 127),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2335 45),Z6254,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3216 64),Z7105,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4852 u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1580 93),(R Z5664 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2551 113),Z6486,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3533,Z7375,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1149,(R Z5250 u103 103),Z1149,Z1149⟩,⟨Z1867,Z5874,Z1867,Z1867⟩,⟨(R u120 Z2873 120),Z6737,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z343,(R (R (R Z4310 u20 20) u84 84) u127 127),Z343,Z343⟩,⟨Z1345,(R (R Z5375 u20 20) u84 84),Z1345,Z1345⟩,⟨(R u44 Z2197 44),Z6120,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3049,Z6946,Z3049,Z3049⟩⟩,⟨⟨Z557,(R Z4726 u127 127),Z557,Z557⟩,⟨(R u93 Z1485 93),Z5549,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2393 45),Z6358,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3325,Z7177,Z3325,Z3325⟩⟩,⟨⟨Z900,(R (R Z4902 u72 72) u127 127),Z900,Z900⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5700,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2589 49),Z6534,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3591,Z7508,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4011 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1190,Z5296,Z1190,Z1190⟩,⟨(R u102 Z1967 102),Z5988,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2933 113),Z6796,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z372,Z4410,Z372,Z372⟩,⟨Z1369,(R (R Z5403 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6170,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3067,Z7003,Z3067,Z3067⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R (R Z4783 u72 72) u127 127),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u29 Z1501 29),Z5584,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2492 49),Z6410,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3392,Z7230,Z3392,Z3392⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z5085 u20 20) u84 84),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1762,(R Z5742 u127 127),Z1762,Z1762⟩,⟨(R (R Z2650 u20 20) u56 56),Z6580,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,⟨Z3644,Z7536,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,Z7544,(R u1 Z4 1)⟩,⟨Z979,(R Z5114 u127 127),Z979,Z979⟩,⟨Z1788,(R Z5751 u127 127),Z1788,Z1788⟩,⟨(R u120 Z2659 120),Z6590,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u65 Z130 65),(R Z4038 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1196,Z5305,Z1196,Z1196⟩,⟨(R u102 Z1973 102),Z5998,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2958,Z6819,Z2958,Z2958⟩⟩,⟨⟨(R Z379 u16 16),Z4442,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1382,(R (R Z5410 u20 20) u84 84),Z1382,Z1382⟩,⟨(R u44 Z2253 44),Z6186,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u44 Z3072 44),Z7041,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4788 u20 20) u72 72) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),Z5593,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2505 49),Z6420,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3427,Z7240,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3799,Z7695,(R u65 Z27 65)⟩,⟨Z1095,(R Z5191 u127 127),Z1095,Z1095⟩,⟨Z1824,Z5786,Z1824,Z1824⟩,⟨(R Z2756 u56 56),Z6664,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z244,Z4210,Z244,Z244⟩,⟨(R u120 Z1236 120),(R (R Z5328 u20 20) u84 84),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R (R Z2056 u38 38) u56 56),Z6046,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨Z2987,Z6850,Z2987,Z2987⟩⟩,⟨⟨Z491,Z4546,Z491,Z491⟩,⟨Z1411,Z5466,Z1411,Z1411⟩,⟨(R u109 Z2319 109),Z6220,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7085,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4825 u72 72) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1553,(R Z5642 u127 127),Z1553,Z1553⟩,⟨(R u49 Z2524 49),Z6460,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3491,Z7334,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,Z7774,(R u1 Z44 1)⟩,⟨Z1134,Z5216,Z1134,Z1134⟩,⟨Z1847,Z5850,Z1847,Z1847⟩,⟨(R u102 Z2780 102),Z6714,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4270 u20 20) u84 84),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1322,(R (R Z5360 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2156,Z6086,Z2156,Z2156⟩,⟨Z3023,Z6905,Z3023,Z3023⟩⟩,⟨⟨(R u12 Z518 12),Z4682,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1452,Z5516,Z1452,Z1452⟩,⟨(R u109 Z2358 109),Z6264,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3270 64),Z7120,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4862 u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1593 93),Z5670,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2556 113),Z6500,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3545,Z7492,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1161,Z5270,Z1161,Z1161⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5960,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u120 Z2885 120),Z6744,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4322,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1350,(R (R (R Z5381 u20 20) u84 84) u127 127),Z1350,Z1350⟩,⟨Z2230,Z6130,Z2230,Z2230⟩,⟨Z3054,Z6951,Z3054,Z3054⟩⟩,⟨⟨(R Z563 u76 76),(R (R (R Z4752 u20 20) u72 72) u84 84),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z5565 u103 103) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2398 45),Z6372,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3351,Z7203,Z3351,Z3351⟩⟩,⟨⟨(R Z907 u20 20),(R Z5065 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5716 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2604 113),Z6550,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3613,Z7516,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3726,Z7562,(R u1 Z8 1)⟩,⟨(R Z984 u84 84),Z5128,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1800,(R Z5766 u103 103),Z1800,Z1800⟩,⟨(R u120 Z2666 120),Z6606,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u12 Z159 12),(R (R Z4126 u20 20) u84 84),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1200,(R Z5312 u127 127),Z1200,Z1200⟩,⟨Z1978,Z6010,Z1978,Z1978⟩,⟨Z2968,Z6830,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z440 65),Z4462,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,(R (R (R Z5417 u20 20) u84 84) u127 127),Z1388,Z1388⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6192,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3093,Z7054,Z3093,Z3093⟩⟩,⟨⟨Z671,(R (R (R Z4793 u20 20) u72 72) u84 84),Z671,Z671⟩,⟨(R u29 Z1510 29),Z5603,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2509 113),Z6432,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3452,Z7285,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3811,Z7706,(R u65 Z31 65)⟩,⟨Z1107,(R (R Z5195 u20 20) u84 84),Z1107,Z1107⟩,⟨Z1828,(R (R Z5822 u103 103) u127 127),Z1828,Z1828⟩,⟨(R u120 Z2762 120),Z6676,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z258,Z4226,Z258,Z258⟩,⟨(R u29 Z1255 29),(R (R Z5333 u20 20) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u120 Z2073 120),Z6054,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2993,Z6854,Z2993,Z2993⟩⟩,⟨⟨Z503,(R Z4560 u103 103),Z503,Z503⟩,⟨(R u12 Z1416 12),Z5488,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2323 109),Z6238,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3173 64),Z7090,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4835 u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1557 29),(R Z5651 u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2528 49),Z6472,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3500,Z7344,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,Z7840,(R u65 Z64 65)⟩,⟨Z1140,(R Z5227 u103 103),Z1140,Z1140⟩,⟨Z1854,Z5855,Z1854,Z1854⟩,⟨(R u120 Z2817 120),Z6722,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z310,(R (R Z4288 u20 20) u84 84),Z310,Z310⟩,⟨Z1329,(R (R Z5366 u20 20) u84 84),Z1329,Z1329⟩,⟨(R Z2183 u108 108),Z6094,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3034,Z6919,Z3034,Z3034⟩⟩,⟨⟨Z525,Z4700,Z525,Z525⟩,⟨(R (R Z1464 u76 76) u84 84),Z5526,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2362 109),Z6278,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3277 64),Z7137,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4881 u72 72) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1637,Z5688,Z1637,Z1637⟩,⟨(R u49 Z2576 49),Z6512,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3563,Z7497,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z3988 u20 20) u72 72) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1172,(R Z5276 u127 127),Z1172,Z1172⟩,⟨(R u102 Z1957 102),Z5968,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R u120 Z2890 120) u128 128),Z6753,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z357,Z4358,Z357,Z357⟩,⟨Z1356,(R (R (R Z5395 u20 20) u84 84) u103 103),Z1356,Z1356⟩,⟨(R Z2237 u108 108),Z6140,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u64 Z3059 64),Z6962,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4761 u72 72),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1494 93),(R Z5571 u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,Z6384,Z2435,Z2435⟩,⟨Z3359,Z7207,Z3359,Z3359⟩⟩,⟨⟨Z928,(R (R Z5075 u20 20) u84 84),Z928,Z928⟩,⟨(R Z1735 u38 38),(R (R Z5731 u103 103) u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2614 113),Z6558,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3632,Z7523,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,Z7634,(R u65 Z19 65)⟩,⟨Z1042,Z5150,Z1042,Z1042⟩,⟨Z1815,Z5772,Z1815,Z1815⟩,⟨(R u49 Z2682 49),Z6616,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4150,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1209,(R (R Z5317 u20 20) u84 84),Z1209,Z1209⟩,⟨Z1996,Z6018,Z1996,Z1996⟩,⟨Z2973,Z6839,Z2973,Z2973⟩⟩,⟨⟨Z455,Z4494,Z455,Z455⟩,⟨Z1395,Z5437,Z1395,Z1395⟩,⟨(R u45 Z2297 45),Z6200,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3102 u108 108),Z7059,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z696,(R (R (R (R Z4798 u20 20) u72 72) u84 84) u127 127),Z696,Z696⟩,⟨(R u93 Z1530 93),Z5610,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2513 113),Z6440,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3458,Z7310,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,Z7725,(R u1 Z36 1)⟩,⟨Z1114,(R (R (R Z5200 u20 20) u84 84) u103 103),Z1114,Z1114⟩,⟨(R u44 Z1832 44),(R (R Z5831 u103 103) u127 127),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u102 Z2770 102),Z6682,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4250 u127 127),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1292 93),(R (R (R Z5339 u20 20) u84 84) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z6062,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2997,Z6885,Z2997,Z2997⟩⟩,⟨⟨(R Z507 u76 76),Z4652,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u12 Z1423 12),(R Z5498 u127 127),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2328 109),Z6248,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3207 u128 128),Z7095,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 Z760 80),(R Z4846 u72 72),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 Z1567 29),Z5657,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2532 49),Z6480,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3527,Z7356,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1145,(R Z5234 u127 127),Z1145,Z1145⟩,⟨Z1863,(R Z5867 u127 127),Z1863,Z1863⟩,⟨(R u120 Z2869 120),Z6734,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z323,(R (R Z4304 u20 20) u84 84),Z323,Z323⟩,⟨Z1337,(R (R Z5371 u20 20) u84 84),Z1337,Z1337⟩,⟨Z2187,Z6114,Z2187,Z2187⟩,⟨(R Z3046 u127 127),Z6924,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z554,(R Z4708 u127 127),Z554,Z554⟩,⟨(R u29 Z1477 29),(R Z5541 u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2382,Z6350,Z2382,Z2382⟩,⟨Z3318,Z7165,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4888 u72 72) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1646 80),Z5693,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2586 49),Z6520,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3574,Z7504,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4002 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1181,(R (R Z5291 u103 103) u127 127),Z1181,Z1181⟩,⟨(R u102 Z1964 102),Z5982,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u49 Z2895 49),Z6768,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z365,Z4374,Z365,Z365⟩,⟨Z1360,(R (R Z5400 u20 20) u84 84),Z1360,Z1360⟩,⟨Z2241,Z6156,Z2241,Z2241⟩,⟨(R u64 Z3063 64),Z6984,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4774 u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1498 93),Z5578,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6402,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3382,Z7216,Z3382,Z3382⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z5081 u20 20) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u102 Z1751 102),(R Z5737 u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2626,Z6570,Z2626,Z2626⟩,⟨Z3639,Z7533,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,Z7658,(R u65 Z23 65)⟩,⟨(R u93 Z1077 93),Z5184,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1820 44),(R Z5778 u127 127),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2719 113),Z6654,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4186 u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R Z5322 u20 20) u84 84),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R (R Z2051 u38 38) u56 56),Z6030,(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,⟨Z2983,Z6844,Z2983,Z2983⟩⟩,⟨⟨(R u12 Z471 12),Z4526,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1407,Z5449,Z1407,Z1407⟩,⟨(R u109 Z2315 109),Z6212,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7066,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z722,(R Z4816 u72 72),Z722,Z722⟩,⟨(R u93 Z1534 93),Z5633,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2519 113),Z6452,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3464,Z7315,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3843,Z7735,(R u1 Z40 1)⟩,⟨Z1124,(R (R Z5206 u20 20) u84 84),Z1124,Z1124⟩,⟨(R u44 Z1836 44),Z5838,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u120 (R u102 Z2774 102) 120),Z6694,(R u120 (R u102 Z2774 102) 120),(R u120 (R u102 Z2774 102) 120)⟩⟩,⟨⟨Z290,(R (R Z4260 u20 20) u84 84),Z290,Z290⟩,⟨Z1307,(R (R Z5350 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2146,Z6078,Z2146,Z2146⟩,⟨Z3006,Z6892,Z3006,Z3006⟩⟩,⟨⟨(R Z511 u76 76),Z4664,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u12 Z1432 12),Z5506,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2336 45),Z6256,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3237,Z7107,Z3237,Z3237⟩⟩,⟨⟨(R u80 Z813 80),(R Z4854 u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1581 93),Z5665,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2552 113),Z6488,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3536,Z7390,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨Z1154,Z5253,Z1154,Z1154⟩,⟨(R Z1868 u108 108),Z5935,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u120 Z2876 120),Z6739,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R Z347 u72 72),(R (R (R Z4311 u20 20) u84 84) u127 127),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1346,(R (R Z5376 u20 20) u84 84),Z1346,Z1346⟩,⟨(R u44 Z2198 44),Z6122,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3050 u127 127),Z6947,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4728 u127 127),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1486 93),(R Z5559 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2394 45),Z6362,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3327,Z7179,Z3327,Z3327⟩⟩,⟨⟨Z901,(R (R Z4903 u72 72) u127 127),Z901,Z901⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5701 u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2590 49),Z6536,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3593,Z7509,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4012 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1192,Z5298,Z1192,Z1192⟩,⟨(R u102 Z1969 102),Z5990,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2934 113),Z6797,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4414,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1370,(R (R Z5405 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u44 Z2247 44),Z6172,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u44 Z3068 44),Z7007,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R (R Z4784 u20 20) u72 72) u84 84),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1502 29),(R Z5585 u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2493 49),Z6412,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3393,Z7232,Z3393,Z3393⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z5086 u20 20) u84 84),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1765,Z5744,Z1765,Z1765⟩,⟨(R (R Z2651 u20 20) u56 56),Z6582,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3645,Z7540,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,Z7553,(R u1 Z5 1)⟩,⟨Z980,Z5116,Z980,Z980⟩,⟨Z1789,(R Z5752 u127 127),Z1789,Z1789⟩,⟨(R u120 Z2660 120),Z6592,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z139,(R Z4042 u72 72),Z139,Z139⟩,⟨Z1197,(R Z5306 u127 127),Z1197,Z1197⟩,⟨(R u102 Z1974 102),Z6000,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2959,Z6820,Z2959,Z2959⟩⟩,⟨⟨Z406,Z4446,Z406,Z406⟩,⟨Z1383,(R (R (R Z5411 u20 20) u84 84) u127 127),Z1383,Z1383⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6188,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3080,Z7042,Z3080,Z3080⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4789 u20 20) u72 72) u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1507 29),Z5595,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2506 113),Z6426,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3433,Z7245,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3800,Z7697,(R u65 Z28 65)⟩,⟨Z1096,(R Z5192 u127 127),Z1096,Z1096⟩,⟨Z1825,(R Z5787 u127 127),Z1825,Z1825⟩,⟨(R (R Z2757 u38 38) u56 56),Z6666,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z247,Z4214,Z247,Z247⟩,⟨(R u120 Z1242 120),(R (R Z5329 u20 20) u84 84),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u102 Z2067 102),Z6048,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2988,Z6851,Z2988,Z2988⟩⟩,⟨⟨Z492,Z4548,Z492,Z492⟩,⟨Z1412,Z5471,Z1412,Z1412⟩,⟨(R u109 Z2320 109),Z6222,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7086,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4827 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1554 29),Z5644,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2525 49),Z6462,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3495,Z7335,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3855,Z7789,(R u1 Z45 1)⟩,⟨Z1135,Z5217,Z1135,Z1135⟩,⟨Z1848,(R Z5851 u127 127),Z1848,Z1848⟩,⟨Z2787,Z6715,Z2787,Z2787⟩⟩,⟨⟨Z300,(R (R Z4274 u20 20) u84 84),Z300,Z300⟩,⟨Z1324,(R (R (R Z5362 u20 20) u84 84) u127 127),Z1324,Z1324⟩,⟨Z2171,Z6088,Z2171,Z2171⟩,⟨Z3028,Z6906,Z3028,Z3028⟩⟩,⟨⟨(R u12 Z519 12),Z4686,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5519,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2359 109),Z6270,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3271 64),Z7123,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z4863 u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1606,(R Z5671 u127 127),Z1606,Z1606⟩,⟨(R u113 Z2557 113),Z6502,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3546,Z7493,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3935,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1165,Z5271,Z1165,Z1165⟩,⟨(R u102 Z1951 102),Z5962,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R u120 Z2887 120) u128 128),Z6745,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R Z352 u103 103),Z4330,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1353,(R (R (R Z5391 u20 20) u84 84) u103 103),Z1353,Z1353⟩,⟨Z2233,Z6134,Z2233,Z2233⟩,⟨(R u44 Z3055 44),Z6953,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z564,(R Z4755 u72 72),Z564,Z564⟩,⟨(R u93 Z1491 93),Z5567,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),Z6378,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3352,Z7204,Z3352,Z3352⟩⟩,⟨⟨Z908,(R Z5072 u127 127),Z908,Z908⟩,⟨Z1712,(R Z5726 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2605 113),Z6552,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3614,Z7517,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3729,Z7601,(R u1 Z11 1)⟩,⟨(R Z985 u84 84),Z5145,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1812 u103 103),(R (R Z5767 u103 103) u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 Z2671 120),Z6608,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R Z164 u20 20),Z4134,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1201,(R (R Z5313 u20 20) u84 84),Z1201,Z1201⟩,⟨Z1983,Z6012,Z1983,Z1983⟩,⟨Z2969,Z6831,Z2969,Z2969⟩⟩,⟨⟨(R u65 Z441 65),(R Z4466 u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1391,(R Z5430 u127 127),Z1391,Z1391⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6194,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7055,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4794 u20 20) u72 72) u84 84),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1527 93),Z5605,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2510 113),Z6434,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3454,Z7307,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3813,Z7710,(R u65 Z32 65)⟩,⟨Z1108,(R (R Z5196 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u44 Z1829 44),(R Z5823 u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u120 (R u102 Z2763 102) 120),Z6678,(R u120 (R u102 Z2763 102) 120),(R u120 (R u102 Z2763 102) 120)⟩⟩,⟨⟨Z261,Z4234,Z261,Z261⟩,⟨(R u93 Z1281 93),(R (R Z5335 u20 20) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),Z6056,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2994,Z6857,Z2994,Z2994⟩⟩,⟨⟨Z504,Z4568,Z504,Z504⟩,⟨Z1417,Z5489,Z1417,Z1417⟩,⟨(R u109 Z2324 109),Z6242,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3183,Z7091,Z3183,Z3183⟩⟩,⟨⟨(R u80 Z757 80),(R Z4836 u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1564 29),(R Z5652 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2529 49),Z6474,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3501,Z7345,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,Z7844,(R u65 Z65 65)⟩,⟨Z1142,Z5229,Z1142,Z1142⟩,⟨Z1856,(R Z5856 u127 127),Z1856,Z1856⟩,⟨(R u120 Z2820 120),Z6723,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z320,(R (R Z4294 u20 20) u84 84),Z320,Z320⟩,⟨Z1330,(R (R Z5367 u20 20) u84 84),Z1330,Z1330⟩,⟨(R Z2184 u108 108),Z6096,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3035,Z6920,Z3035,Z3035⟩⟩,⟨⟨Z531,Z4702,Z531,Z531⟩,⟨(R (R Z1465 u76 76) u84 84),Z5527,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6282,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R u64 Z3280 64),Z7139,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4882 u72 72) u103 103) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1638 80),Z5690,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2577 49),Z6514,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3564,Z7501,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3990 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1175,(R Z5286 u103 103),Z1175,Z1175⟩,⟨(R u102 Z1960 102),Z5974,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R u120 Z2891 120) u128 128),Z6756,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z359,Z4362,Z359,Z359⟩,⟨Z1357,(R (R (R (R Z5396 u20 20) u84 84) u103 103) u127 127),Z1357,Z1357⟩,⟨(R Z2238 u108 108),Z6146,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 Z3060 44),Z6971,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4767 u72 72) u127 127),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1495 93),Z5572,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6386,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨Z3372,Z7209,Z3372,Z3372⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z5076 u20 20) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1736,Z5732,Z1736,Z1736⟩,⟨(R u113 Z2615 113),Z6560,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3633,Z7525,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,Z7635,(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),Z5173,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1817 u103 103),(R Z5773 u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2705,Z6620,Z2705,Z2705⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4170,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1215,(R (R (R Z5319 u20 20) u84 84) u103 103),Z1215,Z1215⟩,⟨Z2030,Z6020,Z2030,Z2030⟩,⟨Z2975,Z6840,Z2975,Z2975⟩⟩,⟨⟨Z459,Z4502,Z459,Z459⟩,⟨Z1396,Z5438,Z1396,Z1396⟩,⟨(R u45 Z2312 45),Z6202,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3103 u108 108) u128 128),Z7060,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4805 u72 72) u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1531 93),Z5612,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2514 113),Z6442,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3460,Z7311,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,Z7728,(R u1 Z37 1)⟩,⟨Z1116,(R (R Z5202 u20 20) u84 84),Z1116,Z1116⟩,⟨(R u44 Z1833 44),(R Z5835 u103 103),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u120 Z2771 120),Z6683,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z281,(R (R Z4254 u20 20) u84 84),Z281,Z281⟩,⟨(R u93 Z1293 93),(R (R Z5345 u20 20) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z6066,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2998,Z6887,Z2998,Z2998⟩⟩,⟨⟨(R Z508 u76 76),Z4654,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u12 Z1425 12),Z5500,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2329,Z6250,Z2329,Z2329⟩,⟨(R Z3208 u128 128),Z7096,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z776,(R Z4847 u72 72),Z776,Z776⟩,⟨(R u29 Z1568 29),Z5660,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2549 113),Z6482,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3528,Z7362,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1147,Z5237,Z1147,Z1147⟩,⟨(R Z1865 u108 108),(R Z5868 u127 127),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 Z2870 120),Z6735,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z325,(R (R Z4306 u20 20) u84 84),Z325,Z325⟩,⟨Z1341,(R (R (R Z5372 u20 20) u84 84) u127 127),Z1341,Z1341⟩,⟨(R Z2188 u108 108),Z6116,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3047 u127 127),Z6926,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z555,Z4722,Z555,Z555⟩,⟨(R u29 Z1483 29),(R Z5543 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2385 45),Z6354,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3319,Z7174,Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4895 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1649 80),(R Z5697 u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2587 49),Z6524,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3575,Z7506,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4006 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1184,Z5293,Z1184,Z1184⟩,⟨(R u102 Z1965 102),Z5984,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u113 Z2921 113),Z6771,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z366,Z4378,Z366,Z366⟩,⟨Z1362,(R (R Z5401 u20 20) u84 84),Z1362,Z1362⟩,⟨(R u44 Z2244 44),Z6160,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z6990,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z4778 u72 72),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1499 93),Z5579,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2490 49),Z6404,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3384,Z7227,Z3384,Z3384⟩⟩,⟨⟨Z934,(R (R Z5082 u20 20) u84 84),Z934,Z934⟩,⟨(R u102 Z1755 102),Z5738,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2628,Z6572,Z2628,Z2628⟩,⟨Z3641,Z7534,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,Z7680,(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),Z5185,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1821,Z5780,Z1821,Z1821⟩,⟨(R u113 Z2720 113),Z6656,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4190 u20 20) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z5324 u20 20) u84 84),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R Z2052 u38 38),Z6034,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2984,Z6845,Z2984,Z2984⟩⟩,⟨⟨(R u12 Z472 12),Z4534,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1408,(R Z5453 u127 127),Z1408,Z1408⟩,⟨(R u109 Z2316 109),Z6214,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7082,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z724,(R (R Z4818 u72 72) u103 103),Z724,Z724⟩,⟨(R u93 Z1535 93),Z5635,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2521 113),Z6454,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3465,Z7321,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3845,Z7742,(R u1 Z41 1)⟩,⟨Z1127,(R (R (R Z5207 u20 20) u84 84) u127 127),Z1127,Z1127⟩,⟨Z1837,Z5840,Z1837,Z1837⟩,⟨(R u120 Z2775 120),Z6696,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4262 u20 20) u84 84),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1309,(R (R (R Z5351 u20 20) u84 84) u127 127),Z1309,Z1309⟩,⟨(R u44 Z2150 44),Z6080,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3009,Z6893,Z3009,Z3009⟩⟩,⟨⟨Z512,Z4666,Z512,Z512⟩,⟨Z1440,(R Z5507 u127 127),Z1440,Z1440⟩,⟨(R u45 Z2339 45),Z6258,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3265 64),Z7109,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4858 u72 72) u127 127),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1582 93),Z5666,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2553 113),Z6494,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3538,Z7489,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1155,Z5255,Z1155,Z1155⟩,⟨(R Z1869 u108 108),Z5954,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 Z2878 120),Z6740,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z4312 u20 20) u84 84) u127 127),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1347,(R (R Z5377 u20 20) u84 84),Z1347,Z1347⟩,⟨(R u44 Z2199 44),Z6124,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z3051 u127 127),Z6948,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4730 u127 127),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1487 93),(R Z5560 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2395 45),Z6366,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3328,Z7180,Z3328,Z3328⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z5057 u20 20) u84 84),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5710,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2591 49),Z6538,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3594,Z7510,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4018 u72 72) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1193,Z5300,Z1193,Z1193⟩,⟨(R u102 Z1970 102),Z5992,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2939 113),Z6798,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4418 u127 127),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1375,(R (R Z5406 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6178,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z7029,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨Z618,(R (R (R Z4785 u20 20) u72 72) u84 84),Z618,Z618⟩,⟨(R u29 Z1503 29),(R Z5586 u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2494 49),Z6414,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3395,Z7233,Z3395,Z3395⟩⟩,⟨⟨(R Z959 u20 20),(R (R (R Z5087 u20 20) u84 84) u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1770,Z5745,Z1770,Z1770⟩,⟨(R Z2652 u20 20),Z6584,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3647,Z7541,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,Z7558,(R u1 Z6 1)⟩,⟨Z981,Z5117,Z981,Z981⟩,⟨Z1791,(R Z5762 u103 103),Z1791,Z1791⟩,⟨Z2662,Z6594,Z2662,Z2662⟩⟩,⟨⟨Z141,(R (R Z4046 u72 72) u127 127),Z141,Z141⟩,⟨Z1198,Z5310,Z1198,Z1198⟩,⟨(R u102 Z1975 102),Z6006,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2962,Z6821,Z2962,Z2962⟩⟩,⟨⟨(R u1 Z408 1),Z4450,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1384,(R (R Z5415 u20 20) u84 84),Z1384,Z1384⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6190,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3082,Z7045,Z3082,Z3082⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R (R Z4791 u20 20) u72 72) u84 84) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),(R Z5600 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2507 113),Z6428,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3434,Z7251,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3806,Z7699,(R u65 Z29 65)⟩,⟨Z1098,(R (R Z5193 u20 20) u84 84),Z1098,Z1098⟩,⟨(R u44 Z1826 44),(R Z5788 u127 127),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2758 u38 38) u56 56),Z6668,(R (R Z2758 u38 38) u56 56),(R (R Z2758 u38 38) u56 56)⟩⟩,⟨⟨Z250,Z4216,Z250,Z250⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5330 u20 20) u84 84),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u120 (R u102 Z2068 102) 120),Z6050,(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,⟨Z2989,Z6852,Z2989,Z2989⟩⟩,⟨⟨Z495,(R Z4550 u127 127),Z495,Z495⟩,⟨Z1413,(R Z5483 u103 103),Z1413,Z1413⟩,⟨(R u109 Z2321 109),Z6224,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,Z7087,Z3158,Z3158⟩⟩,⟨⟨Z750,(R Z4828 u72 72),Z750,Z750⟩,⟨(R u29 Z1555 29),Z5645,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2526 49),Z6464,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3496,Z7341,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3856,Z7810,(R u65 Z62 65)⟩,⟨Z1137,Z5220,Z1137,Z1137⟩,⟨Z1850,(R Z5852 u127 127),Z1850,Z1850⟩,⟨Z2807,Z6719,Z2807,Z2807⟩⟩,⟨⟨Z308,(R (R Z4276 u20 20) u84 84),Z308,Z308⟩,⟨Z1327,(R (R Z5363 u20 20) u84 84),Z1327,Z1327⟩,⟨Z2180,Z6090,Z2180,Z2180⟩,⟨Z3029,Z6909,Z3029,Z3029⟩⟩,⟨⟨(R u12 Z522 12),(R Z4692 u127 127),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1462 u76 76),(R Z5520 u127 127),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6272,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R u64 Z3274 64),Z7124,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4866 u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u64 Z1624 64),(R Z5681 u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2558 113),Z6504,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3547,Z7495,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3978 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,Z5272,Z1167,Z1167⟩,⟨(R u102 Z1954 102),Z5964,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R u120 Z2888 120) u128 128),Z6748,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z354,Z4342,Z354,Z354⟩,⟨Z1354,(R (R (R Z5392 u20 20) u84 84) u103 103),Z1354,Z1354⟩,⟨Z2235,Z6136,Z2235,Z2235⟩,⟨(R u64 Z3057 64),Z6955,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4756 u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1492 93),Z5569,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2412 109),Z6380,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3353,Z7205,Z3353,Z3353⟩⟩,⟨⟨Z926,(R (R Z5073 u20 20) u84 84),Z926,Z926⟩,⟨(R Z1733 u38 38),(R Z5729 u103 103),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2612 113),Z6554,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3615,Z7520,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3738,Z7625,(R u1 Z14 1)⟩,⟨(R Z986 u84 84),Z5146,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1813 u103 103),Z5769,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2678 u84 84),Z6610,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4142,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1203,(R (R Z5314 u20 20) u84 84),Z1203,Z1203⟩,⟨Z1984,Z6014,Z1984,Z1984⟩,⟨Z2970,Z6833,Z2970,Z2970⟩⟩,⟨⟨(R u65 Z446 65),Z4474,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,Z5432,Z1392,Z1392⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6196,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R Z3100 u128 128),Z7056,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4796 u20 20) u72 72) u84 84),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1528 93),Z5606,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2511 113),Z6436,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3455,Z7308,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3816,Z7720,(R u65 Z34 65)⟩,⟨Z1111,(R (R Z5197 u20 20) u84 84),Z1111,Z1111⟩,⟨Z1830,(R Z5825 u103 103),Z1830,Z1830⟩,⟨(R u120 Z2764 120),Z6680,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z268,Z4242,Z268,Z268⟩,⟨(R u93 Z1286 93),(R (R Z5337 u20 20) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),Z6058,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2995,Z6859,Z2995,Z2995⟩⟩,⟨⟨Z505,Z4584,Z505,Z505⟩,⟨(R u12 Z1419 12),Z5494,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2325 109),Z6244,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3205 u128 128),Z7092,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4837 u72 72) u127 127),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1565 29),Z5653,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2530 49),Z6476,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3505,Z7349,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,Z7846,(R u65 Z66 65)⟩,⟨Z1143,Z5230,Z1143,Z1143⟩,⟨Z1857,(R Z5861 u127 127),Z1857,Z1857⟩,⟨(R (R Z2839 u103 103) u127 127),Z6727,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z321,(R (R Z4296 u20 20) u84 84),Z321,Z321⟩,⟨Z1335,(R (R Z5368 u20 20) u84 84),Z1335,Z1335⟩,⟨(R Z2185 u108 108),Z6102,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3041,Z6922,Z3041,Z3041⟩⟩,⟨⟨Z538,Z4704,Z538,Z538⟩,⟨(R u29 Z1469 29),Z5539,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6284,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨(R u64 Z3283 64),Z7141,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4886 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1640 80),Z5691,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2578 49),Z6516,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3566,Z7502,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3994 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1179,(R Z5287 u103 103),Z1179,Z1179⟩,⟨(R u102 Z1962 102),Z5978,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R (R u120 Z2892 120) u128 128),Z6761,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z360,(R Z4366 u127 127),Z360,Z360⟩,⟨Z1358,(R (R Z5397 u20 20) u84 84),Z1358,Z1358⟩,⟨(R Z2239 u108 108),Z6150,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3061,Z6973,Z3061,Z3061⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R (R (R Z4768 u20 20) u72 72) u84 84),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1496 93),Z5574,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2470 80),Z6390,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3373,Z7210,Z3373,Z3373⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5077 u20 20) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u102 Z1749 102),Z5733,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2616 113),Z6562,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3635,Z7527,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3767,Z7641,(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),Z5175,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1818,Z5774,Z1818,Z1818⟩,⟨(R u113 Z2708 113),Z6622,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4178,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z5320 u20 20) u84 84),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2037,Z6022,Z2037,Z2037⟩,⟨Z2976,Z6842,Z2976,Z2976⟩⟩,⟨⟨(R u12 Z460 12),Z4506,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1400,Z5444,Z1400,Z1400⟩,⟨(R u109 Z2313 109),Z6204,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7062,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4807 u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1532 93),Z5615,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2515 113),Z6444,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3462,Z7312,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,Z7730,(R u1 Z38 1)⟩,⟨Z1119,(R (R Z5203 u20 20) u84 84),Z1119,Z1119⟩,⟨Z1834,(R (R Z5836 u103 103) u127 127),Z1834,Z1834⟩,⟨(R u120 (R u102 Z2772 102) 120),Z6684,(R u120 (R u102 Z2772 102) 120),(R u120 (R u102 Z2772 102) 120)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4256 u20 20) u84 84),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u93 Z1299 93),(R (R Z5347 u20 20) u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),Z6068,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2999,Z6889,Z2999,Z2999⟩⟩,⟨⟨(R Z509 u76 76),Z4656,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1426,Z5501,Z1426,Z1426⟩,⟨(R u45 Z2333 45),Z6252,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3209,Z7098,Z3209,Z3209⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4848 u72 72) u127 127),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1569 29),(R Z5662 u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2550 113),Z6484,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3531,Z7371,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1148,Z5248,Z1148,Z1148⟩,⟨(R Z1866 u108 108),(R Z5872 u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2872 120),Z6736,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z340,(R (R Z4308 u20 20) u84 84),Z340,Z340⟩,⟨Z1344,(R (R (R Z5374 u20 20) u84 84) u103 103),Z1344,Z1344⟩,⟨Z2189,Z6118,Z2189,Z2189⟩,⟨(R Z3048 u127 127),Z6930,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z556,Z4724,Z556,Z556⟩,⟨(R u93 Z1484 93),Z5545,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2386 45),Z6356,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3320,Z7176,Z3320,Z3320⟩⟩,⟨⟨Z883,(R Z4901 u72 72),Z883,Z883⟩,⟨(R Z1654 u128 128),Z5699,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2588 49),Z6528,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3589,Z7507,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4010 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1187,Z5295,Z1187,Z1187⟩,⟨(R u102 Z1966 102),Z5986,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u113 Z2927 113),Z6794,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z369,Z4402,Z369,Z369⟩,⟨Z1368,(R (R (R Z5402 u20 20) u84 84) u127 127),Z1368,Z1368⟩,⟨(R u44 Z2245 44),Z6162,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u44 Z3066 44),Z7001,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R Z4782 u72 72),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1500,(R Z5580 u127 127),Z1500,Z1500⟩,⟨(R u49 Z2491 49),Z6408,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3385,Z7228,Z3385,Z3385⟩⟩,⟨⟨Z936,(R (R Z5083 u20 20) u84 84),Z936,Z936⟩,⟨(R u102 Z1756 102),Z5740,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2649 u56 56),Z6578,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3642,Z7535,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3795,Z7688,(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),(R Z5186 u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1822,Z5781,Z1822,Z1822⟩,⟨Z2731,Z6658,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z226 65),Z4198,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1229,(R (R Z5325 u20 20) u84 84),Z1229,Z1229⟩,⟨(R (R Z2053 u38 38) u56 56),Z6036,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z2985,Z6846,Z2985,Z2985⟩⟩,⟨⟨(R u12 Z475 12),Z4536,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1409,Z5461,Z1409,Z1409⟩,⟨(R u109 Z2317 109),Z6216,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7083,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4820 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1536 93),(R Z5637 u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2522,Z6456,Z2522,Z2522⟩,⟨Z3488,Z7330,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3847,Z7761,(R u1 Z42 1)⟩,⟨Z1132,Z5208,Z1132,Z1132⟩,⟨(R u44 Z1838 44),Z5844,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u120 (R u102 Z2776 102) 120),Z6704,(R u120 (R u102 Z2776 102) 120),(R u120 (R u102 Z2776 102) 120)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4265 u20 20) u84 84),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1315,(R (R Z5352 u20 20) u84 84),Z1315,Z1315⟩,⟨(R u44 Z2151 44),Z6082,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3018,Z6901,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z513 12),(R Z4670 u127 127),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1443,(R Z5508 u127 127),Z1443,Z1443⟩,⟨(R u109 Z2356 109),Z6260,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3267 64),Z7110,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4860 u72 72) u103 103),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1590 93),Z5667,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2554 113),Z6496,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3540,Z7490,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3884,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1158,Z5256,Z1158,Z1158⟩,⟨(R Z1870 u108 108),Z5956,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2879 120),Z6742,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4314,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1348,(R (R Z5379 u20 20) u84 84),Z1348,Z1348⟩,⟨Z2206,Z6126,Z2206,Z2206⟩,⟨Z3052,Z6949,Z3052,Z3052⟩⟩,⟨⟨(R Z561 u76 76),(R Z4732 u127 127),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1488 93),(R Z5561 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2396 45),Z6368,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3335,Z7182,Z3335,Z3335⟩⟩,⟨⟨(R Z905 u20 20),Z5059,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5712,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2602 113),Z6546,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3595,Z7513,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4026 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1194,(R Z5302 u127 127),Z1194,Z1194⟩,⟨(R u102 Z1971 102),Z5994,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2942,Z6810,Z2942,Z2942⟩⟩,⟨⟨(R Z377 u16 16),Z4422,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1380,(R (R (R Z5407 u20 20) u84 84) u127 127),Z1380,Z1380⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6182,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R u64 Z3070 64),Z7037,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4786 u20 20) u72 72) u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1504 29),Z5587,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2497 49),Z6416,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3397,Z7235,Z3397,Z3397⟩⟩,⟨⟨(R Z960 u20 20),Z5105,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1786,(R Z5746 u127 127),Z1786,Z1786⟩,⟨(R (R Z2653 u20 20) u56 56),Z6586,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,⟨Z3649,Z7542,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31142 ok31142)
