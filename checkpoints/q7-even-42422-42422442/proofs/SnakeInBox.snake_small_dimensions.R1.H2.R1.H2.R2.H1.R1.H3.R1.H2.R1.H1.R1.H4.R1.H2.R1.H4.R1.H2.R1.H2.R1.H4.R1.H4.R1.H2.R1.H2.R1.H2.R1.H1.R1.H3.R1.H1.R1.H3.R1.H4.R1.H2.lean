import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s35703 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 9002758786880050085908) (lf 57349)) (node (lf 30239724199943) (lf 1080980466318344259) (lf 30239724199943) (lf 30239724199943)) (node (lf 5973286981) (lf 9298023803242437673012) (lf 5973286981) (lf 5973286981)) (node (lf 15638257863) (lf 1130533259983028262) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731907717) (lf 3482023) (lf 8781623039076013375510) (lf 9731907717)) (node (lf 1071952929991475342) (lf 954862086713409588) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430150867) (lf 8265105225299742343240) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574767) (lf 1130534362850115672) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9731948684) (lf 864776894858919964) (lf 9445624769733565399078) (lf 9731948684)) (node (lf 9076653869361651925158) (lf 105563585773596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210438565960) (lf 1130534357481406472) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1135041812513849524) (lf 8560117987306438590472) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 5972860937) (lf 918841538044854318) (lf 9003074066341757288518) (lf 5972860937)) (node (lf 12953575583) (lf 9298167906335885885470) (lf 12953575583) (lf 12953575583)) (node (lf 17114587295) (lf 85222083821588) (lf 17114587295) (lf 17114587295)) (node (lf 70926084087873) (lf 8707836057283482812428) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1597579) (lf 3162439) (lf 9445624759837960749076) (lf 1597579)) (node (lf 15637880999) (lf 16107724912) (lf 15637880999) (lf 15637880999)) (node (lf 118760746303624) (lf 7527136373262611120182) (lf 118760746303624) (lf 118760746303624)) (node (lf 16175145191) (lf 1130531062167699512) (lf 16175145191) (lf 16175145191))) (node (node (lf 9887797121270128132100) (lf 3539325) (lf 6789149506826970382372) (lf 9887797121270128132100)) (node (lf 16308920467) (lf 918844284810657864) (lf 16308920467) (lf 16308920467)) (node (lf 134704738771155) (lf 139651667968076) (lf 134704738771155) (lf 134704738771155)) (node (lf 140203773452463) (lf 1130538762238869612) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801187861) (lf 1135014318951071772) (lf 9002902921859335503928) (lf 46732801187861)) (node (lf 499739) (lf 131951865233436) (lf 499739) (lf 499739)) (node (lf 1810635) (lf 137998105083916) (lf 1810635) (lf 1810635)) (node (lf 1112522164304265398) (lf 8781541966586139164680) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 85837127663780156267462668) (lf 1135006073083625524) (lf 9076870070726705397868) (lf 85837127663780156267462668)) (node (lf 106115624304824) (lf 9297978762848117375020) (lf 106115624304824) (lf 106115624304824)) (node (lf 843843) (lf 747682760361295894) (lf 843843) (lf 843843)) (node (lf 1157563658807279808) (lf 9445408583757311688718) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 11074084997) (lf 3424597) (lf 738672806824542230) (lf 11074084997)) (node (lf 15772000427) (lf 954848892573876252) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939107644646129676) (lf 139650191573046) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 127550328700955) (lf 1941613) (lf 1941613))) (node (node (lf 112711552966797) (lf 105564056191040) (lf 1062939679261229092) (lf 112711552966797)) (node (lf 101716973625493) (lf 16107307120) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 138554572243056) (lf 65426780905495) (lf 65426780905495)) (node (lf 925801) (lf 5534689829625983565832) (lf 925801) (lf 925801))) (node (node (lf 3691241495) (lf 1080950779504255006) (lf 1062958370958917700) (lf 3691241495)) (node (lf 2056347) (lf 95668115193886) (lf 2056347) (lf 2056347)) (node (lf 8389402717) (lf 698140415144149006) (lf 8389402717) (lf 8389402717)) (node (lf 141304224719085) (lf 9445804897225986129928) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8191210140077751713934) (lf 1008911876090257472) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115943860034904130) (lf 9298167914032467279916) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8929278100447367282850) (lf 1153059503383511062) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162383) (lf 9076626824669780443150) (lf 3162383) (lf 3162383)))) (node (node (node (lf 79187223900077411688054791) (lf 3228003) (lf 9002839852772854530070) (lf 79187223900077411688054791)) (node (lf 1062952877763674252) (lf 864785696119324716) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 122059348295822) (lf 8855446067257749012544) (lf 122059348295822) (lf 122059348295822)) (node (lf 132507057823949) (lf 1130531063107223622) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9731956871) (lf 1597584) (lf 9076861023945032040484) (lf 9731956871)) (node (lf 65424633159703) (lf 8855211860285916020764) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 747682759421771784) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880243) (lf 8707538817509052563464) (lf 16577880243) (lf 16577880243))) (node (node (lf 963870386419851398) (lf 900814488306475052) (lf 1071986461069115460) (lf 963870386419851398)) (node (lf 12685058205) (lf 105563719991326) (lf 12685058205) (lf 12685058205)) (node (lf 16980353181) (lf 1062934733740933134) (lf 16980353181) (lf 16980353181)) (node (lf 141304358887647) (lf 8707601870102859120652) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1466531) (lf 13423108168) (lf 1466531) (lf 1466531)) (node (lf 118210990497927) (lf 109962840309806) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676901) (lf 1130534359360454692) (lf 15906676901) (lf 15906676901)) (node (lf 3227941) (lf 7969669061156398088212) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 9002839851673342902292) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 1135023662652096579) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166948361) (lf 7822338320538517733428) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 1130537658029604902) (lf 16040911015) (lf 16040911015))) (node (node (lf 900799099506311300) (lf 3162487) (lf 9003056025554968707094) (lf 900799099506311300)) (node (lf 7583686701) (lf 900819990696493110) (lf 7583686701) (lf 7583686701)) (node (lf 14430134419) (lf 9298239987019668127816) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735787) (lf 1062977065811017832) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10134659219) (lf 918841536836894748) (lf 9076861025044543668262) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 7822338307344378200092) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622493385) (lf 1130538755527983112) (lf 123709622493385) (lf 123709622493385)) (node (lf 2023543) (lf 9445561702846107680776) (lf 2023543) (lf 2023543))) (node (node (lf 729145) (lf 11678277678) (lf 9445840960107865620550) (lf 729145)) (node (lf 17114325175) (lf 139648580960286) (lf 17114325175) (lf 17114325175)) (node (lf 1056865) (lf 972862741596012564) (lf 1056865) (lf 1056865)) (node (lf 141304358904033) (lf 9076861010750892507148) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1089541) (lf 3342663) (lf 8707908119275567382548) (lf 1089541)) (node (lf 15637717129) (lf 16912769148) (lf 15637717129) (lf 15637717129)) (node (lf 1663051) (lf 109963377180726) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 1130534360702631992) (lf 15638241481) (lf 15638241481))) (node (node (lf 95118293049483) (lf 3441023) (lf 8560036937906308562980) (lf 95118293049483)) (node (lf 64325255864357) (lf 1135017066924834888) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771093) (lf 131955623329876) (lf 134704738771093) (lf 134704738771093)) (node (lf 1974385) (lf 1108016360619688046) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283283) (lf 783715955963707422) (lf 9076770962947600744504) (lf 117110136283283)) (node (lf 1548459) (lf 6420241643651337650206) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 972862741059141644) (lf 1827019) (lf 1827019)) (node (lf 1024123) (lf 8560262102494514708488) (lf 1024123) (lf 1024123))) (node (node (lf 990878240020267148) (lf 900827140072210486) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 140750441922744) (lf 105564659515436) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990885) (lf 137998776172566) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 7305649321597894688782) (lf 3219847) (lf 3219847)))) (node (node (node (lf 738671712145571973) (lf 3424599) (lf 9076536757075279380502) (lf 738671712145571973)) (node (lf 1417261) (lf 783713206245113886) (lf 1417261) (lf 1417261)) (node (lf 129756131049612) (lf 8265060184905422045248) (lf 129756131049612) (lf 129756131049612)) (node (lf 68727060930637) (lf 138004547862596) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7527046286980976582794) (lf 109964250185800) (lf 8560181053094384680996) (lf 7527046286980976582794)) (node (lf 134702322458773) (lf 17046831230) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511405016791359471638) (lf 85221547401228) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141303419363561) (lf 7305577260705321746440) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 30238650327059) (lf 1134996726899245086) (lf 1153030364848504900) (lf 30238650327059)) (node (lf 8389140541) (lf 7084369466302363254814) (lf 8389140541) (lf 8389140541)) (node (lf 8389369933) (lf 747682759824424974) (lf 8389369933) (lf 8389369933)) (node (lf 141304224653501) (lf 7305577262904345001996) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 532511) (lf 1080971125838446656) (lf 532511) (lf 532511)) (node (lf 97926681115943859833552900) (lf 7084369475098456277038) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 1130504672546062372) (lf 7047258181) (lf 7047258181)) (node (lf 3326223) (lf 1062927584633323534) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13355786375) (lf 3228009) (lf 972859988790247446) (lf 13355786375)) (node (lf 7449468971) (lf 1008900884195442732) (lf 7449468971) (lf 7449468971)) (node (lf 1071978770662473870) (lf 131954281152576) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507057627309) (lf 1130534361642156102) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 96217938911371) (lf 139647641436227) (lf 9076626837863919976486) (lf 96217938911371)) (node (lf 101717107957911) (lf 8264925057125391384604) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076770979996205891734) (lf 74771354312712) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727329169461) (lf 9445408580458776805384) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3825393685) (lf 1008900885470511148) (lf 1108016358136594500) (lf 3825393685)) (node (lf 16980091037) (lf 7822338308443889827870) (lf 16980091037) (lf 16980091037)) (node (lf 8523604055) (lf 1098963530759962638) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099197104318) (lf 8707691942095406694412) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10773348923200854310916) (lf 1144024264971190339) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486466154191170060422) (lf 8855401021365870575662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 1130538757407031332) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 9445408587055846572052) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1044916484390289428) (lf 1335429)) (node (lf 15503515783) (lf 15033172035) (lf 15503515783) (lf 15503515783)) (node (lf 7047028745) (lf 8265096207105371308084) (lf 7047028745) (lf 7047028745)) (node (lf 1908841) (lf 1153059504457252902) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3187075) (lf 9003074039953478221846) (lf 11476770955)) (node (lf 167133284139054) (lf 1144014370574942262) (lf 167133284139054) (lf 167133284139054)) (node (lf 64327403610181) (lf 116561923440716) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175194343) (lf 1099005862830047336) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 1008892084880957468) (lf 1044936275599589432) (lf 14161207443)) (node (lf 4362543159) (lf 9298077833243826683932) (lf 4362543159) (lf 4362543159)) (node (lf 123159866687688) (lf 698139315498287116) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310421719) (lf 1062924286098440200) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 237595) (lf 918833290969448500) (lf 9076861052532334362712) (lf 237595)) (node (lf 9371810785588483047582) (lf 8855220876281263800364) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123709958095064) (lf 1130533258775068692) (lf 123709958095064) (lf 123709958095064)) (node (lf 141304224686273) (lf 666610814739972110) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4630585349) (lf 3457357) (lf 9003074038853966594068) (lf 4630585349)) (node (lf 127554490237064) (lf 17046683715) (lf 127554490237064) (lf 127554490237064)) (node (lf 1663115) (lf 8855401025763917086774) (lf 1663115) (lf 1663115)) (node (lf 7449976939) (lf 1153059505665212472) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743109) (lf 107212853870620) (lf 828752495953510436) (lf 95117487743109)) (node (lf 93091568025198314593222676) (lf 1135019265948090444) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269653364884) (lf 138552827412566) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7584211049) (lf 1153055655428358260) (lf 7584211049) (lf 7584211049))) (node (node (lf 117110136283269) (lf 878307491057238046) (lf 8781713129760258621496) (lf 117110136283269)) (node (lf 1564843) (lf 8855211861385427648542) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 1130533258238197772) (lf 2056403) (lf 2056403)) (node (lf 2056435) (lf 8707908112678497615880) (lf 2056435) (lf 2056435))) (node (node (lf 1302559) (lf 12214362166) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 9298059827641410191404) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 1044920335768289302) (lf 1990887) (lf 1990887)) (node (lf 3424519) (lf 9002749776382260445198) (lf 3424519) (lf 3424519)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 8781397859094644441110) (lf 2617319431)) (node (lf 59926403915789) (lf 918821195066474526) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040681671) (lf 9371864829330008408128) (lf 16040681671) (lf 16040681671)) (node (lf 110016824881924623630630988) (lf 138005084799044) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9961448981879698046982) (lf 116557896908867) (lf 8560262117887677497380) (lf 9961448981879698046982)) (node (lf 9002839869819446395028) (lf 7379409283991684235292) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415315) (lf 698136016694919176) (lf 135804250415315) (lf 135804250415315)) (node (lf 140753663541480) (lf 8781316786604770230280) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 100615985488007) (lf 783720904101576748) (lf 1098997064119550020) (lf 100615985488007)) (node (lf 4094009373) (lf 8264961087021922041886) (lf 4094009373) (lf 4094009373)) (node (lf 15101305037) (lf 85221681168398) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513899808129212) (lf 675616914483101708) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 794653) (lf 1135012667535679552) (lf 794653) (lf 794653)) (node (lf 12027664485213765386246) (lf 100067235512366) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315693605) (lf 1130512369127571492) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 8560181040999756775438) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3195245) (lf 1107967979624628246) (lf 11208417415)) (node (lf 61026049777679) (lf 819750799357165614) (lf 61026049777679) (lf 61026049777679)) (node (lf 7584096329) (lf 139650862661696) (lf 7584096329) (lf 7584096329)) (node (lf 139104127393965) (lf 1130538759688732742) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671480967) (lf 878288799225069596) (lf 1062940778772856870) (lf 10671480967)) (node (lf 101717107859607) (lf 98966515908636) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 1130512367248523272) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664576213) (lf 9445471630853560107016) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 729111) (lf 1080971124496269356) (lf 8707836089169320017990) (lf 729111)) (node (lf 8523358271) (lf 9298077834343338311710) (lf 8523358271) (lf 8523358271)) (node (lf 1843423) (lf 1153059502846640142) (lf 1843423) (lf 1843423)) (node (lf 70927023841377) (lf 1044912086343778316) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 11611185285) (lf 1008918479804039244) (lf 11611185285) (lf 11611185285)) (node (lf 57729259987013) (lf 131953073193006) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986864231) (lf 137999849914406) (lf 7986864231) (lf 7986864231)) (node (lf 3309863) (lf 7969732111551181389844) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1153002877057794068) (lf 1335431)) (node (lf 12416508069) (lf 1135030264486920288) (lf 12416508069) (lf 12416508069)) (node (lf 119310502125705) (lf 131953475846196) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621353597059760200) (lf 1130512370469748792) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 9076870023447705403414) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 1008911879311720512) (lf 12148170899) (lf 12148170899)) (node (lf 102762089264516544363790356) (lf 9298167931624653324364) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194287) (lf 1071986464089030764) (lf 16175194287) (lf 16175194287))) (node (node (lf 46731190509587) (lf 10469531676) (lf 1153022668267094072) (lf 46731190509587)) (node (lf 12416639157) (lf 117658213859356) (lf 12416639157) (lf 12416639157)) (node (lf 679963) (lf 747682759690207244) (lf 679963) (lf 679963)) (node (lf 140204310192311) (lf 1152996279988027400) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1269907) (lf 1080962877555081268) (lf 9076861061328427384936) (lf 1269907)) (node (lf 8657575993) (lf 8855247897879028072492) (lf 8657575993) (lf 8657575993)) (node (lf 140752589652184) (lf 1130538756333289492) (lf 140752589652184) (lf 140752589652184)) (node (lf 1157564759124345024) (lf 6124994650483552600078) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 4630683653) (lf 3293521) (lf 9076897043945958047764) (lf 4630683653)) (node (lf 1400875) (lf 783712106733486108) (lf 1400875) (lf 1400875)) (node (lf 7315497029) (lf 9371954895824997842998) (lf 7315497029) (lf 7315497029)) (node (lf 16040943819) (lf 118753161936923) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552868493) (lf 107213927612460) (lf 8707691955289546227748) (lf 112711552868493)) (node (lf 134702322573477) (lf 1144030863249358932) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106488855) (lf 9372026976508780085344) (lf 48934106488855) (lf 48934106488855)) (node (lf 8657969261) (lf 630578719186059272) (lf 8657969261) (lf 8657969261))) (node (node (lf 954862087049461892) (lf 963857187447791646) (lf 9076870042139403075640) (lf 954862087049461892)) (node (lf 1466523) (lf 7084333437505344225310) (lf 1466523) (lf 1466523)) (node (lf 9224371956932425629850) (lf 1107970729880502284) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852675792889672658419804) (lf 8781713103371979554824) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 855771350710796430) (lf 918839882200670272) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1663171) (lf 112161729380396) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 1071941933532561430) (lf 1925315) (lf 1925315)) (node (lf 3293449) (lf 747675608032788494) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 7305739397988488773654) (lf 4764852231)) (node (lf 130304812884109) (lf 1144001176435408926) (lf 130304812884109) (lf 130304812884109)) (node (lf 14966907023) (lf 8265105220901695832128) (lf 14966907023) (lf 14966907023)) (node (lf 132507057873069) (lf 140754333728836) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 96216999387275) (lf 131951059927107) (lf 8781695104366632828964) (lf 96216999387275)) (node (lf 65424767508531) (lf 8855148809891132719132) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804250415303) (lf 698140414741495816) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577896691) (lf 6789077433839769534472) (lf 16577896691) (lf 16577896691))) (node (node (lf 819742003734659206) (lf 864785690951942188) (lf 1071984262045827140) (lf 819742003734659206)) (node (lf 12953559213) (lf 7527136360068471586846) (lf 12953559213) (lf 12953559213)) (node (lf 16980353237) (lf 972862741193359374) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711704186634616894) (lf 6789140486433576091660) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 319523) (lf 918844288233209928) (lf 319523) (lf 319523)) (node (lf 14430052551) (lf 8265006131814288850990) (lf 14430052551) (lf 14430052551)) (node (lf 15906709733) (lf 1130531060825522212) (lf 15906709733) (lf 15906709733)) (node (lf 3359007) (lf 9445705821332718682126) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1188989884648439812) (lf 3162479) (lf 9076689879462610255894) (lf 1188989884648439812)) (node (lf 131404458746023) (lf 1008901983707070510) (lf 131404458746023) (lf 131404458746023)) (node (lf 184725470445644) (lf 112163608428616) (lf 184725470445644) (lf 184725470445644)) (node (lf 9298240007368015970476) (lf 1130531064315183192) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 79724190736521) (lf 878297595318222876) (lf 7969885243834116915238) (lf 79724190736521)) (node (lf 105015642742935) (lf 7822284264148849655836) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401673) (lf 1130531058946473992) (lf 5973401673) (lf 5973401673)) (node (lf 139104664461493) (lf 9445480638052814864392) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 172041) (lf 864786796906020910) (lf 8707908146763358076998) (lf 172041)) (node (lf 8523341871) (lf 8855401012569777553438) (lf 8523341871) (lf 8523341871)) (node (lf 17114587351) (lf 747682760227078164) (lf 17114587351) (lf 17114587351)) (node (lf 70927023611969) (lf 8560181039900245147660) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 15369281669) (lf 13691805772) (lf 15369281669) (lf 15369281669)) (node (lf 4899528713) (lf 7822284277342989189172) (lf 4899528713) (lf 4899528713)) (node (lf 7986798631) (lf 1130522264866586662) (lf 7986798631) (lf 7986798631)) (node (lf 3244337) (lf 9445471637450629873684) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 90117) (lf 3408183) (lf 828743699860488212) (lf 90117)) (node (lf 10846928735012479320070) (lf 14228414548) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7047028805) (lf 9371810779537410097204) (lf 7047028805) (lf 7047028805)) (node (lf 15638257831) (lf 1071947981182058534) (lf 15638257831) (lf 15638257831))) (node (node (lf 110510650499205) (lf 3178869) (lf 9445705825730765193238) (lf 110510650499205)) (node (lf 1071961176664260750) (lf 1080962876280012852) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309199059) (lf 117661166649416) (lf 16309199059) (lf 16309199059)) (node (lf 13503521126143666995246) (lf 1130537661385048152) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9731948680) (lf 878307490923020316) (lf 8560262118987189125158) (lf 9731948680)) (node (lf 9076653869361651925142) (lf 9371810766343270563868) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509781) (lf 1098963530357309448) (lf 123709622509781) (lf 123709622509781)) (node (lf 1103514964915290292) (lf 8707691939896383438856) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 5973155861) (lf 1008901984982138926) (lf 9076861042636729712710) (lf 5973155861)) (node (lf 17114341567) (lf 131951999451166) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 137998641954836) (lf 1843297) (lf 1843297)) (node (lf 141304359002353) (lf 8707908114877520871436) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1335443) (lf 3211591) (lf 8560262109091584475156) (lf 1335443)) (node (lf 15637733513) (lf 1135039058432458864) (lf 15637733513) (lf 15637733513)) (node (lf 127556839325832) (lf 105565330604086) (lf 127556839325832) (lf 127556839325832)) (node (lf 15638257865) (lf 1062950677531951160) (lf 15638257865) (lf 15638257865))) (node (node (lf 86321394720907) (lf 3359103) (lf 747687702660694052) (lf 86321394720907)) (node (lf 8929043885775664726162) (lf 963880281084444744) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307530389) (lf 117661971955796) (lf 119311307530389) (lf 119311307530389)) (node (lf 16040911023) (lf 1153059509154873452) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980840616371454885892) (lf 1144003926019784732) (lf 9076689898154307928120) (lf 83418980840616371454885892)) (node (lf 94905178124558540946620442) (lf 9298239962830412316700) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056413) (lf 891789696731144204) (lf 2056413) (lf 2056413)) (node (lf 1144050110474928310) (lf 9002902895471056437256) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 103914386137229) (lf 864791194952532022) (lf 9076897092324469669996) (lf 103914386137229)) (node (lf 1153027620231151800) (lf 7527136367765052981292) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106994141370981130044981282) (lf 1130494776001740822) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 6125057700878335901710) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3473749) (lf 7305649325995941199894) (lf 10000375941)) (node (lf 11745452171) (lf 1008892088102420508) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629901) (lf 109964048269376) (lf 130306960629901) (lf 130306960629901)) (node (lf 68726792478797) (lf 127553751547972) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 6346382602072256233604) (lf 105562780491840) (lf 1071946878650187812) (lf 6346382602072256233604)) (node (lf 134702591025317) (lf 1135039057157390448) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151174) (lf 139654083887216) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1056881) (lf 6051198663690790535176) (lf 1056881) (lf 1056881))) (node (node (lf 5838725143) (lf 10940039198) (lf 1071965570347876420) (lf 5838725143)) (node (lf 9224227824150015983770) (lf 7527082316872943042590) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820749) (lf 1130485979371716622) (lf 6241820749) (lf 6241820749)) (node (lf 141304224719069) (lf 9445840926023005159432) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 253981) (lf 1008913531800387648) (lf 253981) (lf 253981)) (node (lf 97926090784102505085681668) (lf 131952938975276) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 747687708499165220) (lf 1876069) (lf 1876069)) (node (lf 3211535) (lf 891790796243107854) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 9076626829067826954262) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 900814493138354220) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130855441318030) (lf 123158187999296) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507057823917) (lf 1062958374113345606) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96217938927759) (lf 138548129792035) (lf 828753595465138214) (lf 96217938927759)) (node (lf 93694038668630720082395158) (lf 94568469331996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571270) (lf 1130494775062216712) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9224480056519836713138) (lf 8781325793804024987656) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7896026205551422750854) (lf 900827139401121836) (lf 1099008059235991620) (lf 7896026205551422750854)) (node (lf 16980091061) (lf 9371810767442782191646) (lf 16980091061) (lf 16980091061)) (node (lf 9298167940976408625308) (lf 1130533258372415502) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304358887615) (lf 9002749775282748817420) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1351717) (lf 13422362691) (lf 1351717) (lf 1351717)) (node (lf 15503909063) (lf 112161863598126) (lf 15503909063) (lf 15503909063)) (node (lf 16443547813) (lf 1098968479434702884) (lf 16443547813) (lf 16443547813)) (node (lf 3260709) (lf 8559964871516177481748) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 9445561709443177447444) (lf 1106053)) (node (lf 12282355879) (lf 14362001475) (lf 12282355879) (lf 12282355879)) (node (lf 57729259970569) (lf 8855355988668131672116) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 1107976778201088038) (lf 16577781959) (lf 16577781959))) (node (node (lf 1138699) (lf 3252619) (lf 9076843001849941131286) (lf 1138699)) (node (lf 7583834159) (lf 918834389206007862) (lf 7583834159) (lf 7583834159)) (node (lf 16309182611) (lf 138551887888456) (lf 16309182611) (lf 16309182611)) (node (lf 16175194347) (lf 1130533264412213352) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013707411) (lf 954852741669879836) (lf 9076897053841562697766) (lf 12013707411)) (node (lf 1515577) (lf 8265060165114212745244) (lf 1515577) (lf 1515577)) (node (lf 1008925627905638600) (lf 1153006725885853704) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 69826975260759) (lf 891787497708224520) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5973155849) (lf 11677491246) (lf 8707908156658962727000) (lf 5973155849)) (node (lf 12819226783) (lf 7379481350381815316524) (lf 12819226783) (lf 12819226783)) (node (lf 141302345490649) (lf 1044920335634071572) (lf 141302345490649) (lf 141302345490649)) (node (lf 141304358904001) (lf 9445795892225754628108) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 872488965) (lf 3424585) (lf 8781695095570539806740) (lf 872488965)) (node (lf 15637880969) (lf 16912449603) (lf 15637880969) (lf 15637880969)) (node (lf 1679563) (lf 7896125297933001785398) (lf 1679563) (lf 1679563)) (node (lf 16175145161) (lf 1130537659237564472) (lf 16175145161) (lf 16175145161))) (node (node (lf 112710479093899) (lf 3506559) (lf 8781397866791225835556) (lf 112710479093899)) (node (lf 64325255864341) (lf 954875280852942924) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269854716114) (lf 138552693194836) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 7584211053) (lf 1130538762373087342) (lf 7584211053) (lf 7584211053))) (node (node (lf 99516339626117) (lf 810737553727979550) (lf 9445705844422462865464) (lf 99516339626117)) (node (lf 1548443) (lf 6641602572536254922782) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 1044920335097200652) (lf 2056415) (lf 2056415)) (node (lf 1040507) (lf 8707836055084459556872) (lf 1040507) (lf 1040507))) (node (node (lf 990895282651873428) (lf 918834384642531382) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 140750441906360) (lf 7527172396562072010796) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876163) (lf 891797948437413910) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 7969732108252646506510) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3490135) (lf 9445471638550141501462) (lf 1105927)) (node (lf 3020201997) (lf 819742003264143390) (lf 3020201997) (lf 3020201997)) (node (lf 1062970472097464460) (lf 8855355995265201438784) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727060930605) (lf 130852286480452) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7527046286980775231620) (lf 112159850332195) (lf 8707755005684329529380) (lf 7527046286980775231620)) (node (lf 6936804533563976614036) (lf 1144052853481914492) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215052822) (lf 137999849668635) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303419347177) (lf 7969660047360073564168) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 100615985488019) (lf 1134993975838007326) (lf 1044953867785797700) (lf 100615985488019)) (node (lf 4094074925) (lf 7379517371482252951582) (lf 4094074925) (lf 4094074925)) (node (lf 6241755165) (lf 1130494775464869902) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345131228) (lf 8707529812508821061644) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 794655) (lf 12886237248) (lf 794655) (lf 794655)) (node (lf 1630279) (lf 7379517380278345973806) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 90170355908644) (lf 7047258149) (lf 7047258149)) (node (lf 3277077) (lf 1071934784022282254) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134610055) (lf 3260777) (lf 1044917583901917206) (lf 10134610055)) (node (lf 3154436111) (lf 1080958478233501740) (lf 3154436111) (lf 3154436111)) (node (lf 6510190665) (lf 9298239982621621616704) (lf 6510190665) (lf 6510190665)) (node (lf 139104127590605) (lf 1098987171132375110) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671480971) (lf 139651064135806) (lf 891803990382641190) (lf 10671480971)) (node (lf 105015777091751) (lf 95667980976156) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061472918) (lf 85221278515208) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724936101522781798452) (lf 738665110243147784) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5972877333) (lf 1008913530458210348) (lf 1153055653616320580) (lf 5972877333)) (node (lf 1564735) (lf 7896125284738862252062) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 1130537656418992142) (lf 6376054815) (lf 6376054815)) (node (lf 9408965512754617893054) (lf 9445561705045130936332) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10773348927598900822020) (lf 1144024269602144328) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1646665) (lf 117659421818926) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 1153059504323035172) (lf 7986815079) (lf 7986815079)) (node (lf 3211559) (lf 6125057704176870785044) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1062930883168206868) (lf 1597573)) (node (lf 100617059360903) (lf 15033983072) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745161) (lf 116560312827956) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282160193960349040712) (lf 101165472186424) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624254603) (lf 3219847) (lf 9076861016248450646038) (lf 13624254603)) (node (lf 167133284139052) (lf 900825488254632000) (lf 167133284139052) (lf 167133284139052)) (node (lf 48933972254741) (lf 117661435084876) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192058031) (lf 1130537662458789992) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161436819) (lf 1008913529384468508) (lf 1062950674377506872) (lf 14161436819)) (node (lf 4362543157) (lf 8265096193911231774748) (lf 4362543157) (lf 4362543157)) (node (lf 123159866671304) (lf 698140415009931276) (lf 123159866671304) (lf 123159866671304)) (node (lf 140204310421687) (lf 1071931485487398920) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 253979) (lf 918833285130903604) (lf 9445831962804215513176) (lf 253979)) (node (lf 1581121) (lf 7084360466799689891884) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942040) (lf 1071941933398343700) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304224555201) (lf 8559955861018387841038) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2483134469) (lf 3178833) (lf 9076861015148939018260) (lf 2483134469)) (node (lf 1044936279761125512) (lf 17047249022) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1679437) (lf 117659958689846) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 108856349327387) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787525) (lf 86871082819614) (lf 7305739405685070168100) (lf 112709673787525)) (node (lf 101716973740197) (lf 1144026465202847820) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269854716052) (lf 139652339056726) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 925807) (lf 1153059509691744372) (lf 925807) (lf 925807))) (node (node (lf 810733704834072708) (lf 918821190502998046) (lf 9003074058645175894072) (lf 810733704834072708)) (node (lf 1564827) (lf 94568603549726) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 1071941932861472780) (lf 1728667) (lf 1728667)) (node (lf 2056427) (lf 9003056017858387312648) (lf 2056427) (lf 2056427))) (node (node (lf 2080563215) (lf 13087719478) (lf 2080563215) (lf 2080563215)) (node (lf 614467) (lf 9371846803936382615596) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 1130531059885998102) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 9076536752677232869390) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 9076545764274534137878) (lf 4764803079)) (node (lf 130303739125901) (lf 1080950781652107294) (lf 130303739125901) (lf 130303739125901)) (node (lf 13624729743) (lf 8855392024062220468288) (lf 13624729743) (lf 13624729743)) (node (lf 110016382146554406048989228) (lf 135250333057092) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1215997189164187654) (lf 123156242235488) (lf 8707836070477622345764) (lf 1215997189164187654)) (node (lf 9002857884217955877012) (lf 7526983236581629083676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748119) (lf 1130481580922486792) (lf 119311441748119) (lf 119311441748119)) (node (lf 140753663525096) (lf 9002677715489687502856) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 118208171532423) (lf 878297596391964716) (lf 1108004263508508740) (lf 118208171532423)) (node (lf 8389107757) (lf 8855256897381701435422) (lf 8389107757) (lf 8389107757)) (node (lf 16980386013) (lf 137998239301646) (lf 16980386013) (lf 16980386013)) (node (lf 9335178535360133824700) (lf 7305586270103599759372) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6510092317) (lf 1144019866924638272) (lf 6510092317) (lf 6510092317)) (node (lf 12027736542807803314182) (lf 9371765740242601426990) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564549) (lf 972867689868099620) (lf 7852564549) (lf 7852564549)) (node (lf 3440925) (lf 8707754993589701623822) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 1153003976569421846) (lf 13355901063)) (node (lf 96218744414351) (lf 864786795630952494) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513271053890715720) (lf 9372081002112122585152) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 9298240007368016167116) (lf 1153030366660919366) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11745222791) (lf 774708756574732316) (lf 1098969576328691750) (lf 11745222791)) (node (lf 135802102669479) (lf 100066027552796) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603593) (lf 972862740790706184) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104664576181) (lf 747672309497905160) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3825393673) (lf 11544059948) (lf 8781623065464292442182) (lf 3825393673)) (node (lf 4228309039) (lf 8855392005370522796062) (lf 4228309039) (lf 4228309039)) (node (lf 17114603743) (lf 698140415546802196) (lf 17114603743) (lf 17114603743)) (node (lf 70927023841345) (lf 1062926485121695756) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15369347237) (lf 1080976071694614604) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 139649654702126) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927751) (lf 891803996086911014) (lf 7449927751) (lf 7449927751)) (node (lf 3326247) (lf 8560027921910960783380) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 8560181044298291658772) (lf 1597575)) (node (lf 11208532105) (lf 1144037459110920259) (lf 11208532105) (lf 11208532105)) (node (lf 128106595147913) (lf 9298239976024551850036) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621357445551800392) (lf 972878684984377400) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 1155085) (lf 3441021) (lf 9445804904922567524374) (lf 1155085)) (node (lf 16308936883) (lf 1080969473349779520) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632852) (lf 131955086458956) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203773485231) (lf 1130534364192292972) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3557007381) (lf 13087506460) (lf 7969885253729721565240) (lf 3557007381)) (node (lf 12953526455) (lf 8855446047466539712540) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608356753915930) (lf 828747552983023628) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050111280365782) (lf 7969885227341442498568) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1269899) (lf 1080962874132160564) (lf 9445795942803289505896) (lf 1269899)) (node (lf 8657575993) (lf 98967589650476) (lf 8657575993) (lf 8657575993)) (node (lf 843877) (lf 1153059503249293332) (lf 843877) (lf 843877)) (node (lf 1157564759124213952) (lf 6789077437138304417806) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 4630814725) (lf 3342673) (lf 9445831925420820168724) (lf 4630814725)) (node (lf 3154485291) (lf 810733704497758236) (lf 3154485291) (lf 3154485291)) (node (lf 5167947789) (lf 131953610063926) (lf 5167947789) (lf 5167947789)) (node (lf 16040943787) (lf 118757658394692) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293049477) (lf 95668451541038) (lf 891802890871013412) (lf 95118293049477)) (node (lf 134702322573461) (lf 1080981567977685078) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254295) (lf 138553498501216) (lf 65426915254295) (lf 65426915254295)) (node (lf 8657969261) (lf 9445363544462503018504) (lf 8657969261) (lf 8657969261))) (node (node (lf 7822230220957683957892) (lf 1008895937332641822) (lf 9445831945212029468728) (lf 7822230220957683957892)) (node (lf 2056371) (lf 7527055295275178770462) (lf 2056371) (lf 2056371)) (node (lf 1810525) (lf 1130538755796418572) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 9003074032256896827400) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 999886538786652302) (lf 918841539252813888) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1728707) (lf 117659287601196) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 1130534358420930582) (lf 1925283) (lf 1925283)) (node (lf 3326217) (lf 9076545759876487626766) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617434119) (lf 3514795) (lf 7969822184643240591382) (lf 2617434119)) (node (lf 846771849111306380) (lf 783720902826508332) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040648847) (lf 8855401031261475225664) (lf 16040648847) (lf 16040648847)) (node (lf 139104127639757) (lf 972886381565771846) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9731956875) (lf 131954482741360) (lf 9076843009546522525732) (lf 9731956875)) (node (lf 31339772698647) (lf 86871887822876) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 1130485978969063432) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662547) (lf 675614715459846152) (lf 16443662547) (lf 16443662547))) (node (node (lf 963857191810515078) (lf 878307491996762156) (lf 1099005860212703300) (lf 963857191810515078)) (node (lf 12953559197) (lf 7896071241543333707806) (lf 12953559197) (lf 12953559197)) (node (lf 14832803997) (lf 1130522263255973902) (lf 14832803997) (lf 14832803997)) (node (lf 115457138711704186097745982) (lf 738667309266403340) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1351843) (lf 954873077803057219) (lf 1351843) (lf 1351843)) (node (lf 15503794375) (lf 105564793733166) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 1062939682415673380) (lf 16443580645) (lf 16443580645)) (node (lf 3408159) (lf 8781695092272004923406) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9731907719) (lf 3244399) (lf 9445624760937472376854) (lf 9731907719)) (node (lf 131403384938639) (lf 1080959577745129518) (lf 131403384938639) (lf 131403384938639)) (node (lf 184725470445640) (lf 9298077857433082495048) (lf 184725470445640) (lf 184725470445640)) (node (lf 9298226494919463764140) (lf 1062968269717995608) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 79724123619464) (lf 810737553593761820) (lf 8560181054193896308774) (lf 79724123619464)) (node (lf 135802505322647) (lf 7896071240443822080028) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510288981) (lf 1062934733338279944) (lf 6510288981) (lf 6510288981)) (node (lf 139104664330421) (lf 828737102790721544) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 466965) (lf 900815593925050414) (lf 9003056051943247773766) (lf 466965)) (node (lf 8523341855) (lf 117658348077086) (lf 8523341855) (lf 8523341855)) (node (lf 14967038111) (lf 1130494775867523092) (lf 14967038111) (lf 14967038111)) (node (lf 70926889525345) (lf 8707754992490189996044) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 99517413499013) (lf 1135019267223158860) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745223) (lf 8265006135112823734324) (lf 57730333745223) (lf 57730333745223)) (node (lf 6912794663) (lf 1044926383417786406) (lf 6912794663) (lf 6912794663)) (node (lf 3375413) (lf 747678906567671828) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 7969822183543728963604) (lf 90119)) (node (lf 10847144912193109418018) (lf 14227767363) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4899512329) (lf 7527172400960118521908) (lf 4899512329) (lf 4899512329)) (node (lf 16577847527) (lf 1130534359494672422) (lf 16577847527) (lf 16577847527))) (node (node (lf 13490004101) (lf 3195253) (lf 8707908120375079010326) (lf 13490004101)) (node (lf 1071961176664227982) (lf 12080775220) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916691) (lf 123158724870216) (lf 14295916691) (lf 14295916691)) (node (lf 13503584177088541573166) (lf 1130538760896692312) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 9731932296) (lf 900809546141335580) (lf 9445705834526858215462) (lf 9731932296)) (node (lf 9076626847213796245654) (lf 7527172387765978988572) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441764553) (lf 1130537656016338952) (lf 119311441764553) (lf 119311441764553)) (node (lf 9298262528114529304756) (lf 8781478916191355863048) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 466953) (lf 1080959579020197934) (lf 9445795924111591833670) (lf 466953)) (node (lf 12819292335) (lf 9298239963929923944478) (lf 12819292335) (lf 12819292335)) (node (lf 8657838169) (lf 891797948303196180) (lf 8657838169) (lf 8657838169)) (node (lf 141304359002337) (lf 9003056020057410568204) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1597587) (lf 3227975) (lf 8707836061681529323540) (lf 1597587)) (node (lf 12416491657) (lf 1135039055815114819) (lf 12416491657) (lf 12416491657)) (node (lf 1044953874296258696) (lf 9371810780636921724982) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789388489) (lf 1130533261190987832) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 95117487743115) (lf 3383707) (lf 7305658340891777351716) (lf 95117487743115)) (node (lf 1482805) (lf 1080973871396290632) (lf 1482805) (lf 1482805)) (node (lf 134705007239381) (lf 8855446078252865290324) (lf 134705007239381) (lf 134705007239381)) (node (lf 17114718383) (lf 1099009161364930670) (lf 17114718383) (lf 17114718383))) (node (node (lf 99516339626131) (lf 774706001822973982) (lf 9445624779629170049080) (lf 99516339626131)) (node (lf 1564861) (lf 138548935098396) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 891797947766325260) (lf 1810587) (lf 1810587)) (node (lf 9372058511608756486326) (lf 9076689871766028861448) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 121506572181645) (lf 864791188510081078) (lf 9445831973799331790956) (lf 121506572181645)) (node (lf 1153027620231151800) (lf 8265006130714777223212) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892581) (lf 1130504671606538262) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 6789140487533087719438) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3490133) (lf 8560027923010472411158) (lf 11074117765)) (node (lf 15772016811) (lf 1080949682140479516) (lf 15772016811) (lf 15772016811)) (node (lf 129757137707210) (lf 7822338327135587500096) (lf 129757137707210) (lf 129757137707210)) (node (lf 68726792478765) (lf 138004279394372) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7526974222789667537028) (lf 107215269789760) (lf 1153011673150816292) (lf 7526974222789667537028)) (node (lf 134702591025301) (lf 1144046256412147824) (lf 134702591025301) (lf 134702591025301)) (node (lf 103366625961301253300994070) (lf 9372081028500401651824) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192107241) (lf 6789068426640514777096) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5838659591) (lf 10603749406) (lf 1098987168514752580) (lf 5838659591)) (node (lf 4362575925) (lf 8855247890182446678046) (lf 4362575925) (lf 4362575925)) (node (lf 8389369941) (lf 738675560569667598) (lf 8389369941) (lf 8389369941)) (node (lf 141304224719037) (lf 9002650696090946486284) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 4362330141) (lf 1080969474624847936) (lf 4362330141) (lf 4362330141)) (node (lf 97926681079912863791333380) (lf 138550008840236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 1130494776941264932) (lf 7315726437) (lf 7315726437)) (node (lf 3244303) (lf 972855590743736334) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134560903) (lf 3178857) (lf 9445561710542689075222) (lf 10134560903)) (node (lf 1062952877763625100) (lf 918828891647868972) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130856783528078) (lf 9298167925027583557696) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104396091597) (lf 1130533262130511942) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10671497359) (lf 138548129792067) (lf 8560118003799113007142) (lf 10671497359)) (node (lf 93696104730989123407855638) (lf 6715398554930970476572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 828747552714588168) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007157) (lf 9002686722688942260232) (lf 2007157) (lf 2007157))) (node (node (lf 188437) (lf 918828892922937388) (lf 1108015258624950340) (lf 188437)) (node (lf 12684992669) (lf 7896107270340352737310) (lf 12684992669) (lf 12684992669)) (node (lf 6510338135) (lf 1071941932995690510) (lf 6510338135) (lf 6510338135)) (node (lf 9445881521099734106334) (lf 9002758782482003574796) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10773132750418740527108) (lf 13423370312) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14430036103) (lf 8855392014166615818286) (lf 14430036103) (lf 14430036103)) (node (lf 1099008067021611172) (lf 1130537657895387172) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3309861) (lf 8707538824106122330132) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 891794094777991188) (lf 1138821)) (node (lf 11745419399) (lf 1080987063388209219) (lf 11745419399) (lf 11745419399)) (node (lf 7047159881) (lf 112162266251316) (lf 7047159881) (lf 7047159881)) (node (lf 16577781927) (lf 1130538757541249062) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 3277175) (lf 9445777883324803252246) (lf 1006739467)) (node (lf 7583834157) (lf 1080963975791640630) (lf 7583834157) (lf 7583834157)) (node (lf 8929188018558074372242) (lf 139651399532616) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192090799) (lf 1071984265065775208) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161191059) (lf 963856087936163868) (lf 891813885987291192) (lf 14161191059)) (node (lf 35737953558581) (lf 8855355975473992138780) (lf 35737953558581) (lf 35737953558581)) (node (lf 123159866687700) (lf 1153059502443986952) (lf 123159866687700) (lf 123159866687700)) (node (lf 69826975031351) (lf 972852292208853000) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10330573028832359645192) (lf 864790088998453300) (lf 9003056061838852423768) (lf 10330573028832359645192)) (node (lf 17114325167) (lf 7822203208151649861676) (lf 17114325167) (lf 17114325167)) (node (lf 141302345474265) (lf 1130531059751780372) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304358772929) (lf 9445831921022773657612) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1409359877) (lf 3391821) (lf 9003056024455457079316) (lf 1409359877)) (node (lf 101166211170440) (lf 16913031292) (lf 101166211170440) (lf 101166211170440)) (node (lf 13758980235) (lf 112162400469046) (lf 13758980235) (lf 13758980235)) (node (lf 1080992019110461640) (lf 1107986671322202139) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112711552835723) (lf 3539327) (lf 9076545771971115532324) (lf 112711552835723)) (node (lf 64324987297813) (lf 1080976070419546188) (lf 64324987297813) (lf 64324987297813)) (node (lf 990910679573217428) (lf 123159664394326) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7584211053) (lf 1153059509289091182) (lf 7584211053) (lf 7584211053))) (node (node (lf 117108525670533) (lf 864780749256523806) (lf 9003056044246666379320) (lf 117108525670533)) (node (lf 2056381) (lf 7084324430306089467934) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 1130531059214909452) (lf 1826971) (lf 1826971)) (node (lf 2072827) (lf 8781623031379431981064) (lf 2072827) (lf 2072827))) (node (node (lf 990895282651873420) (lf 1080971125167358006) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1597507) (lf 8855337969871575646252) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 1130512368188047382) (lf 1876131) (lf 1876131)) (node (lf 3449251) (lf 8560027918612425900046) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006706695) (lf 3539287) (lf 747680006079299606) (lf 1006706695)) (node (lf 7315234853) (lf 864777999537930270) (lf 7315234853) (lf 7315234853)) (node (lf 1062970472097464460) (lf 112163071557696) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129722466349) (lf 138004682096708) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7527046286980976582788) (lf 112159850332227) (lf 8781541981979301953572) (lf 7527046286980976582788)) (node (lf 9002857885867424759972) (lf 6420178592157042720796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 698134917183275016) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507124990184) (lf 8559955857719852957704) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 118208171532435) (lf 1144003926154002462) (lf 1062968266563715140) (lf 118208171532435)) (node (lf 4094074909) (lf 7527091324072197799966) (lf 4094074909) (lf 4094074909)) (node (lf 8389369885) (lf 828747553117241358) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345131196) (lf 9002677717688710758412) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6510092319) (lf 12885450816) (lf 6510092319) (lf 6510092319)) (node (lf 56630687899719) (lf 7896026214343152943150) (lf 56630687899719) (lf 56630687899719)) (node (lf 7852630117) (lf 137999715696676) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 1098956382189158414) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 1062931982679834646) (lf 11208351879)) (node (lf 7449468967) (lf 11543904300) (lf 7449468967) (lf 7449468967)) (node (lf 7583932489) (lf 9372026958916594040896) (lf 7583932489) (lf 7583932489)) (node (lf 139104127590573) (lf 1130537660177088582) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745222795) (lf 734173611149213724) (lf 972868784883269670) (lf 11745222795)) (node (lf 105015777091735) (lf 7527082315773431414812) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 137997836648456) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724904574675183108148) (lf 7305649318299359805448) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 188425) (lf 1080958479508570156) (lf 1153056753127964740) (lf 188425)) (node (lf 4362592311) (lf 8855355976573503766558) (lf 4362592311) (lf 4362592311)) (node (lf 8523603999) (lf 1107970730014720014) (lf 8523603999) (lf 8523603999)) (node (lf 2105473) (lf 891789696731480076) (lf 2105473) (lf 2105473))) (node (node (lf 88255274414894044026257412) (lf 954875276826345539) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4899528773) (lf 123156980039726) (lf 4899528773) (lf 4899528773)) (node (lf 7047274567) (lf 1130504672680280102) (lf 7047274567) (lf 7047274567)) (node (lf 3227943) (lf 6789140490831622602772) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1071938082557165588) (lf 1138823)) (node (lf 127005875364007) (lf 1135030262339436640) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135754527523827993837576) (lf 117659824472116) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1621357445551800420) (lf 138001057873976) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 11476787339) (lf 3375485) (lf 9445795897723312766998) (lf 11476787339)) (node (lf 3691421747) (lf 918839886764146752) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 8855446073854818779212) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114734831) (lf 1130538761970434152) (lf 17114734831) (lf 17114734831))) (node (node (lf 7748434236364146507923) (lf 1080953531236483100) (lf 1071957873766465592) (lf 7748434236364146507923)) (node (lf 1405158271937331252) (lf 8855392004271011168284) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 761939) (lf 738675560435449868) (lf 761939) (lf 761939)) (node (lf 140204310323415) (lf 1098953083654275080) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1286299) (lf 954862087988478004) (lf 9445840970003470270552) (lf 1286299)) (node (lf 4362575929) (lf 7379508371979579588652) (lf 4362575929) (lf 4362575929)) (node (lf 140752589668572) (lf 1130534358286712852) (lf 140752589668572) (lf 140752589668572)) (node (lf 141303419248833) (lf 9002677718788222386190) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4630618117) (lf 3211601) (lf 9445795896623801139220) (lf 4630618117)) (node (lf 127555698213000) (lf 711654512695427100) (lf 127555698213000) (lf 127555698213000)) (node (lf 5167996997) (lf 9371909859828724056118) (lf 5167996997) (lf 5167996997)) (node (lf 15906726091) (lf 108862053597252) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293082253) (lf 107212988088350) (lf 7969822192339821985828) (lf 95118293082253)) (node (lf 101716973740181) (lf 1080980468466057300) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 131956428636256) (lf 1761367) (lf 1761367)) (node (lf 7584194665) (lf 1153059509825962102) (lf 7584194665) (lf 7584194665))) (node (node (lf 954848892909928580) (lf 918841536971112478) (lf 9076861034940148318264) (lf 954848892909928580)) (node (lf 2056383) (lf 9297933719155262193694) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 1130534357749841932) (lf 2056395) (lf 2056395)) (node (lf 2072701) (lf 9076842994153359736840) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572064459407374) (lf 900825483422752832) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 680003) (lf 8265060173910305767468) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1062934734277804054) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 9445471634152094990350) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543626759) (lf 3440987) (lf 9445480645749396258838) (lf 1543626759)) (node (lf 103915460010125) (lf 10604380190) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040681615) (lf 116561118134336) (lf 16040681615) (lf 16040681615)) (node (lf 139104396091627) (lf 138005219033156) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1215997190170861574) (lf 123154966773827) (lf 8781623046772594769956) (lf 1215997190170861574)) (node (lf 9002857885867424645268) (lf 7895918118056491204636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881991) (lf 698139315229851656) (lf 122610110881991) (lf 122610110881991)) (node (lf 1990771) (lf 9445399573259522048008) (lf 1990771) (lf 1990771))) (node (node (lf 118209782210711) (lf 810742501865848876) (lf 1153040260453302340) (lf 118209782210711)) (node (lf 8389107741) (lf 100066161770526) (lf 8389107741) (lf 8389107741)) (node (lf 15101304989) (lf 891797947900542990) (lf 15101304989) (lf 15101304989)) (node (lf 2089087) (lf 9076473701182937939980) (lf 2089087) (lf 2089087))) (node (node (lf 794689) (lf 1144021520621748288) (lf 794689) (lf 794689)) (node (lf 98531217821732469624815622) (lf 7379562416274619760686) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 1130522264732368932) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 9445624756539425865742) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3309933) (lf 8560181045397803286550) (lf 13356032135)) (node (lf 131403384971407) (lf 918829991159496750) (lf 131403384971407) (lf 131403384971407)) (node (lf 184724396539976) (lf 7822338331533634011208) (lf 184724396539976) (lf 184724396539976)) (node (lf 9298240007368016167084) (lf 1153059506604736582) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11745353871) (lf 878296495806578716) (lf 1107976775717650470) (lf 11745353871)) (node (lf 135802102669463) (lf 7379562406379015110684) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401685) (lf 1130522262853320712) (lf 5973401685) (lf 5973401685)) (node (lf 134706483601589) (lf 7305658325498614562824) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5972877321) (lf 11543273516) (lf 9002983994349209714758) (lf 5972877321)) (node (lf 4228309023) (lf 116558836432926) (lf 4228309023) (lf 4228309023)) (node (lf 15101321375) (lf 738675560972320788) (lf 15101321375) (lf 15101321375)) (node (lf 70927023743073) (lf 1098955282677530636) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 12148056197) (lf 1080976073842098252) (lf 12148056197) (lf 12148056197)) (node (lf 5973286983) (lf 100067638165556) (lf 5973286983) (lf 5973286983)) (node (lf 7449927719) (lf 1130512369261789222) (lf 7449927719) (lf 7449927719)) (node (lf 3178801) (lf 8707601874500905631764) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 8707754996888236507156) (lf 1204363)) (node (lf 15637733541) (lf 16107462768) (lf 15637733541) (lf 15637733541)) (node (lf 128107668906121) (lf 138550545711156) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621357445551784008) (lf 1130522266074546232) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 24740957888523) (lf 3473789) (lf 9076897045045469675542) (lf 24740957888523)) (node (lf 12282388627) (lf 12886081600) (lf 12282388627) (lf 12282388627)) (node (lf 102762974708232082422267924) (lf 9298239989218691383372) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16040943791) (lf 1130537662727225452) (lf 16040943791) (lf 16040943791))) (node (node (lf 5704491029) (lf 1134996726765027356) (lf 8560181064089500958776) (lf 5704491029)) (node (lf 12953526453) (lf 123155772080156) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 1130504670935449612) (lf 1827037) (lf 1827037)) (node (lf 1144050111280365750) (lf 8560181037701221892104) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1286173) (lf 12080930868) (lf 9445831971600308535400) (lf 1286173)) (node (lf 141300197744825) (lf 9297969755648862617644) (lf 141300197744825) (lf 141300197744825)) (node (lf 876645) (lf 738675561106538518) (lf 876645) (lf 876645)) (node (lf 9482770506746634698944) (lf 8781325797102559870990) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 9463472261) (lf 3375445) (lf 6125057705276382412822) (lf 9463472261)) (node (lf 11745468587) (lf 900805697045331996) (lf 11745468587) (lf 11745468587)) (node (lf 7315496973) (lf 9372026953419035902006) (lf 7315496973) (lf 7315496973)) (node (lf 15772246187) (lf 118755510911044) (lf 15772246187) (lf 15772246187))) (node (node (lf 112710479093893) (lf 107214061830190) (lf 972867685371641892) (lf 112710479093893)) (node (lf 103916265447589) (lf 14362476630) (lf 103916265447589) (lf 103916265447589)) (node (lf 47834326425623) (lf 139653010145376) (lf 47834326425623) (lf 47834326425623)) (node (lf 925805) (lf 8707502788712033533960) (lf 925805) (lf 925805))) (node (node (lf 954862087519248516) (lf 1008893184392585246) (lf 972886377069330500) (lf 954862087519248516)) (node (lf 1400987) (lf 8264925058224903012382) (lf 1400987) (lf 1400987)) (node (lf 6510321749) (lf 1153059502712422412) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792889672121417788) (lf 9076861008551869251592) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 999903581552459926) (lf 954868679756505152) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 46734412161093) (lf 8855446056262632734764) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 1130537656955863062) (lf 1990851) (lf 1990851)) (node (lf 3195149) (lf 828740401325604878) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764917767) (lf 3162467) (lf 8707691947592964833302) (lf 4764917767)) (node (lf 1062952877763674276) (lf 810742500590780460) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040845455) (lf 117660629778496) (lf 16040845455) (lf 16040845455)) (node (lf 139104127639725) (lf 1130522267014070342) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 87420906365063) (lf 1335440) (lf 9445777891021384646692) (lf 87420906365063)) (node (lf 65424767508519) (lf 9297870667660967264284) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415255) (lf 738675560167014408) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443662515) (lf 7305586267904576503816) (lf 16443662515) (lf 16443662515))) (node (node (lf 963870386419851410) (lf 900814488306286627) (lf 1108013059601662020) (lf 963870386419851410)) (node (lf 16980123837) (lf 8265006123018195828766) (lf 16980123837) (lf 16980123837)) (node (lf 16980353229) (lf 1044920335231418382) (lf 16980353229) (lf 16980353229)) (node (lf 115457101795695841518534718) (lf 7305649320498383061004) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1368227) (lf 963880284506996808) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 9371810776238875213870) (lf 13490512007) (lf 13490512007)) (node (lf 15638241445) (lf 1130533259848810532) (lf 15638241445) (lf 15638241445)) (node (lf 3178789) (lf 9076861011850404134926) (lf 3178789) (lf 3178789)))) (node (node (node (lf 110510650499207) (lf 3285391) (lf 8560262110191096102934) (lf 110510650499207)) (node (lf 855780147877691534) (lf 11678122030) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1513271053890715720) (lf 8855392028460266979400) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 9298240007367613317292) (lf 1130533263338471512) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 79724123619464) (lf 819740898585133084) (lf 8707755006783841157158) (lf 79724123619464)) (node (lf 135801968320663) (lf 8265006121918684200988) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385289) (lf 1130533257969762312) (lf 5973385289) (lf 5973385289)) (node (lf 1135041812513980628) (lf 7305739390291907379208) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 729109) (lf 900827139535339566) (lf 9076843028238220197958) (lf 729109)) (node (lf 12953575607) (lf 8855446048566051340318) (lf 12953575607) (lf 12953575607)) (node (lf 2089183) (lf 828747553519894548) (lf 2089183) (lf 2089183)) (node (lf 70926889525313) (lf 9002902897670079692812) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 8412526040113556504708) (lf 1135019264605519939) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964745) (lf 8855301945472603127860) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040927463) (lf 1130531060959739942) (lf 16040927463) (lf 16040927463)) (node (lf 3424565) (lf 8560036929110215540756) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 548871) (lf 3277113) (lf 8707691946493453205524) (lf 548871)) (node (lf 10847144907794593103878) (lf 14228676692) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745221) (lf 109963242962996) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911047) (lf 1098969578946330662) (lf 16040911047) (lf 16040911047))) (node (node (lf 13490069641) (lf 3277173) (lf 8781695096670051434518) (lf 13490069641)) (node (lf 4362461229) (lf 1144013271063314484) (lf 4362461229) (lf 4362461229)) (node (lf 16309215443) (lf 131954818023496) (lf 16309215443) (lf 16309215443)) (node (lf 13503584177088541540398) (lf 1153059507812696152) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1204243) (lf 918820090991370268) (lf 8781713119864653971494) (lf 1204243)) (node (lf 9076653869361651826838) (lf 109961632350236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509769) (lf 1107970729612066824) (lf 123709622509769) (lf 123709622509769)) (node (lf 1135041811574325428) (lf 9002839845076273135624) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 729097) (lf 1080971124630487086) (lf 9445804931310846591046) (lf 729097)) (node (lf 12819292319) (lf 138549069316126) (lf 12819292319) (lf 12819292319)) (node (lf 794713) (lf 1130512368053829652) (lf 794713) (lf 794713)) (node (lf 141304359002305) (lf 9003074034455920082956) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 9002983966861419020308) (lf 7158066364012550996100)) (node (lf 15637880997) (lf 1144046255204073539) (lf 15637880997) (lf 15637880997)) (node (lf 127557845983368) (lf 7896107283534492270646) (lf 127557845983368) (lf 127557845983368)) (node (lf 16175145189) (lf 1071957876786708536) (lf 16175145189) (lf 16175145189))) (node (node (lf 112709673787531) (lf 3408255) (lf 7969741127546529169444) (lf 112709673787531)) (node (lf 31339638464533) (lf 13422952520) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510599237781) (lf 123159530176596) (lf 121510599237781) (lf 121510599237781)) (node (lf 9372026984762366017710) (lf 1130537662861443182) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117108525670547) (lf 878296495940796446) (lf 8560262128882793775160) (lf 117108525670547)) (node (lf 1548467) (lf 139648446742556) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 1130512367516958732) (lf 1827027) (lf 1827027)) (node (lf 2056315) (lf 9445624753240890982408) (lf 2056315) (lf 2056315))) (node (node (lf 846763051944411276) (lf 878307492667850806) (lf 9076897093423981297774) (lf 846763051944411276)) (node (lf 140750441922748) (lf 8855301941074556616748) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925349) (lf 85222218039318) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 738668408778031118) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 8781388851895389683734) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 10470162460) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120960038027404) (lf 7896125303430559924288) (lf 120960038027404) (lf 120960038027404)) (node (lf 59930564993069) (lf 129752774836292) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7527046280383705464964) (lf 109960827043907) (lf 7969885242734605287460) (lf 7527046280383705464964)) (node (lf 103915996881045) (lf 16912613500) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151126) (lf 139654889193596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419363565) (lf 666607516205088776) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5838921751) (lf 13087522846) (lf 1107994367903711300) (lf 5838921751)) (node (lf 4362575917) (lf 98966650126366) (lf 4362575917) (lf 4362575917)) (node (lf 6241820701) (lf 1130493675953225742) (lf 6241820701) (lf 6241820701)) (node (lf 141304224653533) (lf 666609715228344332) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6509813789) (lf 1080969471201927232) (lf 6509813789) (lf 6509813789)) (node (lf 97926681115941660810297348) (lf 98967723868206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 828752501791981604) (lf 7852597349) (lf 7852597349)) (node (lf 3293455) (lf 1044913185855406094) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 891795194289618966) (lf 11208302727)) (node (lf 1433647) (lf 954857688666898476) (lf 1433647) (lf 1433647)) (node (lf 130856783495310) (lf 9371954901322555981888) (lf 130856783495310) (lf 130856783495310)) (node (lf 139104396091565) (lf 1071965573368102982) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11745239183) (lf 138551552508028) (lf 9002839861568947552294) (lf 11745239183)) (node (lf 101717107957927) (lf 7822203199355556839452) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 1130504670667014152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329415253) (lf 9076473698983914684424) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1543675913) (lf 918841537910636588) (lf 1153051255569743940) (lf 1543675913)) (node (lf 16980091053) (lf 109961766567966) (lf 16980091053) (lf 16980091053)) (node (lf 8523620447) (lf 1130534357884059662) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099733975230) (lf 828739301813977100) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10773348927599370608674) (lf 1135017065582231619) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15503777927) (lf 116559910174766) (lf 15503777927) (lf 15503777927)) (node (lf 1892455) (lf 1107975678689460260) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 9002686729286012026900) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 972858889278619668) (lf 1204357)) (node (lf 15503581351) (lf 15033720928) (lf 15503581351) (lf 15503581351)) (node (lf 5973286921) (lf 9298077846437966217268) (lf 5973286921) (lf 5973286921)) (node (lf 15503777959) (lf 1153012774474874918) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 3449251) (lf 8781713111068560949270) (lf 9597722763)) (node (lf 167133283991596) (lf 12214992950) (lf 167133283991596) (lf 167133283991596)) (node (lf 1744981) (lf 7896161338824648720460) (lf 1744981) (lf 1744981)) (node (lf 140203907735783) (lf 1130534363923857512) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013723795) (lf 1008895937198424092) (lf 972878680487919672) (lf 12013723795)) (node (lf 3825655861) (lf 112160655638556) (lf 3825655861) (lf 3825655861)) (node (lf 119311374647496) (lf 698136016963354636) (lf 119311374647496) (lf 119311374647496)) (node (lf 13798700558169410289718) (lf 1044909887320522760) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1269787) (lf 900818892459933748) (lf 9445777919608686968920) (lf 1269787)) (node (lf 17114325151) (lf 8264925065921484406828) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214564942040) (lf 1062934734143586324) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304224686305) (lf 6051198666989325418510) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 2483101701) (lf 3440973) (lf 9445777882225291624468) (lf 2483101701)) (node (lf 127555698213028) (lf 17046986878) (lf 127555698213028) (lf 127555698213028)) (node (lf 1925323) (lf 8265105215404137693238) (lf 1925323) (lf 1925323)) (node (lf 1925227) (lf 1130538758749208632) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720901) (lf 85771571191836) (lf 9445480653445977653284) (lf 86321394720901)) (node (lf 93091568025198314593337364) (lf 13691387980) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098997070630109332) (lf 131955757547606) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7584211049) (lf 1130538762775740532) (lf 7584211049) (lf 7584211049))) (node (node (lf 117110136348821) (lf 864777994370547742) (lf 9445777902016500924472) (lf 117110136348821)) (node (lf 1564851) (lf 7527046288075924013086) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 1062934733606715404) (lf 1728715) (lf 1728715)) (node (lf 2089211) (lf 9445705818034183798792) (lf 2089211) (lf 2089211))) (node (node (lf 8117414155484147122316) (lf 12215148598) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 565315) (lf 109962706092076) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1130522263792844822) (lf 1925351) (lf 1925351)) (node (lf 3514795) (lf 8781388847497343172622) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543577607) (lf 3277145) (lf 7305658333195195957270) (lf 1543577607)) (node (lf 7315234829) (lf 900806796556959774) (lf 7315234829) (lf 7315234829)) (node (lf 129757137707148) (lf 9298077853035035983936) (lf 129757137707148) (lf 129757137707148)) (node (lf 68726792233005) (lf 134150821412932) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1171471) (lf 112163273441356) (lf 9445624768634053771300) (lf 1171471)) (node (lf 9002857885867424759956) (lf 6641539521041959993372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 1130480481410842632) (lf 119311441748167) (lf 119311441748167)) (node (lf 140753663541484) (lf 8707529810309797806088) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 118209782145171) (lf 1144001175226966046) (lf 1071975465952673860) (lf 118209782145171)) (node (lf 8389107765) (lf 7822239229252087496734) (lf 8389107765) (lf 8389107765)) (node (lf 15101305045) (lf 1130504671069667342) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513900345000124) (lf 9445399575458545303564) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 532509) (lf 13087801408) (lf 532509) (lf 532509)) (node (lf 12027736550504451858498) (lf 8855256906177794457646) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315693637) (lf 891802896575283236) (lf 7315693637) (lf 7315693637)) (node (lf 3522841) (lf 7969885230639977381902) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355835527) (lf 3342697) (lf 1098960780235669526) (lf 13355835527)) (node (lf 7449468943) (lf 1135001673762045996) (lf 7449468943) (lf 7449468943)) (node (lf 7584096333) (lf 138551351017536) (lf 7584096333) (lf 7584096333)) (node (lf 130307497500845) (lf 1107994370387132486) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96217938911367) (lf 711654507528044572) (lf 1044926379994939430) (lf 96217938911367)) (node (lf 135802505339063) (lf 8264952078723155656732) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777753) (lf 891797947497889800) (lf 1777753) (lf 1777753)) (node (lf 112434676543674628493180980) (lf 9002749773083725561864) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 466967) (lf 1080958476085649452) (lf 8560262136579375169606) (lf 466967)) (node (lf 4362592303) (lf 112160789856286) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 1130538755930636302) (lf 15101321431) (lf 15101321431)) (node (lf 70927023841393) (lf 972854491232108556) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 12148121765) (lf 1008918473160097859) (lf 12148121765) (lf 12148121765)) (node (lf 48933166964805) (lf 9298167915131978907694) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274535) (lf 91269867536422) (lf 7047274535) (lf 7047274535)) (node (lf 3260711) (lf 7305649324896429572116) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1098959680724041748) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1135030259721961539) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906183) (lf 123157382692916) (lf 128107668906183) (lf 128107668906183)) (node (lf 13282160193960349040712) (lf 891813891691561016) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624270987) (lf 3391869) (lf 9003083047152732979222) (lf 13624270987)) (node (lf 12282405043) (lf 954868683783176256) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632900) (lf 123158993305676) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203907735727) (lf 1153059508886437992) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1220629) (lf 10940022812) (lf 1098979471933341752) (lf 1220629)) (node (lf 106115288719541) (lf 116558702215196) (lf 106115288719541) (lf 106115288719541)) (node (lf 778323) (lf 1130493675819008012) (lf 778323) (lf 778323)) (node (lf 140204310323383) (lf 1107960283043233800) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1302683) (lf 1008905283517022260) (lf 8781713156148537688168) (lf 1302683)) (node (lf 532537) (lf 7527082324569524437036) (lf 532537) (lf 532537)) (node (lf 140752589668568) (lf 1130537656821645332) (lf 140752589668568) (lf 140752589668568)) (node (lf 1157564759124345056) (lf 6051207674188580175886) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 2483200005) (lf 3244369) (lf 9003083046053221351444) (lf 2483200005)) (node (lf 127555698196616) (lf 774704907478728732) (lf 127555698196616) (lf 127555698196616)) (node (lf 5167996941) (lf 123157516910646) (lf 5167996941) (lf 5167996941)) (node (lf 15906726059) (lf 138001997414468) (lf 15906726059) (lf 15906726059))) (node (node (lf 112710479126669) (lf 94568939913260) (lf 8560118002699601379364) (lf 112710479126669)) (node (lf 99517816152213) (lf 14228258900) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254343) (lf 9298240000213807661152) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584194665) (lf 6051162634893771505672) (lf 7584194665) (lf 7584194665))) (node (node (lf 954862087519248530) (lf 954849988058832926) (lf 9445795916415010439224) (lf 954862087519248530)) (node (lf 1466539) (lf 6715398556030482104350) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 1130537656284774412) (lf 1663131) (lf 1663131)) (node (lf 70926889558125) (lf 9445777875628221857800) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 105014031999119) (lf 900827140743299136) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630403) (lf 8855355984270085161004) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 1130533258909286422) (lf 1990891) (lf 1990891)) (node (lf 3227913) (lf 6789149494732342476814) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617368583) (lf 3490139) (lf 828744799372115990) (lf 2617368583)) (node (lf 130303739076749) (lf 1134993977180651550) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845511) (lf 9371900858127027437632) (lf 16040845511) (lf 16040845511)) (node (lf 132507057873101) (lf 140747891277892) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 87420906365067) (lf 131952335257712) (lf 9445705833427346587684) (lf 87420906365067)) (node (lf 1499191) (lf 8264852999531353325596) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 1130484879457419272) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986913395) (lf 6124994647185017716744) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782145159) (lf 864785697394393132) (lf 1062977062656868420) (lf 118209782145159)) (node (lf 12953559221) (lf 7379562407478526738462) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 1130512367651176462) (lf 14832804045) (lf 14832804045)) (node (lf 70927023792239) (lf 9445408582657800060940) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 303139) (lf 918844280247222307) (lf 303139) (lf 303139)) (node (lf 12027736550504384708614) (lf 7822284274044454305838) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6778560549) (lf 1044925283906158628) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 8560262105793049591822) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3342701) (lf 8707754997987748134934) (lf 1122313)) (node (lf 105015105872015) (lf 954858788178526254) (lf 105015105872015) (lf 105015105872015)) (node (lf 184725470281800) (lf 8855355999663247949896) (lf 184725470281800) (lf 184725470281800)) (node (lf 8855504637150434525356) (lf 1044953871208480856) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 6420178585566483398790) (lf 783715955829489692) (lf 1153012772662444070) (lf 6420178585566483398790)) (node (lf 100617327796375) (lf 7527136358968959959068) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288983) (lf 1044920334828765192) (lf 6510288983) (lf 6510288983)) (node (lf 139104664461525) (lf 8707610875103090622472) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5973155863) (lf 13087637548) (lf 9445705852119044259910) (lf 5973155863)) (node (lf 8523341879) (lf 8265105202209998159902) (lf 8523341879) (lf 8523341879)) (node (lf 1827031) (lf 1130493676355878932) (lf 1827031) (lf 1827031)) (node (lf 70927023743041) (lf 7969885229540465754124) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 15369412773) (lf 13690830915) (lf 15369412773) (lf 15369412773)) (node (lf 7047028807) (lf 7527136372163099492404) (lf 7047028807) (lf 7047028807)) (node (lf 7986798663) (lf 972868789379727398) (lf 7986798663) (lf 7986798663)) (node (lf 3211569) (lf 9002749779680795328532) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335435) (lf 3342661) (lf 9002902902068126203924) (lf 1335435)) (node (lf 12416508041) (lf 16107044931) (lf 12416508041) (lf 12416508041)) (node (lf 127557845983430) (lf 139650057355316) (lf 127557845983430) (lf 127557845983430)) (node (lf 132506789404873) (lf 1044936279022436408) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 42334217805837) (lf 3506557) (lf 9445840933719586553878) (lf 42334217805837)) (node (lf 16308953267) (lf 1144019868133081152) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400518164) (lf 138552156323916) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114718439) (lf 1108015261108060268) (lf 17114718439) (lf 17114718439))) (node (node (lf 5704687637) (lf 1134992876326379548) (lf 8707755016679445807160) (lf 5704687637)) (node (lf 105565532897460) (lf 9298167905236374257692) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810643) (lf 85221546950668) (lf 1810643) (lf 1810643)) (node (lf 1144050111280234678) (lf 8707754990291166740488) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1946329101) (lf 13087703092) (lf 9003083094431732973676) (lf 1946329101)) (node (lf 141300197728441) (lf 100067101294636) (lf 141300197728441) (lf 141300197728441)) (node (lf 876647) (lf 1130493676490096662) (lf 876647) (lf 876647)) (node (lf 1157564758318907584) (lf 9076473702282449567758) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 10000343173) (lf 3391829) (lf 6789140491931134230550) (lf 10000343173)) (node (lf 11611234443) (lf 918820095554846748) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 138550679928886) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 138003205521476) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552835717) (lf 98965710725172) (lf 1044925280483311652) (lf 112711552835717)) (node (lf 103916265447573) (lf 15033565280) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641372183) (lf 9372081019704308629600) (lf 52232641372183) (lf 52232641372183)) (node (lf 8657969257) (lf 9445372551661757775880) (lf 8657969257) (lf 8657969257))) (node (node (lf 1237015) (lf 1008913529518686238) (lf 1044943972181000260) (lf 1237015)) (node (lf 2056363) (lf 8855220868584682405918) (lf 2056363) (lf 2056363)) (node (lf 6510321741) (lf 698139315632504846) (lf 6510321741) (lf 6510321741)) (node (lf 114852565098911132447113276) (lf 9445795890026731372552) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 999903581552459918) (lf 1008911880586788928) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 42336097181701) (lf 123156845821996) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990819) (lf 1130538756467507222) (lf 1990819) (lf 1990819)) (node (lf 3244301) (lf 8560117990604973473806) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3195235) (lf 8781478923887937257494) (lf 4765048839)) (node (lf 1062944631225090188) (lf 819749699845537836) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130856783528134) (lf 9371909865326282195008) (lf 130856783528134) (lf 130856783528134)) (node (lf 139104396091621) (lf 1044943975603830854) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 96216999387271) (lf 1179715) (lf 8781713118765142343716) (lf 96216999387271)) (node (lf 65424767508503) (lf 7527046286976412385308) (lf 65424767508503) (lf 65424767508503)) (node (lf 118211661586583) (lf 1130493675550572552) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880275) (lf 7969669054559328321544) (lf 16577880275) (lf 16577880275))) (node (node (lf 963870385950048390) (lf 900814494413422636) (lf 1153049056546455620) (lf 963870385950048390)) (node (lf 12685058221) (lf 8855301933377975222302) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 1130531059349127182) (lf 14832738461) (lf 14832738461)) (node (lf 141304358953199) (lf 7969732107153134878732) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1400995) (lf 1080973874818842696) (lf 1400995) (lf 1400995)) (node (lf 127008023060679) (lf 8855337970971087274030) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443613413) (lf 1071946881670430756) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 6789077440436839301140) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13490004103) (lf 3342703) (lf 8707836062781040951318) (lf 13490004103)) (node (lf 1071961176664260774) (lf 918833289694380084) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839167571) (lf 116561655005256) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 1071975468972752984) (lf 1957999) (lf 1957999))) (node (node (lf 79724123619464) (lf 864780749122306076) (lf 9076689888258703278118) (lf 79724123619464)) (node (lf 7010591510958326464662) (lf 8855301932278463594524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288969) (lf 1071941932593037320) (lf 6510288969) (lf 6510288969)) (node (lf 1135041812513980596) (lf 7969822176946659196936) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3825377289) (lf 918829992434565166) (lf 9445777909713082318918) (lf 3825377289)) (node (lf 12953575599) (lf 123155906297886) (lf 12953575599) (lf 12953575599)) (node (lf 1826975) (lf 1130504671472320532) (lf 1826975) (lf 1826975)) (node (lf 70926889394241) (lf 8560262104693537964044) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1368103) (lf 1144026463994478659) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 105565196386356) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 1062940781927301158) (lf 16577798375) (lf 16577798375)) (node (lf 3506485) (lf 8707610881700160389140) (lf 3506485) (lf 3506485)))))))
set_option maxRecDepth 524288 in
private def p35703 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cae0738102a653116c0815283a506205a993c1a302754c9601884eaa64707642fc82e104114c860ec85fb04114c7e1358206a63b20444149292a6370ec42fb84b707a94c661c7858124754c5e4368618a62b21643f853138a521112988c6050ebe4aac987c5b70d4d135e26b930d89a614e2985c61926134984432530784da081a982c675260716dc37e44eb875e174c24883c689d313a429384eaa603124c1e352ff8a260f6428652fd85c24ba297dc5f709820f523dcc8590f710c1e305806907d10c16182832f060d4be601e80f92571491e0eb9246a5d3076497452f78e8219cc21584470aa2129428952f582be057400780e501114bce3f687c591161f12978c5bd0b624bbe26d83e8a5db003c0058158a5d7002c0ad52e98bde016c10442d583ea04c4168c2d5064e0b42973c57707b2138a904c54f0ade1642600c5710b290d1e2be86950ec90d161c6920882c305846008353172505861a48345068e2e720aec161002e0572972c42b08c14b8e0848132a5c31ba458b52df8a9e1c1e28485908e031c1c2d487008cfb007405591c28cf319f42d38678a5bb154c3c78594a5b7119c22f809701ed4b662f68618a5af18cc35352d5811e030a0dfc32b064a15d40df52d381d6009a968c67f08bd085e1c3838b042d4b3e2df8026a59b04240ad52cb8b4a169c35352c98a561182963c81110dd4b1615d8132a58718643d2c7a510c94b060848138a57f18cc33d52bd811e03da95dc5770a714ae604780c6a56f042404780268e471cbc396879a8e3f1c7c2d88722a39b065c8e68538a553049c95452b583ba4ace3068216a563154492545998a3a1662957c5710b221666290845e837b15fc0de45978b3214742cb48ad8aaa492a407c8ad0646204c40752ad85ca22a4402c88f10094aae302875f0e394aa62ad81aaa4170e2c90552a78e3a1c6c17e84e4835b06540d652a58aea1642951c08f01894a860cd819501894a7e24186e2910b224c442529d83be08fc013527580a649d294dd1b502654a6616e8208a52f0dfc1d0529581c2040a410c7b30f4b1e9441083d2a52717ec1e9c3b107a54a462968460a51f0ec402f83d4910f21f4443528d86560cf412d528b83ba18242e05289a37a1eca943c11109a61232942c57108c11f7e03c87df2507224c3da528190d21fe644587f8a4ff185c93ec20724f746f4432483990b220e293cc8910fe949de9308832a4eb0ec41e9927380f2208444887b2a4e310441fb8cf0a4df08f413e526d9c560a9c6cb526b80c61182934c49724cf226c420c88f1081499635280f708c11b7e2e087310dbe14e21e2c3af0789498e1d883cea4c322444104af58a4a14dc22341e983ae07a2568caf503922b4292fc065011149760bc816d030a3f7a92dc06324b301a423047398e521ce292bc06d249d49569298cd902ca3352929c17902da35ca928c5fd0c59493e03a8460a4931cc4924524d875e172420183c48f7f1efc3f0524b8ae21642924c6db0a71491e15385cb006e07aa922c5c9080e1862921c6fb0e9d49060848134819b16041c787688193032400680cca47f1cbc2bc87190ecd1bde37b86f10b8148f61a9864f0e7948ee0cb81bc8ea31cbc1c185730f1a1d9c302835d0aa61d44319813c997f15cc397878d19730e0c3b44c61996a1ea63b78cbc87570eac6338c610ede31921d5c3ab19721dcc65b43ab8eee1df465f413d8e5a1d3c3a886d90bbe170209bc137001e04f21d4c3ab064a0ea23d3c0090f521e9a3e6c88f0f9948e61c6876aa46f1ac42f4861aa46b172c0f452338952143290fc4d907d1001e0038001243d48c614f8342a45f0a5c180522d8212057a3b5c72f0ed5201e43e8806a45708f412d4879912221e26b2cd671aca14e2914d22710cd207642c881ca44f224c3ef52258db21c82911c2a5063d488608583428fcf042402382c902711eae3d587e68133066c04c521f8b9218648f683c6909f21f4427521d8aa2486e2158446a43307c4013521783ba085a90ac10902b11f562aa87d4a42704b40938026a42316dc37f520f847a0a0a906c6a508c9482e2bf819701ea06fa8fac19523e94826397857d0d4a1da2903c1dd0c1e085a902c35b074d480e24084b08f7f222c3df520186ba0e9a8f9c19523e51f2e43e87ca90e7222c43951ff8aa2111a8fec55323f70d8c8fcc72d0ea147de44988169097216c42547ad8f5a21228f5c19523d547d62af91f386b606b28f8c81d10b21f928d7c35923a51ff62af91ae8fa71ff444787d2a3d715848f551ef800e00042e483c50c3247b640b889310cd47ae1b481aca3d318cc33a51e78ffa223c44d51e5847a09fa8f1c5ff0c5919be11e866f03e609728f0c5db0dfe16c431651df8b4a1c728eec6050e39476e4518894a3b30d641d051d7817a06b28eac1df03c20d0a8e9c23d04c147462168538a3831ca48e051cf83de0d7c12d51cd822206f28e5c3b9077614e28e4c47f098d471e11e835f068547160e78a3ca38706b40d48361027147062a6873aa37f1f748dec8910fd121763d2885d0b4546ee1c6837f0f3146e60848026a36f065c0df48979132225a3ecc8a50fb1228e45288a2a36b0c748d9c357074146c62d18865112221728d7c19501821f561b281ac8f5f1ebc3ea51ad94da027c55741ab832a06aa8d5c63f067a14e28d4c42f08bd) (ReplayFast.packedGroup 6 0x4249f88feb27ea3eac0be8f8e9fd7429c0be8feaa7eb015c9f9c26b25e607243f452f380ae09ac10392f301a94fc636086b321b14fbe98a9320a7db4bcc10153eb887649329f4d0c703063fba9f3c3f727cb0fb485f53e3a7963eac9cb90a6a7c301649cb537ba6f64a4a9efc059104b17b43608824a7bb042495353db8a4e14bc23053d98146009a9ebd3cb1f1e4e5c7f553d584d61fa29e9c79507514f462ba91b6a79f15540d453b981a64bcc103523da47a431c1fb90d0a72f4a4c2fd826b26f720a43f98206a487492c2b893c69fe301949538109022206249218223246a05ec7f88f8f1fe63fbc02c86c10bda0fdc412c3d3104a20dc23d85830a214d6636090c8a4870c2c11791d708c617f492193590c5a143c28885db0a9e12c29acc6c9268b143c28893018a9e300297dc57125c9490e185839724854bd60d882d702b94b162bf838f236d4a9e0ad815f070e49fe2bf91b6a4fb21ec34152439f5608bc85391d704d6015c23190c70bfa17ec3f486a90d7a434c2ec862ca47b10341fa90c8a46b183c1f451d78c020fa28e1d24b0ae24ee28d5d1cb272d32fe30692a6914b01ac97a4899832a470a449c5ef24fd22462e2937a911f17bc93e488d8e6646aa445c04d27112206028931e90fb017c9a2486187624bea42dc05f26b1216608592c490af075c91a48558e5248f2429c72d24851d463a88cbe908b157c8eb473f8e521cfa0f3c1d703cd07b60eb81ec83cb075c0f241eb83ae07aa0d0c19103410f061d783c087870ebc1e143c9875e0f220dac1930369080e0ec820287ab0ec41ea420783b2081a102c1d904091d76395875c8eb31cac3ac473b8e521cea1ebc3b107ad1cf6394873c8eb71cac3ad4813880e4c023ebc8130fad1f3e40987ce9017216c405481190b621123e4c8110f911eee40887ba904f216441347c790b21f1a418c8811061018644780609057223c41547b191321ec23d1c8990f4520b644c882c901b22944064801914a2002428c87d111920de44588368f7b224c3de4009912200222d1c8610b45146e42a851a901b214428d480b90ae146a3d8c8530a350c8e40683228f47202c19140618f620182004c7a300114c163a085df260949e60ca9278a68701649a152a58aaa4a92904c50324114bc603992f0a643017c9904307876e0c1a10bc1dd042d4a7e398929ea50f0eec94343478e5e0d1a949c05f25254f361bf91d899731cbc65c47d5832a1f5208ac19902291b8e39886e2848f077c12347658e5e1d923b3c72f0ecd1da63978768834f06540d341a9832a06a20d7c195035d07f60ed81fc8c7f1ccc31f474f8e5a1d3a3a6c72d0e991d2e396874a87d30edc1f442a383c20a8a246c3bb091906ee0cb81ba8383065c0e041b9832e06e23a9c72d0ea547061aa91c0a6fb15f49be53778c164dda91fc389247d033639780cca40f01d490353cb80b2017c7d153c9866e0cc418043cf8bda0ec498583cea74b120427153a381ae009a97bc407274908262f781d927460822132c5df25ed097e12f832904c94f1e2908464a78b1a64368530180724c029e1c0e702014f062f593a325f94efe20c83b709b20c1a9dec6330ce54eee28e93b98a4211829dbc7f905214ed615281388fe720443f953b38ebe1c7a9d8c2d7096a057a9d7c2e7068549f60ec923704da49f29d6c42b08954e3e302938ea4ff076413686b124fd4eae93d8616a75318cc8d453a78bda1e929d2c039248a47b498053a3a4f618629d0d3090c2d4e7e2e492d8a73b15fc9cdc42b08bd19f62af867c907f226441f5301875e1724980530787624c1a9ccc60d05e648929cbd2490a720444246539583b209c410343c7875e0f1a9c9c5c70c314e460ec8208a71f1d7c38d52b380e2077417e92b2a65b177c996538d8bda0f4a9c5c59d0c2d03b60768026a60f12e41ea484983b24c1a261c4c30a3621244478854a71317bc98f5387812614e29c2c5c90bd21ac430b538384a60d0a9c0d1ed25b14b1e3dd92c70c2d4dfe96387baa6fb1a9491c537b8d6e185a431c7f30b46204443152ef80e64bba9bcc4a30a71116622c8538a6ef0edc03984e107d14dd6446887d0fde4a62438c89310e1119e215853888c7118c29484668f8322443e0487b911621ea9b9c2bf051d4dc62fd805f03b209b49b847e983b21fa29b8c631040e4dbe34187f3102221fa9b6c24304f94dae3c493698ae616529b3c1b301a94d961cb8290901322944048322a6c70e0c3c583a6a63f076498f53618ae2163a9afc6d90e354d762ec86330d8a19da9adc59b07a50f461d883d0a6b30b6c9905357807e02229aac38323694d4e16b931d80be4c7499044b38952144a257c4af0a3e12ca9a8c05f26a14c7698e87f2a6770d6412d47c581a61f1441252798ab606a240bc8171126017c99d47e9840e0a4415fd2790fd10ad615f82b506854d4698d931525314d3e2158464a533076494c534d8c62194a9a5c4b50e3d06f60de92bca5df18041db841725dd4d2624484e6a68f16cc2da8026a68b0ec417092fb26424c5698a8826a43f0edc2ff8417243d4d0e2f983d2a683082c38f533f8aa6492a99ec59b24e9217e449885f0b4522264488888a677208c9495339803a032a99bc1d900a24a662fc9298a66b0ebc01883c6a667092433b53318bf649d2997d3030ce54cb636c87410df9)) (q (ReplayFast.packedGroup 6 0x21a443591f70ff2201c7f8829105263d74133826f049200f48668609242e0b5c18a816f02f60a948218fef25c60be417b81a3068618ec048c091048d42d600383070832435410f90b4a1ab1b041f583970c3621a43fc8837052211dc23d826f0872162486a90d321ae021c3638ac0a143001c85092252192088486e5225800e0c1c20d821f031242da86ec18921654286850830680ab01549b350a18d820fac85050d9a1b2432420e90c6a1b3106420d90d0a15f3fc421d8faea07b40f49fe50ad87060e9a855c381074d42a62c393caa14f12ac09c50a5872e4f527dac38124fd3ece2a7924a9f6310e49264fafa82611da7d6d0bd083242ea7d5c49307853ea62378ac09f4715442c7474b8aa61d2a5b2d3bb26c1223e17a93b28c3b0ca40d6445780ca4b3206ac2e902bd001e18383eb010a021c03f8007083a106c315822b01aa42948538ac1157a1b0c27a84b708c64eec9ed90af156e42b45b284aa81ab03547d28fab1f52115c0bb8f9688af4d4c7d5815f0212060c7c740d584d64f8447088dd14fa42cc86393e902ee410c08492cd02be009c1c3936c800f0c1c00380d48413153c25640d587d63eb485493e121921064868826b00ae021c104904508ae17d42fc90d921b6187486e86c30b0a11ec41987c1237a03540a082028c3b015c9d982d7157a050c9f64457a5e6050c55e4209a1523eb4135822f00fe021c20c90d1217e08242f385f50bf2436486d82f5245a4ecc9128ff321ba12bc24986c3156a1a6453b4209a17e43447d690a904d6375c6ec822f25e606c40ad815d259a04441768ff3157a29f424984f7050a114422b8ab7157e153c29c4007860e001c1f582092612015430e942b214908261f5841921563e8c7d58fa700b617bc44785c9248a3ebc9e0820910d6181c7d982d7109e48949d98fb11f6a12442c281470a01001e0038306a4f721949fe523da7121b0493d4007845e0fac003923d26133e8c7d4927d8d8240f430d523d8c3a429436080590bda4c22003c07f010a0fac20c90ab1f2e3e8c7d58fa70bde172497b8f8f021248b416b8319041204e42478006a157187485386c12143186c43488370b0e11ea30ed3890d8246f430e504787a61abc9d0503d90ca3fb693092929fd717b41e985c9261521be2e48618904b15442224307904a0c1c7f58f97043e05bc7d24825860e088c7f58fed060e21bc0339235043e2094a1a4c8182520452412c055190205bc41290b69fe300d49f54b658db24e3a437c067246a410c02c942c860f21bc18394111f523e8c7f58f971fda08aca128fa490df0c1c7f68feb10dd2d2e2e983c690df21bca1793e104564282437c22b282242cc0b79042860f21bc1838fa2949f4e4498a83d4860f3eb47f58fed0d8217bc7cb8a4f00f60c1c7d4929324c221949fe8fa6860f17bc02d830727ee3ecc7d792fd04da224c3f6859d24f921be4378fed1fd650a402a81b31fe2501c1178b65028e4c745a590a9063617b43608b5707a6075491e4c81a38605bc640486f9fd63fb403493f707d2179c81e8055151242a4855940521461abc13780d527fa1f244374aa383664fb2527caa3028e050c527503da08a40f4823805704e21abc10387ed237a21ec432938b0d053fb67f693e328224fc27f6cfed04463fb4033923527c9500e34c84629fdb3fac7f69403284d4fb69f680d4a807506c1159403214305bc8505403a83608aca1a85fb02de500c979543582de42caa13cfed27c950662948594a77309ac9dc4fed9fd601a48eb83e90bce50647f68a8983664bca527ca4f284e2a22a19c35b035550c61c081b8a85f01649cb903ca85b4114a15c5ed0d824c261e993090c3550a681e8057272e410aa13c3870371509616d931ca8470a6408a54218d9218b29afc5ff26bd507e14e8114a83b166c1e2541ba0860fb48205419a08a100c82054178a5e111aa0ac5290b21504e41b88188c3b219430dc61d0b36186a81fc5750375320681f90b3216a161c25c8c80a82301a48eb540f8bfa118aa06c5810381502e2168098a813373c6e88538a80f15fc0dd5405836640f2a01c1b3207d500621d83c4a6b74d6c1e253f980ca4a9a9f8cfa907da3e9a9f3d1ed27f949ee93d93fca7cb4f9c9fc5359a7fa172401c886723ee0f1a7f8d0c91f5242949ac85ef271246f443293fd21753fae0328feb23ae3fc4111822b21423e948598057272e0fb485853df8ae2144297ac43108c93fae7f880651fd64f949f892f5043e3e9485b93df21654bd6288858325ea3eb47d48fa30d824f2e91e9292a5eb4bd423d8833237a49849e590c9252642a29e5d389214a4f2c9c6538980ae4e229fdc5ef040d4bd69ac86c1215217ec97992f526394fc61f4923527ee179c288858327f63eb47d393f127fa11ec9ffc83910d94fee2c193f108f620dc43493fb27fa4fd485453fd8b92185a9fdd3f521454fde30383e8a7cb01947f893f727ca087c85b83f721654f969fe93e527f54ff67d683f71f514fee9fc83f7279642a42fd93f2a7f3432420190baa7cb4d6436093e4a7ef0fa491a85e70c0e4fc47f693f527c73eb42018fa69fdb42a420190a29fd73fc47f58feca7af17b436083d3247b49dc23d4fed80ca4a9c08493d7247a087c85a817d1fd94f5e863817d1fdd48f691e93e302fa4f5a7f5c06507d248d42f38607254e) (q (ReplayFast.packedGroup 6 0x1fac79e840923224bbc91e54478fd63cf4017822721c11a1e3f58f3d0d0e51160189164a88717d4440543d855250f29f4c5db0c591a1e8d0826f0fd63cf402693e90f6e1fe435993648d0b1a142cf8686a7d31fac79e8079031605cc8c8909325de4fa2a20c433287f175c1e2543d8baa07aaa1dc5d7280150e62f9802b24e950de14b8302a86b042491d542fa21217d4103542d8fd6061479e542b80f250a69448206a84f1fac79e81670302424c9779190a84b1fac79e822125de44d40c59190a7d30fe48c15381880a459291ec16d212543763f583f91e791fae86e9381247a460c034803d0fd644d420c808904564664360821f221217bc9f680f91fba4e248de88650c2e4ade2019164a47b1fac89a923d0bda4ada91ec7eb226a4adc9f6923d00ce018c8848fdd271246f4432941aa47b4e0401e87eb226a48f4044821f01f244247ee83f727c148f69f683eb22ca506c91e93e910c9506e36083f70c2d4fc641b8476a7033e243f59135044a08ac10f90e1233244242e5824b0bde49f43ee87e1244e46f43fc886727123f743608617051e0fdc9c04b4983662d229f5c3c523da185a9dcc05727714fa67f69108a47b100c9f551a380c62a8e07c80888fd743749f49109247a46643f585fb0bea460c8d092ef08b6424c7ee805b05b609ac55147eba3461faa93ec033049607a28d1d1a324fa43828d1d23d045246623f5d3f1247a46649f4910921ba4bbc8c1805f28363f7498f87eb244e459411490e1284200ec81981eb007e042415282a9027212a48d1542180720a9c0f5541ba47a466486e92ef230610749f491092842017c03280890052010401e90e11f12092c0f487dd237a498499082d7283550868b290dd083a03e47c4844908760fb463c541b914a501625a83d6a587016c16d9390a47b4fa488490dd0bde4b0c8c184190d824fb430a8865237a4e2491e8fdd00b6116c84991a109b609b410282d711494fb62e49164a47b17bc9c482071fba09b491e53b9811a4ee2961d16527d2442402f85ef0b920fc496153eb8d8243547c48feb00b23f7493d93ea8a37210428d53e9843643849f482a7206600fc86e93ed0552468c254813902124fc60b79092a7d3088c8cc821b21c24fa48b253eda7da088c8cc53eda2ca0a949f493eb843643829f4c5c9007607ac91386c110ce100c30d5229a452186a9f1c03b07e24f8c0f55281851e4a0430d536d8172112286ed0dd21c24644112936ca7cf489c4338616a7c7489c43392d8a76321b430d530989024aea912c5270b2143768b290dd232248947c480f91fba4c249b6c18922694d9e01d85d727820a9c9adc81f0f5607aa984d16523221004984821f22114c2686c92b784564662912c03b0bae092c0f487e5103a4c24a0050dda32243748c192b721c24894014803f007a45948198f8907de124c125936ca44b464486e918307ea46449b390dd23064adc870922524fb175c8b25225a44a466487093b124fa4594084803b20664f0440f87ab03d60a9c9ad53b1a44a466487082a527614f2e02f85fb10914f0624983c6a763088c8849165007607ac7f687dca4fb019493e87eb1046088c884805f0bf64c849d883d4a4fb47dc8b2803b078e123c24981392065489687085ed07f6172c912927d226a186443391f7244e491c819810921b64592912c029007e00f48b290331f12124c1259224a4fb087c93e9108a56f43748c191910452466493e821b221149f61fd927ca1bb464486e8029008200fc01e916521c240cc7c48493049610049b65225880e4db286ed367232243747ee83b700ca4894884925f07d6106c8b291990b9217bc36086171f2e219c7c491f7011e49ec40990e12066076c8dc5225a44a088c8cc845b0d8210343668aa4a44b07741db806507d6106c8b291990d82186c43391f710263fc481992b71f1143769b39191019e497c1f5841b22ca46642e492250d82442430d886723ee489c40990330212086c86e53b580ae09ac2f787e8a7671aa4316522587d648929d1c03d01114e8625c83f507a94e2e2fe9420a70309b491e9182a6f3010412f536d8bae07a48f883c6a6cf424c0b89190a6b708ac89a5353866209829a1c57709c54c2e2bf923aa61310048c85307895204e293dc03b0b96185c43391f7244e0f140f4843304924be291ec45b234148968b290d91fb9437687090db80760f1c0f5848f276943662f7923c9f4b0bc47d29206889f200c17244498892148422750d78bf6017c136937a9f5700e47d550d58b924e047f850cd84f6182490b50b782124e8c96650b5804e052c07b4fa5841603d40ae4f97a7ce3fc27c7c48b0dc20452253c4a726f10c1e02e9306800f001c1838f8f043e3e927c7c3071f1e05bc7cb4f8f860e001c033821f1f4a05ec9ee8f8ea167094c31b8090a1430df41d14833806a10ec23b8835106647dc930935a8f8b01649a1826f0f89411614f929ea08709142e04ff38a4e14bc2324fefa3da186a7d6d26124f50c1e003821f060d184e296853708c10c563608612860f0c5402c800700ce0c1c1f58223010e3eb47f590b7157a3fbc86d8ff302de41127f9c2fd2566482c0ae4fef80b23fac260904502f64f747f94fada85642fa435c5af0ce5201e360861a862b0c1c8508fad21b242d4003821f1ba2373c360806707d642cc30d839710ce) (ReplayFast.packedGroup 6 0x1dbc39e889511461d6c144867f17c2532e073837f0742040c10f828498f71e4c8fc4aa98aaa0d6c325864d15521e4c63d530f8b624c3aa64c5490e79531e2aa9368a98b1b848cc54c38aa653063c98c00a97f52fc5b354bd96ce52f4a5fc1c3160d52f65b394bd28ce321a9b4c78d26d152f60e58c84901f0a544074aa98c82192c32691f9155202dc63d54bb8aaa30028d9c54f236552e63d781a090231e441d447ff816e47d228cc2af0ff61ffc40488110a32126aa5bc64f0a921cfaa5ac36923f121562a48854a96710ac22254b18d32039c23254af8e0244eaa56c56f0b2952ae3c78c00a953210424d549188625242a53c6630cb21702a52c3710eb1528e073827ca3070d3c374873a95a32b445b344c7a306131aa50c31b0741527e0f782990595527634a86cea8fb0d9ca3e549b8aa21642a49c0b12925526611e80e70d4a0e34141549783de0b2aa4ac6810eb5524e0528026a923036c04c548f8a52112aa46c5970b2215cc3cc480b9016227aa45c0b9020952263c48596a90f0a54a42c34f23ce1ceaa3ec55328f9520e2aa81aaa8f30d94a3c54818d3209faa3fc485022951f63c79464a8f71e3c2cb54798aaa4592a3bc1ef059951d61ac9454a8e712042725471816a47aaa37c3e30b8151b605a81a6a8d7154c600546980da009a870c5a921c1519e2aa8b56a8cb199c8fc4ad18386072c5688aa7190a51948b28b06a8cb15545835463858a1c02a30cd0502da36f25abc79518012b461ac836515a2073c0e18b56a8bf0d74a2a530787164c1aa2ec70d195d479e8f382aea8b70e84198825ca8b304bc0d55457990e13f46544b238c9e2c8a3aed1830eb951561bf83a6a8a7128429c54518aaa50caa22c70d0eb1504629384aaa7030a5440451b38ade46ca090c34b0a86027c09081a0a60f038c9e851b98a9e164a8d9c5030b25460e42588aaa2cb02d40d6513584b644261208672a1c316dc33947d386fa0c5c8d942b18fa60ac2827c4a90e0140ce105827c9f1315548f94f3d8aaa06b276bcf3d1f12017c02e8ed69f133cf477a805b1db93cf6027805100a6413a750c5d724f93a7e20d94109043042402193068fd700eca1e91f109d50696021813b032a069429c468780d646e2139c7eb1e7a511441082730d0e116c8c187eb1e7a0fe49c08078904309cc343845b23061fac79e83f908aa11749c088211d423a7c3da87b323ee489c930929307a644242cd81dd00da087411090e1226a49f401781e903d63e2412482a7011e40cc0219165078a10cc06581a5239614e40868026a89f17ec103544d8fbe49f2a13c59b040d4e0613986870fd64e0479e48218d0e09cc3f58f3d10424e06029942690431a1c1398821284d466608582a290431fac79e94450fd63cf48cc83ff0bda20849c0544b80da4332a24c02f0fbe4fb2a23c57b24750c562f785cb062950b62b98766a84f116c8c152b7808a04125a5c4951695293e25a82d7149d3f762f786188d0f4adc88487eb1e7a3f74026868722ca00c403c87b3237a4c7ca1686870fd63cf47ee804d22ca00c403c87b5244e47dca1392b72212166c2f783c5233210cc11390e103d2092493e8f890086436c00e8103018d50b6a169134a88716dc381542f82921e9a9e0c02d08124f02a13d033284e466495b91090fd63cf40168fdd009a4e243f887b9082201e2a13c7eb1e7a00b495b91091fba0134a1391830bf64c7c3f887b907f201e295bd2b7233250b41109134a1b7175c86d54258af646da36ec6dd05454c9e0219326a56f4adc3f58f3d1fba01348b280312849130e2b2847f0985509603c87b910da201a9f6c5cb24f94ec603c93178f724ec291ec5ed07fe00bc2e5923ca5ab091c1a1463b8c76091a963c6a90c3546862db85a70e0546462e585e90d624f9c93e4fa58056013403c4273a3223e947c491a104e646642f486af1f2e459291ed2c700f146463f58f3d04e610448cc50dd89aa133c29c4fa584e646643f58f3d08223e92849c43307893e96139919925aa43842e591a10bd23e9491e87b9262d3e9686e91830fd63cf40278051009a424c8848fdd030e06148c8913509b63e9291ed23d27031fac03c8f3ca5ab4b5481987eb02f23cf296ac04503b648f486e9183076e468413991990bd21fac79e93811fba023c03780270212424c02792d4a70348f43f58f3d009a468413991990bd24b5635880790f7221b49fe9164a47b1faca228f3ca1bb1fac79e8053234209cc8cc93ed208f17a4823427384e6460c86e9165234209cc8c185f30fd63cf4018927484e71fac79e8273009e01448499425221109ce1399427206509ce3f58f3d0d0e511413946878fd64e0479e4273a3421a1c359806f076e1fac79e80790f661edc8de87f9106e212488481dd247a3e24047804304e6009c0849092a47b11dc21d916484e704fc8d088492212077434386b300de18041db808f008609cc90b8027043a043414e8221247a0c0c192833104ba11dc21980caa47b3a8474f81a508b3114c22c48498bea2122139c04323421a1c3598ea11d3e099c147829104920e4c91e8397226a09cc13b942e84e7068c021808f00de0edc8ea8027021604941a1827306120c7a91ec0e725a91a1e8d087eb1e7a3f743439135247a46f4a218221221148f63439135288e1fac79e804d0f6601e48b290dd2306)))) (q (q (ReplayFast.packedGroup 6 0x54e64338806aa6f17bc2f68199033647dc9138813031633346778ce119aa3a840ee8cdd008e0edc01355358c664a2a739ce6f1ce64cb4735553387b22aa2a98c199032e136c0ad552d8bd61862967c199033616f4967552795ea19da9a3c19903364d1a317c62f10b954962d7867aaa3f013c03c550f8bb214dc29286c50c66111c33b550d983a1dcc60f4fab8d8a18b274cd3210fe2209c1eb4dc7887629926c7c197155122e66e3832b067a098445c8e471b1e33ec020950d0a4a14dc2268d2f08762ee26c7cdc71172391c69780292876376c0238d8f1d12102c7d5951f1cc6116c74c86b10bd23e5a7d5cdc71172391c0148d2f2876376c0238d8f1d12102c6b08fa50f6a47dc7f84d8f9c8e1014723943b1bb6363ca8787b50f6647dc8de92612a4e3eac73192932a493eae7d5921f04e608741138dff2532388a7d5cd8f1c8e39ec21d8faaaa4f0144a92c21d1bfd543e0c0816700f239ec6da805325de398aa1dcea10fca2074202943aa50705e46c74dc786560cf413088b92a1e371c12785370a4a4a0c9cbc44b087a4e5a941cdc7049e065401f92831b02067c0408a36a507149429b844d049e4a0a6e3c5370a4a3334020844d2a1a371aa87d50f117200a435e8d1f2a2a173ca8bc4051f5f3ebc1e255118822116c72f550f8a6e1494225824f00ee0cac19e82612a2a4e5e0828a64a50710fc5dc4dc7aa2a2ee26cec3c5130f4a0c03c4981a44e1fda4becda71c2625de17892ec92c710147254953880a347a493c199032e05fc0b38dc71b3a0bc40ac48f9a6fe01e215fc26d0bea014414782bf040d22e6195833d04c214dc0cc83330a4a066c9cb88b903b6078c013844d076e249c47c824f2a2234cc68f8d251a32543c13f86ad04da34ac4c382290c5633341f9897c91f30edc2928537089a0cf40ca83331a5e3a647238e6312a609fc6ff826d1302027c47c49538be600d410d821d19f63a241f9805300f21ac49bf93fc924f0cac19e82611172066c0cc81db004e16ac0fe81950666065c49388f5236a07144ad48b9a72e0cac19e826103320ccc0cd95252a1a22e413f81dd12ee009a45cd50d2a4606640cd89532a2e549c74c8ddb04da00cc6ff81dd004e22e44b18e88aa4f10f4a915517aa2a34baa86d5172a1a34baa8bc24b049e376aa89d51304de09ac70155138a6e14b429285331a9235961368d64a72f0cac19e82610a6e066419985250336545ca89952704fa54b40ed8027089a0edca988d191a1e347c6928057272e0fc41f98d2b04523332a98c24f2a62254aa96c33306560cf413095172a4e09f4a8985370a4a54b41278953089a54c6a91843f2a5f37bc1358d50aa5b34646878d1504d609344a9552b8a5a54a61db8460aa4f544c195833d04c214dc292844b2a4e093ca9455278d7a549c68a824d2a535454a91552788b634940cc819b032e076c0138d1f2a2a0fb44fa89d90d3218ac07b80870845548e0cc819b12ca259c01355138332066ca8980272a46391aa92c5370a4a112aa91c32b067a09840ed8ddb1a5e092c29b8525089a10ec4b25521810e08c2a89c32b067a0984a8b8d2f0a6e14942268e472a42544c6ed55219bfe0edc73185fb1c8e00d4a908e89045233ec1f99274aa4337fc1db8e6300be17ec72383f10b92548441383d2aa4317ec436941aaa3747dc5a555178a6e0664292819b03ba009c1db844d2a2e34bc7238e63006a546c6ed821b043a33ec744951f881654762f69274aa37391ca89c24b0876259a4b1ce470bae00d41db8e63044633ec1f99512917322e41db8e631c8e0fc442b89630fca021c3dc8cfb00a601e2a8bc5250a6e1134a8b9510aa334f9c42b55178a4a14dc226824d12ce545621e84391a3d544e029944caa230edca88824f087a259aa88c199032a347c6928d150b9e086410d821d1a363334695803108161adc2f6861710ce47dc1e3848f02fe04d4688550f9a6634bc2e2832b067a09840cc83330336346413f826d12a6093468a81db004e347c1db8d2500be0fc444949538332066c4a98951004d54361268d14aa1729540e18a4690a715641b188528caf195c33085c0aa13177c25555078e6618e429c55058ab6025c0478539065a06b2a81d1eb00865332a80c14d02a6009aa6ec2c929b953fe1dc8444a9fb197c32a85c0a9f71bcc37c85c082ab0e1c2bd8155247553e62d885a50e0553de1c38151037153d61c0838f0f3d53ce2d885b30b6a1c0c9548026a9e30fb42028efc95532aa40e48b66a9df082c14054ed81c20f9423154eb8a8a1ba439f9267093553a603d8102a9cf437423054e586d21d3a24dc47f09ea126a554caa9188552d62b094b4a99b1584a6654e38afa1d9aa70c5b70e09537e03784eca9bb178c0fe42858d4a0a0614283310501534e3c4869729a5536e603830d1851536609f80cf03694f269e4827ea9af1db460054d58bba07f2a69c38d0ed1534605b91eaa99f154c2b987850b2953361b481aaa957154ca5541a9816e06a2a60c7950b2d31ee2a98c7aa97f122408a54bd87ca4b92a5bc35d23f152a61ae8793074d510ea54889a991b0dec2b6875a874b0e0c3c383a486a310c404c412186a2048437487d7114252da568c5df288619da554cb6715a252f4a5f835b039632145538baf0aaa3e243ff94c7155231e4646837b0ada530464583530a92) (ReplayFast.packedGroup 6 0x333421d8cea800b22e40c78619013a176429b85250f4e33346778b0519ba111c675803507da54f431986c526ba19cc12480050d86342c3a08d030ba60f1440a926125260874670400587da00d423b8833106a00143de80a0960b186429b852d08be0cac19e81e304b622e40c786192a1e027254fc5d916091e9e45c818f0c3202742ec87a707d60fe454f8e67160b1b149284a9f8a6e14b496847a78c321e9c69280531536347c4ebc0790f6a47dc99e83c48f4f063c30c809d117214dc19e832b0a4a00ac3d381e32876096c2238e3526ba50e472547a7831e186404e88b90a6e0cf4195852d0a4a14cc4eb825b281250e43d349d7805622e40c78619013a275c71a821d044e37cc70b805100f21ed43d987b723ee46f441b83c507864a642e9848f1ce61b0c23b49d78056014c93980530056063c30c809d00f21ed48fb821d25260f4ca0e8dee92a71acc23b47a7aa1e377a08ccddf044e389a04ec53703320654292819b1a5633dc72f802b07f20ec40298a9f12a6092c6eb81db088e108c7218b0513ae276404e8027008e362c08c87b500f104668fb87a702320f0a4a9cd2b19ee397c54f83f90a6e06640ca85250336254c6eb81db088e108c5828bab13b2009c02381fb1b16046c602495380a60fe40158952953f10ec7214953a67a513230cc18f12a633dc30c8e43033606641db81dd004e00a4695943b1bae011c6c5821902fe387a4a9c61911720cf419585d912a618cc362821d04b6549a4a9c619044222e42ec86190c1e34a41f593330c3234a4296853712a61494223832b06661da41d18a9f19fe33ac6728d0b080210ec1cc8cf318a2487c9444a9f866614b43b4853708ca183c4b1953b243e537490b80e7080a384c72b8e5307321d5c54f553b881e101471d495392a63332694cd8f0c5654fc6c784172a76346c0c58d28aa7754fc6c784170a6e149422386192a760cf4195843b2a8639fc359821d04b6374c1258bb6aa8710ec64d86b30316389aa9fc5370a4a111c45c8ccd19fe33ac359843b2a7e326aaa0c25b0cf154fe672832b06661b2c68583a307323132a9dce13031638eaa8ecd89031635f270dc17f1c3553761998339243e4bbc18153338d9618b2944c7571a0d220603c9289109118661db88810a6e0cf429683330a4a066c0cb8447266609fc30c8464a89310146f753339172176419e81990656066c31986c50cee096c0ed92189a7335e40b381811b424bbc6fb4881831e34ac67b8dfb1c864ccc7468051005610ec20280790f6a1ecc8fb91bd078a166c4408d38a667014401588490fe21ee403c9317880a390a963c199032a011c1608132a46f25dc6d847c59a32380c6f987c51a912a6e01580311a3d298691b92c714c20a2454d52c7850e0a2c535523794b648dc53d5211a42219d291bc28d14e535562f992748f7f1efc0504d3988b63572664c04729b931d61f58c7507e6494472f4c7587d64944721418f831e2aee208840319d5186608280f6898739fc9c28e3a886b10cc999418f98ea54ec30c818f1aaa332469486c12a8255141e58d150b9600bcaa187b50f6e1ee48fb883710da185c2f485eb1a6634e426c845b1a3e11ec23b80ff078e14f421a84c31575355630881971aaa43362118aa89aab14dc292819b0332355422388b90bc2076c63a83b7004e433431981f10ced433629b8525088e31d430c86110d82433471d8427087631da866d53b1aaa1b0491b4dab82ce54c46d34d55aa761864a9f8d551b565524aa54dab8d82553c30c8dd32a7654fc6aa95470f6a47dc7f88dca98eb54ec30c86a9258e00ac63a93172a3a355630885370a5a1494299940928924644028804d009e399c6f98d551b5643341788236a62f00ac30885370a4a111c21193172a3a38d298bc1db033206540cd843b1f2e276458285ed004e07d40238c050236361263ad53b0c324b1c308853703320654292853303360edc98b954b1ba6076c0138e3b088e109c023843b095a3624582811d18e9552ea249191009a39fc22d8d58a62f1864a9d92c70d52552498b954b2a9f377c2f48f971b95552ea9d8619258e4c5c3549237876e06640cd81db004e011c8578e4b1b02552c91b554d8b6e19eaaa5c86723ee059ca98954aa62f1aa498b9546aa973fc46d3554780563e9403c804f2a62551aaa4d4492322013402795311b72551e22d8d40a58f1aa469495412a8a345401795430f7221b4963554380f2013caa15545aa820edc0cc819b03b6009c0238d1102ce550ea988d12aa8334942f680531a3e00c447c93fcaa7f00aca8e523d80a648f2a9dd53b19fe1ac467590af199954f629b852d08bd1f1604687c4aa7722e4a9d86c719d6333430885370a4a111c360843b18ee2ab4211845b01fd54ee6668ceb1a161afc857539989b24e6230cc61919d6347c403802b10ce21b491387b927da01e46e5818b00a2384c10c8dee9a7334e46f394492322014c0268ea91cde116c6b6553780a60f5230cc1870c314a060cc8195008e04d230cd537199a339430c85e70bd617bc6838ce105e6485c10c826719ba092c36092808c3300d42e48199032a186497b886719aa47dc91383c709d63a842478d0319ba0b14023813aaa6f17240cc81952a6e186497b886723ee489c0c58ccd19aa00d475083c709d633742478d03008e0b2409d5537aa6e)) (q (ReplayFast.packedGroup 6 0x664296819b004e0edc23081491a5e066c02285250a6e066422281db004e0edc950819701f22aa410e84228293026c0a48d61272e493c6ed8e7b19f605246b0809b27ae3a2445c806b044e20ca9ebce7b19f600ac02880790f6a47dc7f88e46a49f37fc03680049bb7376c9278e46a72f39ec99ec5a119f5493e73d8cfb005650ea73dc1491ac2026c99e46198332066c30c4149829233ec0678537013614b42308069117105260678537013614b40a4924f000905260a485a1880a391a0a4c08d009a37fc0a48db500563e943d9826b001105266ff802b009a16847d287b50f6647dc73d91bd27220b5c0a44e7b8b36500472345a187f210442078e631d124bbc73d41498f6649840cc81972526398c039953302c500260ec87c1237a081c10180d10b420524004537384d629d299ec06311714a461fc9510a51315341aa873ca4e7070c49651ada35a291a92cc3f727ad371e29b852d24b1345629b852d08c934469f68ccd93020a3a419cdb502e6388a04ec32b067a02741308ccd19f6093c29b8525272d0276419809d0d6633fa04ec6331a2a17f441986a90bb200146888cd100d633640368ce100de33bc00c801b067a0cac292809d044e096c33a862d07d621f46838dc7027902760358cd900da33840378cef19ca0b6c04e931ca4a3006c00c86330b82002c1958525067214cc33a81fd29f61d3c3718dc78ebe03cc35348339a2a00146888cd100de33bc0368ce10bf601ac66c8ccd00960ccc19c8dc7049633741138ce505fe0b6c4198ce1067a0ccc67f827f04da1fa45e783990d96342a6e3c0051a2233440368ce10096347c67f88339a2a2a7c1f588329a3f09b49b98848906700146888cd100de33bc666804b106633aa68ac0051a2233440378cef00da33842fd8ccd19ee1b041fb8f9719d534460028d1519de01cc66c807519c209ac19980cf067a09f46884d15819e31d2688c0cf032e03ec0d98a48947b00ec2eb8d151d41021651e808507e2101c72d4a3d9c6a390c1fd8e3a810b021472f497f8b5616b401348f7873226da09dc491140d02161f78e76800b14dc292800511ee0774223833d03320cac0ca8339033604ec111821f0436096c68883b7004e00fc0408085059628f468f840312fe360451b811b14b9347e7218dd70496371a688cd111c86375c72f843b006a092c2eb81e907da34568f883c49a2314dc29685250a661b045318d111fe23e5c40f85ed0f564fb4a044d119c6a372c2f693ed0b964f9a531c3f7080638d209dc00511ee077468f81970446087c10d8d2b1a3634542018a63007617242018199032a066c01383b71a4a17b4a0d886723ee489c1e381eb248e123c152813b1a2140f61db845e92ff49cc68f4935823e53aa47bc005067a0ccc0cd819712fe4a4449a827f2a7a03dc1db8199032a066c0cb8081004e24a40e188f6926b25fc49a903d25124942948c97f207a24d499e928912fe001449a832b067a096c0cb819b04ce03dc94885370a4a53741368dc30496111ca408deea9bb14dc2928ddf0496111c725948188760204a91533da4a24a4499e8dc304da377a99ed33d1bf637bc701840323214cf61368e4b1d1a100c36085ef1f2d4a4668c826d1a65494629b852d0a4a14cc22d8d252812397c9f687e5103a3fc471a497f86560cf449a825b117249444bf95132a1e2c146a293ed0fca20747f8952e9a8b35741358dfa960b370c1358d4492ff4944199833d04fa0cac49a825b032a2c144a888f7013e2bd44bf4b05a4a20ccc19e827d207a0cac49a825b000a22e429b81990a4a066c2239291160a009c99e94810496372c2018dd6a903020452d533d8a6e14b49995291a4a20cf481e832b126a096c002853703320654292819b088e2c149488026a6674d742325291810a020451e5251867a0cac49a825b117214dc29685251a32343c23284471a3e49449ae90d91a55494629b8525088e347c9ae84031a5540f629b852d0796118492883cb06560cf449a825b000a22e481e953d25124a441fb92d187da390a948c1972522298e0428aa8947b2a8451e809f14c54a460cc819b004e363c948824b010e22da948c19b032e375c360808701ee1a6446b528991720cac19e893504b6543a81ecd1915ea347c2fd83ed21ae34cc9ae8d2b0d8240f2928c32b067a24d412d88b90a6e14942d585b9088e19dc35492511a3e34641f685fb21ae34cc9ae903d1a55494663a85b906560cf449a825b117216ac29b8525088e19dc002833329024942939c24b1b9549462dc85ab0cee0f2c29b852d0336065c07b845f26ba1b1c9288def1c86395c02f83f70b124f5a928c43b07da021c4ec4c758a6e0f2c9484935800a14dc0cc852d0336076c0208027076e11840cd81990a6e149422381db000a01040138b05032e24d468f8d1907da31d40438aa89a53244c0e1893e98eb17ec02f819b032e03dc133937a926b066c0cc81db0082009c49a82250656065419981970742384c602c3971262070c4814935832a065c49a4b05876e06540cb8d251c6a24d621d87a79212070c49a461983b60104013418f867a0ccc0cd819701ee116c13f40a1879654f204ec3eb153d001645c818f0c3202742ec8537067a0cac29680050866028454d845f0d8a4d7412d8c75043a1e9c21d8e350f7b4cc46f747a79a4a4cc468c40a1800a) (q (ReplayFast.packedGroup 6 0xb60288601008a010c014800b029254ec01688131aea01e467d87b50f6609248fb91bd287e2124219935d1b25204ea9d8051008a00a40a480790f6a1ecc8fb91bd1092204c9e083c51ba639fc2198cfb04924d72409c0450292166c2eb82071bbe099c261c0110026176419585250c661b142e086a7267a19cc05f8674862b002418a84c31026220411081811c3528ee365930492fb175ca104927823e047451d48818012002c00283150986010c4098d89031608846be4813882e363a261c009001600140218d38862b10140058005008600b66c081811b5638ea004c07700122aec98b8009805a130c6fd88131cbe00242fd8880801300b42618dfb00a20024721803100ee052418a80791bae1ed42f0825703fa47dc11a82c10586362c5a58e90902700b42618dfb00a200247218031029206540cd8813001601bc18a8d5d00f2375c3da87b304ae47dc8de80cb263e10cca0e4813876e00b400481990336204c6eb888b83b6011401348138012130c0168dfb00a2390c01880790f6646f44248e8d0f6a47dc03b819519f650fc124843326520322261c02d0012065c6a283b71066010c6c5817f0986387c0279236898700b40048e431a8a0edc41980451bae175c0218d8b006205240ca807919f61ed412491f7244e0f141e38b4b03d610cc2478e91054a03242ef87030e0216dc3a0867700ee4ca436843159c86078e2eb8031032a066c03c8cfb0f6a09248fb9093019500b66a28009005a078c0058043008a0c54360888b08b625f42e48927270a4ff46ef8d930bd605fc7548e2705e64ad413384c31032207c3fc87ab052207ac1c9922289874e145a588131d4a4e6426149278016065c433886d23ee489c3dc83c700f2013c4938d7312ee54c4a8e49279a56249a4bec1971b9636042e58e4b0bd2185c4339227248e059c4be488b8d82011402183b70292343c6e58d811aa2172c02680790f6a1ee4913886d03d6185c15685eb0bd2393c729888b1c95343e360804500860edc03b8149032a35b49268433020603241248d3f0f6a1ee4913886d10ae4e149fe8d750bd62d2c6874d3f80f201340bc8d3e9adb065c40f91f70f76219c03c93fd009a013c2f58d411ada0bf49764d0f9bbe379c6f1888b8c661b642ef928a862b00240f18043001600b46a2831500f201440278d791b4254c40c08df6862b00240f18045008600440168d450f7221b444583150f7221b43da91f7076e05246f78d0f1af21b04319860716964ff470385eb0bbe382c36c85c0862b1ee443683149117372c6e185c91fb9078e0168d45076e06640cd8833219a10cc0f1929100f21ed43d991f7237a49346e58def03b6222c013806f1aa14a460cc819b0096014401381db1b85078e6a283b7106601dc0f18230a19b35141db8833001201dc0a481950336032c12b8230805b35141db800900ee05240148031005e00b44198dcb1b02178412b81fd058208d26b4c1851c2d351603b8197219934ae08f81ea9a3309240654881805249d2004c0050012351403692911ad2220468c8df32872380a440c0051a8a01b494880091ad2220454d8005009601e43d991bd27f609b42f792751ccd2206002804b1a5637ec746802b11014a460028d4500da002494893971cbe34ac6fd802b26614e5e6a29291272e17b454d9274a72f0024002804b0d82397c692802b08224ec299ed2c71f4a04f2963c52d06660ce429986e30e821d9a941c5c907893e96319875f1b631b1c3534d6987f2104472f4d458c260026002807700ea00241184d0f9bf6380c9c28dee801301dc0028075046a01cc0048077157636c4963933c801301bc03980750096343c6958db11aba37ec6a280089a1f01bc29b852d08ca00640a486330bc2006c30385c100de01cc03a804b0d823e946a48d411a1e17bc01580790f661ee48de886d25fa185c6b685c70db235a27d2c07300ea3e943d991bd271205b46d04fa59f4a4a0a99ec1671b154b4644386eca50705b4689525b836636c2927d24f24af495c0e281cd1225495e48181c71385493e0ca8197127f24c447881d3127d3a2607c80049cf74b4472f4e63801600f4002497f8332066c4bf4e478656149433c86770bbe1d3a711c199033616e42dd80269bff14dc296925a9b6b14dc296925b000900260158fa5011a00243d94d2fa37e07a2419c1990336077403a80268b43010c06541498b42149429b8445106605246978db50206376e19e832b032a066c01e825d019536d62d081491a5e0cf41958d6184ba186267dc5d700761f7e3ef81e8906716840a48d2f0a6e0cf419581950a4a066c12e88331173111406548338b420524697833d0656097430c80f919f6010c94146198a6e06542928445019116860a48d2f0a6e0664292819b03b601142d08dff0c3220cc0138e47088a0edc9508e63117203e467d8031266122e60a48d2f0336011429b81991066076ca958026906720cc45c8db4906720cc29b852d08c2018c0b68cfa917320cc73186190b4237fc03593e11ac120ce02586190b4237fc034806f00e633ec6b08db51c8e00c413590d900f23a243d991bd04060b6c1138e228c334cf430c8069117118660a48d2f008a076c0cc819b1bb6009a2d0c8330b4233ec03386191bb70edc45cce4707da398a2d0c5a1106714dc2969257029234bc02281db0a6e) (ReplayFast.packedGroup 6 0x14dc29683c324d6184a3e2ce351bde4f846a84613832a066c0628433018609240cc8613004e1b0446d4613832e077430992bd04ce1edc2e5862f0f7b38d43348dee8f6f14dc29685250a6650246e1866980be2202317c03b1a310f0e29b852d078516765a582ad26b510d60d2843500fe001221ac1490a6e14b401e802d078703e423041a5884604660a485370a5a0464362845e823300241e1841d19d633bc1f581490bb2167467081190c66184c0d2822719ba00ec7f687dd102a078c21a943e834b17f40a4863300121074675809d07d617640cc832b032a0ccc0cd819719ca18bc0d281db04ae0114928802707423012317c09d0bb208b40ed8257008a07f433a94fb0e8218ba2cec009078610746758cef013a0fac0a485d90a6e14b410e82210b3a069422f86d90c664a2c317938f0a0a4cb2317cce506560ccc1d18d0b0d860e644e441a599ca337401d85d7068214dc0cc832b0a5a0ce429982cd1a0650f43f2881d078e2d2c24781a519a9167611083b1083a002468385f7083a00246758149043a337401d85d70c0607741f585d919ca167431787410cd2207c3d581e312fa092466a84a9147519a601d85d7287e0f1c219848f265d18be672832b06660e8c68586c3073231a22cecce51a0e33740eb832b067214cc1668d030dc61b5c154943d133e1f7431785c08787052454f953c83c700ec2eb81e8823333bc67f8ceb19c20fb486b402d832a066c061802b8cd20312004c149001200ac1f58a9f005a54f2050c7c508c900b601583b7005a20cc19e81990666066c050806f08b651244b1802704fe09b44c440a180560fac0a480090c0217647d58d14805704640508009005608846b4402b81420464015802d029200242ec832b032a0ccc0cd8df300a2078c0ed82571c6a089c06580311c2e10cc03c87b50f6647dc8de83c3078a212494c848f0ba6399c7378e6b1ce618cc36285fd0db24cb436183990b820e8c4e441e3823202846f98051005600b46e781e31c690466015802d0012065c1db88330b3a046440987b71552105c0c38e3a8f6f0edc419819b0332009c0ed87b7006201e43d991bd1092116c3de47b78f6e37ba409c051009e368497781871bed04661db802d10660464028804d1a91046619983b7005a20cc19e827d033606642ce802703b64b3c01580090292046436288131aa237bc6e5826b005e25ec4c2807907b21b0c3d98e57237a4e3c98f85f91ca5204e0ed83b7005a20cc01880790f6a1ecc8fb91bd0f6e204c219943f078a2c14a134813805a0edc41980090292076c3db803100f21ecc8de86010bb206540cd80cb049218b467d83d9160a081c10185f905ae1c846f347b7832a066c6e187b7102633ea2cec02b001205241db802d106606540cd804b00e601bc3e295130232095c11380cb0866261c01880790f6a1ecc8fb91bd10f20f0c1e288cb091e166c51d82071c1e380c2ce86c30d05261e6d381731c25232e01883c50b36174c1038e068f8b18042ec86c507ba18b208cc1190f7b06540cd8ddf1c9600bc67d807904921ed406591f7288104660ca819b0d66046412480cb08661edc42493f10fd91ede6e18def005e261ca1f41199a3e370c67d8dee8057052400485370a5a001457a802b00de04649469332805702840028af50096006400d814900121764692802b00f21ecc8de861300da37cc4248e670c661b142fe86731a1e170208cc02d000a2bd4025801b001201dc19e8333106601cc037827d01fe2a6c03c87b5044e046468981731a35046619c833305fe065c08c8def1b4235241d7843b011a232c528942f151504663db81731b4e04646a047b79c26353408cc43b26e50286050802f0062372c00480a10062089c0c28e128143028408c83cb029200242ec852d0c661b143db86730cea10cc124825701721f1497289d700a633ec3de49d78336065c13d806d01ed1f1602989d71b951ede01681190292002436285fd1a5634cc02980790f6e20dc3da922723ee0f2c3e285d90a6e0654296819b0d4a4cc493a859b0bee1184a678d39019610cc1e28e5308ee3e943618e569a730524319832b032a0ccc124825703d2370c6f3928b28963e9417983a3249d34ce0a48633079614dc29686a701ce1182695c1950336031433880c28f8b17f436286330b7a16fc68792ce82330f2c0a480090bb2001400d8019023218cc36285fd0b821f14687cd0f0c660cac29292c70ebe04f23e2c149001204642ec86330d8a2bd4339411980a601e43d991bd000a002469587c500e249d42cd85f31a6636e4a268173023134ae002806d1a551f161e587c52a26513a695d33124ea17cc7014d0f8a6e14b468786a69a330f148f881e89a1f03cc230481388663462261c6010016001419e83330986116c13e431584ce2202016c02d2a7a002418a8603005a002c00281490a6e14b4261827b08c10c5618a802d0016001402280290292002419e8195066637bc6e18df300a60fcca9e85fd098609f4073807919f61ed412491f72882032218ac051005a002c00280290292002418a953d0bfa130c1338813110239bc2fc942a910317ec9bd4813829200b400483152a7a17f400885d9002618cc2e0800b000a010c01486d900a201e499887b51c6a3614a8d8e6a862b10141fc8e34805b002c002804300120c5401692ef24a5))))) (q (q (q (ReplayFast.packedGroup 6 0x17ec2ce411987ee0462692c1952a09346e2eb93e29a330fdc86a4d158bda506a689c4031f2d343e20190d89a0f0fc47f5467d801a19f2681c379292927262b289c899ff171ca964935869e24d267bc0df29d133ce1af947681ab043c06a4cef80ae4c7a57ac56d15e92b961bb8ae499cb15c49a74ce1807650fa66ec6051f49336602f944e99ab15148c143a586ba0e92668c40926492d2e01c8b4a994b0d948b24c7d8ab65162430c05d10c121e61c093d0908b065442241c18afe070236ec5e110f10aee15d86dc98f70d7463d4c758ac25392602c07524692cde0d69503018d2c160d581ad011e484a57ac37b0eb12b962b4944483830e2c07a81c095770cc4192825c8ce310ac2ae867108952a7e3c89200953715d4531c7950b2928ee2bf89d781ca46da4e4c4f12391261e1c2903292c716041c7876692771a540664929a36e2aa2465c337064e07bc12e48bd84fe0a0c04794689117222c23248938abe06b2445d2bd00de117a440c38f281921e6022825703f920ce2ef95348f8b17b42e492d90062219c43291f724c20f1c27a9536842f085c91d47bd8086068c99c93268dbb042c36e47b7a3ee489c86d462f8aae10ac984461380ca48b22cec307262a4b0a2c2c143028e2d52261c1990336222a249c4d90e3d10d62ef932e8667070c0e58a42834b0a94380411980be411a050d1f7250502760399530810b4eac103402d892231fa004c1490a6e0cf40cc852d0666066c0048119005a33cc0428cd1034a124c67783b719d6100404e8ce104fa09ac21a84c312f6028401344c3801200b42498cef034a0524042809d19a233841358435076e0f74199833d04fa06640cd8027020622ea21ac5370a5a130c232409d823200240168cf3034a02742498cef19d610041db84348927021463a41a5805a00240428cd1023233cc67b86c1081a069467780590bda0f4c7d68cea834b0464004802d19e633dc206808519a20edc0d2883319c2436467541a599e633dc20686c1013a1494299800b008633ac2138cd5095a43640d2849319c231f49ac85eb0bd2341c67f869905e64ad2042c009005a02140378cef023233cc0358cd9097201b467085fb0a5a14cc272804b029214941fa90d7274221f467f88291a0e1fcc302944f04ce3e942c78d0b0b0a32b2042c119001200b4679809d029214b429281970b2233ac2008aa90842109c1db8085086b20cc10e822100863374672936719a902161db819719e633ac2008aa90b0e06640ca819b0c5602146758cf3013a14942998043098633542568cff09261acc6524085804e243c0e1893a805b00b4042818f80c63a22042c149023202146e38e630a6e0cf40cc852d066614940cd8591031e0edc419802704fa119421a8e3b1aa237bc2c3826b130510d6199833d04fa100c2008e771ab237dc362826b130611c44c2418f831e396c2008e34831f0fb41fa8e3a810b00b40438d8e805b398c0cc819b0c26001401681dd004e0edc1118084805b398c0cd81950c260014061824902924a842198879086a0fac0cb802d257a063c13387b7062a1ef2016c613000a398c0a4887903360cf40cc833304fa00b458288bb117a009a016c43507d605247318613000a4a84219819b032a030c124802d0332167418a83b70836390c01386c111ad184e03f84348b3b066c0ca80c304924a8421983150f8910d67318dff011102169508149033606540618249086621e40168119010a184c6eb8e43062b175c31741638bae00ec2ce41198232058c7318069083202240b1811900d210641db8e631066066c0cc8027000a05249a383e909b60ccc18a8e230a6e0cf429680f904fa119454f8d5d24b610d2409c0b90ce510d60a481950a4a065c47681d1039e24ec4968c0126d236c218ac0051cc60cf41998197011203e413e84351aa237bc6d3826b062910d60cb83c388062aa218ac1b31251058e08c83b7001205240ca809d062a0fac20b8cf719d61b042e48163106600a4021804519aa33742ce8d030bbe0f0c21a8867270a185c67f85eb0c664a2c36c8d06886b47dc913924d03c610cc12480c887870524004831507d60464675841719ee17241db8163106600a404e804319aa011466e859d1a06177c03a81dd0d820664a4980b3078633fc2f4938526b2219c247922703d60a9438087030e8216dc3688e4687874ca408c416399d6105c67b85c90d820fac67085ef21b24ff46688865237a116c0378ce10bde0fac0cc819719fe224c136805b040a0f6466c82d702c50c5608c8009078633dc97786010292176418a8333067210d4037845b243e33fc9d980e71026088418192069027341c2f88cd9032a0ccc19c819719c20c2402d826d05c21fa459b81c515c910d60048149078633dc29b852d153e11921e1cabb1b1d0c566c780090292046418a8abb19ed0c5604e85d90c020c54016862c862b02740058a9f008633549778cd90a6e14b4232818f044205a467241a5813a011411b4119823206940cb8a631551046608c81a5032e39ec55441a5823214dc29683eb086a069473183c31cbe204c18a8dfb08c214dc2968e8913ae117a18ac8130336065c02f93e11aba3a2418a80f69027019c0318dfb27c235721e1c8130786220243cc195033621e21e1c07d07860012440c149032a066c6da887984ae030a409cdb507d6) (ReplayFast.packedGroup 6 0x548e1f485b1091931fe27d84ff18fd5416a82878b2a3b0754a8dc1cb16c136268ea8d890685544e2d885a50df9224e05b8892aa2302d4082550f835e009c28f8114949b072c0ea8a4caa0f13dc27d8ca29ae700546b9550583aa1e2c6308a9c9c0f07bc70354eb8ab63292a72c4650a72120c91b50ad870e28ea630c0e525892c6e2ac86f70e9d0d166308383240a2afc4eb8c61068a2c6c856835916fb2fb41448bbe96372c6c0e18b7c98c3305c55f89d729461ffc1ad945518c231d4a5a94cd23d651c42ef80a30cee16dc2dc85bb0e06484c94ac07b252931865bf8cbd18c215b465a8cbb17da325c1a794dd9a0653268ed8d40a9472dfc0e18b1c93af15fc1c089d6a943082ca515373a3b61cf2173c34305ce09f26f9c1951be52dde1ad937296a32ddc5a84df38ac237caa4ac5e30dfd523e2ad81aca90b0c6c18e82a29ca7018c7298088a903178c38254778bc207f270fc1f11c3d3eb61c781950e5e0da48ea8faca8df0bd418f5469803a005c07b545988b6107aa27c0f3050151362ef8704a1570d648554e138afe384aa24c357074d36ae2bd8daa8e2f0d9438b544587024c2a589c11b1625218e0ec88630409223621795071119479e21c8c768e7f479c39f54418ab64c22a1fd2c727451b7e30586de98730dd41bd8c388f4708ec1a587a2a8770d6c8554e17852a0c3c70b473f869e1cfaa1cc5a50bc2436aa17c42f0ced47a6006801d027132dea669503027132561b490aa977b47a431993a0976b2ed464c8bc10c9a32da5dacbbd0c922ed25decc95177950ae2bf819523aa157c422842b239a19f2a00c1f12801509e1b38342a843044429c4e678c4e399aa0ec25b0c66178433942e5861e0b92a0dc55709614e061b99380a81b15f42e087130d3e1daaa00c0bf04b54e3e631938f186d4f1e28e93c6a7f7082c1c291e4a7e3122c371531fa63e30da9f3c73105420d0a9f1c01d001e03129f0c01d01894f5e3748545023e5212630cc6119754f061be94a09627047c58953b3869e35029d8c1db03ba08ba9d5c03d01894e862d286a6a733051c956539786b20e9a9c7c30d182d4dee31586d2a6e70c6c1d1535b8c0217029acc57f064a46da13ac6d929f21c7204ac27501294d1e18d83a8a55b0ddc38692ad15c948462ef9210a67b177412f53398b4a1bfa999c5db0dfd4cbe00f801101894cb62948446a64f011402182caa64b30dc65e931f8e1a32b2350c69b0d4135b62eb8d6ca62f18ac11b52d3801604d2967c4830a714b1e00a800b018d4ae6010801301854ad61b186fb0ab21d4a948c61f07b6108a946c3eb19c136e66dc8c62a4b748540d54c958c9e3252906c42b24193e5e07a8f9696ef051c0a08b76a4a7077c0ee827ea4a310bc984524f8af21daa91bc69d0d46170291ac5af0ce9488e823828082a305440a58026a07b010c02282d09ab33564631463ba07a31d204ac0950c7547268e48cba9f5b15840ca94b51f5a18cc06651c9997a1dcc6314dff891214e233ec57f239637fa30ccc7d06c206542af88450cfa186469c51c783b60784166518388ca118c217946ea2cb15a43868ae509ea11fc0a384c6a1b708bc11b8067242d436603581589b9f0e0c6e750d588723382866c381236d36d62158db4a127182c38e50478c1a1c726e7c78b1b9d410e2c091ca9cc717f4731503d858a5332819d2bd00164a8a7f5c561299a0b143a94fb780c6019c13e4fad8e5a258c06685810c0a37ca7d5c35f03f638d27d2c6090d4d3e5e34c82809d53374ca034ea59f6e0b7c7cc4e9187b6118a746c22f0d960ea2744cd8b0b8139fe3cb83a8805700ac12d4e7ba47601ac8db4e7786be04ac05d81a69ce722544518ae49cdf374c0dc4e6b80ca0562733c6210b81398e2ff876a9cbf0f642bb845e9cb70cdc12d4e578bfe1c72729c00d01ed393e24685389c971234a834e4780ca057a71dc605261e1c7271ac03d04b5389e11b822f00ce4ad2711c5691a05387e05d825a9c3713d48e44e1782820b92709c13f2475383e64284fd194d35462ad8d509c17152421e873c9ab3356465d4e07853204241654e03866e0b4a39dc3490e7537fe6e991b69bf714dc31f4df783de097a122c2451b151d0e3a191cb29f537ce8e5813c9bdf0e246e7c6951b9d379e1ec84629bc707846c44ddf8d2e03326ebc51d291d1c5e06087169ba703c49694dcf8afa1da2076c0f301d9364e0cc8299238d03be0778d929b9713742864d498a5235226e3c4f5194d370e092812b004d36e61888c369b6b155c2224db1892a4d626d5d5012475369e20c84609b4318240ee88330b8209041a182630086388a6c9c0e9004d30be91d91cd02bd2d46617814316a1363e14d86e2976b192c5da4b0b8a9215345854d8b885e18fa6c4c299004d1c5e2af81ae8e271c5c3894619824a009a225c5250a6e18642254d81835636040d64d85a3aa410c1a14d818086031a6bec1ad0356010c95c4d7983de08c26bac3b9207935ce00e815e9adb46fc0f54d698afa1d926aec095048d0ace15983429ab31df465a4d51825e06ba350c6a10b811c4e38985c0960b156c5824d4d890612aa6a4c2410c7d31f61b08c7c9a8b14bc2224d418c92532269fc1f7046d1a2e34586910b8134e61b081aa9a6707bc11b4d2b8aee1192349c23d04b91a3634686930b811f161f887c48b3b)) (q (ReplayFast.packedGroup 6 0x4c761148e9510c6398410d8dfd0e621cbc1368e8f263a0b5c8ee55a38b9a568a431c2290e6614d41a0852b0a46076c1db8e4510c63a5436f93bf0b8617842f18e791d163a4cad1c49108720f02431c2290436089472283af076e37f471087330e620cd419d81db0e1217e416e83012b4217042e185e10bc63a2c7498b4b0dae36344318e8f2b465696135845b1abd568e6fe82dd0bf201a410287ef10a21c3c25a93f70c2610646d981771cf1218e136863110c556866fe82dd067e0cd4303827f1d1e09b45e583df08322f3473c84bb030636cc3098d8cab3f22449c98e9cab3b17b42f78df4ab37398472283f319f156562e485c71ca14ad61ae92b4810b017c0425593849a07a2ac6c05704d602127afc24d1ebd26060f489810525561e1ad81a68c1317f43048230aaf3017426083d6aaef0fb421c85cf07a600041e254178aae505c25840858bde0212abac5511801558691d8aa8aabb15d4a9ec381247554be3598d1eaa2354448a4840122ed54461fa83ed22a9541605b8448a9e7018c04454e7805e01e2a21c05100f14a3e2fd928ea7e30aa412681e6a3e300ec8f853e79dfe05c476c539986b6523a993c56f28e54bfe552846b15592a862388aa0a5a7005c96951f1a3e20f226d5c3811b554ad63c9874ea4b315540d751c7852a4e62695c3a907061e5a641ccd50dd2510a5e9c37b036908ce69584628093320c5e98361009254142c1879b04661b2c7f5423397a6320c2c195050f361584aae83610092567405183190356040c16080e101ce08c41199216a16f016492c4b0b8a822c2a34ec2a127e1091634e8244a16b0cf400486410656098281ec5a529e522f692988bc9e5315dca734e8980d642da69fc06b2169320e18e804899030ddc5e44bd3aaba32045e9462f83324f9a024d55d00921e445e94049809218ba5e9d51d0e8703940814049aaba012436489d717a6040a024d55d00925444aae80491906160ca8287912a5e1d0a641d5050b061e6c640c61f2ab9012602486c92aba040c0728bd3aaee547237ac4db2b1904c609880ca8ccb0dc41b7836d17a50126aae8049076e041408180e101b6114c37a83630cca1584a98956c8ccb32043328741207a032a640c3b70d9a1804aa883630196551481e86f91d110126024955d2a5e118a496c1d5039624c237ac0490c5f5414abc42338b6616d46e1404986ae08cc365958704661b2caae959b01c2039c4eb8791009210943e995610856117c2bb8c832b25189678684031e5108ceaae82330ffe187e4eb82d58396074456d42338d9a18acaae959b01b6275c3c88357009204141d0832f2a8a31f455484ff03962ccc5c38b7516de0ef4327914c8263007409a4049aaba54142c1959b0092190400482330c3e160caae959b009208cca8286cb0f360d8c33287412aea036c0708131020a31f4aa242338d9634fc11a86410012036c07080e70f2208cc3e99206846708ccab99575084614442bb84810c5e549416a461f88a60edc3cd872325fe0d8c3a0874708b24c248e384830a224a44a7e41318b32108c2888577090235d425881311bc50126aae959b01ca54142c186cd00921e6caca92b50b32144c28695830c3e18942bb86f31aea46a42e081cb03aa24b2024d55d0d9a566c06d80e10b060d5c31095310c56189c28985110aee12046ba8e8905aa4bbc6408027264e012216acd750b3246a42e086f509620b54a9e559d820a5572478c58311e154a61dc9528ab37040caae5599802a002c06547438e86199c36648f1a4ae24c40e988f0ab2f246c0e38946ab2b1e6c95a92fe9bf73014231474386be1b2cac893c71a9255a41db86010f361d0caa9833d1bf53526295853508c91d0e36493c70c021b2c1db87431a92554aac9d567155156463648462ab1f15dc272558d80e60fa2ac5c60f0b813a260f08e88ab131584a6682c92b05561e1d09557046934ae69583e8aab710acaad4e89866e0a6c74455858c561b32ab3d5652acd1d0e333835f0c021194ab48521085e1d0aab3cf0d2ace3ca2ac1c3630ea55606197832505991d0e1b187430ea555fe0868134aad3076cab4557d83aa2312abdc5610ea555e62c1879aaaef1f4ca258234aaeb108c28955738a5614d422f4d5186c23542ab8c485190155be0e888b0a53f0a6c94f556d9b8606aaab5c38123695596ab2914b07e645baab4c1df04b9559e1f88f1aaacb0ffc205913caac7481c0aa8c04aa1f0d846e18de32a1d558611a86cd2a4a485aaafc64100115576a82955d0b061e6c8da83812a8d55763c89526966f15848f5808f166d4c0e2ef93030cf5556e3658444aab31c3462e555786fa0dfc903433386662952aaac1d1148d554e1b194fb0ea555462ae84449c9f0a64727554d8b525532aa7c4390b9e3eba727c33b0536393aaa5c3611bc60b3c16681db1b8555262af8444aa8f072c52a52b3a566138a119c1db03ba08ca10bc60d2566085aa98c1db2a6107d6553846b155d012609881f5009122ee46088bb050e22daaa2d3270195550e059802699030a64640553f8b5a16ec33d55258b4a549294fc6f5253d320e27b84ff190554f60948026a8a7003400580f6894b1294a29553b864a1daaa99c087020554c60ee822caa2b54540a4552f81ca5472a95c29905a510fe21f8baa857b481c11842b3857a0acaa93c1d51539) (q (ReplayFast.packedGroup 6 0x1cc43978e56811712a437e405d84da2f3202cc08b00ba016411284031b5205bc70a43d5953a07145234395aa3a0e540e481c315f90e565ae81cf15ad0c8e1888c68811701641f5822504360cd419d806501164ddc180832309b64c749fb8d488647016402e82d9881a100c71f426997862fc41438c6884030b74068c26d17a1022e02e805900c30fdc2018e3680bb0164112821b04521cbc7108dfd00ba398402f85fb00c2034416b82dd1d2a022c3028e8f10921fc441394050e3d022e398872f01161c92068ce21065a0cd406883a1072e308a068cdfd1cc20cfc19a833b06020344302827f1d1e09b4710832d066a0e841cb8bda81a31cc4397871b0117391426e83ef1cf1018611482251b6605bc710405d8452086c6fe822500c201746fe8e211b660b6c19d833505fe0cfc068845b04fe022a068cdfd1c4236cc16d833b066a0bfc19f820080c308a410d8dfd044a388402c83eb067e0cd419d93771d2a0c0416e806101a2080613e808b9c420cb419a808a81a30184114821b1bfa0894710805907d64ddc74a82dd06760cd4180833f065a116c13f808b87420e5c5e440618452086c6fe805d84da017202cc225043608a419a833b10c646f402c8e211bfa01846d980d11cc2022c9df84191d2a0c04ad086f481a30164114886304363fb46fe408b80b208a443191bd044a388410d8dfd00c236cc398872f0116357c135805719de080c94c85e705ae09a474a408b8452086c1128059076e218c8de8e211bfa1ccc19f8535068214ac19a852303b6116c13f8e8f0bea09b4102808b05ba1b7c74a408b9d1e391473c85230a6217842f18e8b1d2612ac24886ad0d9a2f92030c05b10b60b6c4248e6104060176ad28e8e80b3218c93091bd044a086c19a833b100e219c8fb805905fe01742f7938900c2022c02d92c31092353c7148e1d060e116c70c408b8e6214ac39785311b4a350c6d7808b1b7e03446d684e500be1c9442486051b7503463998535068214ac29181db076e1b7c2f085e31b5236dcad18dbc811736bc16e935101a101869c485ef00c236946a1808b1b7e0b7499080d1840a36b4136845b1b75022e9df92931b5901862f792c325fa38bc9df92931c31017610d805910c649846d180612b3a37d402e83d280c3016410d8da3044a37b4030852b066a1064ab0406182ee37e202cc21b100e219c8fb80590bce17bc100959c80b3089443191bd0e621cbc02c806127124e4416b808b01a2182c134c4e10e49034693091bd10924e4416b80d10e621cbc13487250c0a4a4c7344269896a13741ea81891cb90346398872f1c52181439284b509c20f5470c408b90c646f442482250116353c714845b1fda3862045c863237a212493092991ade3aac22d92931ce1018602c821b10c6498403083d31be9018610d822500b2218c403886723ee1f0402083350676076c03083010402181c0458d7b1be24bdc6fc931d1a91022e3038e05076e019430992152a020f7c0d8808b0112035c6a5826f01a1080619d8335043608940308301076e010439987310a4614c40ed85c11be2178c0fb8e09169635ec309810909b6429a030c3b70e6614d41a0852b0a46076c9df86df1bf217842f18df11c02568c70440598452086c1128863100e219c8fb91bd0e6614d439883410a56148c39781db0002018402c83b70c164efc27093770dbe1c9404385e10bc607cc16b82011bf237c42758e0884034e2410282670402356c6a984eb1ad50806196833528b21b341d08a6080b30004431880710ce47dc8de805900be0e5471b928308663ec47f88e651a4e095c97c405984360894100806110c6201c43487f924c201040ed805904ce358a02cc2691bea01646a5820100ca0cb419a83a1072e0b6455489b70112035c0a842d980b2352c0328087064651a416c815a864701646a587310e5e05540a58dd30b661c6a134cdf506460802030c21b044a218c930806104d10e569c4805f1aad09a6100833b066a0c0419683a1072e09a46fa832382f635ec30982d9896a498a134c05f1ce20b7461142019c32017c6f6406186760cd410d8225060204fc03b832d0e4e0f2c5388bcb019e4c7422d858704020dcc6f68ccb1c1a01847028d6705b209a419183950742310a2c3c335067e09fc19d8301263a161c5f08d679bf237b4196852b066a148c6b34a798b221c8a2c3d31d1d0a2f8470e852b0a46021c2c8858714f13a1698e832d0a560cd429182dd1d0a2f846b3c087074216442c3839715312f2e538821b044a218c40388690ff246f45e58d67271235bc16e8d4e9acf37b46b1c6c126c92f2e1008bca94e30edc19d8335043608941808863237a1ccc19f873103b64b9c13e8a7117964e241368d670c0e17046a985e123de10e46b14bcb876e1ccc39881db1a9609bc70286070b8237c42f091ef08723802538cbcb010e29c2973c33b066a086c112830110c646f497382052b514b9e19d83350436089418092e72b5337b498e81891bf14b9e10d822504da0cec19a8301263a14c4ad492e708b6184c7408e4d25ee3652ad4c21b044a0cec19a830118514c7620c84db1149218e4328815044a086c11483350676201c7108dfd10c6398402f931d0e1221f494c83011b661fc4413928f096a184cad3cd8d02f6388298ec22904362194403881510c6398498e86691bf9) (ReplayFast.packedGroup 6 0x33b42e185e10bc607cc0fb8cfd1a0a1adc30d886710e247dc22284390782102c32886e91819102e3968c9f0dd219145cb43d1895600b2100c059040233b402e821d00b2080467c85c907a217b43608d151a26219c4328ccf23ee4984abb840b0bc233f2205c5ed0e661cb49c69577000233f494182570d090f4602e821d00b2080467c83cb24e108061fc820085eb10cc4a9420180ba087420580530796391401882f500ba087410042f580a61ecc93082f51d2a17dc1e942f580a60bd425a83d08d0b10cc33d440b87fe17b4029805d0432102c70a886f006223e2205c0531a0e102a2e3c4dd05e9102e2058e51031605fc0b98e3f1b0636a425487e685fb1cc4397860d05fa1c92205c3ff0bda014c3d242f58e621cbc306871a80bb016402e868505ea338c6f8840b0b8e37d49cf886723ee0bd4342805919c637c4205805d11ee38245a58d7b008e26b424782c1027204240b68da28b8f102c01885c71bf223dc704860b1c1a33fc433886d23ee1ee44d68b4b091e35ec02382c102720424a8f8da28c171cc4397860a8b8f0edc20587330a6a0d04295852303b6171c70686df0bc2178c7008e090d6e3fbc66846ed90ce186a2e3c40b0b9200c4398872d0bd654b497b88671af647dc16089ad09d6123ca408e0887bf1b7408242f580b21a142f7887b00ba26a443291bd2712334c4d982d724c2219c47b8d050b8e0bd467a86ed19e2103468282d7110a342436b83b719ea47dc0ec87330e62148c396853103b60f7c2e08ced095617841d7849119fa217c655864307810f7e16b88851a120cfc19a860704fe34044f5826d07be2f82442c7310e5e424a376c72f00be0fec98d928f2696342217ac68500b221ec02e85ef135221948de938919a626cc9308867110a0bd468492fd19b629c4678805f280a33c403588f71a0a1b5c2e382d7065a148c397922d19ae06ac938928f0e1a2c9c08d811d0dd929c626d845b13d70cfc19a872f04fe34041368bf30e1a2faa4d9c205264209b45e58cf085eb26cc16b82f525d2336a4d9c7310e5e124c8ee8cf1279634024d4c87b00b2017434285ef0d8218542e388f71a09182e30584d90e3521ee43d91bd10ca1a1402e88f7135126b62e4840b266926a6aca84111fb9269e12b867a90f71a14208805d0e621cb443d8685134e21b43dc89a900a21a144328849271239346a9845b1fda38da4d4c0312885269eaca8fdc91ef1cc4396887a90fb185c9bf944290f70b0ca4a47ed8c0e3982342c87d00ba089c02c8cf91bfa014447b86851d1e116c730933100623912342c72d0e5e17d413688490d661fa43f68393106e21ec23d86850b061de43cd8e9691ef01741138dfd0e660cfc29a87310a560cd429181db04fa357c6a484612a5209ac30385c11c8a178474594b308722f8a43ec05d044e016467c84051c891c9e3568d1e8cd305fc6c6420180b2566c03c405d80ba016411a405d93d6016419683350676017431085ff0c460c041008869074630a41888c4287e7536c621420183b6177461a833b066a0c04196887d135a21a41d189a713ba39d202ec1db0bba30d410089eb00ba01643998731066a0cec2e083f31c6e37d401886690e4e23dc18089a91ce123de398872f199519a6398872f0cd21c6c26e818b1cb9201e1d188f71ce919a66fa80511ce24cdc3f887b900f10fce40383f3136619a419d8335060226a4538872f14661cb45168a210ede21a470846699c1a2794315866921ae3aaa4d9c80707e61cc4397871b0e3a12d426e82d71366062c6fc49b3a7de4a3a403c7310e5e37c42fd88071caa1c6c38e84b509ba0b5c3939321262a54da403c9b31be1080640389eb00ba01640ed8cf90bba3104671833f066a0cec2ff85fd0602342413f82011a01310661a8cf119c61ccc398872f0b8231046848a4f0e4e332e26e871a949f17ec02f87310e5e1c6c527871c9883338c4d9c33506761c2416e8301136530d63998731076e4d6a5e5c45b1a012f261ff8053274d2d761db86de8f4b1e949c94ad78c0208d24f5ce1500b208d402c8ce713d638641f98ded03b6177456b85fd16b92b5e6f687330e62170456b8b5da1ae38a256bc66914e318ac4f246698e661cbc35382670cd127ae399873103b60edc4038e210bba4d6a403c0590c2208d202ec33b066a0bfc02c833f0a5614c411a8587100e179c31085fd0c0209fc276805d1c5e38346df8eab05b6034202eced7066a0cec17f805d13d60cfc19a827f1bea080473449eb867e0cd413f872f13d6368c70282df09822f4461a8681186127ae94c82dd0fe2209cabc80d11b75017619f833504fe0cec17f8ded1b4a386471482e1098201724d3c2dd134d277672c83f31a19269e396872f184630fc42dc7731881201e0ed833b066a0bfc02c82350bba161c39987310b8208d41db833b066a0bfc42d880710fa269c4d6cd091ce20fcc72a49a793660b741708da490fb338c6fa83f31be1216e1db833b066a0bfc19683eb0c56216c43483a310fa38446d18e0d07320b7c4d3487d90fa26a616e89b290fb36fc75a82db0d8626b2434c32d066a1cb4397886387421e6242dcded1b4a386443e8e2e900f14ac29883b709da0cec19a82ff0e5e26a44ee89eb0e1a38bc70682db1b7d1c9e3938cf51cba0fcc71f47278e4e33b41fe8e368e4f0fbc2048cf08b0f)))) (q (q (ReplayFast.packedGroup 6 0x1cb42dc85ab075a47dc913885f19c207b43228433049219ec75145058e5e16cc2de871d062e07544e741f78276281c72c80591bd6174c196872f067616cc2de8815054a0b3443083eb0a0a20e438d881b03ee3ad2430c9e5076e39d472c83f113ba08ac74b4815933e01646f58e590ba60edc73a872f0b66009400d85bd055238c463b83eb0a0a20e438d88151d6a49844308dc102be0bc49498e1098ef27941db8e7512cf0fb472c48eb80b237ac0128013054a0ab409c8d9a827739641dd84ab02763a1a473c3b907763ac475985388f4f1e9c6a58c770b2d1e9e6a585b30b5618b46ad85711a9616e42d583b70036004c1dc8021249610842308c290b2e154c2aa85510cfe1db433980c51ac603dc35289670f4e23ac47349678452097a475c9671ace225445188b5191a23aa6b3d28910aa23d26b1c013249615440108d5b0aaa03142dc85ab0aa619cc1db84211a96482c114825f0b2e30a42d985b90d4e1e345308d5b9a9616cc2d583b70c5a021c2104d578036004c950800493eb1e342cb49eb832a15544f549718ffa19d24b3c96713ea193c4b849678c92192c4b34d4b8dd60edc20f89e49a8715bc2724d29a42e08c2683c6eb13c929c61c09424910f0dfc93746eb8dd629c4200888694e31bac20083b71a0e29c4115910d03121baa683c3f50dd533fe1cb910c94f315542c948c58ba2564a443c3b707ea103489f46eb94e20edc4628887044608ac67f8d0721da29e43759511073234a2375c6a9110e1b2436586eb26e24532694c9cf14e22314443822b075129e64628a79110d341e1f688c499ff0fb48874cd7849a078a5a5c5f316953336acb8d28918b29c41db913d118a43e41118cfe918b0edc89e8a71118a446c1158cfe918b350c6838cd706160edc86381ff045e0c2c1db913d0bae00ec666917707320ea44624cd78616350c35483b7227a341c86385d7007607fc53883eb0b66006c1dc822f199a45dc1cc8d4b0fee489cac98ea122e2335c7bb4d4b85260a44125826b1eee03e47e74ccd8d521b24365917322e209b41268ccd2b25350e1db913d07d616cc2d584030c5a45ba68ad5812369341e1db913d14e208a467fc40322dd335e07c86c50465334e1ac9362999f092c7c0488787ee0fb48a546eb87da453a209c7e3110e1baa1fdd56507fa104c204913e87df0fbc1fd8f0e94e329c46674cd1880e3c72667c3b7199e3c341f68f1a999f0edc1fc8405227932ae1c591b698ef1b246144c418aa253fa614c5711ae92f2e2b885389697017c136936f109129e61f585b30b5618b2538c40f076e10041fa8f0a94870d7c0f78e03239d28f614b835f292d28ce1db83b90afe039423049f994660edc1dc89f908de15f4510869508bd27ae39785732395277e3588d1e85d70bac9d746378c6618dc14146538b4a16bc33b459f99de167c32949d985ba09b410247df80a600bc3ef49b38b96185a4d6c35b28a926a61a9864b0a821cf24d3c35b1609254e21d8a3c927f093c39348f98a9e164247bd257127d21f61f68817902e435243dc5cb1a2921be31993a10ce520e601d83c6906f154c95a4819860e3692403c67f2ae51f9e295852314f11ece2f786c110f91aae355934c8f4b14d4295926a8dbf190419f832d04c2348421e824f176d13ae27591ed24891ad6324864b17711a16399872d0d8a19ca334c24f1771183629a92c88bc71b24ab9459b8c8646c2259c4ab005b00b474942f38e621cbc30682f30e3911f651d8aa888ef0fe41f68cec881733c47348e6505fb01443934201aa4e2a640e78a4283f339841f68e4483ef1b5c968405d8d62015c68f405980b2017410e81f703f2100c2028cf883f333b42088e4483ef080402e81db03ee178c3288e3703b601740fb85e30ca208040fc8e65043a3984360840b0432386402c87330e5a108c17e8433087619ec12b8d2685fb172401883c5103220dc23e8583031605fc72e84b31b0d07e602e821d0402076c0fb85e30ca2398436080590e6614d439885230c8211142118e370872276463b928b0d9907de205805d043208740ed82fd0b361a1432885c303f207dc23b86690d6a185c43391f70dbe38540b98da88cd339146d980310872013c6ce447780ea1e9423b8e211c2a38ac6bf86b51b6111de35e8477107221b4448866888ef11dc21c817f1b051e961db85230a62042401390a70a560cd426d92cd01d646da342c40b0402017410c86848dbf00c47d84685830a38622cdc59b05fa102c02e82190d0a17840fc81f71c4a392474e959f10ce47dc4d68b4b02e6123c6c892c11b6d1a162cd82fd0816080402e87330e5a076c3288e6d1c6e1b049c980311a26219c69391f7249a10cc4d38e648ca31ccc39883b72b15166e100805d043a1ccc39881db1cc23a2c1db860f0ca10bf6205820100ba086410e87330e62076c2f3859b05fa398474583b70ca317842e042fd80ba087410c82010816179c02c81db0b36194417e87330e620cb419a85eb0bd21a142f085c1076e38642118e6913be1b1c40346859c4a09cc74e861b10ce47dc66881731cfa171c6db46518d82080402e821d0e62398474586b3076e1784a9a8e8e8b371af42cd82fd9c2a391471b85eb1caa05cc6d484e105f9166e2cd803108723eba205c20100ba087402c87330a6a1cc429181db19f233c41db860f0b82) (q (ReplayFast.packedGroup 6 0x3ab475a86050d4e1aa41fa90a8889b4ddc75a85f913b233bc756845b1ae110fe01f925e84c7100472c42519cb23a8c02c8deb067e14d419685231a7a098c2268251087d232e08691cd064a06aa464c1970aaa4a94986923a9163120428184aa910f004c130825d011e4862430c383249d1e9e19b832905951d861258d108ebf1cb439787988e8f004c05395428dd7004c05793d88dcf497476281651db1130e00984c3000916f600792ea8b7332843bc8c4c85d30ba421e84391edd0ba67c0843b2299004e00982e9142516ce2aa94d68b5715cc3b245818a4614ac2ca455d86aa06821dbc37d076d0c5e18b922e8a5b159c68144a586fe479224ad1a704da442a248c0b504b511c63c38cb887771dc442a43b7862e50da167c0e705010ad68fb8ce0827701646ea8dcd09223792012c33f056900861fb84111e15004e0098c28803725c4339401380360ba450980250aaa2d5c1748a13004a15541dd80130eda1652009c2e9142600944f5802113aa15540ca83bb2396016419f832d059e006c33f813b0d8e004c12e8c411262256c4dd8c8d23b6215209dc02105d2284c0128555032a0eec8e582cf0e6a1e9c2d583b70b7a04ec72c8e7507da12544db402185d2284c0128555032a0eec8e584711802004e1748a13004a155419681ad1466016419f801b00260084363825d1882031a24ac5090df911c60e4894687770ba42b88a128773151423f811f19050b3e51682e9142600942b882ce827704ec473402585d2284c0128551003631043638c00804b246c1dd83b905d2284c00d8795272e0e0401243bb87760ee42dc85ab00260084065867b11c2006c1748a130f2a04141d4845d84561b4a1ddc01b05d2284c1dc879528d50ee64e788e11466246c0e28946875b10ec7c143a587022a7a174c8e1146611c2045c08b05950b9e1ab84948547172401d93ea833f038c65540c1a6e6323200dc2a3003603041c78a3b11c103064f5891b004b070c4a3401b85460e942dc85ab003600940cf88c90dce03020cfc72f032e1604430838f24760eb43a382e68183284c48988f0804b284c1dc95510dd615f463082cf1999006e1518a130e5e0e942dc83b7004a006c1dd8021033e1d8c3af87610f420304252819511960d6c8e586eb0ab61a94630845d048e0d0c28684ed02b20ba42b144a581820a8c509819f0f421294296855d13ae565a296c52d1425129650984a50a5b1bac6308ccc894b284c9b6956e8183067c3d085b90b5619d433980c113ae2382060c0c11999067e50985b90b56067c2968675018219ca0cfc2a3074a2384252819f11ed14b61518755077255244fc445d870611720cfc38f0b0248ec43081970e5e0ee450982e71242156c25383ad0aae067a252c9d71999117605a810504be08942b1441f98ea12a4a6642e79b96258a151c2a30b6616e435388e111620edc1dc80e7277611842238571016e3332151c5b30b721a9c1db83b9054615c423080e711c10ad602c825c8547284c2d985b90d4e22c415182b506fe4814acb42b5925a284a151c7970b7216cc25285710aee147435388b1074a0a8c15a82e728be23da173c5b90b6612942b882a30d4e117417381030f3e221c10f93cc85cf12942b883a50a3a15dc15182b508ba004c01080cb02010ad62dc85ab06d251c4a66867724661d4a151c5b30b721a9c252851d0ae2284c22e852d0e5a22c401285bd0042107c1b494cd1b0208f4467879f06fe4f341738343056a0a8a467d4751499129639685b30b721a9c1db83b908c20b3c0738d572396154c20f8a12875b0ee41dd84a7094a0eb245ac059067e0cb412e40c18772157c060844691630edc1dc857f01ea11821d2c5b90b660e943538d0724161e9c50983b70842021c481455d8b7216ac1dc92b9088e11242ae8674883f16e42d986a72416107a375c8cf11b50e963d38a13074a11c60e58946883f22c40e388b4874b1e9c509872f0b020e944658a332add0e96238838f0f4e284c1db8421083e08ac04383a52afa158e1ad83a0874b21841c787a71426009400985bd2a4e0e948da856302664ccc25744718f4e284c3758471155124864e787811441244e1c18787240105fe0bf8fe09213038c96248cf88de233a238ca3308e1240e0e588b4919315f41db801b07720084932845e88e3236c23888c891eb4bfc2378aa091d71e0c6f74861832e2182465c1950abe472a282c89328e21412430c72f2085208e1b386670e9920561b394648dcf51c4a6886768c8b1e4433394b68ba70c741d445058cee52d20d7c369035d125618b90a083ef0d5c0fb41a98abe06a21d6c55909610b3e39681950ac2472a14bc8cb19e507de14b8317059d067e2dc85ab002600842e981f7075a067c28280cb0cf63e2c0e88a190c9e25aa1d6c495199907de2e985b90b560eb449081f70cf623d43279034875b14140e883ac8ba727c40e8890883ef333428290ab03ee244a282cccd03a2073c85589c2892b244c0ea88b113ae240a1d6c96b002600844f880cb013e3d3a0fbc1d5120504ee09d91cb032a065c2ca8ccc827704ec0fb848f075a165428643ad896a0cb402c833b03ee123c01280131cb212546cd8139059a23ac09d85d3076e39d43968c7707d6141c5098a2d0dce141475a85f7075a208c94795371c22087c68643ad9cb201646f5803b03ae) (ReplayFast.packedGroup 6 0x94402c833f065a097401c8dcd1c9209345d781a50b4a391402c8e490d82148c29a8445067e0cb412e841100c20b64676860b0dea39546d485eb03ae354c22d92f90d9a1b7a0ebc1b325e6087c6f841a59c8a01646e68e49049a174436085230a6a111419f832d04ba1cc4396872f03ae104403082d9034a33b472880690dfa1bfc15281e70fc21fe414983930e461e6428193f70d99075e0098e4500b23734724824d0ba21b042918535088a0cfc196825d0e661cc45d58bad12be10f436685c10c12348494592f91be256346a941a580b237342e881d70e5a018416c860b1caa17ac36b861512ea2f142cd8bb88073148c29a844501a201640d280390bca0bcc21c840318f10bce0098059067e0cb412e87330e62376412684390d7a2eac5db896507da1b343f685c0807303440d285230a6a111402c833f065a09741e080390bd617bc2018439175609346f482f31b890f0602c833f065a0974068840b1bb100e620186b70b9e0f4421c80590e5a185c9f58867007247dc6bb83c1058a0ffe247870087a31adc2e7803b049a54620d2c0590e5a377474586c10076175c20183d107fe4ff443391f7244e20e40f5848f03490ffe2f585ef04e60bcc70043d180263a2c02c87330e62179474e83d10bce17bc2e081dd1c010f4602c8ddd0bae1cb49fe8867078b0bfc64540d1844203421d1c24f1a2d03461288733067e0cd439783a301a2180422d86c904fa1a9a068c0d100b20cfc196852b066a148c396872f04560f1413f825d07fe34047408e9b07a2103c35e895f089a2eb21ffc059080e37546fc8cf507fe39f2203c0590d66101c6718cdf19fa09b41268b9112a21132203c059081e101c7008ddd04da17d4028942929cd101e35985350a4611dc61a8627088a479c203447780b2257c4bd824d04da3712068c33f066a182c115827f06760cd4977830901a2368c0b68ce281a311dc068816d1a1111de977852b066a336cab084051b510346068816d1a01034617080d0889b189c61a440b849a10e45dc4409849a1c9a203c0591be239246768dcd1c9a0ffe12682fc874709442f1822b07461ccc29a852b0e5e117c2fe86a708ee482c55443d180b237841268e9a878b1b2c2c88796874737d4399872d045633c402883a30bb21b2c9c586751cd20924a9743a380b23744399833f065a1cbc12e8e650d7a093420586c90bfa1a9c53580e70c190a9e2fd805f1d31098e258850e84a3094473a896704c63a5c15383a3044238421d1c01304a239d41318e970e661cc41e28ead0bfa0e8c02c8deb0bb2396440b8ea2878b094440342ff807647dc91388390dd207aa131c2511cea098c68683ff00b237ac2e58bc925b1098e1288e750bda098c2038e5884c709441fb8e7484a30bfc68683d100b237ac72c85d70076094474382631d2e4bbc6e0804f00f233ec3da824d23ee3a8c1e28433054e1804399872d0bb218b411086850cf61aa47088ead0492347a131c2ff1a1a0f4402c8deb1cb2175c01d82511d0e098c75a85eb0f661b049fe8e1110da30143dc84db00f2013c6e042ff87a239641318eb505fe3a5c2f5840780b237ac29583350d82254c69e927b12510f4672c83d108063a5a1e8ce5905fe101468642ff84560a9a128c2631d6a14ac19a833b0a6213bc72c82511b82139c25d8c051c220c241708c27080e102474b8e9f1a19094672c84010026098c75a82511d2e1804399873105fe0e8e4f085c085ff396427785230a62176c1e88eb284a301646f58e590bae00ec15387310e5a17ac20384eb25ee49147598d9b10ce0b1408491f70f6e20e4021848f289a0942131c52b066a4ddcab0860b04c63a1a153c2a71a1a061471842a79c620cfc2958335067614c4153806300ce01a40328d7104fa384473a8dc105fe09ac16d88db1d6a13b42608bcc854f38c422682a70b3a0e8c11187e58e620cd4397833b06020bfc2ff8cca81170164398832d0e5a0cec045459d80b237ac398872d054a0aa49998eb287470a9c2268059065a1cc4396833b0746022e2ed808b26650e8e2c38eb51c620164196833b059a088c70882dd17e90a9e718844d074601646f5872d054a0aa41538eb3209e366a1d1ce97089a0e8c9df8e750bda01646f585cb0e5a167472c803b07e207ac3f29227103a219c41c83c50c2e224424784330d5210d4751459d9d2e11341d193bf1cea0164196833b059a0fdc60343a380b208bc0098e97089a0cb419a83a30e62167473a87ef0d820fdc5f08c8718860a1c36986d1175e198ca9a47ef80263a5c02c8e31065a0cd41d1873106761b041fb8c8718861b4c368820b29b620cc166459d9d2e3ad471883350676183c37a8dc106060b7c90386c1278a30ea226c44d1c22088c2ce8e87081a3a5a2cece31065a0cd41d18397188511367438e31089a37043f78e7507ea16723f7c335067607fc17f888503fe0164295853109ce475c117444d83fe3a1c02c8e31065a0cd41d1833b089a1fbc428884926ee3ad418085f905ba08bc00987330e62475c30084b50e1e1b5c75985db0b820e5c4d148499c623a1c0ff832d066a0e8c19f8e75119e2124756827f04da0fd41cb8bd491b70164398872f1cae389a467c1ff1d0e38c42958335067614c418084e30c26060c6cd48498c0a0fd4527444d8e661cbc2268e7500be3364424929904ce))) (q (ReplayFast.packedGroup 6 0xb416f81dd0ca2184417a82ff180a094402c82a5074617941e8861b190e219c36392271d4e352475085e924f634da1e8c32d066a1cb439783c58d52218a1d1c03b096a170c396872f0e02123c1e3881b23ee213c43385010c36160c354879685ff016419f832d1ca2177c179824d04ba2eba17ac059065a0cec37282a9059a301a16cc2d900990bce2ef8e4885bf00b402c804d0c2208ba15ac3a124961e72155c4ad0e01075e7d88e7c811738741548e82810b02140458b970c922e62045c64f0c96302a042cc0f173a193460d404d810a00b412887330e62013443480132a62399a026c085005a094402c832d066a0cec1d0804d059a022c3f3404d84a200b40428335065a0e8429a852b009a075c3af92ef0d92117a0fcc5d90ce50136128802d009a0cd419683a10ebe1b2c2918535088a1b24295923b08be016419f832d04a21d7c365825d0d9214d4300806904664be401c8b9303922caa026c335065a0e8402c833f0a6a1cc4291872d0e5e0a9499981a5007e075c111875f0f361f9436486cb0b0e09fc12e8445009a005400b813300f63602026c013054a069411187e503c61aa401f80590e661cc419685230112188431385c1004604cc09c81ad0a0603e400381f91b4a37b471782e1009a2f420fcc2a91b7a3824757839700b617e402687e883c700fc032810902be482409c41d7866a0cb41d087e6834b01640d28dc91bca0aac6bb41a5a4da0aa41568d7e82c71764068c6cb0ce9021601695a700c20164117803f00ce02247228e21072e0cd419683a100b2376419f85350a46021407c8d2d04b6111c125843b174502167228e210a560cd419d8d5f125246dc0278401180a39e426c84db1d2a0c0c6d982df1691018602c823680bb023c494404f80c207e2026c5350a56148c298826b1ac900e602c80390746377201cc24d049634c2016c01301a20164398803900ba376472285d7005a09240428cf9080a33ec3ef804b009a013c0288e611abe36cc6fe845b05e2077430792171d1e529c07386b31549021619f832d00b2096c1248dd90bae00ec10f8dfd03d21f748de8163010a39820b1c3ed1fd9021601e852b066a01a404480f91abe24a467784010bf239e43058e94805b034402e8e4500b2376401c82510a6a0cb429583350a461cb4397802d07da10142008e6119f239e40348085023235240b186f52476394c07c8d2d088e06b4125843b165e070c56f41638a6a148c396952503ae111a08cc6c71779021619f833502320a0c363808482330cfc19a845b043e09fa016c0d100ba391402c8dd90bae00ec01c82510e661cc4291872d0a62046473c802d0cf610cc670881f0f5607ac15286ff096500b60688e790a4614c42ef950900590466396872f1552046435486b31d1e482c5de4119866a14acab08929155201646ec89531a5a00ec396872f034a3a3c08c816308660ad441a41a58d8e2ef40cf8aa482c70bd408cc72d2a4a4be437a8cf91aaa3982042c16300b20cfc29a832d0a461cb40d2405d8072094402c833f0a6a0cb4291872d00ba021408c86c702c60696223954082c7058c19f8335034a0f040ebc03d15450696396872f03ae2ef20b1c0690f4904662018163034a04620b1c1630bd2100c36080591a26345c0d2c03d0a560cd48d1892882c717a420186c10e661cb44a982a3136610cc433922703c6092433d85df02c649ec6a441638b92058a042c2510072017420185c90d820164399833f0a6a0cb4291872d010a111c12d867b0cf2177c36381190bd24e1468988671a2e058e0b18d36823301646f089531a690216009825101a200e402e84030b921b0402c87310e5a021408c8cdf034a340436388331912341417f86ec834b016466f85c90e661cb42f493850546219c219922703c6092433d85df078a341208cc25101a200e402e808503ba100c2e486c100b214d429585230a6200c408c81a50d8e37849c28d5510ce21b4a0491f70f72183c328933500f2177c09d804f0dea367a0d2c403066a11f4552411984a2034404284030d82321c360923d0062100c2e487330e5a1b1c08c85e9270a0a8c433886d086647dc91387b91072078c0f580790492047c027867b0bbe004c0ee85350a56119404781631b2e36f4021868682c71cb41e241198026077429a852b066a39a432884650bbe023c75381631b2a010c3439560810b0164118405d8d8201646e685cb00ba092c69080851be204646768411005e1eca08ccdf100b237342e5803d023256348d18d52823300f46f8806100d2022407c8d53276a0e4c3af86c71a910216042821f19d9021602c8dcd0d8214ac19a8411247a38dc6028aa91252055407a920680bb01646e686c100ba33b4208802f2452215a02ec33f065a01640d2825b1b9a172c360803d010a393410f8df1023238dc034808901f201746a94085867e0cb402c825b0d8e075c10f808483af00f4399852b0e5a1cbc353886f0c0e4b9405c94f2810b37c402c8dcd0b960cfc19a826704fa116c71b8061010906963608733067e0cd439781a519da075c03082f30c0e1b1c22d86a70783087c13e42f3843e393402c8dcd067e0cd46f8827f04da017452d87611aa603e469041d7867e0cd45d686c7043e39346f8827f04da2e2a0d2c0591b9a10440178bad10ae1b1c9138e4d10ce17a44d9403981a2) (q (ReplayFast.packedGroup 6 0xab412589170fde19ec403c0cb1e951fbe0e181d112861d74507460d8b5a16fc37f81dd0496183407c87ef0d7f40ec81690011f2a1afc9da47ef8236245a306c5bb0b5a07747c68f871e9a3d947c286750d7e4ed47a286d108b63df41fb860c81a3034446e47eba172092c7b440d1875216ec2d68011004616fc0ed87eb276203449998133226642e48038715055a092c47d8f690386074407c892b10f2265a3f5d3b1075216ec2d685bf01a24ccc2da85ad0022008c0ed813302f61fac3f788fb083a074431693d3132d1fbe0c490248fdb1ba450147eba00e40c41548ff48fd3077c0f083592ad2557c1a147e787020d748ea47e58fca07540e888fe8fcb243c0e789be8fbf05ec76047dd8fba05f40c381891d891f763ee8eff02f63b2a3eec18502f240123e2c7c50fba05b40bc8fe08fbb1f1476581651dbd1f160be818702e23b023e0c18502da416a015c3590022077c0ed801f005655a23dcc11b12151ede48e864b11e50b9638682e48f6b047408f88fa8f4b0654396836923a91da64d0864b13311c564aa811b11e518fe3b98a2885cb0a54172433f8caa0cfc3b4851d0a5247e4194863e867f0c9419891f90a4218fa16fc7150d150a0e1f78f0a81df0a0c92980ee804b016419f802504b61b1c16f479d802a002c0624765870252a23b0c7290a8a1ec23aec5750b950dbe1b8836f187a24245e7475181ca501a393c38b01c606e2343c38b0d0d1c8e1bf91b48e2701343b3470b86b6155479e86b703551c162bf86f7a36e39ec17946ed8e2a1c4401646df9c8e003c92f46b7aaba186443c46b1870250aa350c3d92b1d1a362b9878d07061d9a345c5790ec91a1e2ba93d1002648ea342c3630e9d195e2b985530ece01343b44651805e014469793908c8750f436b87dd11121c3a30dc3f708e649dc9c64619811e010c0094615a36e184619281ac8c1b263c08d8904809b18148fc86330099182e3198607005917c61b885690eba13322f6c0bd088d17ae23f85650989178e2b793a48b9715442ca45c78be22762009c0130d0d170600989a68b3b004c6d5459b802655b22c3c0132a951406009955289d7004c6f144b38026543a23ec0131b1111de0098b1a889b004c6e1440b802653920a8c01302a1101e009940c87ff004c75443f3802648da1e8c0130d410f3e0098618878f004c8c143c580261a2a1d1c0131cdd03b600980ec8683004c6e940ef802603ba183c0131b410bfe0098d8485eb004c38942f380262c1216fc01311790b660099534856b004ca5342ab80261a32128c0132a01075e00994fc837b004c32b41a5802653ea09ec013242504ee009949281a7004c744408b802634fa030c0132539017600986f6809f004c3a8404d802604f2016c0130b81009e00980268007000c16f4029a38a2a4a001c061009e0174128802d009a000c29583352ac2004c01480590e660cfc29a8731065a14ac291872d0e5e171c069928b1f4a170c363825d08c2022c9d68039175625844ae8bb1176604ec68b8d271a6234ec43d85ed0c86219c42f870b079d04ee02c832d067610ec21e82f31c4a37741668e9d05522e52069c0292ae5022e01e91a2809f0944016804d009e000a02ec05d00c30134308802d00c10176128802d000601340148059065a0cd419d8067009e0e84391805d26ae0b2c0338089041600f41f98e151c32346468e405da60e2aa2027c611009e00a6014860f180a01d419d83350dea136418192070c22017402c832d059a0cfc11b828301ce4d5c0d28a8480bb077432885df00521b3443440298676301426c83350c1e1bd418192070d3221a2001c2d905be0774026802d000638fc02e86512a7201646ea803b0b9647dc91381eb0052022a02ec0591baa00ec2e587310e5a397468d92d9054a022c43391f71072123c38280298bbe075a001c01305b20b7c0ee804d005a14ac19a80030052172c0698e151c6e17b496c886710ca489c9309247060e062c6c18da919da00fc0388109004e4fb402e8d2081a704ec70c85ed0b961f1496c92f719ce219c4328d7f01a6498440c413b8b961cc4295872f0a621fac09d81bd0f8a39b4155803b0b961cc439691f7244e20e40f5848f054a1c142ef8fb11cc906f62e5872d19e2341468d92d9054a219c8fb83ff107104ee2e587310a561cbc29881bd02760aae433952d197e39c209dd3670276361a0ded3670fd6172c291872d0a62346c96c82a510ce04ec1558d96827714ac19a956101a7042401f87b6805301640c48dc880070b6416f804d005a016415a8dc9030635dc36080591b9a01d40ee86510a560cd430d886710ca47dc3e0813b000200a40018031006a337c68b80d31252004c1a08335011e03e434381bc81a7016413380d31a8e03d4554413b80b237342e183c70276177c7d88ddc856b0b7c16c804d005a0944399872f05ea385417f82b507461aa43588fa51c510e8e70a83c507a238a41d191911a390f4670a8059067e14d419685230d8e389412e8445049a10e45d543c58e661cbc7d28bdf1c5209bc2f491911a9e49ec68e42b5865a0cd4291872d0e5e1b044a98d1d07461a6415a43a39c5235242f4927a85ff184403042f5809a18440168059046e013416f81dd0ca2170c16c802d04a20cb419a872d0e5e0bd417f803b074607ac9138867078a186a1d1c04d05b2) (ReplayFast.packedGroup 6 0x334c43681dd045603e4368867f0fda204c35f82e30835204e30682e3a6020b8a3f6c03906b2076c0ef825d0c8228a43f68c8d128516ee0ed803903be0d6412e81dd066a0e9c3b686cb102514ae0ee81db0b7600e443683810fd20d64855852b116a07a486686cb01f208c243dc54f0a1d21e62ba92dc90db077c0ed933b00711aee1b08892811b272c35d8a0e806702340194869816e157c2bf80e50c2918fe31f89ca90cf153c284858e90cb445c201912c90c719fc72f485f83e61a4a42bc20d289d0be636886330da507ee0fd84ea85ef0be417b834290a31d0421a484f853a52fa2dbc5b70ced21261fc927490730da4abd4611837606e428e86108bdb003c005815e8bd7066409d90b4838305440e04167a00a059c77f44f189e217aa1fec55f0bd90fbe1fe83ee90670c3c8e3481f870a5282296c7750a59030e2a780c2867f1e0c19f45e38a06178a18bc37d062d206e2a788b0903315b45e9481180b23772401c77b13511f9e73d8c2e8fcb1cb46f9467d832e19f21e3c577078d166e1b0859a86730ce472744078712101a389c5d928710ace02c82b28ccf0df45bb437586ea385a2bcc37d153d11c62bc835d07061e1c38984708caf1e1432b41e18cce0782012c01100462624a2a837f004a20420f0c36710060782333c3670ccd0a8e4b982a311b907860ef81e10a0a1efa151c1db03be12442dd83592ad2190400487e511ba0a8c36581df03c220643f38342903307740ed8813aa42000a151c1db03be237424890ab05451fb645388972512245a3f3c39d27611f961ac87e703d223723dfc72d284d1e7e1c6834289230d9424845bb8ed2272a0f4c5bb0b5a077c0ed825b102655a2019c0330f7e07a2282c3250fce23742dd85ad0a0a51c444980d10cee0e143f245058a0a1f9c46e85bb0b6a1fb41c780e329ea1a9c3cf47ed8fce1fb23f2c8190fc91e7e2a9801900461e7c92587ed070e1d44072815f09b6118a40ccfeb063d1f9640c88dc8a0b0c9428287e728d61f923f6c81b0fda0724476481ba4e623fa40cc5b50b5a206a3f3c7e711ba16d42d68819073a206e9d89531010e18b240cc72d0fd31fa401c47e78fce0d7428282a2902f25340e189228a0b23742dd85ad0a09199e33395688ceb07740ef867490230dfc3f448078a0e492a3f3c1970e5a1f9a33ac38d0ce918fe31f8a2e9007557cab447ef81ca490a3f6c1c512851ee63c4893a8f6f15cca6947b581ca4a9a3b4c1cf122d1d7628385968e2b23e42a794108e0f0a549eb46bb8ef228ba34bc969050e260a33ac69704fd038e0ee81df0716038a291c78518e911762da85ad03ba004400c81db011218b4118441b8f6a1ee44ca41af8ac206ba0b1c8c1116e0a3446b40d181a225444bc828d130903460688957051625b2068c2870512271201cc163063a076c01c832502c6078416582cd070216b42df80d10dfa04bc151c2a312850b8e51486bb141d0a8e0e1891681a354c40b1845d00720c940f081db059a0dfc1c183810b7616d42d68019003e2044353862d01a2106c07b846282c700e41be89af00720dfc4c482a30a4615b40b1872900720dac4ce8973052a064c3d187db1006050418782e304d606d2291c039070628ba222c76f1a050a8e151803882c700e40b182a38702250a0b1c163298628a20b1c1cb141d030e28493608073030c39691b50b5a16fc37f8973065a0e9c39786750f2e1aa40b1860d0a4614c40088023007254fc258929b0ffe237201cc0c312e619d450785350a46004400f8039088a031c0e589d71285058e3b6800307d61cb42dd81dd03b63794704824d1d3a54fc0b184331d2639442f782a28d771dc4517467581860cb41d38973236a16b4061872d0a6a148c2dd876d0f2a000c33a86bb088a1fb235dc5ad0b7e1cb437f852b0a463a74383860c88bb0c749d840d18b6a4fa418e80872a61030e06187a50022007c00c81df03c20d741a180050196002432085372aa1030e2d685bf01a21aec3ae8973102e0d5c1ad839f0dfe201c1c9801103b6007c22e8715018603e4115864103ba1b4c35f876902361edc48a445d8c8218343f7864b08ba28723f7c91d0fde153c0e189490aea165240bc0d10c8200440ef801903c2007c1a18525032a14dc45c8004900f004401181328ebb25cc3ae83a08fdf24740e88a148fdb1fb4511864d13f51fb6327864b13e51d76068835b1452192c50e93d3102d1c56127824d1ec51aee068875d0fda0d6c1ab85ad0022008c2df81db25361bfc35d89730e2a09347fc4715849a05e477846bb8726076c3f786bb0e2a076c12681791ddd1aee7fb8ed30ba21aec126802f13011fbe39b8a288fdb0e9c3aec1df03c21d741a1875d074206540cb80110032008c18d929b02b24952306ca290fda2672068c00923aa0344306875d873e54c2306c35b122e0d5c306802306b60044099875d133a25cc3f795752a7d1fbe08d8011003e1fbc12588068ebb008c00881330b7616b40ed801f0386206449589550eba19ec0658991013e3d8240cc1db02363fd43f7953e81c7038c13e460d86b6205a068c00923aa0d6c1ab80d10456183240bca0f03a2245a306c00923aa0d5c1ad80d1073e23741c980110046021c94d860d11f6070c4eb892a8c1b16b42dd81db12e6183448b87ef023619ec7fa460d8b7616b4008801f0c1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x182e2b7801f25621d1c016860b0fd21fb4958860b0fd227d44ff802d08da27a23f4c7e90b2e1e543c68a268fd31d1c4e3948913a5182e30586570b2e1e5450f46578e8e2732305c56f2562195c3a3802d0fd2182c3f6c9b508da26e22c9c5530f26164a305d2b1005a182c46f89d7126611b4554460b8e5615b430588a70fb60dec2b6856f2496165c28f876d0eb23234384867f09ce536492147e98322064c457890113ae23ba32bc53b0b261d1c32b87931202152c4dc46578cae247c2a589fc8d7f0ed41d886be8fcb398c31647b181ae02340d447a58f1e214a3b4c0e3207d1d8627c8a0a880f0d943ea80a9035602ec2034757875e0ed466a86e924d11d1e0e481cf128a246446f930728f2262c14389748e0b146c24c46eb80d202222f8c82b105d133623688c687ff00b423689e6833f0e341ff402d805a25143a384b511be15d40cf8705099a1bac3a890ad027e28c44c586810be11d1e46f86eb0e8e15543ab850701ca1bda3abc1cf12191d1e4038a0a8e17154c3cc4705805a1a5e3828944899b1a5c266870598c2237a266c02d099a251237bc3d92385133637b8a3111be1d4409f90ad0dd61c142838a2b1362282c2b484cd10961dcc4558ae48e0b237c3a8813f01ca42b437587ef238619fc1ec85f1876a0ec44d88a0b0e1a17c237bc879143d1bb62aa83650faa110c0d546a18a3e1a82375c8df0d2e275c4e646bf8c16211c26246b7913a20c422046b1908e20fc24c4697805a2512343c3cf123119f62ba85550b2919d62b58193076a0ecc27a87610ce913361da83b10e1a1332016c1c3005919d6423863e8cb71554a46402d805a492c2aa89188caf15342a489068a471924944402d8a0e13bc1d783b50cae20fc50581c90cb619d43438a31005a148c4808547023a1262291c02d03920ebc1da819d0a461b9424b85430cf91a1e2b581c9107e064c1d783b507661cac3d881c30a8619f441b86e5093a045ca2889188cfb26e446194d1120119d62848a048cb7141c2848657141613bc2b581c90cb628140c983b507661d842a1854713a227f448f87ff11c9196e2b581c9107e064c1d783b50c161ca450489d10932070c08b9451123d195e28386570ad6282a32bc84709de282c31fc3b50762050c26245158af651ca24ec49d0a2a127a30ed1c90c3a1dfc3bc8cc68c3b4724637877118e1186611e8327053a09748e98045004d18362ad808d0961182e1d983b50f6117ae32d802a8b830c3c1888bfe8b7f01bc8eb45bb8aa61d4a2dac3c50c3a02622d6cc17194e1ba465d459d80864f8409a459b8aea054491d452b8afe10ac2af81590a4e0cd4196923b002606aa293c195119614e2282c35b0d6112ee1b48b36896f12ec25b90588a03009c09981390152523a259c365035912be0728462892b15c49cd4477a0b2418c25b905a840709ac02b820288e3177c31a802a80230044382445d802217aa226c01108e1070600881c08887004430c441b8022182a205c0110dd90136008804c880f004434343ff8022195a1f9c0110d6d0f4600886f6879f004438543c78022221a1e2c0110dd50e8e008874680270044009434180221702199c0110b390c56008859a85eb004428042f3802212ca171c01108ed0ad6008844c855700443f242a38022102a128c01116b90546008815083d3004420341e180220ffa0efc01107e5077600883d083b700441e741d780220f1a0dec0110789069600883a282c7004433e40ed802203b20acc011068104f600882f482770044179411980220ad2077c0110555038e008825081a700440eb40d1802206f2063c01103490236008813c8117004409d405d8022034a027c011011500e6008805c805b0044027402b802200b2013c011004d009602d9322803f15542c840118022009401581d5139500460ac80250056004446981df03b612440718314802300e40ac8025002200ac0ef81db0922038c068855526d6007a011c62b2a41007e31f82a301c6272c14389888033129c2874011804a00ac2aa81590aea16543b682a30492058c0ee80110032008c0ed801f011a482440388990112031caad8230811b0094015855502b215d42ca876d054609240b192a503ba00440ef80190046076c046862b0d920224287822d18fa0c7c1c380ef117502360128159005615542ba85950eda0a8c12481e902c64a9401c81dd0022006401181db003e08c4044841925be226406381dd1f2e52cc08c939c80730784012803902b21e941c58879071e00ac04682a305c60c5634b89be85c70b8c14389ca85c707544bc41e982c619d445d4159804a00ac4e581c9128500e628287a48057077c0ed803909222372012c769004a078401c89ca804b1da42d6801103be006401185bf03b600944e5803910da0d64015824904ba4cbc221843302b20c6c18e845d02661bfc1f581e9095e12c490185090a4e057ca9e833283d316b42df86ff0022008c09981db083618347fb8315202d05663b489cb007209241d4876d054500963b489cb03ba077c0ed803906b209740f48e8d00720d640f485bb0fd2009466981db03be0974124852b0ed20774008801900460c6c18e815902660e7440b82e304621b1415185ad0b7e1bfc2da871d03ba204c24a8757206e059484b42e380720d640f485bb0fd20e742d685bf063a1bfc00880230266) (ReplayFast.packedGroup 6 0x466441c85b78b5216da32bc017001604e2322c01d02164b5230cd5071959058e2bf943502c5182e37980c7037a4a4474883db25f2018c22f81af08620ad22d1c0bb004d166e336865d005515062a28549191d00b6016934c8a571e5c9024515815647d2285c7312461101e2aa8406805b21cc01685a28a0b00b442e43e186ca0f8227fc4170da113ee1ab9454899b1e34aba44c586c20f8224ec365002112660a08c3287c3155479e81ab00860eee1c3859b011e4f421dac1190c310ece1be831b0ac50ec62b08644875f1e4419fc63b07510cd62a88a9a83a70e04396857f0a0a12ec8db41c78f2a26b20c8c3890e320642016c02d093a074c0e389cd0c162512199c0dd236d02f6344833e805b00b405e8a10832315f428540bd83222462055c0ab017a009a0edc5db0bb220e20c8c1910cae0ccc2ad84ef286613fc27b89e31416076c343433389f628120edc57b0902049c09681db1a4a038c01383e10a29076e2bd84810ab606540dd91b70c2a038c19a9386839b03ac2954191832224640e6849d03b619d2190c36528d9076e50586570ee2072c19088b30af60e0453881f7247623440a684c5117e076c095815883b715ec1c08e7b03ee234426288bf03b6233453883af0762561c047846f08d60ccc46c88c7007a0f640249148864315041d783b30ffe0c84ac3809b016a02bc1da43218ffe15041d783b30642026c02180b5076b028c1998933124a193c35b83ba86431ffc26691f30ab6045c3b885670e560ec44eb893709320ed4235884106422aa444d83d91c16348a33ac1911416127448c86751456161c343c1cb128919d624e865783aa273231fc195261253b4308c4310119146e2bd8564876b0ed41d985450a3612661d783b50a8a12622dac561240507360e689188b0f15ec538838123d65334221923a8acb158407281bb0c2a540c05180e2839b28c424e8697039a237c4e6853d0ffe287c23789f68a7b0e0c3c592048a5339dc0ac450b8ece1dac34a87a089e712240a68125284513c630880dd81ba035c01344c58a8a1d5a0dcc349070e156c0dc91b7029614a41e285b507fd0d2606e94f683230d240a1819111de051c47e83871c2506461a48147028612740c884c503aa04fc49789a5070e4c2a262c143128a04fca1884c506822812262c06f00c605b41d783b11e150f463b6943a86930d242c4849c8693064424e891903960ec41da8565098a211c44b882d03aa0d244e6872d07a21ffc28288b287a30ec41da8565098a1eb445483d113da24cc46691eb299a028c046841f01ba53dc27843d1a3d6026ca6683690ac20ec41da8565098a211c41684b5005a0ebc1d9853f088219043a992331c7a38e435f4349875e0ecc1a48937129624bc459855b0a821ffca7591f31266249404d864f08810d261a489bd13a2230c63e854129d626344ac834f10aa1cf44dc8641112602dc1e883251bae46da1a4c34913ae2342278c9ff15ca26aa1ffc08d24f10f4606e87b086930d6c1c0801083ef0d6c1c083d0832300b41ff891103ee123c25a84f109e606441a444f3805a0ebc1d88e391c6633a420c850a89e300b41ff891103ee13c40c8c5430a8a0642278c569075e0ed41d8816d02f21ac426243ff83ee123c25a802d075e0ec41ff8e391c66142c20c8ce90a7a0ebc1da83b102da05e435884f087ff14f41a4c5690e560ebc1da87470d7e20f427941f787fe00b40fb893d11de253c0ea88b3125e1ffc499802d127a11bc6e7894083ef00b40fb8349143607542c34349805a18fc1a4891103aa24021a4d319027e0ec41da89630e1213244238897107e00b41d78fad0cae24ec4e08a17141a15141a488d50efa12646a089ef022e06a232bc1d50ec118fea1d8c61115d07de24e81d503ee161e47489d713a513ce0b2849883ef14f40ea84b5075e0ed41d89319258a04fc2788847107e126424b8117023e1b9448c87610f16561ca19855f03ee266c237899283ef023c03581f70bda0c742c3449d805a284220fd31923d6533422192c487ff07242b5863f0cea211c41f83ff005a0ebc0e58a1b1222270450b94cd0f0e045c63a86e509390ffe33a8143032600b43f681cb0a8624440c8ca1711aa53444f7402d8322107c24783ff005a143c2cb419189e624640c886870cad13ce32b878d033a15541e79433022e28c43f486570fde107c40685450e5200b41d783b50766278c4a284f303261c12406c6570f2628aa3f4c3ff14151d8663088c28e8f0ed41d9872b0ad2203220fc747139a107c5028a310a9e4da2343c78d1461107e1ff8a0b0cae204c34381910fde2814016841f0e56278c27c89450326050c35f85490fd227da20fc02d075e1d845158793083e455427c8aa88ec328ac3b6841f0ec1204e0c889188d0f064434386568fdf0ffc2b4856d121a0f3c49c47618ae2164a0c8c65703221cac1ff802d13c6282c3b0856903862514aae8765027e28ac2a686be8fdb1cac2b486be87ff195c1ff860b93ae237a1ffc94503860ffa266c9d712650ffe48c865711be0ffc3ff89f687ff195c2b7802d07fe22bc266855514c623621ffc6570c16140c277856f005a24642aa8f89286651e42ca809b022e1db43c9879507fe276c2368a0087ff0ebc1da83b30a86126442188411062226c22087ed0c920ffa3f6ca2510aa25ba3f4c7ff11bd)) (q (ReplayFast.packedGroup 6 0x295447f81cb11fa0bcc2b28b8903961db429acb8706f2159c0e581950aee2ccc42a889511461d6c3ac867f0e1214d4a76846b15520f6472f8de70b3214bc3ab9215286523fe47e83b30ac923f62b281d105aa275c52342f38aca0bcc85583a9272e0cc405d81cb0d620b5405a849111fa0b04ac342f38eda02ec2b281cb11fe329405a94eb0a3a561c48082f3070213c491d88f725810bce05d80b52b0e1db447e8e77024a04140808e6b00c6036c17948fd839602eca758ca50a4223f2480c0bb194a1484a7581550fa623f65ba8b8717122d1c66a856706f22254451846b0eb619fc47e48ff8aca187c05d465f88de29ea171c64d16450aae0408230842331d42b08577240a0aac171943306fa0ea4a818513058a04e49608275269106bea5a865f076206bc63a865500720d6c8f592a9078a1884108807b0461025604a91a91ab923f672f8b6691f72b0c42a8a6a91ef020408248f386aa0d3c56748dba6aa1e5a468c6490c9a2cd240ac6490c9a2e822dac72d102a10c42ac819511b60f8c1f280390b692326965938a85571e442b0943305c6540c15548858ede5372030c06111091c66240871888374c3c20d4815832a51023bfc35f293d074e4eb81d286ef13d41dc42e586ee0b9234fc77f1ab10eae34f83aa8f6708f44c3478b863a1c023a6d3cd047a0dfc85a835911a118fe2b788c885cb051c172436f88221eca1b6c36d06dd02f63c180bd06c623cc063851f0e9a197c069840b1b1d182e0e88b0085570f642bb836918ea52d430594f92342034c96082ab0f150b8e1b48561032a236c171836929da04ec31f460ba96a195432f8561102a31d42bb860a91e70d8c063874e8b6b02342da482d816a3542171c69105c600e436388388c7f06542b088db0e5a118c31f83e3105923c61888b9e91d304745fc456583aa15921a8c0e514761d441928331029a054c1e28351034e23a407148ef81c648ea476c0db056923a601f80fc91cf022c08044f18af613cc27880af014603743c3c0e30375146639486e9061e0a5408f851889e315ec279812b09e2038c06e878684c3022c13045658aca0554a8d45658b062a742b2857711ce07440e588e911da2d8c612861d18e6039451d8751064a05340a983c50c2a069c3c3855b056a315c34b8c0291db2a740e58c6116c1239e2b28a9d0b0607440e588e711d32c0c630839482570d8409581a68acb2a743aa85830aca1e6c0e881cb1602239e28d8b608acb15dc3aa858303a2072c5808b6101ca28ec3a88565064a0cc40a681530c3a0f141a881a7056a0ffc2e087ed063e52ba472cc4b0eea31423c3d1b706621e1c30a46eb8ece1baa0d7c1fd008e01140d74767807a1d9a470d207242e1a44231441ba596106a46fc2250bc905861a78160842708f410948dd8aee481c46e958e8f4f010401f87a71f55237690392b291b71ccc92848d9a78e12c246bc359278123560ed862c91a72b142378ab290873f2c1368fb88cdf189c015429f8bbe0b4a109c213053e130c1a140ad847a500411e866f041a077431780ac876b08f41ac8842853f0a7c10a83b491a30acc12d48cf8bb24cf2466c51d2625232e19b811500c1231e2d491de918707c471a48c1890212b44608088895b00fc25648c180ca01a4a3948bfa40e22fa427c14f109d22fe56b884b846a212c11648bd846a08b42ee938a917708c430492169173072c5a248b783e608c245ac577247605340ac4843a35e210c12e48b38ee23272435c5a510d518de1bf823d06b246bc44386370ce522c60cc9220915f44d412f48ab8f3a4e8a448c4db277522262fe85b103ad221e13085e104b514d629a8e5f0005221601385a301311e06627877118a11dfe44387810efe330234fc8850f021de43bf8cc485bf1a7c16f488798d21dec6374885910a1dc43ba8c6a910b31b43bd8c7290f3147c6a24847908e258a439c1bd07c64e6a436d2ed24812176205868a8d7f1afc5c3471986ce147c243874f0e3247e2425c5dd0c59211e26e931890870114951483d88a24372381c1991bfd138e38186db09c51e2e36d84ec815b1e2c0568026905f249c520811b15011e7e397823d0f3d20b601c85b4905701ac90a481786ca06aa409c2a1297d20368d088388b8320342e08c228d7f1afc5ba480d8b8220320abc157029e009a406c31317e91fbe1888c3e8fdb2ffc63786e918a91fa62d184b28f632adc56386e915091e2e3c5802686e30dc41bc8c808f170184a0547878a4202623a3c23d0e8d1d9e01f81ae815304e401380a9035d1d8624386e28eaf1164276474786ca387a2d1c0a90b451c6633687028e0f1a649fd4705853a1efa05dc0bb2a8d1afe3748b468d6f2e1c3bd8b828d632e243b88b8687a3072c52840e99f522aba05dc57b2aaa0d9405d838b047a46dc91d80e91c3e038a05dd5552a4e0f4405d45298ee21dd456140bb8b0e02ec56342bd84b6097c2ec9108817715ec05d8a7102aa14a40fb87fd057a334c35b8ab6857b2ae45488697150d02ee2c38ac70af60e0491d814d0ffa07dc53881550d621afc0ac9397017607c48f9958704be00fc36386cb057a166235fc6b714ee2aac5408ab5069e532429646b78d6e2a2c34b8a7e8d6f1adc2378a828d6f1a5c2378a8c8d6314a45384697861e1c1a294c4f30a511a1e22d86cc8ceb0df49cb42bb8576) (q (ReplayFast.packedGroup 6 0x72c57b81d316b102ee3bc88e480fb013c008812b075e0e040b1404f8ace04ec0088049062e07540e881cb009e311c5ac8af7152a42b46108ae51066051c38688a917ee1eb463e8e1b1889013e008813b062e159c02480bb009e0ebc1d889d715162b9441981470e1a22a453f87ad18fa386c555404f8176004402789d71561013e1e88011027602ec1d78317076e275c90583810ace29d422288a7112e200c532857f00fa433491d8aab01d6013c1bb8e7714fd0f46008813b0176275c55643af93ae197a05dc1cb002204ec18b8567009202ec1e88b6b075e2d345728833028e1c344548b430f5a31f470d8b68875f2dc45b685830a562cbc4018895114614b459d879713590c5e3ba88b283732b940a383168277091c09d81b900221de43b881cb0a520ebc09542e590020b92294c76d0f0250ec5b843af8a7e16e209dc011194204ec0dc801103aa072c2948589075e2d62294c049002207540e585290c8a14fc54a8bf7035e20cc6104645839607540088b59168620cc54f837d169914a62948b6a835f1cb4a3881ae8b13313429fc791192914a61d28c4682770754008813b1941091e0088ca0827706e4123813a869322a43d68e1a848f0044626956b025504ee0e58011048e30340e5801110662dbc5578c2d002204ec64f83771921091e0248abd188e275c5b541b983aa04ac00881d10cbe275c57b412b802204aa098c043026103a606686891bbe258c1c781970e5e1b6437088230686091c6ae80e882a3051c3868e1a82770d240dc80d702760ffc0468327015e0f140a8947e898f03949e340118b12004224ec28b158111be59f828d165100460ea801081d335cc440401188de03a454e801118c211ba074c0111b9e275c074446f83962d840e580111b9e14a21dbc0490763275c55e42d5828e050c525401183aa004203ec3870939004603e80111539074e1c381638e5a1584a8181632999004603e82d5039600441d881d32a8d0ec62b0872d0762540ca6683b70702058a1dbc46f14a50c5e38684c68023551c1c091b500922af41c0835b158e2a141bb8011156d01c61db831700e2056a16ad55500fb01f416a853f08de31b229fc9d70d610b5616a807d0092159c29f864508de30ec62d8ae50e1a20cc0a388a917fa1eb463e8e1b18a5191629f90ad2a3514fe16a807d039614fc4eb804908de30ec5bc8ae50e1a20cc0a388a911721eb463e89c916e514fe1d982d48a570df4a38852a85ab0b5403e89d703a211bc57f449b8e5a06be8f595030c8a028c0a8872680fb126c024807d035e14fc62e461f8376184c07d453f89ee0394856920b14761d44192853e8c175564611453f8b06040c3098e4700ca53340d592a911c21e6c9dd850d220a3a7c7ec918f1a1e455224dc07d2a3511ae34886d0835f182c03ec61f0092072c3a689d7101a1ac40ae84f706b6072c29f85830d6e229c41f807d0ac21e44a66874f0752045c37292330c76126c84181af028e2d3a03ec1cb170e072c35b846b1552229c44b8855166602d4a7595870202041403e88ed03961d6a406c37d153e1f4c0e5875b05e611ac31b8aa88eb72e1c5ba8377168d1d364eb8b7a8cab038403e80fe8c8b47ac05194cd06d215840ca838706920f1404683150c8a1954406463781c218da35bcae516a9197e0e88a3e8423193463540498092482c108463780fa040a108c2112a8d161e598864f1709159607394028a5311bc5c1421183aa0842280c8b10a0108460e5821116c10a1606c80df004d084e02c8212848b307442a8b9a8433039c34c94ee842301241bf82d50ac60c7402482d50b0608440fb8561299a540c396837f0ac6065496081390912039c2bb932b0a72021c10f851305021144272421185aa01241bf8563063a012416a85290b060dfc902879703ee084433c85630e02039c9be8285048a102c10c82210bc908461bf920528e21e5c1ad8195047a02d4108879f092218dcac3810b03e2037c280452980920dfc16a8563089b039c34c810306f3087c14042f386b64e6495483c4842302d43a641f786b64e649548cf7078907d60808103007a032a05dc1d103962b4a024c1f514fa159402481f50176373c5368289158107d62b289d703ea01242b281d1039607dc226856115b507de0e58b870aca01240e582d50a7a1adc1c183b3236a14f45c18b55168e1a5c5ba94eb05122cca024c049155e15944eb80490257072c5b740498256012432f856513ae0bca095c56500920844179812b13ae234a095c5870256275c294412b86f229c42bd81f702aa161c1c0835b13ae02ec6be85210eb60a248da812a8eb702ec2b388fb112a228c3ad886311e91ac60e58b888a6b4ea433b42f388de01240e58b82842301242b281d10c3e02ec5228289146d07d60e58b408093012453e80490aca07d448181cb00922d020fac1d10396275c566412b94de297c52e869714cd01262b28049074a551c2b280490f22160c10882d480931594095804903a2275ca1d8a468257072c52a81cb171204ac2b282d503961ac41798534825701249a385648093159447e835b0eda0bcc47f8901070215ec0fb90cd120635f429081f515722b2c5488697150e012445a92f9025507d61bc8ac70ace29b442a889511461d6c33f8e5f03e9240e1c0857b2476053473d90cd01ba0f1447b49018396) (ReplayFast.packedGroup 6 0x18bc14241d18c82198c00481d083e34fec3d9820b047a039c047879d27c64a8c9d583c703e24ef42ec8230912308f4a0e91d290c715bc3a880e511221652422c1370fda1c0480b457f8a0e218a1fed4f1222d0736215855507fa073481f81bf0afe01cc9ee81aa8a4f149c7948325108a0562472c4550ed51cce2ec93bc80571cc4399802a91b30e34a1648d3864a4d4a45fc06907d122e60088b1c8fd71fac126824f1eb122d660288b388a643721b7c0310b920dba453c5551a711d5e2fe8756912f0044a6780489107022c082488180224cfc02448638ade526a2c4c64d16b114162c48505082210148a5485780221c042d6913a90a700446424561a40e158490b483fa10e06cc7ed48238d32215a407c80f10461df43b98cc2904731a43b78c70901f3304663877718dd20360088c36901700445df480980222dfa2dbc011182d12362db848c900b004499248038c9619245d147fb80222fb236dc6db09191ea60088ca68f23004455f434580220d122bec0111531142e0088cbc842b004465d42138022318a0eac42b2575074611e83850a1603bc11e83850a16479410a8213023209720e5c10d027100462be801103aa07440e58b0116c221a454e46118f4248fa2bec61113ae15f40084611aa8e00440e88611148d1e1e9c088948f07180c182478181b22c62302c60515911dee032815a8ef30e04a2347758eea23a23a9c75318e11dd608d811f15f11dc60e48b8686e7275c554437186e22f741b98c248eb7492434e4615847e185224fc545093d13963b784e48eaf0e149e441b98ad206e23a9c4b50c151d3e3bd87a88473541c11c474d98fe383a31dc35b252d09ee070863a82c706640b1423f814a08fa056c27b015914661a785188e4f15dc3ab47218e42093c7af4721999e434a382cc55077a310a37fc5df0dfd084632782108ddf1ba464f449f8dd23354933849e88df3fcc20d93da885b1894237430d852a0c3495643fba41629f21f7d44b0b310366593870d15e5029e3cd912a8133090c06c842d014e026209dd56702760fec1f78cd08aff15fc97246238c4618a4015468f8252009a2bec1d103961a3caa3417f82fe3b7a233c72f0afa119a35bc0db00251a3e3ff8ada8abf157c05b921a89cb192c1a984e48d1b544c9f446878172097a338c0db08c118ee2bb94bc8c4b18941458287166118965af8289165918662d89338848b091460646118afe0d6c42281cd219918163868a8e805b18c4016444f852a0dcc3d1844e8b131414312456180da118a29ecf0302f2401a282c401081a103c78744f19fe6236224dc5df29c219ea1d2c68d19590d763098750835f18140154049835e275c024947129450d2e005813283bf039c0ef8280867f180423142399b8e18620d7cc63009251c430841518c561a1c21140cd817219c205ec56902a101260d7804904721e4419f834a8093318c2c481af0936012405e8db90c22214c65387550a361c7c98f8cad0a1a18ec27a9128817b0e942c44049835e126c2c4823906ba32f41b180cd017a1a3c024449b8b1206bc11c876d0f06073c65e83a5163a30dc2788c7d195a459465343a5839e08e424d8b1c86d70ad4a6642af8a0a220c37741af977e06bc11c86b7055e0d2e1d294a2855f1e441d2853d240a1584a1989ad18ea0ea41b581170dca0c2c65e8c1706960a5415787fb17da1cac11d880903262dfa0d7c1af186d11ae310846a8d6f318c308858923d6028ca8194cd06d21adc954808d01ba53a235bc589299a540c96087508b13162463145798af61e1a0d7c2390af2318c0d786108c8b0e8c22441af847206bc2c4c1c916fd0d7665e88eb047332d432289d70c8a0d74391823886bb528c3228239063a0d743ff8c7d0b111ac6358818502de3b8a358cf0502da417a2c4c561062e01ec31b8aa9117e144c707956703b623542c486532b110d7632287d30473191411c89d70ffe528a11cc239177d0aee3588af484732df490594a3182e1cb4322835d16fa0dfc0ca94cd0d6e0aec1a182390e0a19fc1ae94ca8e0b0d2c322945f0eda244c65e872b16fe30dc0c98c8d06f6203a35bc64506ba4f02358c8a9100a0dd2348c105252a0e8a322c64518c51a3627c8c848cbf15f4073920c8c8b32d41468bbe8c23073c58e42df8c22129a05ec78305be02f230ac0e1004d16e604580fa8b1308dc1168603242e18dc316423f847e52422c1c68d0f1a13742cb45678f2652ea29fc5530f261652296c3d90b32201a21bce0b086e202a295c08b26f20412294c5550aea28ec3a880e5215a0c9430a81ab015e028c08480e31c8e1d0a27bce7310a913a61aa8569110909869e881bf207e0cc40a9814d04c1139634080c0888b1d44072814d02a6239a1e8c57b11dd0ede0678102876316fc23243af8f2a42aa19bc31b27a5034e37980d2862f0d8469c8125078a06b214fc0e502010a0e12b85ba848f139427484872556488a0e9c3670cda176c3a94163847a0e14382413baace0fec141412ba23210ec7b540e9915e0cdc14f40bb8f661d1c076404992c603a4390401180920044557404982563184024407d828e050c5a6404f809e2bb408f8b08809f046c08e8c088093091c09d80110092159c027807d0176058c0ea81d1188e308457b84f7106606e4a668bf708fe04bc6224163802201f402781d503a2)))) (q (q (ReplayFast.packedGroup 6 0x56424484ed071e0e1c1a888c701e20e2c10b852d092a03940448381254600a61b094ab23c6008401443619dae125430f8799005200843658361155d1cfe54b81cf14810d861b0873f07f2246c7798f13127e3ae239fcf0b21d63db48a09143049e0bf21b0c4050872246a075c73f01d60d4424a8155147614b42cc8c010f7e16e43ca85eb06c20c7c2e08701154e1ec489083ed222d16e62dc8aa68f7f28ec9058329064e065c3b287bf2956298239fd20906a10db660c811b06d90b2e18e82ca8ddb1ddc56440eb8b320d4451d80eb092a2aba075c351092a28ec9e8857b247603ac376873f153614b4422cac108da2a9a376c5550dda3602321c5f90c851cfe51d85ea8cdf1884337466b8cd60fdc1f6915c8cd7451c201917c8cc345ec20191448c3f166460045eb878e2a722dccac108da2aba291ca9d06222a3a28ec66110e60342274c11d11d90d463c889d70426073c1a888b8875701243c84321850e2b8a12dc66b0bd5070608f873e81f7275c905887d241624ec4eb894118c20c840e0825b128224ec1908b0b13ae01243548c610756482c42288ef11d621ec291834f0236227c3d781a10ea2026c072823f01f5096e12d8153847e039451d8751066205340a980e31f5616e212dc9d71276482c4a08c610642070642287b311de070447d84e910f503a61af825f01d2096a190c321016a039411f875101f703ec04080e28643329428e80b5064242b4072861e928302e414f493d863228f249dc049042904f609e8300910b1afc0e487ec8e57147c91244b7896e448a010c72b080600821eec3e507ba143a04ec09d24a915b62b68884927351e449bc925126707240e78ada81fb39dc1af80b5034e049430a80fc8d371a6c0e781c316bd24c6889843b1ed124be86e9522925b01f40a08b6a92531db4a35880e81fb03f41af823f194a069c15a8069277524965b081c3160114862908c4c8e571cac20283ed1e391cae78783f9227d14865b781c5161d14662909418878746741e1916a89eb1484a0a447f8aa24cb4a4d444f839231a20dcc1b9083f07245c1436d9832047c58a41b9958242b45608775037230ec590814706222b046309307072651e425a871f17e232a46618bc318fa1cac3868c19063e38b422741b98eea42b40dc84f518760db42ba930719862c845f8838f0aaa51e420f8e7b1786330418b823b0a8a146460c41b989ea11fc5908775215a30ec2d981b88903120424481388d0b154c34249078eea31a43c98cc090fb249443e828b120d249e3cb9448908b0a2c0e78844924b0a2414687b28c17182c3a98c5e91d3073c583470b8b2e1c2c2c8430d93ae4c1c493830d17ae073c146892d15cd0c364748c61125224943bb9307215a1d4409f8beb17a2073c1868aeb18fa2f1a496d479171924a6493930724122f9a493c8e9124e24a2495c8630b2d24a698381cf15d5249e4938c6112521aa4a5d851b0f3124a69838bea924f318447489250eee13d423f81b9260e42b45e84925a60e2fca474d30717b5239e473804911d10dde3b783768ad315a41a494a4924720241e788b89243177c166491d885615c497d841b08c91f7e2d2923483171544a5941818dce49743ef417f830205fc0c581831d81060676c905b03023f7a468cadf0c962c422c3c8d1165e192c5b8432b8b0e2db2171cae105c62c32076c19906562474076491f8286051c5a944c3861e30ea195c1990656065c14280df031e00149e0804321b2495219ec00509860cf419580090c82358248ec0090c820cf4195800b000a130c6b0473f861e0a54374873e879f0f3c486c9d70f2114f629e818502f63b3a485c213121607243c890ad10111e86315823488fb01243d041fb86be0d0c23e81fb016223d242bc69f0f42243442b491b9e220fb478f49198d7a1acc360919691ff089c36648cb891252fc12ec8cb064e097247ac3271cb51c1e47a8707038a23fa387c4052a9d190e16e86d70c861c3c00093748023004458949178022528a1d2c0110749012600880488b5b00442d6461b8022186a48ac01116a124460088c38921f00445da490d80224e3a485c0111b71242600890b6920f00445c7490580222cf2481c01117dd11d600884749203004464c48ff80222c7a47ec011192d11ee008847a91f7004462c48f580223192477c011189123b60088c1091d700445fd48e9802229a2473c011178121f60088ba490f7004457e484f80222bba23cc01108f111ce0088472908b004457447b380222f623bac01119691c1e0088b808383004463340f583824fec383889106ca1ecc07380f48d372bfc0e48ad881eb03d4a8546518ee62c9a0e8c137109e143a0e0c1d1076602d43a387b3011e070454e857d8392295212ac79928a21e5a0e8c7b301ce07420eec5730b2e21ec2ca41d184921ecc9fd81d106b20d7c12c825504160e1411886090e0e07741e3c1cf148d0776580857d2546010c1c2832d0656115410583c70c5a07743cc80c30eea1fb4380880f2075077616b85730d36077409e86510a9e4b3a328c7750fda1c04422900120623b4c7fb90390b9e17e432843c7a546010c10585db08b61a942be87990ae216542a787750fda21148009031203e21f47fb4385811e03e49d541f198de07240e78adc83a31ecc04793fb047a0e140f881d104ba217c02280ef018a) (ReplayFast.packedGroup 6 0xd9c0a985bb0ae251e43df872d03f6038430a80f908ba0434925853908b212a421780210c06031c09b41fb83a201243df836702a616ec0f3d24b020612a40efc0870a1d0746024836702a616eca3c885903be074402483670b7651e439681032412019c10d813715761bcc37c830703ad077e3df804902a615c4a3c872d01c2185422180f908ba0434381920908b21c9c2178137004217fc17a41d1809251e4a3e87bf0092201c9048137058a1be4164846f045d054e02494c3047e0334a3c947d0f7e0d9c124872d0e6a1904336825704a600240e888150f0a1d0414d838524960a8c3da8807026e04d49698373067e0a9414c81fb02a60b3418c821f07220a040ef883d0daa19849f285d50826079a151c04928f2530c1ae893685370124a6194790e8624da0e8c0490f7e300412b823f06ce1d040e882d32a5613ac30a829a83a31cb43df804928fa15c433687850e820a8c47486410012094c32e94c328f20d9c1f3830d01f2492c0e8880705f6166c1ed8623004107461b9850f03a222cc18f85c10c190c3618687410092190400482570cda530ca3c947d0f7e1cb4a998373067e492c28781d1109e0c7c2e0883d10ca151415693e487cf1854a74808a867f4e2c19f862c861b012406694c317fe15c43df830d11120124a61947907ce42b449943e7863e1704043874302ba1b9a186c80706e60a2c23681c9061a2d0a151c641001212c4429852f0c2a0a8a14dc74106ce0b4c14d859b00f60f9c304846291d30124a3e94c328f218be59081cf18d10bee34e862f1f1e0bec38f48898a1e1642429c4850961213e0eb846325e2204a40ad46b009111be44493e885470a8c23747b98092530ca3c947d0d360d76856835d0e851ed640d874123651d3e005800f0f6a056a31fc7bf0aa61e4230dc6b517521e4c5e24285a96a18fa10ac6a90f220a1410a876d07061e4490280fb122d0856354879100921d3c10a40a188e6186c41a800101411dce80481791e0d1da63028abc8ec31d847ae824d1ef51d86125824f2195198633083ed07ee456a008c74d0a261c0409b85ad0022409a34fcac715921dcc54e460da9e23bec1fc910c884b109409d44cb926210e47b34021884600841b9413b82760dca1dec3bd06e51326265851709911686258860d0b4118fe8fd81368a4f19f43b680030a4d13a6a61804886e70dcc2748c428a4f4a942b88555032a18fc215852703990dce1b98aa68c7f10ac31f81cc89d323a44298aa715524c1c5f09479050e2eba008c01109d2213a2a2c54520360fb4808454587ee151233fcb5b03862bea2a2c40320190f56360919a8403080407d8394866b0f5452a4245838a24120dfc555279e06ac9d18063037d027e04f876d0b5a52ec578867f0b5a027c0e186bf0f7254343b087ec813f19fc2d6869f28ce2bc43b4869f0cfe307460985450b5a0cd41d783cf181a2e6c2bd824515e2227c08e809f29711a7e54285ad110a1a7c2948af08cff2a1440a87610d7e306460e8c130a8a16b448d94c728f21ffc60f857b010a30343b7856d01822f1c33f932b0c76039c1bc491b902a1d8435f81c315e120562d688150aaa246c5cd8ca51509246e3f6828d1831205634f8af08ec3275c542469f839e1fb2322cc1919821ba465441fb88ba07ea170c2e11f350f061d58214859f021c3a1428580921a7a121c097094d07de04c80dfa79a08f41bf83c0813307dc7d9850924124cac04c8069180a4fdc16740998132090c07392fb03e9026606f809928a20a1400e80e703e90a16904881f01be02641bf94a906521e5439183c1260e057433c82850a7a1b9c042830f18762054616428599ee021c0408285004e09f40808093180a4a12255ccc328ba30ea223c081256d037e40f83290f1a482438f80990f2a0dfca54930701be4a7c0ae9571088e02cc1d182851f6e040a223c54f020a3edc3228447282e1f7c23840dfa7860264194879506fe52a405980df050a12ac08140dfa412207c98380de89573edc1d186452422505a06fc15d01320664a3f8485067611a204cc54f06521e543b6837f2952037c04c932b007e3edc0138199025204346da92110956142400184688cd71c7c554866b0f02070c3b08b7b171220cc5aa41338d7a09ca06fd3c30086037c17980cb003a1c8c09940df86fe037c106827c86530dfc1d3832907520f0607383c1265501f6496807d18551d8638f8aa90cd61d843c048fb8d7e070c9708b2491df3f9c0b68ed291db05b476748eb826e129c8dc46ed8dda2c82463c1370fb90bfe01582fe8e9f1d3c3ba487b9016192c3ba481f86360dfc1d08329103d21ce0e18b248f7f154c024476983861afa3b0c1c3168d1bb60e18b828af70d3c1a98b9a89e71d8434e815a88d315442158bca87fb0ff419581c305c50ff635a8bc5071f193464f4035806a10eca8b43618bea4e52014c02908c503ae53981cf147100a60758381064a00a42cc81ab01ca17aa10bc17902da3fa2078ced502ca3ba2014c35101d60c9407880431e7a00fc29681b701ca002c1c3838f07020e2c2bd845f0a5e13b410b88c70051056656086ed153903c607883510af611a4218876881e303ac1c3838f07020d442bd80e501e206dc0ac852d09120224ac784ed0a06231c1b084f304ea0c7c2e08aa700420ff48f194ab0f610d862bd80eb036e)) (q (ReplayFast.packedGroup 6 0x70c587444f8c4e176c2ec8529042a1db43a594bb089e174c980813706da1914818444f8c4e17643b682150bb62b043a584e9089e2e0a294c21503161db43a586b9193610e456084e919821cdc29482150d721db4a5d869a8a5308543b694bb0ba64c0409b836d202d13a64eb8c61101d0d061a083ed07f23c421a0d141080a3c7a042c085115a31f433f873a810b14a43ee8555194a0214354876309d219e4456857123e602bca1987ad032a413c3eb80f901c20d041e2850f021a0ecc38f869d1006209c4468622904f22ec48c480380b2535422c80208faf4a5429488ad05e61f5a3eec8ad03ee039c3ebd5330a1d14a62948c5c8ec714a43ff8c5c810b32bc3d685550a523174659879515360d6c1d38b7b06fa021461942df832a0b7a294c5290ec51efe22d80208f73021c98b47b580da08b23d6cc61298e1d8c62e467f8c6e143a326c67f0392073c56a45898a42193457181cf038616223bbc40d0eed1e6e3cd840508063c023d2c69b0f4347ac33c479b9df61034888477780ee008426d816d080a41aa3b1c1c916f51d067968405229d1cee2aa83168e1f1c3c399c3ed07f23c62387cf27080a4522386c4051e611626596858916bd1be6202840f2299105620a914507f23c5220ac4050829071659981c517511bc66b985ed0195132e498843d09950b8e1718ae30c9a2342108cc6f100608445d3464b8c9605e40b28ee08c9723b47f242118c96084464d46e78ec60d0a36dc0a70aaa04dc2078179080a403a35ac6b522aa101479746b585c2103c78c46a196ea070c0e48af88ca324940e7865086bb03e41ae40a78fa6055405389368c3714842ad8685077a2dd40e181c90c351a16834816f221d156e499859e83231f5c45091c10e762c02053c3190aaa1f4c31f81910aaa1f4c2ad863f121618743a68513014d19c643e87748cdb42b43c842bd8ffe02d415e466580de0602330c5510206041403583a30ae210ac0cc942087ab1af41ea465d80061c0a312c6bd0a8117ce2f986b307a5186e57c83bd15ed18561f386148c2f56445b24615877a3c32306cf1707da3c9220ac3ed1e45034e069846c86c346fc4be42718c620d842fa827126dd0f4e1e992770829182e1e580208983070c59044b99682070c57544b7896e09bc1359050896f3e641368f9c88ef11dc25b911b098244a225bc4b9096d18265578a6d0c9e2b1a090cac7155e291c55b812114d917561f480208b6701a4231435386aa0d4c57145ab83922022103c267040e1fc441383d2835f1b640d7459f87ce31522cdc6a12495161e2c383f507da45422c3d17505c245122bbc5710ce115b68ad82e1231913e639083f50ec10fae1e2927880f30fac03c447b87d6185a23ac3eb08e911ce1f58472882b0fac23d43d387d60f4a1b9c41506e5101620283728807100c1b943bf877e0dca207c40f06e5104627c837287f30fe41b943f787ee0dca1fac3f506e50fc61f8837287db0fb41b943cd879a0dca206c41106e5085e206837281430fdc05040f1842e03c209ec3890279156636488c88a3b15dc28e4545880642ba165c35705951506018870e8a0b021c3d0430d8ab20c321b0c05706c113f6495835089ef1b1439943718cca0dc2272d2dd00910bd631f82f4894351ec024446f8f4a0eaa236c685075510de31f9582885b152421b40ad871a02b2213c7890b5510062aa93cf007e22621a5c01706950b86200837285b7109c1708f9f05b63f02170c2dd05c1109e7528fba882718942168b3887cf13f41b9429798320a5c5d3439180d6537a10ac2150ee90e3e1d5879a851f09342e8826b051e1fdc3fa8871237a167a15dc23d06b20dfc1a14085810a02f455e40858b66021204cd07106e610147734085a9761ffc2aa8ca5298e0b5c38f945107261e4c3ca8679010a02640978723071e09cc15d861a871f1c345dd8cb10a8213945f542bb8d6a0e3a04cccc11786326c27b8cae810b19e416b871f01320aec042827281331c34a2e8bbb192632c460a83530d2e15b4651809917d502f6a2885b315ca20cc45487ad017a2a140978ab68657161c195435d88861f72189c02108b61b420c0c60102ff22cc1f44175953a0c4c542416b832a065c19a4169810201ec013416782ce05a40c0416782fe059c0b581751d890c363788d4c860f1af4359913085f7183c3018020854718341b9429b8b821b9a14cc623046d0986282842706e5031e06381fb816223da0e8c4591166128436d41b196c21ddc5c4417388da0dca0b4c16902ee05cc7654153983203361898c68818f031c14f81d0818f031c07281d0818f03340638153047e4a5401381d10f7e0d9c8fc8103010e0a641b9929508ba012492585bb0ae2530ca3c947d0e5a06c4856940704c24f4418f85c10222143c55d8539043610bc01c85e705360a8c36081fa8547100c801429b9f7e4bcc8724299809251f43df81d3067d07ee60c811b1641077e35e84391935033606680490f7e054ca61947928fa077c403826103cf0dcc34d846d0a41077e02483670b761bec08187bf03be492a0e8c049298624e2063c0490f7e0d9c0a985bb03a2079c0e880490f7e0d9c0a991f90f0a16ec07c80e108ba1cb430a810d08b200849af924b0952110c07280c728f204dc16283050f7201243df836723f21e14a619479026624cc30540c78092) (q (ReplayFast.packedGroup 6 0x1fec226863a8b0f0d4448b456786a220242b3856b838622e22b3c3b306f50e561a88394871f0eac33c890f226d0dee10985ab06a30d44336837b0e3e20141d5890d071e18742b38511074a46522b3c2cf0f2115661f68edc801b0034005803d07fd149e774816f1e1103d63fe80f4830f061c3e0427b8aa230043b6842b0ae209ec403865d074507362a88527100e07322a5c4891a850fee0cc8026838b071457143af8e420ba45dc435582421e0c31642e5881e0fd41708f0a824300448f1411b8182373c56440c187f60304560835503861e443ca8aaf0a96067452a8a8f07020ebca2491ad150a046c09081a123661f441728abc87f71e440608337158103061aa8aaf0a9619243b78d41112a228c2b380c107f61564557854b06aa1dbc32480c1151e1dbc3c88a550702482455b8697236a2a121fdc76f157a388c1fd456783861a041fd455982aa29521fdc3fb14a911ee35785e908e64ffc23d4557a24a06140bd816f1e4e408421f907a8aa7097c536454d80221f92260c065098114a61278eb687e344bc88c83f12249091612287b289f30dec2d58dcf04251386289845b0b0d0dee63087908693122c1d1412580224e2a05ec357063a46d40f79581086a516a038c79128a204bc55b879109c22abc2b384f90f22519c5609451024a0f3c2aa8807157a29545638143017a15ac1bd876f151e01c438483490eb113e63c89467108913863c894c71591135644e873889a314f4781844302da4172260c54f011217b428188c0840f023c2fd805f040e03da24ec49d05c20fd48a0449da29a0fb48b8444f89ba223a1d6c3ad22ad0f5e36689190ee90efe1df840307da45e21dfd15707ee45021aec3bd19510bf614487fa855b47c466b42978b7a497a148cc3f18461df461d41f789aa4f7a00cc451107a00620edca9d093a29f20c0c1c918dd057e16b831e819b031c3de85ba80b719240f84049a52a475a008c5dd0bb2176c31386290b4a113c00180110eea012464d8ac100b60b8421c840507da10ec1df8149019a057c1158f2b1e7e163408192950301057e3ba8ac108720fb421d83bf019a0ef40af8e9f103632a20afc149080a0b840018f2b1e7e212c2c688b502050336865834123023dec115822301f2447c87e8fd3072e50f413593b70fc1016e31485db0bb2113c00886270092326c560805b03b6000c2ee85a9019a08ac11083410e1e040c082815f07f205e40b6900d0886419a0afc77519d63bac7858ef3049a0fd402f8d1f1e1a3c4c2c6858b08aa14e40fb881b090a129c7638165055a3b6c60c806b0632057a0fbcf0b07ea3c3402f85fb0a1e4a1c25a84d11db60f5c30688290fe60092066c05b0022189c31485db019a0a443ba8ac103ee03e48e142918bba176446784f9178507de56087750206041438a835d28ae1a12066c6290bb6176400886270092326c560805b03b617740668223068207dc1fc8185221907de77582911df5033600886270c52012464d8ac10bba08b404085db0bb2113c02d81db0b86130407c82fd03ee0ea48b390c5019a0e5c126829683ef1dd42c681f68983176408084cb02f605bc2ec84c1087a3d4435b8f468983404c35b906c83ef2b0411680f905fa07dc8a08fc921e217ec02f90a485fb44348718fbd055317ec02f93f283ef07dc8518291872e093415482971a2a30620fbcac1045a03e41cb81f705221fdc3fa9227237a33649f890ba83ef1dd4133826b1f4e210c12682a90ab24da414b41dba2c610548a2843d0456088c7ba911721e603e41cb85fb00be4f547e6405b8022189c3148ac10eea113c00185dd0bb2176c0ed808100f608ac1118e9f12fe206ca2b81f71d3e016c25a90bd21da443c342864309c2454a02dc4b525de136417e91132232438c85890570b1a093402d883d1a3e445217ec16f20824134321907083ef445c0c4816f22a24bbc83741db8c52189c2ed85d90bba00440ed840f03ee4544977816d20dd07de31380111582040c31486270bb617642ee801103b6103c560877501ce116c2df881b03ee1be485e8741049a0bf4925872b21da1b6c46e41f78022189c560810525de176c31380110eea18a42df881b158203843a1844f000607dc45985530aaa163432285d30d3507de4bf804324a9076e5608eeb1e2209343a180fb8eea2f0c5c1947909810126313801101f61dd2008c629089e17742ec85db0c4e012439a81db03ee21e422495050d0e026c29488b90a9a21ec944889f0f5e157408b941b00220b4418e82008a5317640c581f78c5205cc47e81db0092113c2ee85d903ee2ee455d9479161e28ec0e18b6e83ef05cc47e852905122f8c0fb881f0e4632446168697181914a60b9828d1899076e3148173155e1e4407dc5d90315012631481730bb2176c07d80490f2220dc0c58ab0809318a40b981db0a52012448045298c5205cc0ed80fb0bb620dc64f41db81f618a42ee85d90bb6062ca8294b30aae0124008831d1a2903ee31481730bb2076c3c8804901f62404a82870683b718a40b985d903b6062c55741db8bb2062c3148173193e17640c581730bb6076c2dd832514761482274c6bd0681113e31382150bb2176c3b6874b0c52113c660821503161db40b98ab1297613a458881c316e1113e31486270bb208540c5844f02e61dbc3be8ca1189a2abc63094c716de) (ReplayFast.packedGroup 6 0x8f4197833b0a0202a205dc13d157902b600d83650aaa06ac00d80ad032a0d943cf838d0ae6067c397807f041a082c11e88b1298a168c4489238815b006c0ca83650f3e15cc03f820b015a1c5ca62923880ff006c05d80b5063e04ec11a80e90c56058c03f865a81d3006c05d80b5063e04ec2e08163080e02a40d681c1117a0a0441580e883833c24207912a835b006c2aa876d26c1069e24084e682c7006c1b285550356006ca3c80bb016a0c7c2e0807f080e058c2838509157a1c040ae87b105aa41820b1c01b0aaa061c00d9479017602d418f85c1027601fc11e84070eda413c001879b024a0a0413f882b071a069c28181631579069e00d8555032a143c3d888b30829061e600801a82cf52ec00d413b803603d405d80b528f20d9411e84070e8e04ec2838509083a170418f8abd02ba08bc02c80a9027222c41c681628277006c3a39479047a53cc044828104fa01a403f80bb016a170418f838d10461a8c8dd880f03260fc207ac8ad003502a600d8365290501fe00d80bb080e03d40b380a900fe39ac08494cc8153006c3b394790a06141c09d808880ff006c1b2819f02ce15bc3b3947900fe1baca798d43048e1c6203fc01b0ece01fc05485b5264d02a600d80a907b2152a0b3c01b28f202d418f85c106ca067c203816681eb006ca3c80bb016a0c7c2e08365033e101c07a8167957a05740b1c71f027903d600d80f50a0e140c05d80b5063e51f41b28555045a212ca7c8283035903d600d80f528f202ec05a831f0b820d940cf84070aaa058c21281d30e8e08b40b381870bc617fc186871c830f006c2b783652582496412b883904ea138a0b3c01b0ade152c0b394730271058e55e815d0e3e11da07ac01b0aaa03d4925413d8c0a0b5483140f581ea02ec05a831f082e08d209dc017196d03d600d80bb016a0c7c2e0947d01ea23543cd40f5863e1704300879a817703d40b180ba81fb1f5400d40e9830e4f9a05ac3b300360dfca549479158e006ca3c8a85003651e43fe8aaf0a92101ca28811706fe52a4a3a876d279a0c2c52a81c71582531c9d9889510022a3c00d8375290e1da490487b08037006c1bd80e901fa04f200dc58700360ecc00d80e901fa08541d5879108fa184405a87010b5a143411c9192816b1e44a7581fc803703a40fe80fd0f220eac00d831f10ae53ac1ca401b83fa0e0c8ec858701d207f400d80fd0eea1e441d580b52b0e53aca3185ad020a021c289874d0d824632074c0e9034e07f43c881ef048a02d41ca40e98402090410981fd06be006c07e87910756070405a882d03de0c6407488af056a01ec45b92070caa006c289813a83830e540d3c351122e07043c883ab26aa03f4493833103fa0d7c05a81a7058212420e0c1c103f9091610081fd06be03f41d5825f11ea2484457420181fa09143c887750abe0802122c7910ffe161a120c1fd047e1e42109c37b03fa1e44a4c824083fb084c0fe80fd07561e5c1bd84fb068909061bf83ab01fa249a109c1fd0f22006c07e83ab0d4a197c33c83d683fb202c07e82fd0ee9006e1bd801b04420d440fe83830ac6245a0fec37b003608841204193802218b209ec2950689006e00d822b0516004407e87910036021c31685fd0b5e048411581fd06a2091428883a5053a084c0c9813c853b0d4448a815d20b6070448541fd803603f43ba835107561e440fe80110456021c31681210b5e17f43ef828b048a24540ae8511074a41fc3569080851703f41d5879707520dea122c0fd0f222174430847c84770d5c16941fd803607f4109c0fd0f220044115808706a907f600d80fd06a20eac3c882130f2e11f41c480110456021c9c5812110c207f2109c213003603f43c880110456021c31681210ead084e10980fd0ce1084e07e82e7068907f61808193853a1dea00dc0fd0f220eac0fe82f300361fec2c3835b044e0af410987910ffe0c7418d872901fa08541a88809101616dc406857b11fa064c11d878710a9084e07e87750756239c144890280370bcc07e867103fa0bcc1a7801b1172084c07e877506a20a2c122401b8bb2089c00d434f8f220e5405a822704bd0bce9958790852b03f41d5879684830eac07e8e7e803703f41d587910036090424841fd845a1e4414a948b0f220a540fe86bb01fa0eac1ca88db075107f614a85dd0f2207f40078690852b177407e879107560a5417983a90f2e0e0c1d08357088e07f2179c29501fa08543c8847d12160e3a14ac37b038303f41d58d2b23b103f607e876d06f6174c1a888090ad6159c1bd80fd0eda1e441e087ff11fa15242db834f101a0a5427c86d30c821384081807b05e607043d444e18f220eaca2583df01f2021c9cc85ad0e0213821efc3df046113e61bd80fd0eda1e441d483c10ffe23f490282950d8a18ac11582271576040c405845b0c9e0d0214ac0fd0eda159c1e087290f220d4436884f906f620244068193122205042d285b7052a070c45c9205135a0cc41d487fb0456089c0818491019e202c3d187db1032142a2d2c76d0ba503f61bd8dcf01fa06742c3444d82060414047954481fb0dec45c87910ffe23f407e83c11172113442a87910f5253ac40540fd8ace0f041bd88b9089a20343c887ff0d2e16dc47e885501fa202a226c567101a22e4285837b112a228c3ec8791124632340a0881904de))))) (q (q (q (ReplayFast.packedGroup 6 0x31c33990e106861d440e5876d03ce09041ac886f110e117c198852f03ce4f048da871d09da19aa0f5c04f011216e42ca80210ea2072c15093a90cf219dc1ba82450b861784131846325ae057e133828d083e0fb483a90c91fa205bc02a803b223a1f0c3e3821f244e1fc487d81eb04060a940af441fa27e41ac7e3816f00aa44443e3821f0fe23364877428d87ee100c8338fc303661b045c142638042039c97c85af0f4a071414484b882ff4d5c22f92db0a5e00a4131416ba0220fdc806404f809e072c2dc404f87960224150820f09de19043b680030326013c33c8735048a1d240b587510012053c0808103013601dc45f829d21ba20f4214817f0d82107c483417f82fe326c5dc86b3051a20fc5ac43738d6645620bfc17302fe0ef42a183730be2110220dc3bd0e0a07245ba417f96ea0724629416b8cf205ac0ca81ab0976360400c92f4809f013c2dc416b866a05aca03814f80de05fa027c04f06861d440f3404f8326022410786410eda000c1208245288a16e406f83430012106c0a78103117e235c14e8561017a04dc027855b08063e4480a826f0971156e7f18ffd1f2640ac2fa8a88809f0db40b9804e829f03840bf40898112091c2dc8089048e091443581930cf20d0c14183a110a215b44eb80bd01d723ec04f4089829e16e40a786cb0d8e16d40e680690b5602249d1800f080207342d58335241603acab18aaf0e7e0f9c1de90ed04da453a0a7c5b70d961b1c2da84f5039a16ac14180bb01ea131c18694b10d4214842ad80db077a453c2e388bf0b7643b410f920702d2053c30d45c7839a183c87685bb84da12e22dbc28301ea152c63081e68b6b1b2c13045af86861e822d6d2d7005112b60148334841314e4256820908621a3a1afc35f0f4e381c0134033887600ca2cac6cb0396064a0e6c5950399167e1f3859f039e2c5a172c2e50b4b169478683ed1e3516ae13f80ba8b530cac0e482108b4b0fe4202913c8b3725f48df85c68b2f1b0435e918a875f097c1d74595842e0fd4170913e8b27443c201912687f70b8410b9157087a3dc20eac2b50b220fec0ea447388e6504c94645918402066c8e8456d8ada085c201915083fb16441fa81fc8b23446c1f6910e839b073489e83f7229507361f6840322dd006e0e6801a8317062c00d458f8db6006a066c0cd003516368fe801a8983130400d4085810a006a2c5c73b0035161e2cd801a8413082400d45838dee006a2bbc5770035160630b801a8aff198400d43e187c2006a2bdc57f00351006200801a8aeb209400d4427884e006a266c4cd003515ce957801a8ae323ac00d456fa50a006a234c469003506fe0df801a8ad7187c00d45678eca006a2aad4ad00351316262801a803f007c00d447f88fe006a2a8c75d0035146628c801a8a9f1cac00d44f589ea006a2a5c70b003514fe48e801a8a5b24a400d4513914e006a288c863003507760ee801a8a1b236400d450b8b06006a284c52d00350cde19b801a8a0f14fc00d4503a98e006a280ca7900350eee1dd801a89f719f400d44f9a982006a273c5930035138e2dd801a892b125400d44e1a5f6006a249d49b00351246403801a89034c0400d447d90ce006a23bd46700351096a55801a880f1edc00d40c38186006a1f9c5e300350f5e1f9801a878355d400d43b38b96006a1d5c5810035078e0f1801a874b206c00d43a191f2006a1cad45100350e3e41b801a871b3e8c00d437b9536006a1bad4cf00350d9663d801a86b74da400d43519f12006a1a7d1b300350d16a44801a868751e400d430da486006a180d3cf00350bf6952801a85e7482400d42e7a5ba006a160d2df00350af690e801a856b15bc00d42a18b16006a14ec50300350a56284801a8517141c00d42838ae2006a13fc54f003509f63c7801a84f71e2400d42798ae6006a13ac785003509462ba801a848f1e5400d42458f26006a120c78d003508f62cb801a8473165400d42158b22006a109c58f0035083e2c6801a841b155400d42018aa2006a0fec2e12219074e00d8b3328f22b6a0e5c653018e21aa0e3c2510eb50706958801a835b006c90e816301f24fdc67241a7a3fe006a0cfc41902c7006c2a8921b01f24bea09ec01b0aa209ec90d413b827610142018f34827745742068f1681df05f40bc8f2a81d311240bd80b5a00e132c02740ad863a1e62054c539094e072a03fc01b00061db42c04061803601fc1b2823d032a082c03087b70152411c39886e1068609e413b80f50926118a054c01b015201fc106820b0e8e0d942038555015a06ac00d856f242a069a056c01b01520184a3e807f041a1d1c1b28503016a1c0434e85a302724962054c01b0faa006c03f80610152101c105815d041a0d942aa85a3015a02ee925801a815b006ca3e80ad016b083c08c8693043a217c07786cc815b122c15086e3209e0452054c01b0f6e4d02030c01b00fe083c106820b0e8e02d4a3c8365047a101c0ca85c1063e02b405480e90a5e14c41a1827700c21224088848b0e4a02ea074c01b080e02d4056947900fe082c107820d0e8e03a438f813b0926141c0448193004104ee00d807f015a082c20380b50e8e083410780e9003602b403f820b0e3e15bc05a870a81d3006ca3c831f0b820d942aa925b003602ec2b784e70a0e02240c9879a815301fc106874706ca) (ReplayFast.packedGroup 6 0xd44171407d824208ac00884ed06aa143cab880df02e601f435e80fba0ee0fb483640df9936306426184ca8113036c07081050886010c01380cb0332049c22c850f00420484393407781ca036c070820f009e1db4001845d01be009c044807702fe043422c804f09d2326c150810d0042048427681930c060d04085824901f6089c55d854d061212ac306843902da0fe483340fb809e1ac407d86ad068105fe02780e101ca01dc06f808901b6009c22e82a1041e1db4001810702d6117c010852f283e04540f78227065e476414d416b829e0f8c22c812d890a143a083c8cb0a1e121412e947e81bf003c295408981c2117407280db041e013c3b680030026009c088845900ee0224090810709d2037a083c93d0efe07bc0ae80ad1576493a06fd1e1082a12c43224089809e24641a186ec80ef0d0c07c825f11a608a4112891923b21a6a027c76d00061904044820f0542013c01b8077025a072c2ca80090dea0084032813f0862009c0878109020e05ac2188641001211540fa8101018e037c12982590dce1e620b5c04f006e04b42ca80770112072c37a80210eda000c10782a10c82002409f84310c6a14bc257846301f2004c2d7826502c212c40b58679148603aa0b5c089009e04b401b859503961bd423184af018e0914131413f8a72135c088812280ef00dc027808900ee0904122867910d6064c37a813f00421bd41ac803d0082235c91586df0b5a4bb209fc03700ee09140fd867880ef00dc027808900ee04b40e585950dea0082096c0370b71041ea6688170cf1027e90581da80ef00dc01e803f060201dc040833480ef0a7c2dc4037809e022410784ef0c821db400182470d9609ec13e86c7001200dc083829d09ae00840328077087e4e8c18084ac80ef008401484630aca10c4040802101f2033c0ab801306021a840f880770e020584374809e80ef14841de854306e200843208077124a12e414381c480ef019403b813f06be290c18586e50e72225444d87d90f9a21040c68497023a145c0da8ada820f00dc32080090d8e09f43658247009e0224150820f0eda000c287802100e6047c083874f0246044442985390bbe18d433d8463127a2292091d3f901ba1dea083c021020e047e22b8613007e025a083c02100ca143c06c834307d6553437f885281b312bc49b4097870e052c1994073809e1b2c01b802100ca091c21f93a3060217aa01bc089041e013c039827d0dea549426d850f012e123c12492f107961904004827b048e1aa409f84ef0eda000c08f823f0e9e05fc0138077020e0424088885308b21bfc152835f058624f41858007006e2c640e78c5c806f0364264884d0f9e063401b81e50fc21f8c3fc87cb0526073c09140d981b2073c3a9411f8112083c027807304fa1bd4a9284db0a1e025c052c2470bd5025e40b81270fd1013e096804f048e09f43b68089041e1b2c3638097023e029414e816b095e24920b5c343260605843f694ed0b1505860b0840307da45ea0b0d14507ee456a08fc0a5023d051600e80a30801047e0e781c9005215945a0828703a5029614e8641001213bc00184d921ba10a421883e511660f8c08181690202026c3a88641014a0d0c18a811f08361d445dc8161028a0724626414596ea2d0c5ac8697050e2d3410c8b3a823f05140b0816b03922dd408f8b4282d731145fb811f823e127a0b0c18116e105160a2877118dd05162a48441106222740b0873c814b040404d86410d4207d429081f1077a150c08c84410d3a20c437284d4812f04b4027827d0d960224107876d0006143c04b817f0041025e3b680030112083c02782470d9609f4363812d0a1e190400482a1014a025c22c80db090a05a204bc76d000602241508641009e002428782470d9609f4363812d014a03e403181bb095e03e4290864d03e2025c0a281eb02ca3d241f68f46828b0c940b2843b02d5025e03180090006129c01f8429012e009cab88243028a0c9621d8267a0ce0fdc835414582de050c0a288f30e5210ec13383f7097e12f4720842c84cf443489f9143044a087c85d90eb0496277a121c54903d6050c479873d113a20c422083ed08063de20f5cf5107da3d4a0ddc30104860ffa052c10103760294a9288bf08c502961a185211bf60a041a181f10a92095c32680a50136143c3208169045e1214ab8831f283e045c25c84b7028623cc39e889f0f5e157456d417f8c82002408180e108b2053c24288832a4904b6320804f00121b1c13e827b0d96091c04482a1041e1db400181eb04ce00840969407051a01bc28782df02fd04b602786cb01121db4001820f0542091c363827b04fa07ac1338021066a0c942878c05025a31f411886dd096651da192c04f048e0cd436580890eda000c10782a10d8e1904004827b04fa07ac1338021053a43741f28431062a413c3d887771e66100c78a4267807e4d5ca7985b283d7190400481eb053a099c19a8029051b501c1f1814e84cf144c1808817093650fc3d88203202e1014769420382f2059477241eb82fe0c0440b92c72a4a50fc2ea417f8c82002419a940724760c94198838b070e1c7c3b4813b00c653cc461954d2a4a053c0bf847108bd037e06380de809f013c2dc81eb018e0d0c3a8820308c6079c06fc24101be21ba101c5b9009e02242ca802101f2039c15093a903d6)) (q (ReplayFast.packedGroup 6 0xa5414e812720523a7c80e83ed2025049e201901281f7049c14a829d0c96059409a90851d3e03ea09ac40320d9049e0be816520fd047603481ac821f043c1fb84032019043e80d83ed2021042e1508480820f183420283f9228d037e380864502c1029e78f824d1dd900f635982be8067042c01e8107047a037c085803301f211fc02782e91936029c35e849c8067037c01e80330216057c08740df807a047430080df05c9047608581930079041e0af82e4814f042c0af803d8066042c13081cd007a0b8410b8fc701f2116c11e847f06e6013c1fd8c9a807b0984019810b007a03e411e847f014d00f67eb84031f8900ce11e80cf006600f408040a7809e165c083403d876e029c0208225007a02ec093820d04fe080409a8137056e00740f782c72a8900ce05381cd019e00cc303830c806700cc0ff80a7076e073401e810b117e070405d82f3009e18fc11785970b6e0c743c586450ad9029e08580a70325041e1748c9a814f033c300940e807b033c081803d014e037e115818903f9029e085815e807b00f401f821705c202ec0b8820d04fe4904835403d842e0b8401e817d202100f61fa82e1021600cc0ff80cf007a18042fe85ff0502450c13586b301bd00f608581928067033c0858033007a029c170821707ea43bc87586011d3e041c07a811d02fa3fea08ec03f0456490487181772099029e170840f1de500f6081821705c200f411190110306087c888403d80ce00fc10f8223222207347228e4302ee3014141906b01ea137c92092e304fe0822019c11d019e029c201810302e6440c602821b01ea434410f912700663dfc01e82f3024e05bc920907c82e7042c08e815f8c02064a019c5d7049600ca053c11d019e43b408180f5180a088c10f815f240e02ec1798127014e04da0afc21f2416082c179812710da1a1208ec10b039a057c08e90ec82bf073408583ed21f204763018192821f3f141f68fce8217043c07a85ab09ea08f436585750d92091c2cf810b0b4a040c02480bb098e039c0af85210c2a0ef40bc816d0b1e403c4369068821f02ec106827f047a09840e680690402013c36693f70d32043c0e78933088a2b8c1438aea821f09840e68069047a080402786cd08b6040401e84a10eda091c9fb869902be167c08786070a762494637810101361d442228a3b07764d649208353065e436c18f8b0105a6047437281910341057e350844518aa073c1908ae6821f040401e80f50b5608940879241024f164c0bd90230806403a087c0f50ea2186a085c4f5047a1b242b9857500d21804114823301ea0e141d74107a7d20e92074c5fd0325037e1f3841117ca0fcc5f4405b8b520d0c290805b0d3502d61f6907280fb100c3864077818e18fc0828103011e01dc03e84a30952008403785a080fb01dc14e81050206023c06394cd019600840228c05055501de0828103004201dc287809d00f901de04780c70086032c0ca807d0a1d004e1ba80a3032a031c664863f0e5a12a407c850f056a155428d84e50a0e013c06f80b500f605a42c5810d021246840748019002601da074c2b509da118c0d786a70b86057a05ac4a90169037e0c980b5a9f201ec1b5407d8c7e1cb445940778d9a24645e1405589520a2c380813723d21cd431f94b50e8a06746c080850372241a009c6cd1232326c009805500ee16e42018405075a03e47984077a2ae430420685b904963c4407c8f7280ab093c12685b9087242fc7ad840d01f23baa009c6cd1232326c009824f0c8e093421c8fa7217e430c7ad85e904de1a0c410805480270efc48c86cd0952326c009835d12321b347e4915722c24304137840d04963c447b98821280e41b40b781b322260de459f40139936191c1268013087230147d390bf2186136c13785e90d060156820887f0f920152009c4391f4e428c13890c28003004c0008011067d00060098103054211940808093007a013c03b80cb08c6040c03482a108ca0404049803d004e4efc000807d03de07cc05a84db1026075a05ac46307d2143c30c84f080fb0a8455d8107236e1dac26d815d11ae1e62000c103020200f423180690492246415084650126009c9df81090ea201f455d920f0ed61e641c988d7236a481c09b829d000e12ac13982930fee489c4628cd70002457487a89df22d101f6112821b03de0c1460c8137053a130c34d8241095609cc7e0913904e243a203bc04f1232004c231810300d20a842328101012600f401393bf0b16042c8278c190212049c34e850f0c8a075c2f288df04360c1461d830f05b6445c8738d0f2259004e02780e500ee004c06f807d077e05cc1ca85a880fb004c090810b00ee03941fe80130242042c0c9860301b6037c150845f0a5e46a4072804f068209cc07c8229045605a403e810f02fe143c34684b505a203a405a8fff1fea190c818417f832616c4008820f053a12c40ae91e103d20b2c3cc4173809e0ff41df40df8026083c3b6800301be11640c7809c81bf004c03b820f0eda000c299816b01bd042e150820f04aa54ec0d540df841e1db4001853301c2133c22980e501b6013c013892f07d616f447b838507fa192a009c0e10542083c3b68003002614bc299810d094624bc22f401380ee039406d80e10542083c027876d0006022401f818f01f2009c009845900fa0efc19585a90386) (q (ReplayFast.packedGroup 6 0x15aa0e2c58509322dea0dcc8f1175106de12386d0836b09ec1a341b3809e02b20d7c51908c904961e081250929034e069858c835b08341238554835745fc20191488353060c0b2810e83470fb476341a183120424091419182c606420cec06309c106469d182bc831b247c618814116f1062e201908c8307060c133418982f6043a04bc387012e48ea0bcc17907f2101483340b5816a41ea0c1c40307da41d20c0c0c1159105fe1ac8087045208aca2d804f075105f6141845e82f3156476d40c1948e0304563417184a208e20a9d14907ee457a0a8c6cd0001052621e8668827343041f690ca824f132c5dc411d9ee60fb47bd41178c6a19ea077c0ef07da100c88e40b79de60fe487540b3823a4fdc05b80b2821b3dc41fb8f6c81df44441fb910c816f013c36640b39d3e4fdc36840ad8d8a15aa01ec02d00aa143c15a803d014f083411c403d80aa01f4287802d014e055401e870f0aaa18fc38084150e6e21cc35f40a780aa143c016803d0e1e01f4053831f06ca1e2c2aa8415041a1cdc59281c30a221afa053c3a90b820a8a04dc8cd076500f601680550c02064c99486ce805b01543b6820f0006040c016860125de053c0ca813724a900b602a812500fa024401683ed07f23c4c31881251e262d2c77986030442064c77d827d048e0e5c38087ed082900b6092807d005a450c785802f2176111c10e94d521d6092401e402f805e093446282bf0fc243ac3fc8293044233fa016c12500fa173c20284391e4200b413e82470e0210543f683971dfa23fc0538eed0d5600ec43a8877103a1eac1e481ed0dd21bbc9b68bc4805b041403e81210326326c08385e70c0653e49b680b31dea1054a6a81d90dae029c01640918122026c48c87bf0205026e02a80910d52064c30084e881231af40a4805501360efc48c806927ee02443b6820f000620f204dc6bd0d520154115812101d2064c114822304e653e428784b50d660c1c8cf90df0c86441a048c6c307a9017e034883d27ed01762878055810e040c082811700be0a2c14a8091026e010c0d1805d068602dc35e815100aa138c3224091852a0a2c02f81170136024435e828b052a04d41b68ec3015a3b1a048c103088e043404881270d7a0db476685c501de11ec3df8ed081df10e47634091888e089ca6a80c70e0203bc0484127820604d4211845b12310436081813702720434940820d0686200a04dc1270206041408b805f0516026c021805d0d7a054614a8137016e0d0c1458085033a068c02f81b900aa138c10893c107ae140c48f84ab0e3e427204dc1050136045c02f828b052a05e435e8c19026a05441b280c7164232a40a98547069a2f0c0d0824d0561054614a87010a82405a09ac19d010a0e54a668343035206e41084127822e017c14a81270d7a19141b294cd0c5d049e3728137107203be35e864481ab02a44429460815b10e423940918ee605ec769405f852a03bc09b820d030e03bc09382950cae04dc0438105078a04340d181030686083406a81490542017c3cc872f0a7202b418f8389116218f40738090815b0a540778137010e041408181490542195c1e2810d041a049c06a805f0f321cbc29c84550516010c02e80ad0d621acc0a94127852a04dc04381050086040c0b3958505421aa414a8137041a052422d86c908aa02a467e8e651d1648f440840ef810e04140778135024e03540438149020614f4325808f063e51bc035802705da04440a8820f0f320a843af88e50a710546a71880f1e7e05e481a4135824e021c145805f13ae0e54081864b075615fc047815d0cea032a093c087022f054408140ef810e0a2c3a185bd0c950356043828b01aa192c3a7808702060354325806b299a041404780c70e5a052401380cb022211a206ac295010e041408180c706ca18fc1458137050a02dc41c827d00aa03543a180e7082502b608284d10205017e1b282950e020a2c082805f13ae02b432286bf01aa14f4325839f2782057206ac103020a052410782a1008604dc9608085028636dc05486b308aa423a056c17902da40c484880432581017e08183650e023cec06a864506ca090410782a100fa040c0828cfd02921b043598f311e72105c056805f1d9e115402180a881ab0414781807d051614f40b7804300ba3b8202fc179024e045c077853d022e035479f86c300fa088477b85fb00be0f4a06ac07d05160a5467e81490542083c081864b0a7a01ac06a82211dee017c2f98f3908aa113c29c91ab250e13cc0db8a3a824f05e478f40fb84be1d84536407d80fa0d02067ca5914ae030451a407d819e01f407d40cf81f6062c0b8813504fe049c1708f2b041e03ec1708f2b25de3b8430080cf1d7a116c0bbc6cf0325033e06781b3280e2dd41de817382062aba0b8c40519f904d605d92ef029219940938ee11d7a501c0d9810314a9049e20280fb9e221be407d915725de04d207dc40d1e21006607d84a3053a0a5413f814900fe00641df8459024e01a49ab93f70506061c23286cd00020b7c21880c703e9049e03e813480330a5403f80fb053a09fc0a48127068230148eb86650092005c005828303c22af400c8281026a101479c8ee11dee09b40a18a48826b41b40b68f10824f049c836816f0456444a093c29d1d3e0a541f6907702de08ac88f40fb8c9603ec7f28171204a) (ReplayFast.packedGroup 6 0x6fc3b6804700860c2c1d4880e808f0c2c3b683a900ca0554023406580ca0a2c043862b04c101963b680330a220c2c3b683a90b82019423580d280cb010c3b682b5014e0c2c1d489250fde0c4442d405b8752011e15a80a7126d010e3b6823d0eda48fc18583a9008614340da8047018e06e41cc826905122f6a023c76d247e0c2c1d482910d860c8a021c28b0eda48fc18582b50e22136426e8043008e19bc34491a8808f101c91f82f90da61c4c2054043a6320c2c3b683a90242060c1cc8c2302822d82020c63f047100e634d8589018e016a003c017000e16e415e85b90086008200bc1cd00ce0084040803902460074150811f002e03bc1128065009e0efc00386bd03be326c09a843d021a03e40658abb24fe057418d869a8073005c077806700ca013c1df8007039a1db400182a10a1e00840c181a90d7a077c64d843d007203e40864039844a01ec08094071bb60634253831b0126023434d401783420082003c021000e0194023400780ce0034010804f077e001c052803f11562abc21e8016800f019c02783bf039a0034354876d0a1e123c01081a1008203bc01c821f044a001c2e880bb227e031621c82ac8177100c87585ef27e902960108abd052e075c0c1407383622e0a033d345039901960b180208083008402081cd0a1e000c00681ab0102058c010818f039a0a8413f804f0d9a1154253813f0351010600681ab0042018c02394f3274601cc02080fa808f0af4021c19d274500e67e884031f8500662e0831f01dd005e7bc84031ed9003601b8abd0072005c01b83cb0822003428781cd0452160403193a30176166436283ae801b00dc00680a50901003613f8039002e00dc02180bb02ce09f400680fd24be182400c4043806e005c13f83cb05060f349d1806700c6019423182390d92060c0a183ed07ee3f1c97990ee8073005c1e5828325ca018c0c840178796182c092860b006e0f2c1058011157a005c29781fd037a05f200bc60b006e0f2c00b81950a6e0cf40be879d0d8a545455740178506182c1e5820b00221884015850f04fe00dc29c842f0cde005c25480390db2041c0da876900861b241f683f90459010e387869f0cce060200bc3cb0416143c13f82830c160044310802b0a720f3401b84b10086002c00b842f0cde011c23b812f02ea0a8c18f904505de51bc0d281d702f1011e20a842f0cde1b54247801106961e7423781b3054a2abc03e8df70b9a29b4023864711c60aba023caaf022e29b4327807c80870f2c105850f04fe12c4141860b002218840158539086200dc0468043018a009c094810902f2050c02381750546089c07083cb0365011e6e7837b071e033a021c3cb0416143c13f84b1008e010c1e5860b006e06cc070c2170aa500de01b83cb00420f2c01b81f300661aa41f683f9043607b4789874308c6038411992cd02f2120400c816f0c620a8c5a582211de508ce0f9821b03da0fe401b83ed045b3b1c78983ed07961aa40d9817b00fa0a8c3188221169602da10dc1f30066042c1e5939b043307b40f9421780fa0fe41268528806f07cc1e586a9042e07b40d080ef043e00dc1f683f721de0aa47e3403781ca00da0d0c08102de06840c14217879612bc231803783e61204123807f0066042c0c7807b01f206ec49b4019852a00dc00c41d383a609ec0ee415b890207ca07ac15b01ea2b6a0adc4f9039e2d8208ac2470719025e128809681db2af43b487b105aa4272064c199000a0e8c19e408b8506141c3c5806d073a0324070845d01160e1412382830a0e03b405ec0bd026d03b61ac81150f8a52fc11d853127060172064c359070a01b412382830a0e023c06293e32066010c02293cd076a084443590e1009e12940768217058225dc19d85df046501b61d4806d064e0cbc1d3406d830e08341c2827f047a0a0c283808f00da0d5c1ac87bd0e025664065800f019208640ad40c98506141c0c3827f0e020834117406d80da061c106838504fe0a0c283808f043603240658131008a0e9c1be92ed045a4c0c119c23b045f03ac101c20311dd08b60c3827f047a0c7401e82aa8437061c106838528ea40cc070808b074e0df40c3827f041a149428f8283047a14641d585070f160c742b8811502ba08662a884db01d61052036c187041a0e140368219272e032419482fb268e485a10cc37d2aae0fba076c0ed290a0aea10bc0ed06fe521417f41f985064ea40fc8020842313dc3df420b88420b92104d2d326ad07fe0748494824304840748d68837f18fc2aa4085810a2af201fc1bf007e10fca79940683fb121c241850e825b122409641f38a1e00ca0f6c6c90901049e12f812683d72ee40dc84ca83d346141f6916683cb0794364848103d2031c9ae81e50d9217f4069805d094107a631f81e50d9215520f2c0c726ba18fc2fe819303ca08ac440828b052a015421b82f50b1a0b1418c86f3054253340828103011e032c378800f24aa392a0f2c5fd032618fc24885fd0326031c9ae836503ca10dc17a858d0df618e413a808703d208b40f582830a9507ae1b180c70c7e0a8408281030672023c036836b2a8907a61b18437018e0b2415c94cd08990796063935d0bfa064c02a8880824f1fac09341e18eda08f20edc50f09b600820ecc6dd00aa09820ebc14314a903fe18980fe83a70d1413d869509fe)))) (q (q (ReplayFast.packedGroup 6 0x51418a801328c6037c0b08091009e1ffc434805a802700cc0a2807b041e0c54a6891eb0026013c066402d802e00cc0d4829d030605bc0778137058a0c743a8816100660084005807b002e0a7402d802f086d001601680170042002c03d800501f200cc123827d01020a742b784310af2016c0b080570e01001601680210016005c002802f827a013a002c02d004201ec0028033001604043b68003041e020400b829d00961b3422a813f0e0614e40d484012afd00b6025803300221884015803d0d96091c01681f3006e00bc08081050892063c040807b045608a40dd803b04be1d8457181eb072e070c04b8b2c805f00b40f9848f006e00f436586c90d52010402e807d0ba20314785802f2285010602181030082089c030402d805a00f402e802d008608a4115803d048e1b2c12f803b072e2ea4126824b0239010e114803d0d9604e4ac880f90086112412f8bb9029210e47ad40438272093c3b083ed1eb500b601e82470d960414081807d011e00b402182a3044e04f40328bb9049a010602083f907da3baa032c343157607ec1e88520805b040c082802d044201861518043830a05bc0bd81790886068c764402d807a1b2c03e86c9005a05e476b816f02da0a8c1138439016e3bac2048f12805b00f4365803302060a7412386c900d600b42c580d8807b02b4367821900161b3c3878043054600cc14e806500c20c7401e406581360792030d49d00161c3c02580a70e86005202ec0f92b21016e44280578b1624da025c033056a042c0f940419dda101485d403b8892049a005c23d010e120428782b5014e002c27e89368017002c043823d0752120428782b5035a139404085d304561e2c09b802509b61de4075804102ca00ea020d089080641ba012c137035205840758fb5029a0372005c48100960094043823d0016143c15a80a70082203c423869a80970094043823d075212042e9822b0a1e0ad40538507026e0db43c58645007740b42019016804b1b0c00540158ca207c2005c23d010e056c003802500760fb40d5800b04464402005c00709ba0204012803b07da06ac11490cf069e0ad4053918900961aa400591870d8a07a421c828f002a3f52005c3ed000e08a4867822b2482002c2cd902080970fb40d58007032608ac07485e70c06002c04091872202490413682dd040a0d84810403b800e00940a98007004a4524240850f096a13748b6822b0016088c87b82dd054d009626d815a802b1204003850f0a32000c0c784d7041a005420183ed22fe00940bd80812482408200ac481000e143c28c8003031e135c106801502f602049209018802b45241fb801522bd009611e841d0456002e89283ed2231001e012800b006a05940b7803b0456001c034935700b5001e0d48007069e155410682088077402c88c935707da01a42ab40258016000c01a8033004a00ec22d8481031e03e428c850f21ba069c106804b0da2144411583a902de04ac290404b801600ec28c80330902143c0018025031e4374106815f00ae1de4025405ba032100c81740578066143c28889368077002ca03803a809700cc240850f056a155431f80a700960ea201dc0330902143c15a85550c7e029c01d822b126e012e2e9878b01d60f0a01dc0330902016c287402582b6002c01a8025035605bc1159124804b0ad4053800b000600d42aa85190a4a05940b78025021e0fc42b8831d0ea224da012c3ed002b08ac88c400b801610342018f188017018479b800b0c021c3a005c0611a163cdc35a8003006a064c35480570e663c9c0fb802523ae16fc60280150016012c75f8ef9007611447a085f525e64ee468f81431d76092404280ca80770044287827f0762017429c402580c23cdc35a87331e4e3c640fb8d0b000600d426c8f4300ca053c229820d0a4e03c411082270ae23be477882a5004a00ec6b6406580c23cdc35a819300ca1b143998f2703ee06ba032c06100ae1ccc7938f1900fa10e4032845b02e5019603081771e6d015e38780570d6901860b6803480bb07f40de4057840207dc11c4035878200d2026c6c10a8900d611e8035009a3ba42029072809b00d405a93bf213e41cc0c5804d0452412c02e80611eae03e41118fa120aa015c2fc93f280c3175c21d8479106a489c93e405d816a41cc0c593bf213e01a49d1822b04463d5c832830520aa10ec16e8a8a806b37048398035083a1064846907b0d82028421d8f5712123e8407c838500c6023c97c84fb0b4603dc10380611b2609dc82a4035a0e6019420b908d0d82172477480351eae0174078406580420134774907b00a641cc31285f3212a426c31581f903ca2b02026c2830d521af43599095213613dc2fe935d0c7e0d9c02681930426427c20e84171dd241cc83d80310bee212202ec23d1dd2103414a805d20aa0bec03a83c1030e08340c281370b3a4194081831901ce485a02ec36f20e5011e26d828c80871db42408047084a011c02181f306161db49bd87b9010e18ac28286410bc20164368800905b203fc010825700ea4afc1a48468808f0c2c023876d0752203c13c80a718c224da023c04306161db431f80c703e6021c023846d00ba05c4185876d075224da02ec513062e33243da8102808f010c18580c70c7e1db41d481e100ba0e6c44b817100e6070c580836918ea224c56840438eda) (q (ReplayFast.packedGroup 6 0x57438f8393000e422c3608ac1048e06dc23b869920e201347aa806d0f3a3e7c47093b520a5001e38f815d000e18ac00690791d3e0262003c00102ba1c7c5608007006a091435986bd213213dc139400780021b0c5604005809e01f2000c001041a002400a8933000a091c1078b01038603d2002c001041a007400a800b0206041403689248003000414180090c6e005411c8215048e00143658010800b0a0c10a8007001208e412380010c6e0054002800f010604141e28936800f0a0c00080db0862369c0814005800a001c000810308a6108a002c0010c6e009c0cc80090506085400e801302fa1b3420c83db020a005c0658317003e169c1418215000205f420c82c1020a076400486cd05ce0074981800507b652c411c82470c6e00540118299242e0bc406a8009050608e412380010506002417382c10c6e005400c401f85060854000817d08320b0400486cd05ce00741ed80172606066411c82470c6e005401585390152044400cc05b0405005e0cc81190cc619640e340138506002400086370472091c10a80150d8e004602b805480130074008800906ea007c00980150016040c082806d126d004e0088009002a09041ba801f126d0046000828b0aa20f6428485870b06153c27a820b268615dc073808302ae4c42004c01d00020a0c16080150012002c0538103020a036c036852d0022004c09880cb0e9e03c2009c0010506007400580a7020a040c06d801301ce061c29283ab0a3208f431b8015002e15c402a80f104b242cc17b815c802f34cc0f783191176481c0be4013800208c4022801903b1004600e80150012002c081810500da14b40738283014e20540c3823d00020b0431b8417002216640fc930f0dfa016c01c91a48013001c08180e701b604140128799018e18fc39682830a96007400082c10c6e00242c581310196003c3a79255002610dc37981d1004202540f28d8b0c45004e00e800105060b0408280c70c6e162c098810301b6032c3a79255001e18fc428801708a6004c2ec802080131e64063872d0506000402a86410e921b748598009005a176420b8534805b08dc11882eb063d009600e8015048a00940ae802d11ae19e2016c24500020a0c1608015004a05743e9801f00aa001c18d88c6804b00040438245003e1db400e800105060b04081802d005e19e410881f9004a105c05e87c4805f000414182c1002a00cc3e9871f005e04ca019c00105060b0409b80550f8900be3c081c316ea2dec5c4916516a900b6122802d003f00740008637050608341a1801f062e19e402a402d802a1bb2012c10301b6041400e800105060b0431b8015123219e421a825704b20d0c058802509d6022c1664025826e08ba00ec001050618dc10080c9092615ec1d9921b0746007408180e7004a105c1ed94b3216600b4068825b005e0444089803706b600ca01bc55f002a24da019c71b0f3200cc118823507be0e741594033a40e555c18d8302805f000401283db04020a0c24994b30c6e032490d83a3005a096c068801d0206105c07383b308d2119c19680590f324f04694402d8e62122c234402585060004249801d0206039c31b82010582486c1d180b908560ecc0be82012966108c363930519ba18cc34e8622803b067c00040199af2032a00bc6790e5a123429c4015859e0002009c0c7285e10da003c0870001001636684e52a9900060198005000e002c040807b0eda083c001801502d20664096805f02d611a40278013009202cc45f8001018e005c0fa4013800e002c3b68003002a05a40cc8033025a11a4027820f000a05ac080805f01020a7400980cb018e0004366817f000e00540b480050066002c3b68003041e06640b58081053a004c2bc89368027001c005876d000600540b48199006604b4234804f041e012c29c842f000a017c9df807b062e004c38080010d3a19bc3664013800e002c00994cc802b001c005876d000600cc10780050096066c06d843100be1192003c0050066001c0ca820d00fe0414081808f015e01bc0b58026800f0014081806f020a01fc0198007040203240b583a2800f0054002810308b600cc03b8007030e013c0a840078206039400a800508b60414019827f041e143c0ed806d000e0c4c26c868b0a5900560028103020a01fc019804901ca04f400c8665041e01b400a4019800a0124081806f027a00cc14e810508ba04c404e4015800a040c037803302be116c90f842701ca012c27292ef002a001a00bc63f062e47ac1b48839014640f2002c005002e064c00c81cb003a0d9407484af08c6009407c91eb03cd00960198005002e03a40be852f08c612bc0c98019039600741b280c70c7e1cb403e8089299a00e200ec0190066001400b80e9009616640008238803300140ff8017802e04f400b802d00420204019800b041e1db40018005053a00bc920818901de006418c801d01c600940278039077d0076040804b006600740cd8e6b027e035c0498100803300940198017053a00b40108081005e490408784d300161db4001800500960db400c809102ae164402740258066008400b829d005a02040179241031203bc0258507063a1c04012402f805a00cc010800b041e01ec0408017053a051418a815703c60e5400c402d80660084005820f00f6005c14e80050352060c0b780ef005a) (ReplayFast.packedGroup 4 0x2a007c0110eaa070400680070af6000c00782830856080438181950a2a03cc7944011800a0004141875515821dbc0ac8507158d003e000950a800f00043b48006801708040ea40058002002c0028a8e801b000454e400580020cdc54e80010afa000419b8a9d000a00041e3400580020014212833702aa074c34f8abd001a0bf426284ef156e0ee4542400585060004212838724fe48ec0a58e7b032e09fc1d082c1047201fc0e78a4707c200fc0dd80ab0c120012006c001084a2b1a005c2830002002c1238239040208342128ac70236291a005c00105060b5c2128523153a003455e81d30ed2051c34f8ac90ad2073c55b8a4700160e82006c28300022a740068a47032a083410a849100fe072452a803f008e0084141820d092201fc10a8195008e08e43648028801b00040e78a9c80170a0c00081d30e3e0a5463e800d063e448c83192ef098204ea004c4870516125401085fd085615d4010851d0325001e0e2815d0e3e0a0c003843304020024773800b08ea20d441d91f70f7641c4018928d249a01e48248215211601440298417043a43fa005c40520e10026000871f02ba001c1418009269e138474f860700d2422c1f486c1083204545604009800e0af400080630506057438f93a3257a141c160872300021c0407640078002))) (q (ReplayFast.packedGroup 3 0x2adc49a94491509001e0008a9d000e00140008393013d001e000857c8007001c000857d0005001e000801b078e000e0008003153a000446b8a6d06360df400385632a15001e00280011582482c1448a7c8007000c0068001099a2b22001c00500022b04003800d0ace000c3b78ac680070a0c00094451f6a01ac1e783810eaa080421581c100120cec02c800309220b0438f8769245a3664165882e80130a0c0cb84d70fcd001e000800f153a00443aa80070af6000c0008005050615ec21581c105e6002ca2994f3057a222c95e8e3b08b600241c8400b85060014000842b0402118429f8f29099e0f749d6844b017e) (q (ReplayFast.packedGroup 2 0xb04002400b8506000400180070012003c273800a801f0a0c003850705060004006847d0516001655e80050002000c00380090eaa2b040c08ac7156e01c41bb8a84801b001400080030b71002e28080c08013000456480050002001c120850312260e0c0018aaf15822b1c324950b2632142c0ee8abd0186) (ReplayFast.packedGroup 0 0xa0c000800300121d54003800d001609140c0820d0922)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35703 : (runProg 6 (evenMask 217) (s35703,get4 s35703 0) p35703).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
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
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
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
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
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
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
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
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h12 h16 h24 h40 h60 h76 h80 h84 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u40 (R u24 (R u16 Z373 16) 24) 40)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35703 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,Z7224,(R u1 Z3 1)⟩,⟨Z953,Z4659,Z953,Z953⟩,⟨(R u40 Z1829 40),Z5606,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2604 113),Z6432,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3830,Z7379,(R u84 Z179 84)⟩,⟨(R Z1197 u88 88),(R Z4831 u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2110 109),Z5774,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2796,Z6640,Z2796,Z2796⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4147,Z7604,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1408,(R (R Z5145 u60 60) u124 124),Z1408,Z1408⟩,⟨(R Z2263 u60 60),Z6016,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z2995 u124 124),Z6833,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u12 Z580 12),Z4388,Z7788,(R u12 Z580 12)⟩,⟨(R u93 Z1582 93),Z5305,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2424 109),(R Z6194 u98 98),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3284,Z7017,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,Z7264,(R u65 Z30 65)⟩,⟨(R u84 Z1024 84),(R (R Z4712 u60 60) u124 124),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1866 u98 98) u104 104),Z5654,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u84 Z2661 84),Z6512,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z270 u8 8),Z3879,Z7490,(R Z270 u8 8)⟩,⟨(R u93 Z1299 93),(R Z4859 u8 8),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2165,(R (R Z5815 u60 60) u124 124),Z2165,Z2165⟩,⟨Z2831,Z6684,Z2831,Z2831⟩⟩,⟨⟨Z478,Z4184,Z7702,Z478⟩,⟨(R u29 Z1471 29),(R (R Z5187 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2315 109),(R Z6064 u98 98),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3049 u124 124),Z6852,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z696,Z4462,Z7844,Z696⟩,⟨(R (R Z1653 u80 80) u88 88),Z5452,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2497 49),Z6242,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3316 u124 124),Z7067,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R Z7310 u98 98),(R u65 Z64 65)⟩,⟨(R u93 Z1077 93),(R Z4761 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1949,(R (R Z5706 u60 60) u124 124),Z1949,Z1949⟩,⟨Z2734,(R Z6545 u98 98),Z2734,Z2734⟩⟩,⟨⟨Z293,(R Z4006 u8 8),(R Z7526 u98 98),Z293⟩,⟨Z1347,(R (R (R Z4898 u8 8) u60 60) u124 124),Z1347,Z1347⟩,⟨Z2209,(R (R Z5869 u60 60) u124 124),Z2209,Z2209⟩,⟨(R u40 (R u24 Z2859 24) 40),Z6748,(R u40 (R u24 Z2859 24) 40),(R u40 (R u24 Z2859 24) 40)⟩⟩,⟨⟨(R u12 Z518 12),Z4239,(R Z7736 u98 98),(R u12 Z518 12)⟩,⟨(R u93 Z1498 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2332 45),Z6106,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3195,Z6880,Z3195,Z3195⟩⟩,⟨⟨Z776,Z4535,Z776,Z776⟩,⟨Z1733,Z5501,Z1733,Z1733⟩,⟨(R u113 Z2521 113),Z6292,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3382,Z7126,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z113,Z3769,Z7350,Z113⟩,⟨(R Z1145 u88 88),(R Z4802 u8 8),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5743,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2772,Z6580,Z2772,Z2772⟩⟩,⟨⟨(R u103 Z333 103),(R (R (R Z4040 u8 8) u60 60) u124 124),Z7559,(R u103 Z333 103)⟩,⟨Z1380,Z5098,Z1380,Z1380⟩,⟨Z2235,Z5978,Z2235,Z2235⟩,⟨(R u113 Z2934 113),Z6774,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z563 u76 76),Z4331,(R Z7759 u98 98),(R Z563 u76 76)⟩,⟨(R u93 Z1532 93),(R (R Z5265 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2365 109),Z6150,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3245,Z6954,Z3245,Z3245⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4578 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1800,(R (R Z5548 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u113 Z2555 113),Z6388,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3491,Z7181,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,Z7245,(R u1 Z18 1)⟩,⟨(R Z960 u20 20),Z4667,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1833,Z5618,Z1833,Z1833⟩,⟨(R u113 Z2614 113),Z6440,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3850,Z7385,(R Z189 u76 76)⟩,⟨(R u24 Z1205 24),(R Z4839 u8 8),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u109 Z2122 109),Z5784,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2815,Z6654,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z434 65),Z4156,Z7625,(R u65 Z434 65)⟩,⟨Z1412,Z5158,Z1412,Z1412⟩,⟨Z2279,Z6024,Z2279,Z2279⟩,⟨Z2999,Z6838,Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),(R (R Z4410 u60 60) u124 124),Z7796,(R u16 (R u12 Z584 12) 16)⟩,⟨(R u93 Z1592 93),(R (R Z5311 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u40 (R u16 Z2455 16) 40),Z6206,(R u40 (R u16 Z2455 16) 40),(R u40 (R u16 Z2455 16) 40)⟩,⟨Z3298,Z7029,Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z7278,Z35⟩,⟨(R u84 Z1031 84),(R (R Z4722 u60 60) u124 124),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1871,(R (R Z5669 u60 60) u124 124),Z1871,Z1871⟩,⟨(R u84 Z2670 84),Z6520,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z281,Z3883,Z7495,Z281⟩,⟨Z1322,(R Z4866 u8 8),Z1322,Z1322⟩,⟨Z2178,(R (R Z5847 u60 60) u124 124),Z2178,Z2178⟩,⟨Z2840,Z6694,Z2840,Z2840⟩⟩,⟨⟨Z495,Z4198,Z7716,Z495⟩,⟨(R u93 Z1486 93),Z5208,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),Z6074,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6863,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z719 u80 80),Z4476,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5461 u60 60) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),(R Z6256 u98 98),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3320,Z7086,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3719,Z7318,(R Z87 u98 98)⟩,⟨Z1095,(R Z4770 u8 8),Z1095,Z1095⟩,⟨(R (R Z1973 u98 98) u104 104),Z5720,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2748,(R Z6552 u98 98),Z2748,Z2748⟩⟩,⟨⟨Z297,(R Z4012 u8 8),Z7533,Z297⟩,⟨Z1353,(R (R (R Z4902 u8 8) u60 60) u124 124),Z1353,Z1353⟩,⟨Z2213,Z5879,Z2213,Z2213⟩,⟨Z2871,Z6755,Z2871,Z2871⟩⟩,⟨⟨Z524,Z4246,(R Z7740 u98 98),Z524⟩,⟨(R u29 Z1504 29),Z5247,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2337 45),Z6118,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3199,Z6908,Z3199,Z3199⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z4540,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨Z1737,Z5521,Z1737,Z1737⟩,⟨(R u49 Z2525 49),Z6360,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3390,(R Z7132 u98 98),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3795,(R Z7355 u98 98),(R u65 Z118 65)⟩,⟨(R u24 Z1152 24),(R Z4808 u8 8),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u103 Z2029 103),(R (R Z5747 u60 60) u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2776,Z6588,Z2776,Z2776⟩⟩,⟨⟨Z340,(R Z4047 u8 8),Z7586,Z340⟩,⟨Z1389,Z5110,Z1389,Z1389⟩,⟨Z2239,(R Z5989 u98 98),Z2239,Z2239⟩,⟨Z2965,Z6778,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z568 12),Z4350,(R Z7764 u98 98),(R u12 Z568 12)⟩,⟨(R u93 Z1536 93),Z5278,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2394 45),Z6158,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3261,Z6987,Z3261,Z3261⟩⟩,⟨⟨(R Z906 u20 20),Z4587,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1815,Z5573,Z1815,Z1815⟩,⟨(R u49 Z2576 49),Z6396,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3498,Z7187,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R Z7251 u98 98),(R u65 Z22 65)⟩,⟨(R u84 Z972 84),(R (R Z4699 u60 60) u124 124),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u40 Z1837 40),Z5633,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2628,Z6448,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z226 65),Z3866,Z7389,(R u65 Z226 65)⟩,⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),(R Z4848 u8 8),(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,⟨Z2150,(R (R Z5799 u60 60) u124 124),Z2150,Z2150⟩,⟨(R u103 Z2819 103),Z6662,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4171,(R Z7691 u98 98),(R u65 Z447 65)⟩,⟨(R u12 Z1419 12),Z5163,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6034,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3037,(R Z6843 u98 98),Z3037,Z3037⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4434,Z7825,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1604,Z5427,Z1604,Z1604⟩,⟨(R (R Z2483 u80 80) u104 104),Z6216,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3305,(R Z7043 u98 98),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,Z7284,(R u1 Z39 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z4727 u60 60) u124 124),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5694,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2682 49),Z6532,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z285,(R Z3980 u8 8),(R Z7512 u98 98),Z285⟩,⟨Z1333,(R Z4874 u8 8),Z1333,Z1333⟩,⟨(R Z2187 u98 98),(R (R Z5860 u60 60) u124 124),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u24 Z2847 24),Z6706,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z505,Z4212,Z7723,Z505⟩,⟨(R u93 Z1490 93),Z5218,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),Z6084,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6869,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z724,(R (R Z4503 u60 60) u124 124),Z724,Z724⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5471,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),Z6270,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3343,Z7092,Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,Z7328,(R u1 Z91 1)⟩,⟨Z1114,(R Z4775 u8 8),Z1114,Z1114⟩,⟨(R u103 Z2015 103),Z5724,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2755,(R Z6560 u98 98),Z2755,Z2755⟩⟩,⟨⟨(R Z321 u8 8),(R Z4023 u8 8),Z7546,(R Z321 u8 8)⟩,⟨Z1357,Z5063,Z1357,Z1357⟩,⟨Z2218,Z5958,Z2218,Z2218⟩,⟨(R (R Z2891 u88 88) u104 104),Z6760,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z555,Z4314,(R Z7751 u98 98),Z555⟩,⟨(R u29 Z1508 29),Z5253,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2357 109),(R Z6130 u98 98),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3208,(R Z6922 u98 98),Z3208,Z3208⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z4547,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R Z1787 u39 39),(R (R Z5529 u60 60) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2529 49),Z6368,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3451,Z7139,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3811,(R Z7360 u98 98),(R u65 Z128 65)⟩,⟨Z1167,(R Z4814 u8 8),Z1167,Z1167⟩,⟨(R u40 Z2047 40),(R (R Z5751 u60 60) u124 124),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2780,Z6596,Z2780,Z2780⟩⟩,⟨⟨(R u103 Z344 103),Z4124,(R Z7592 u98 98),(R u103 Z344 103)⟩,⟨Z1394,(R (R Z5124 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2243,Z5996,Z2243,Z2243⟩,⟨Z2978,Z6805,Z2978,Z2978⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z4356,Z7777,(R u16 (R u12 Z572 12) 16)⟩,⟨(R u29 Z1557 29),Z5283,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6168,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3267,(R Z6995 u98 98),Z3267,Z3267⟩⟩,⟨⟨(R u84 Z921 84),Z4604,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1821,(R (R Z5581 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u49 Z2586 49),(R Z6412 u98 98),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3505,Z7208,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R Z7256 u98 98),(R u65 Z26 65)⟩,⟨(R u84 Z1017 84),Z4704,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1853,(R (R Z5647 u60 60) u124 124),Z1853,Z1853⟩,⟨(R (R Z2652 u20 20) u60 60),Z6500,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z244,Z3875,Z7393,Z244⟩,⟨(R u93 Z1286 93),(R Z4854 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2158,Z5809,Z2158,Z2158⟩,⟨(R u103 Z2823 103),Z6674,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z466,(R (R Z4179 u60 60) u124 124),(R Z7696 u98 98),Z466⟩,⟨(R u84 Z1441 84),(R (R Z5180 u60 60) u124 124),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2308 45),Z6050,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3044,(R Z6847 u98 98),Z3044,Z3044⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4454,Z7835,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u24 Z1624 24),Z5439,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6228,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨(R Z3312 u124 124),Z7055,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3694,Z7290,(R u1 Z44 1)⟩,⟨Z1042,(R Z4754 u8 8),Z1042,Z1042⟩,⟨(R u40 Z1936 40),Z5701,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2719 113),(R Z6541 u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z289,(R Z3992 u8 8),Z7517,Z289⟩,⟨Z1342,(R Z4888 u8 8),Z1342,Z1342⟩,⟨Z2198,Z5865,Z2198,Z2198⟩,⟨(R u40 Z2854 40),(R Z6721 u98 98),(R u40 Z2854 40),(R u40 Z2854 40)⟩⟩,⟨⟨(R Z509 u76 76),Z4231,Z7728,(R Z509 u76 76)⟩,⟨(R u93 Z1494 93),Z5224,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2328 109),Z6094,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3179,Z6874,Z3179,Z3179⟩⟩,⟨⟨(R Z771 u80 80),Z4519,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5478 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),Z6278,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3357,(R Z7097 u98 98),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,Z7344,(R u1 Z101 1)⟩,⟨Z1141,(R Z4783 u8 8),Z1141,Z1141⟩,⟨(R u103 Z2021 103),Z5738,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2764,(R Z6568 u98 98),Z2764,Z2764⟩⟩,⟨⟨Z329,(R Z4035 u8 8),Z7553,Z329⟩,⟨Z1364,Z5069,Z1364,Z1364⟩,⟨Z2223,Z5966,Z2223,Z2223⟩,⟨(R u113 Z2921 113),Z6768,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z559 u76 76),Z4327,(R Z7755 u98 98),(R Z559 u76 76)⟩,⟨(R u93 Z1528 93),Z5259,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2361 109),Z6142,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3234,Z6948,Z3234,Z3234⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4556,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z1796 103),Z5537,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2549 113),Z6380,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3460,Z7157,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3818,Z7368,(R (R Z164 u8 8) u20 20)⟩,⟨Z1192,(R Z4821 u8 8),Z1192,Z1192⟩,⟨(R u40 (R (R Z2054 u8 8) u39 39) 40),(R (R Z5758 u60 60) u124 124),(R u40 (R (R Z2054 u8 8) u39 39) 40),(R u40 (R (R Z2054 u8 8) u39 39) 40)⟩,⟨Z2784,Z6632,Z2784,Z2784⟩⟩,⟨⟨Z380,Z4136,Z7598,Z380⟩,⟨Z1403,Z5141,Z1403,Z1403⟩,⟨(R u12 Z2251 12),Z6008,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2990,Z6817,Z2990,Z2990⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4378,Z7782,(R u16 (R u12 Z576 12) 16)⟩,⟨(R u29 Z1568 29),Z5299,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2420 109),Z6182,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3274,Z7003,Z3274,Z3274⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4612 u60 60) u124 124),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u40 Z1825 40),Z5601,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2590 49),Z6424,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3547,Z7214,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,(R Z7238 u98 98),(R u1 Z4 1)⟩,⟨(R Z957 u20 20),(R (R Z4662 u60 60) u124 124),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u40 Z1830 40),Z5607,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2605 113),Z6434,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z180,Z3842,Z7382,Z180⟩,⟨(R Z1198 u88 88),(R Z4834 u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2115 109),(R (R Z5776 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2810 u39 39),Z6644,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4148,Z7612,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1409,Z5147,Z1409,Z1409⟩,⟨Z2269,Z6018,Z2269,Z2269⟩,⟨(R Z2996 u124 124),Z6834,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u12 Z581 12),Z4402,Z7789,(R u12 Z581 12)⟩,⟨(R u93 Z1583 93),(R (R Z5307 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2435,(R Z6196 u98 98),Z2435,Z2435⟩,⟨Z3292,Z7022,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,Z7272,(R u65 Z31 65)⟩,⟨(R u84 Z1025 84),Z4714,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z5660 u60 60) u124 124),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u84 Z2664 84),Z6514,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z275,Z3880,(R Z7491 u98 98),Z275⟩,⟨Z1304,(R Z4862 u8 8),Z1304,Z1304⟩,⟨Z2166,(R (R Z5840 u60 60) u124 124),Z2166,Z2166⟩,⟨(R u103 Z2832 103),Z6688,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z484,Z4186,Z7703,Z484⟩,⟨(R u29 Z1483 29),Z5188,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2316 109),Z6065,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3050 u124 124),Z6853,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z714,Z4470,Z7846,Z714⟩,⟨(R Z1654 u88 88),Z5455,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2505 49),Z6244,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3317,Z7082,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,Z7311,(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),(R Z4763 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1970,(R (R Z5714 u60 60) u124 124),Z1970,Z1970⟩,⟨Z2742,(R Z6546 u98 98),Z2742,Z2742⟩⟩,⟨⟨Z294,(R Z4007 u8 8),(R Z7527 u98 98),Z294⟩,⟨Z1348,(R Z4899 u8 8),Z1348,Z1348⟩,⟨Z2210,(R (R Z5870 u60 60) u124 124),Z2210,Z2210⟩,⟨(R u40 (R u24 Z2860 24) 40),Z6750,(R u40 (R u24 Z2860 24) 40),(R u40 (R u24 Z2860 24) 40)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4242 u60 60) u124 124),(R Z7737 u98 98),(R u12 Z519 12)⟩,⟨(R u93 Z1499 93),Z5238,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2334 45),Z6108,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3196,Z6883,Z3196,Z3196⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),Z4536,(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨Z1734,(R (R Z5503 u60 60) u124 124),Z1734,Z1734⟩,⟨Z2522,Z6350,Z2522,Z2522⟩,⟨Z3384,(R Z7128 u98 98),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,Z7351,(R u65 Z115 65)⟩,⟨Z1146,(R Z4803 u8 8),Z1146,Z1146⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z5744 u60 60) u124 124),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2773,Z6582,Z2773,Z2773⟩⟩,⟨⟨Z334,(R Z4041 u8 8),(R Z7578 u98 98),Z334⟩,⟨Z1381,(R (R Z5099 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2236,Z5980,Z2236,Z2236⟩,⟨Z2942,Z6775,Z2942,Z2942⟩⟩,⟨⟨Z564,Z4332,(R Z7760 u98 98),Z564⟩,⟨(R u93 Z1533 93),Z5267,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2381,Z6152,Z2381,Z2381⟩,⟨Z3246,Z6956,Z3246,Z3246⟩⟩,⟨⟨Z883,(R (R Z4579 u60 60) u124 124),Z883,Z883⟩,⟨(R u103 Z1808 103),(R (R Z5556 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2557 113),Z6390,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3493,Z7182,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,Z7247,(R u65 Z19 65)⟩,⟨(R u84 Z967 84),(R (R Z4683 u60 60) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1834,Z5621,Z1834,Z1834⟩,⟨(R u113 Z2615 113),Z6442,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z194,Z3854,Z7386,Z194⟩,⟨(R u24 Z1210 24),(R Z4840 u8 8),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u109 Z2128 109),(R (R Z5786 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2816 103),Z6656,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4162,Z7630,(R u65 Z440 65)⟩,⟨Z1413,Z5160,Z1413,Z1413⟩,⟨(R Z2290 u76 76),Z6026,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3011,(R Z6839 u98 98),Z3011,Z3011⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4411 u60 60) u124 124),Z7818,(R u12 Z585 12)⟩,⟨(R u93 Z1593 93),Z5421,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2467,Z6210,Z2467,Z2467⟩,⟨Z3299,Z7030,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3654,Z7279,(R u1 Z36 1)⟩,⟨(R u84 Z1035 84),(R (R Z4723 u60 60) u124 124),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5674,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u84 Z2673 84),Z6524,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z282,Z3885,Z7497,Z282⟩,⟨Z1323,(R Z4869 u8 8),Z1323,Z1323⟩,⟨(R Z2183 u98 98),(R (R Z5850 u60 60) u124 124),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u40 Z2843 40),Z6696,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z502,Z4202,Z7717,Z502⟩,⟨(R u93 Z1487 93),Z5209,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),Z6078,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6864,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z720 u80 80),Z4479,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5464,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),Z6258,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3328,Z7088,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3722,Z7319,Z88⟩,⟨(R u24 Z1107 24),(R Z4772 u8 8),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1974 u104 104),Z5721,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2749,(R Z6554 u98 98),Z2749,Z2749⟩⟩,⟨⟨Z298,(R Z4013 u8 8),Z7534,Z298⟩,⟨Z1354,(R Z4903 u8 8),Z1354,Z1354⟩,⟨Z2214,Z5902,Z2214,Z2214⟩,⟨Z2877,Z6757,Z2877,Z2877⟩⟩,⟨⟨Z550,Z4247,(R Z7748 u98 98),Z550⟩,⟨(R u29 Z1505 29),Z5248,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2338 45),Z6120,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3205,Z6912,Z3205,Z3205⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),(R (R Z4542 u60 60) u124 124),(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨Z1765,Z5522,Z1765,Z1765⟩,⟨(R u49 Z2526 49),(R Z6362 u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3417,(R Z7133 u98 98),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3797,(R Z7356 u98 98),(R u65 Z125 65)⟩,⟨(R u24 Z1154 24),(R Z4809 u8 8),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u40 Z2041 40),Z5748,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2777,Z6590,Z2777,Z2777⟩⟩,⟨⟨(R u103 Z341 103),(R Z4048 u8 8),(R Z7588 u98 98),(R u103 Z341 103)⟩,⟨Z1391,(R (R Z5112 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2240,(R Z5990 u98 98),Z2240,Z2240⟩,⟨(R Z2968 u60 60),(R Z6796 u98 98),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u12 Z569 12),Z4352,(R Z7767 u98 98),(R u12 Z569 12)⟩,⟨Z1553,Z5279,Z1553,Z1553⟩,⟨(R u45 Z2395 45),Z6160,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3263,Z6991,Z3263,Z3263⟩⟩,⟨⟨(R Z907 u20 20),Z4588,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1818,(R (R Z5574 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2577 49),Z6400,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3500,Z7202,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R Z7252 u98 98),(R u65 Z23 65)⟩,⟨Z979,(R (R Z4700 u60 60) u124 124),Z979,Z979⟩,⟨Z1838,(R (R Z5635 u60 60) u124 124),Z1838,Z1838⟩,⟨(R Z2649 u60 60),(R Z6494 u98 98),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,Z7390,(R u65 Z227 65)⟩,⟨(R u24 (R (R Z1227 u8 8) u20 20) 24),(R Z4849 u8 8),(R u24 (R (R Z1227 u8 8) u20 20) 24),(R u24 (R (R Z1227 u8 8) u20 20) 24)⟩,⟨Z2151,(R (R Z5804 u60 60) u124 124),Z2151,Z2151⟩,⟨Z2820,Z6664,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z452 65),Z4172,(R Z7692 u98 98),(R u65 Z452 65)⟩,⟨(R u12 Z1425 12),Z5173,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6038,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3038,(R Z6844 u98 98),Z3038,Z3038⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4435,Z7831,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1606,Z5432,Z1606,Z1606⟩,⟨(R Z2484 u80 80),Z6218,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3306,Z7047,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,Z7285,(R u1 Z41 1)⟩,⟨(R u84 Z1039 84),(R (R Z4728 u60 60) u124 124),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1924,(R (R Z5695 u60 60) u124 124),Z1924,Z1924⟩,⟨(R u113 Z2708 113),(R Z6533 u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z286,(R Z3983 u8 8),Z7513,Z286⟩,⟨Z1335,(R Z4875 u8 8),Z1335,Z1335⟩,⟨(R Z2188 u98 98),(R (R Z5861 u60 60) u124 124),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u40 (R u24 Z2850 24) 40),Z6708,(R u40 (R u24 Z2850 24) 40),(R u40 (R u24 Z2850 24) 40)⟩⟩,⟨⟨(R Z506 u76 76),Z4219,Z7724,(R Z506 u76 76)⟩,⟨(R u93 Z1491 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),Z6086,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6871,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4504 u60 60) u124 124),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5472,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),Z6272,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3351,Z7093,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,Z7330,(R u1 Z92 1)⟩,⟨Z1131,(R Z4780 u8 8),Z1131,Z1131⟩,⟨(R u103 Z2016 103),Z5734,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2757,(R Z6562 u98 98),Z2757,Z2757⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4030 u8 8),Z7547,(R (R Z323 u8 8) u39 39)⟩,⟨Z1358,Z5064,Z1358,Z1358⟩,⟨Z2219,Z5960,Z2219,Z2219⟩,⟨(R (R Z2892 u88 88) u104 104),Z6761,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z556,Z4316,(R Z7752 u98 98),Z556⟩,⟨(R u29 Z1509 29),Z5254,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2358 109),(R Z6132 u98 98),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3209,Z6923,Z3209,Z3209⟩⟩,⟨⟨(R u16 Z793 16),Z4551,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1788 u39 39),Z5531,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2530 49),Z6374,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3454,Z7140,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R Z7361 u98 98),(R u65 Z129 65)⟩,⟨Z1186,(R Z4815 u8 8),Z1186,Z1186⟩,⟨(R u40 (R Z2051 u39 39) 40),Z5752,(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,⟨Z2781,Z6598,Z2781,Z2781⟩⟩,⟨⟨(R u103 Z345 103),Z4130,(R Z7594 u98 98),(R u103 Z345 103)⟩,⟨Z1395,(R (R Z5135 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2244,Z6002,Z2244,Z2244⟩,⟨Z2979,(R Z6808 u98 98),Z2979,Z2979⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4358 u60 60) u124 124),Z7778,(R u12 Z573 12)⟩,⟨(R u29 Z1564 29),Z5294,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2411 109),Z6170,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3268,(R Z6996 u98 98),Z3268,Z3268⟩⟩,⟨⟨(R u84 Z922 84),Z4606,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1822,(R (R Z5585 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u49 Z2587 49),Z6414,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3506,Z7209,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,Z7259,(R u65 Z27 65)⟩,⟨(R u84 Z1018 84),Z4707,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1854,Z5648,Z1854,Z1854⟩,⟨(R (R Z2653 u20 20) u60 60),Z6506,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z247,Z3876,Z7394,Z247⟩,⟨(R u93 Z1287 93),(R Z4855 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2159,(R (R Z5811 u60 60) u124 124),Z2159,Z2159⟩,⟨Z2828,Z6676,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4180 u60 60) u124 124),Z7698,(R u12 Z471 12)⟩,⟨(R u84 Z1444 84),Z5183,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2312 45),Z6058,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3046 u124 124),Z6849,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4455,Z7836,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u16 Z1625 16),(R (R Z5440 u60 60) u124 124),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2490 49),Z6232,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3313 u124 124),Z7057,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,Z7291,(R u1 Z45 1)⟩,⟨(R u29 Z1044 29),(R Z4755 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z1937 40),(R (R Z5702 u60 60) u124 124),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2720 113),(R Z6542 u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z290,(R Z3994 u8 8),(R Z7522 u98 98),Z290⟩,⟨Z1343,(R Z4890 u8 8),Z1343,Z1343⟩,⟨Z2199,(R (R Z5866 u60 60) u124 124),Z2199,Z2199⟩,⟨(R u24 Z2855 24),Z6730,(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨Z510,Z4234,Z7731,Z510⟩,⟨(R u93 Z1495 93),Z5226,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2329,Z6096,Z2329,Z2329⟩,⟨Z3181,Z6875,Z3181,Z3181⟩⟩,⟨⟨(R Z772 u80 80),Z4520,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5496 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),Z6280,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3359,Z7105,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3763,Z7346,(R u1 Z102 1)⟩,⟨(R Z1142 u88 88),(R Z4799 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2022 103),Z5739,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2768,Z6574,Z2768,Z2768⟩⟩,⟨⟨(R u103 Z330 103),(R Z4036 u8 8),Z7555,(R u103 Z330 103)⟩,⟨Z1368,(R (R Z5070 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2224,Z5968,Z2224,Z2224⟩,⟨(R u113 Z2927 113),(R Z6769 u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z560 u76 76),Z4328,(R Z7756 u98 98),(R Z560 u76 76)⟩,⟨(R u93 Z1529 93),Z5262,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2362 109),Z6144,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3235,(R Z6949 u98 98),Z3235,Z3235⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4563,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1797 103),(R (R Z5539 u60 60) u124 124),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2550 113),Z6382,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3462,Z7159,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3821,Z7369,(R u84 Z173 84)⟩,⟨Z1193,(R Z4822 u8 8),Z1193,Z1193⟩,⟨(R u40 (R (R Z2055 u8 8) u39 39) 40),Z5759,(R u40 (R (R Z2055 u8 8) u39 39) 40),(R u40 (R (R Z2055 u8 8) u39 39) 40)⟩,⟨Z2785,Z6634,Z2785,Z2785⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4138,Z7599,(R (R Z400 u80 80) u88 88)⟩,⟨Z1405,Z5142,Z1405,Z1405⟩,⟨(R u12 Z2255 12),Z6010,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2991,(R Z6829 u98 98),Z2991,Z2991⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4382,Z7784,(R u16 (R u12 Z577 12) 16)⟩,⟨(R u29 Z1569 29),(R (R Z5300 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2421 109),Z6184,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3278,Z7004,Z3278,Z3278⟩⟩,⟨⟨Z926,Z4614,Z926,Z926⟩,⟨Z1826,Z5603,Z1826,Z1826⟩,⟨(R u49 Z2591 49),Z6426,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3563,(R Z7217 u98 98),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,Z7241,(R u1 Z8 1)⟩,⟨(R Z958 u20 20),(R (R Z4663 u60 60) u124 124),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u40 Z1831 40),Z5608,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2612 113),Z6436,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3843,Z7383,(R u84 Z183 84)⟩,⟨(R Z1199 u88 88),(R (R (R Z4835 u8 8) u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z5780 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2811 u39 39),Z6648,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4150,Z7617,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1410,Z5148,Z1410,Z1410⟩,⟨Z2270,Z6020,Z2270,Z2270⟩,⟨Z2997,Z6835,Z2997,Z2997⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z4406,Z7790,(R u16 (R u12 Z582 12) 16)⟩,⟨(R u93 Z1590 93),Z5308,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u40 Z2452 40),Z6198,(R u40 Z2452 40),(R u40 Z2452 40)⟩,⟨Z3293,Z7024,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,Z7273,(R u65 Z32 65)⟩,⟨(R u84 Z1029 84),Z4715,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1869 u104 104),Z5662,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2666,Z6516,Z2666,Z2666⟩⟩,⟨⟨Z276,Z3881,Z7492,Z276⟩,⟨Z1307,(R Z4864 u8 8),Z1307,Z1307⟩,⟨Z2174,Z5843,Z2174,Z2174⟩,⟨(R u103 Z2833 103),Z6690,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z491,Z4195,Z7704,Z491⟩,⟨(R u93 Z1484 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),Z6066,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3051,Z6854,Z3051,Z3051⟩⟩,⟨⟨Z715,Z4471,Z7847,Z715⟩,⟨(R Z1655 u80 80),Z5459,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2506 113),Z6252,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3318,Z7084,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,Z7314,(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),(R Z4764 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1971 u98 98) u104 104),Z5718,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2743,(R Z6548 u98 98),Z2743,Z2743⟩⟩,⟨⟨Z295,(R Z4008 u8 8),(R Z7530 u98 98),Z295⟩,⟨Z1349,(R Z4900 u8 8),Z1349,Z1349⟩,⟨Z2211,Z5871,Z2211,Z2211⟩,⟨Z2867,Z6753,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z521 12),(R (R Z4243 u60 60) u124 124),(R Z7738 u98 98),(R u12 Z521 12)⟩,⟨(R u29 Z1501 29),Z5243,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2335 45),Z6114,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3197,Z6898,Z3197,Z3197⟩⟩,⟨⟨(R u16 Z780 16),Z4538,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1735,(R (R Z5506 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u49 Z2523 49),Z6352,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3385,(R Z7130 u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3793,Z7352,(R u65 Z116 65)⟩,⟨(R Z1147 u88 88),(R Z4804 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5745,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2774,Z6584,Z2774,Z2774⟩⟩,⟨⟨(R u103 Z335 103),(R Z4043 u8 8),Z7582,(R u103 Z335 103)⟩,⟨Z1383,Z5103,Z1383,Z1383⟩,⟨Z2237,Z5986,Z2237,Z2237⟩,⟨Z2946,Z6776,Z2946,Z2946⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4334,(R Z7761 u98 98),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u93 Z1534 93),Z5271,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2383 45),Z6154,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3258,Z6968,Z3258,Z3258⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4580 u60 60) u124 124),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u103 Z1809 103),Z5568,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2574 u98 98),Z6392,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3495,Z7183,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R Z7248 u98 98),(R u65 Z20 65)⟩,⟨(R u84 Z968 84),Z4695,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u40 Z1835 40),(R (R Z5622 u60 60) u124 124),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2616 113),Z6444,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3855,Z7387,(R u1 Z195 1)⟩,⟨(R u24 Z1216 24),(R Z4845 u8 8),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2133,(R (R Z5787 u60 60) u124 124),Z2133,Z2133⟩,⟨Z2817,Z6658,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z441 65),Z4167,(R Z7688 u98 98),(R u65 Z441 65)⟩,⟨Z1414,Z5161,Z1414,Z1414⟩,⟨(R (R Z2291 u76 76) u124 124),Z6028,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3018,(R Z6841 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z589 12),Z4427,Z7820,(R u12 Z589 12)⟩,⟨(R u93 Z1594 93),Z5424,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2473,Z6212,Z2473,Z2473⟩,⟨Z3300,Z7035,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,Z7280,(R u1 Z37 1)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z4724 u60 60) u124 124),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u109 Z1906 109),(R (R Z5677 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2675 u124 124),Z6525,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z283,Z3886,Z7499,Z283⟩,⟨Z1327,(R Z4872 u8 8),Z1327,Z1327⟩,⟨(R Z2184 u98 98),(R (R Z5854 u60 60) u124 124),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u24 Z2844 24),Z6700,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z503,Z4210,Z7720,Z503⟩,⟨(R u93 Z1488 93),Z5211,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),Z6080,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6865,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z721 u80 80),Z4500,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1659,Z5469,Z1659,Z1659⟩,⟨(R u113 Z2510 113),Z6260,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3333,Z7089,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3724,(R Z7322 u98 98),(R u1 Z89 1)⟩,⟨(R u24 Z1108 24),(R Z4773 u8 8),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1975 u98 98),(R (R Z5722 u60 60) u124 124),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2750,(R Z6556 u98 98),Z2750,Z2750⟩⟩,⟨⟨Z299,(R Z4015 u8 8),Z7535,Z299⟩,⟨Z1355,Z5059,Z1355,Z1355⟩,⟨Z2215,Z5954,Z2215,Z2215⟩,⟨(R (R Z2889 u88 88) u104 104),Z6758,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z551,Z4250,(R Z7749 u98 98),Z551⟩,⟨(R u29 Z1506 29),Z5249,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2339 45),Z6126,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3206,Z6914,Z3206,Z3206⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4543 u60 60) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1773,Z5526,Z1773,Z1773⟩,⟨(R u49 Z2527 49),(R Z6364 u98 98),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3434,(R Z7134 u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R Z7357 u98 98),(R u65 Z126 65)⟩,⟨(R u24 Z1155 24),(R (R (R Z4810 u8 8) u60 60) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u40 Z2042 40),Z5749,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2778,Z6592,Z2778,Z2778⟩⟩,⟨⟨(R u103 Z342 103),Z4122,(R Z7590 u98 98),(R u103 Z342 103)⟩,⟨Z1392,Z5118,Z1392,Z1392⟩,⟨Z2241,(R Z5992 u98 98),Z2241,Z2241⟩,⟨(R Z2970 u60 60),Z6797,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4354,(R Z7768 u98 98),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u29 Z1554 29),Z5281,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2398 45),Z6162,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3264,(R Z6992 u98 98),Z3264,Z3264⟩⟩,⟨⟨Z908,Z4595,Z908,Z908⟩,⟨(R u40 Z1819 40),(R (R Z5578 u60 60) u124 124),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2578 49),Z6408,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3501,Z7204,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R Z7253 u98 98),(R u65 Z24 65)⟩,⟨Z980,Z4702,Z980,Z980⟩,⟨Z1842,(R (R Z5640 u60 60) u124 124),Z1842,Z1842⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z6496 u98 98),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3873,Z7391,(R u65 Z232 65)⟩,⟨(R u29 Z1255 29),(R Z4850 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,Z5807,Z2156,Z2156⟩,⟨(R u103 Z2821 103),Z6668,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z455,Z4174,(R Z7693 u98 98),Z455⟩,⟨(R (R Z1435 u20 20) u60 60),Z5174,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u45 Z2298 45),Z6046,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3042,(R Z6845 u98 98),Z3042,Z3042⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4442,Z7832,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u24 Z1617 24),Z5433,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6220,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3310,Z7050,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,Z7286,(R u1 Z42 1)⟩,⟨(R (R u84 Z1040 84) u88 88),(R Z4751 u8 8),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u40 Z1925 40),Z5697,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2713 113),(R Z6534 u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z287,(R Z3984 u8 8),Z7515,Z287⟩,⟨Z1336,(R Z4885 u8 8),Z1336,Z1336⟩,⟨Z2189,(R (R Z5863 u60 60) u124 124),Z2189,Z2189⟩,⟨(R u40 Z2852 40),Z6712,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R Z507 u76 76),Z4220,Z7725,(R Z507 u76 76)⟩,⟨(R u93 Z1492 93),Z5220,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),Z6088,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3158,Z6872,Z3158,Z3158⟩⟩,⟨⟨Z750,Z4515,Z750,Z750⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5476,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),Z6274,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3352,Z7094,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3737,Z7331,(R u1 Z99 1)⟩,⟨Z1138,(R (R (R Z4781 u8 8) u60 60) u124 124),Z1138,Z1138⟩,⟨(R u103 Z2019 103),(R (R Z5735 u60 60) u124 124),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2762,(R Z6564 u98 98),Z2762,Z2762⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4031 u8 8),Z7548,(R (R Z325 u8 8) u39 39)⟩,⟨Z1359,Z5067,Z1359,Z1359⟩,⟨Z2220,Z5962,Z2220,Z2220⟩,⟨Z2893,Z6763,Z2893,Z2893⟩⟩,⟨⟨Z557,Z4318,(R Z7753 u98 98),Z557⟩,⟨(R u29 Z1510 29),(R (R Z5255 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2359 109),Z6134,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3211,Z6930,Z3211,Z3211⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z4552,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1789,Z5532,Z1789,Z1789⟩,⟨(R u49 Z2531 49),Z6376,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3456,Z7144,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,Z7364,(R u65 Z130 65)⟩,⟨Z1190,(R Z4817 u8 8),Z1190,Z1190⟩,⟨(R u40 (R (R Z2052 u8 8) u39 39) 40),Z5754,(R u40 (R (R Z2052 u8 8) u39 39) 40),(R u40 (R (R Z2052 u8 8) u39 39) 40)⟩,⟨Z2782,Z6600,Z2782,Z2782⟩⟩,⟨⟨(R u103 Z346 103),Z4132,(R Z7595 u98 98),(R u103 Z346 103)⟩,⟨Z1396,Z5138,Z1396,Z1396⟩,⟨(R u12 Z2246 12),Z6004,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2982,Z6809,Z2982,Z2982⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4359 u60 60) u124 124),Z7779,(R u12 Z574 12)⟩,⟨(R u29 Z1565 29),(R (R Z5295 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2412 109),Z6178,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3272,(R Z6998 u98 98),Z3272,Z3272⟩⟩,⟨⟨(R u84 Z923 84),Z4608,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u40 Z1823 40),(R (R Z5595 u60 60) u124 124),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2588 49),Z6416,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3545,Z7210,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,Z7260,(R u65 Z28 65)⟩,⟨(R u84 Z1019 84),(R (R Z4710 u60 60) u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1864,(R (R Z5650 u60 60) u124 124),Z1864,Z1864⟩,⟨(R (R Z2654 u20 20) u60 60),Z6508,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z255,Z3877,Z7395,Z255⟩,⟨(R u93 Z1292 93),(R (R (R Z4856 u8 8) u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2160,Z5812,Z2160,Z2160⟩,⟨(R u103 Z2829 103),Z6680,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z472 12),Z4182,Z7699,(R u12 Z472 12)⟩,⟨(R u84 Z1450 84),(R (R Z5184 u60 60) u124 124),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2313 109),Z6060,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3047 u124 124),Z6850,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z671,(R (R Z4458 u60 60) u124 124),Z7841,Z671⟩,⟨Z1639,Z5441,Z1639,Z1639⟩,⟨(R u49 Z2491 49),Z6238,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3314,Z7064,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,Z7307,(R u65 Z62 65)⟩,⟨(R u93 Z1070 93),(R Z4758 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z1940 40),Z5704,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2726 113),(R Z6543 u98 98),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z291,(R Z3996 u8 8),(R Z7524 u98 98),Z291⟩,⟨Z1344,(R (R (R Z4891 u8 8) u60 60) u124 124),Z1344,Z1344⟩,⟨Z2204,(R (R Z5867 u60 60) u124 124),Z2204,Z2204⟩,⟨(R u40 (R u24 Z2856 24) 40),Z6743,(R u40 (R u24 Z2856 24) 40),(R u40 (R u24 Z2856 24) 40)⟩⟩,⟨⟨(R Z511 u76 76),Z4235,(R Z7734 u98 98),(R Z511 u76 76)⟩,⟨(R u93 Z1496 93),Z5230,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2330 45),Z6100,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3182,Z6876,Z3182,Z3182⟩⟩,⟨⟨(R Z773 u80 80),Z4527,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1723,Z5499,Z1723,Z1723⟩,⟨(R u113 Z2518 113),Z6284,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3373,(R Z7118 u98 98),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3765,Z7348,(R u1 Z103 1)⟩,⟨(R Z1143 u88 88),(R Z4800 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2023 103),(R (R Z5740 u60 60) u124 124),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2769,Z6576,Z2769,Z2769⟩⟩,⟨⟨Z331,(R (R (R Z4038 u8 8) u60 60) u124 124),Z7556,Z331⟩,⟨Z1369,Z5071,Z1369,Z1369⟩,⟨Z2225,Z5974,Z2225,Z2225⟩,⟨(R u113 Z2928 113),Z6770,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z561 u76 76),Z4329,(R Z7757 u98 98),(R Z561 u76 76)⟩,⟨(R u93 Z1530 93),Z5263,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2363 109),Z6146,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3237,Z6950,Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4568,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1798 103),Z5541,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2552 113),Z6384,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3488,Z7165,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z174,Z3823,Z7377,Z174⟩,⟨(R Z1195 u88 88),(R (R (R Z4823 u8 8) u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 (R Z2056 u8 8) 40),Z5770,(R u40 (R Z2056 u8 8) 40),(R u40 (R Z2056 u8 8) 40)⟩,⟨Z2786,Z6636,Z2786,Z2786⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4143,Z7600,(R (R Z401 u80 80) u104 104)⟩,⟨Z1406,Z5143,Z1406,Z1406⟩,⟨(R u12 Z2257 12),Z6012,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z2993 u124 124),Z6830,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z4384,Z7785,(R u16 (R u12 Z578 12) 16)⟩,⟨(R u93 Z1580 93),Z5303,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6190,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3279,Z7006,Z3279,Z3279⟩⟩,⟨⟨Z934,Z4615,Z934,Z934⟩,⟨Z1827,Z5604,Z1827,Z1827⟩,⟨(R u113 Z2602 113),Z6428,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3566,Z7221,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3585,Z7243,(R u1 Z11 1)⟩,⟨(R Z959 u20 20),(R (R Z4664 u60 60) u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1832,(R (R Z5614 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2613 113),Z6438,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3847,Z7384,(R u84 Z186 84)⟩,⟨(R u24 Z1203 24),(R Z4837 u8 8),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2121 109),(R (R Z5783 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2812 u39 39),Z6652,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z406,Z4155,Z7623,Z406⟩,⟨Z1411,(R (R Z5154 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2273,Z6022,Z2273,Z2273⟩,⟨(R Z2998 u124 124),Z6836,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),Z4408,Z7793,(R u16 (R u12 Z583 12) 16)⟩,⟨(R u93 Z1591 93),(R (R Z5310 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u40 (R u16 Z2453 16) 40),Z6200,(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,⟨Z3294,Z7028,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,Z7275,(R u65 Z34 65)⟩,⟨(R u84 Z1030 84),Z4719,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R (R Z1870 u98 98) u104 104),Z5666,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u84 Z2667 84),Z6518,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z277,Z3882,Z7494,Z277⟩,⟨Z1321,(R (R (R Z4865 u8 8) u60 60) u124 124),Z1321,Z1321⟩,⟨Z2175,(R (R Z5844 u60 60) u124 124),Z2175,Z2175⟩,⟨Z2835,Z6692,Z2835,Z2835⟩⟩,⟨⟨Z492,Z4196,Z7712,Z492⟩,⟨(R u93 Z1485 93),(R (R Z5191 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),Z6068,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3105,Z6855,Z3105,Z3105⟩⟩,⟨⟨(R Z718 u80 80),Z4472,Z7849,(R Z718 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5460,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2507 113),(R Z6254 u98 98),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3319,(R Z7085 u98 98),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,Z7316,(R u65 Z69 65)⟩,⟨Z1091,(R (R (R Z4765 u8 8) u60 60) u124 124),Z1091,Z1091⟩,⟨(R (R Z1972 u98 98) u104 104),Z5719,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2744,(R Z6550 u98 98),Z2744,Z2744⟩⟩,⟨⟨Z296,(R Z4011 u8 8),Z7532,Z296⟩,⟨Z1350,(R (R (R Z4901 u8 8) u60 60) u124 124),Z1350,Z1350⟩,⟨Z2212,(R (R Z5872 u60 60) u124 124),Z2212,Z2212⟩,⟨Z2868,(R Z6754 u98 98),Z2868,Z2868⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4244 u60 60) u124 124),(R Z7739 u98 98),(R u12 Z522 12)⟩,⟨(R u29 Z1502 29),(R (R Z5244 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2336 45),Z6116,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3198,(R Z6907 u98 98),Z3198,Z3198⟩⟩,⟨⟨(R u16 Z781 16),Z4539,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1736,(R (R Z5518 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u49 Z2524 49),Z6358,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3388,(R Z7131 u98 98),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,(R Z7353 u98 98),(R u65 Z117 65)⟩,⟨Z1148,(R Z4806 u8 8),Z1148,Z1148⟩,⟨(R (R u103 Z2028 103) u104 104),Z5746,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2775,Z6586,Z2775,Z2775⟩⟩,⟨⟨(R u103 Z336 103),(R Z4044 u8 8),Z7585,(R u103 Z336 103)⟩,⟨Z1388,Z5108,Z1388,Z1388⟩,⟨Z2238,Z5988,Z2238,Z2238⟩,⟨Z2952,Z6777,Z2952,Z2952⟩⟩,⟨⟨(R u12 Z567 12),Z4336,(R Z7762 u98 98),(R u12 Z567 12)⟩,⟨(R u93 Z1535 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2385 45),Z6156,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3260,(R Z6982 u98 98),Z3260,Z3260⟩⟩,⟨⟨(R Z905 u20 20),Z4583,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u103 Z1810 103),(R (R Z5569 u60 60) u124 124),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2575,Z6394,Z2575,Z2575⟩,⟨Z3496,Z7185,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R Z7250 u98 98),(R u65 Z21 65)⟩,⟨(R u84 Z969 84),(R (R Z4698 u60 60) u124 124),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u40 Z1836 40),Z5623,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2617 113),Z6446,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3861,Z7388,(R u65 Z221 65)⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),(R (R (R Z4846 u8 8) u60 60) u124 124),(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨Z2136,Z5796,Z2136,Z2136⟩,⟨Z2818,Z6660,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z446 65),Z4170,(R Z7690 u98 98),(R u65 Z446 65)⟩,⟨(R u12 Z1416 12),(R (R Z5162 u60 60) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6030,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z3023 u60 60),(R Z6842 u98 98),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z618,Z4430,Z7822,Z618⟩,⟨(R u93 Z1595 93),Z5426,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2482 u104 104),Z6214,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3304,Z7039,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3674,Z7282,(R u1 Z38 1)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z4726 u60 60) u124 124),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5693,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2681,Z6528,Z2681,Z2681⟩⟩,⟨⟨Z284,(R Z3979 u8 8),Z7500,Z284⟩,⟨Z1330,(R (R (R Z4873 u8 8) u60 60) u124 124),Z1330,Z1330⟩,⟨(R Z2186 u98 98),(R (R Z5857 u60 60) u124 124),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u40 Z2846 40),Z6704,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z504,Z4211,Z7722,Z504⟩,⟨(R u93 Z1489 93),Z5213,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),Z6082,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6868,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z722,(R (R Z4502 u60 60) u124 124),Z722,Z722⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5470 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),Z6268,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3337,Z7091,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3729,Z7323,(R u1 Z90 1)⟩,⟨(R u24 Z1111 24),(R Z4774 u8 8),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R Z1976 u98 98) u104 104),Z5723,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2754,(R Z6558 u98 98),Z2754,Z2754⟩⟩,⟨⟨Z300,(R Z4016 u8 8),Z7538,Z300⟩,⟨Z1356,Z5060,Z1356,Z1356⟩,⟨Z2217,Z5956,Z2217,Z2217⟩,⟨(R (R Z2890 u88 88) u104 104),Z6759,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z554,Z4251,(R Z7750 u98 98),Z554⟩,⟨(R u29 Z1507 29),Z5251,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2356 109),Z6128,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3207,Z6916,Z3207,Z3207⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),(R (R Z4544 u60 60) u124 124),(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R Z1786 u39 39),Z5528,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2528 49),Z6366,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3439,Z7138,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,(R Z7359 u98 98),(R u65 Z127 65)⟩,⟨(R u24 Z1158 24),(R Z4811 u8 8),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u40 Z2044 40),(R (R Z5750 u60 60) u124 124),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2779,Z6594,Z2779,Z2779⟩⟩,⟨⟨Z343,Z4123,(R Z7591 u98 98),Z343⟩,⟨Z1393,Z5122,Z1393,Z1393⟩,⟨Z2242,Z5994,Z2242,Z2242⟩,⟨Z2971,Z6803,Z2971,Z2971⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z4355,Z7776,(R u16 (R u12 Z571 12) 16)⟩,⟨(R u29 Z1555 29),(R (R Z5282 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),Z6164,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3266,(R Z6994 u98 98),Z3266,Z3266⟩⟩,⟨⟨(R u84 Z920 84),Z4603,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1820,Z5579,Z1820,Z1820⟩,⟨(R u49 Z2579 49),(R Z6410 u98 98),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3503,Z7206,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R Z7254 u98 98),(R u65 Z25 65)⟩,⟨Z988,Z4703,Z988,Z988⟩,⟨Z1852,(R (R Z5644 u60 60) u124 124),Z1852,Z1852⟩,⟨(R Z2651 u20 20),Z6498,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,Z7392,(R u65 Z233 65)⟩,⟨(R u93 Z1281 93),(R Z4852 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2157,(R (R Z5808 u60 60) u124 124),Z2157,Z2157⟩,⟨Z2822,Z6672,Z2822,Z2822⟩⟩,⟨⟨Z459,(R (R Z4178 u60 60) u124 124),(R Z7694 u98 98),Z459⟩,⟨Z1440,(R (R Z5175 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u45 Z2302 45),Z6048,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3043,(R Z6846 u98 98),Z3043,Z3043⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4450,Z7833,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5434,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6224,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨(R Z3311 u124 124),Z7054,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,Z7287,(R u1 Z43 1)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z4753 u8 8),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u40 Z1928 40),(R (R Z5699 u60 60) u124 124),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2714 113),(R Z6536 u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z288,(R Z3990 u8 8),Z7516,Z288⟩,⟨Z1341,(R (R (R Z4886 u8 8) u60 60) u124 124),Z1341,Z1341⟩,⟨Z2197,Z5864,Z2197,Z2197⟩,⟨(R u24 Z2853 24),Z6717,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z508 u76 76),Z4227,Z7726,(R Z508 u76 76)⟩,⟨(R u93 Z1493 93),Z5223,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z6092,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3169,Z6873,Z3169,Z3169⟩⟩,⟨⟨Z767,Z4516,Z767,Z767⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5477,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),Z6276,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3353,Z7096,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,(R Z7343 u98 98),(R u1 Z100 1)⟩,⟨Z1140,(R Z4782 u8 8),Z1140,Z1140⟩,⟨(R u103 Z2020 103),Z5737,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2763,(R Z6566 u98 98),Z2763,Z2763⟩⟩,⟨⟨Z328,(R Z4034 u8 8),Z7551,Z328⟩,⟨Z1360,Z5068,Z1360,Z1360⟩,⟨Z2222,Z5964,Z2222,Z2222⟩,⟨(R u49 Z2895 49),Z6766,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z558,Z4326,(R Z7754 u98 98),Z558⟩,⟨(R u93 Z1527 93),Z5258,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2360 109),Z6136,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3216,Z6931,Z3216,Z3216⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4553,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1791 u39 39),Z5535,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2532 49),Z6378,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3458,Z7152,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3817,Z7365,Z141⟩,⟨Z1191,(R Z4819 u8 8),Z1191,Z1191⟩,⟨(R u40 (R (R Z2053 u8 8) u39 39) 40),Z5757,(R u40 (R (R Z2053 u8 8) u39 39) 40),(R u40 (R (R Z2053 u8 8) u39 39) 40)⟩,⟨Z2783,Z6630,Z2783,Z2783⟩⟩,⟨⟨Z347,Z4134,(R Z7596 u98 98),Z347⟩,⟨Z1400,Z5139,Z1400,Z1400⟩,⟨(R u12 Z2249 12),Z6006,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2989,Z6813,Z2989,Z2989⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4360 u60 60) u124 124),Z7781,(R u12 Z575 12)⟩,⟨(R u29 Z1566 29),Z5298,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6180,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3273,Z7002,Z3273,Z3273⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4611 u60 60) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u40 Z1824 40),Z5599,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2589 49),Z6422,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3546,Z7212,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3641,Z7262,(R u65 Z29 65)⟩,⟨(R u84 Z1023 84),(R (R Z4711 u60 60) u124 124),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R Z5651 u60 60) u124 124),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2660,Z6510,Z2660,Z2660⟩⟩,⟨⟨Z267,Z3878,Z7397,Z267⟩,⟨(R u93 Z1293 93),(R Z4858 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2162,(R (R Z5814 u60 60) u124 124),Z2162,Z2162⟩,⟨(R u103 Z2830 103),Z6682,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z475 12),Z4183,Z7700,(R u12 Z475 12)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5185,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2314 109),(R Z6062 u98 98),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3048 u124 124),Z6851,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4460 u60 60) u124 124),Z7843,(R u16 Z682 16)⟩,⟨Z1645,(R (R Z5451 u60 60) u124 124),Z1645,Z1645⟩,⟨(R u49 Z2495 49),Z6240,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3315 u124 124),Z7066,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,Z7309,(R u65 Z63 65)⟩,⟨(R u93 Z1076 93),(R Z4759 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,(R (R Z5705 u60 60) u124 124),Z1943,Z1943⟩,⟨Z2731,(R Z6544 u98 98),Z2731,Z2731⟩⟩,⟨⟨Z292,(R Z3999 u8 8),(R Z7525 u98 98),Z292⟩,⟨Z1345,(R (R (R Z4895 u8 8) u60 60) u124 124),Z1345,Z1345⟩,⟨Z2207,Z5868,Z2207,Z2207⟩,⟨(R u24 Z2858 24),Z6747,(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨Z512,Z4236,(R Z7735 u98 98),Z512⟩,⟨(R u93 Z1497 93),Z5231,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2331 45),Z6102,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3183,Z6877,Z3183,Z3183⟩⟩,⟨⟨(R Z774 u80 80),Z4534,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1725,(R (R Z5500 u60 60) u124 124),Z1725,Z1725⟩,⟨(R u113 Z2519 113),Z6288,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3375,Z7122,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,Z7349,(R u1 Z104 1)⟩,⟨(R Z1144 u88 88),(R Z4801 u8 8),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5742,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2771,Z6578,Z2771,Z2771⟩⟩,⟨⟨Z332,(R (R (R Z4039 u8 8) u60 60) u124 124),Z7557,Z332⟩,⟨Z1370,Z5093,Z1370,Z1370⟩,⟨Z2230,Z5976,Z2230,Z2230⟩,⟨(R u113 Z2933 113),Z6772,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z562 u76 76),Z4330,(R Z7758 u98 98),(R Z562 u76 76)⟩,⟨(R u93 Z1531 93),Z5264,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2364 109),Z6148,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3242,Z6952,Z3242,Z3242⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4576,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1799,Z5547,Z1799,Z1799⟩,⟨(R u113 Z2553 113),Z6386,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3489,Z7177,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3825,Z7378,(R u84 Z177 84)⟩,⟨(R Z1196 u88 88),(R Z4829 u8 8),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2084 45),(R (R Z5771 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2787,Z6638,Z2787,Z2787⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4146,Z7603,(R (R Z402 u88 88) u104 104)⟩,⟨Z1407,Z5144,Z1407,Z1407⟩,⟨(R u12 Z2260 12),Z6014,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z2994 u124 124),Z6832,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u12 Z579 12),Z4386,Z7786,(R u12 Z579 12)⟩,⟨(R u93 Z1581 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6192,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3280,Z7016,Z3280,Z3280⟩⟩,⟨⟨Z936,Z4619,Z936,Z936⟩,⟨Z1828,(R (R Z5605 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2603 113),Z6430,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3569,Z7222,Z3569,Z3569⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35703 ok35703)
