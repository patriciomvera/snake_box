import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s19105 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135039060579942512) (lf 57349) (lf 57349)) (node (lf 532535) (lf 7822284277342989189172) (lf 532535) (lf 532535)) (node (lf 15101305049) (lf 96766955749396) (lf 15101305049) (lf 15101305049)) (lf 3457359)) (node (node (lf 5167751181) (lf 9371846795140289593372) (lf 5167751181) (lf 5167751181)) (node (lf 118210990497927) (lf 8265096208204882935862) (lf 118210990497927) (lf 118210990497927)) (lf 1117024664621465828) (lf 864776894858919964)) (node (node (lf 1279038238836817932) (lf 1144013269854748712) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7584096335) (lf 7896161338824648720460) (lf 7584096335) (lf 7584096335)) (lf 132507192074417) (lf 918833285130780707)) (node (node (lf 11879686309) (lf 864785691690139692) (lf 11879686309) (lf 11879686309)) (node (lf 5973385289) (lf 82472499068936) (lf 5973385289) (lf 5973385289)) (lf 136905641238745) (lf 1135017070347386952))) (node (node (node (lf 7158066364012550996100) (lf 954848888546983964) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1581237) (lf 8265060178308352278580) (lf 1581237) (lf 1581237)) (node (lf 1990891) (lf 8560036937906308562980) (lf 1990891) (lf 1990891)) (lf 3375457)) (node (node (lf 122893) (lf 8265096193911231774748) (lf 122893) (lf 122893)) (node (lf 4899512329) (lf 7896125303430559924288) (lf 4899512329) (lf 4899512329)) (lf 110016382146554406048989228) (lf 1116978477548462108)) (node (node (lf 352291) (lf 918844280247222312) (lf 352291) (lf 352291)) (node (lf 16309215443) (lf 1135039055815114830) (lf 16309215443) (lf 16309215443)) (lf 68727329169461) (lf 864791194952532022)) (node (node (lf 131403519221903) (lf 963864884029276204) (lf 131403519221903) (lf 131403519221903)) (node (lf 1117012018962530504) (lf 96766150443016) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 14093884496544902529118) (lf 1144026466477916236))) (node (node (node (lf 1105927) (lf 7527055294175667142684) (lf 1105927) (lf 1105927)) (node (lf 8523341871) (lf 9150548929844295155764) (lf 8523341871) (lf 8523341871)) (node (lf 16443613413) (lf 8560181070686570725444) (lf 16443613413) (lf 16443613413)) (lf 3482023)) (node (node (lf 117108525670547) (lf 819749693805658152) (lf 117108525670547) (lf 117108525670547)) (node (lf 1044945627757707400) (lf 9298122889031309770816) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 9298240007368015970476) (lf 136350381572136)) (node (node (lf 1035927981531652258) (lf 136347495546920) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 119311307415701) (lf 9298276037806919712880) (lf 119311307415701) (lf 119311307415701)) (lf 69827109511255) (lf 105564055650368)) (node (node (lf 4362477613) (lf 8264952088618760306734) (lf 4362477613) (lf 4362477613)) (node (lf 6510321693) (lf 78074720927756) (lf 6510321693) (lf 6510321693)) (lf 3457297) (lf 138546787237955))) (node (node (node (lf 4899282953) (lf 8264961085922410414108) (lf 4899282953) (lf 4899282953)) (node (lf 125907840344261) (lf 7896107283534492270646) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257831) (lf 135255500439656) (lf 15638257831) (lf 15638257831)) (lf 3441021)) (node (node (lf 14429642887) (lf 1008901980485435432) (lf 14429642887) (lf 14429642887)) (node (lf 130306960629957) (lf 1144024264971239496) (lf 130306960629957) (lf 130306960629957)) (lf 140203907735727) (lf 963864884028997667)) (node (node (lf 7046766629) (lf 7084333445201925619756) (lf 7046766629) (lf 7046766629)) (node (lf 119311441649815) (lf 7305541231908302716936) (lf 119311441649815) (lf 119311441649815)) (lf 140204310421687) (lf 1135012667535679552)) (node (node (lf 64324987412517) (lf 9371864819434403758126) (lf 64324987412517) (lf 64324987412517)) (node (lf 1826911) (lf 7305793435686459179020) (lf 1826911) (lf 1826911)) (lf 3359035) (lf 1144030862041055299)))) (node (node (node (node (lf 1204357) (lf 1144050653250650179) (lf 1204357) (lf 1204357)) (node (lf 991287) (lf 9150449850652492824628) (lf 991287) (lf 991287)) (node (lf 876611) (lf 134150351650836) (lf 876611) (lf 876611)) (lf 3424597)) (node (node (lf 112710479093893) (lf 8265060165114212745244) (lf 112710479093893) (lf 112710479093893)) (node (lf 1035937878814244998) (lf 9150593966940080570422) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1117024664621449416) (lf 918841536836894748)) (node (node (lf 10537312397) (lf 1008906378532012072) (lf 10537312397) (lf 10537312397)) (node (lf 7584096333) (lf 9298122895628379537484) (lf 7584096333) (lf 7584096333)) (lf 132507124990128) (lf 954862082686738484)) (node (node (lf 15906250925) (lf 8855301941074556616748) (lf 15906250925) (lf 15906250925)) (node (lf 123709622509781) (lf 8707601867903835865096) (lf 123709622509781) (lf 123709622509781)) (lf 1121531563521933528) (lf 112163272900684))) (node (node (node (lf 4630814725) (lf 1134992876326158364) (lf 4630814725) (lf 4630814725)) (node (lf 1482925) (lf 9371864822732938641460) (lf 1482925) (lf 1482925)) (node (lf 1597603) (lf 96768029491236) (lf 1597603) (lf 1597603)) (lf 3514795)) (node (node (lf 401421) (lf 8855401011470265925660) (lf 401421) (lf 401421)) (node (lf 119310502125765) (lf 954868679756595264) (lf 119310502125765) (lf 119310502125765)) (lf 139104127639757) (lf 1144000075715338268)) (node (node (lf 29140078370853) (lf 1144024264971190312) (lf 29140078370853) (lf 29140078370853)) (node (lf 1744981) (lf 9150548947436481200212) (lf 1744981) (lf 1744981)) (lf 136905641320629) (lf 954863182198366262)) (node (node (lf 1071953480082833550) (lf 7896161321232462676012) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 104576584825608356753915930) (lf 107761266884616) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140204243271902) (lf 116561319460942))) (node (node (node (lf 9597689991) (lf 7084360458003596869660) (lf 9597689991) (lf 9597689991)) (node (lf 565315) (lf 9150593965840568942644) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 127556503011396) (lf 16443547813) (lf 16443547813)) (lf 3309941)) (node (node (lf 117110136283269) (lf 954857684640038952) (lf 117110136283269) (lf 117110136283269)) (node (lf 5302231115) (lf 9150666030031676768320) (lf 5302231115) (lf 5302231115)) (lf 69826572574799) (lf 138551552344104)) (node (node (lf 26940786663461) (lf 1135023662652096552) (lf 26940786663461) (lf 26940786663461)) (node (lf 8117540287063797563540) (lf 11811553307) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 69826975031351) (lf 954868679756505152)) (node (node (lf 7583703081) (lf 9371765740242601426990) (lf 7583703081) (lf 7583703081)) (node (lf 8389369933) (lf 81373255860236) (lf 8389369933) (lf 8389369933)) (lf 3391773) (lf 139651063988302))) (node (node (node (lf 109960357789828) (lf 7379562406379015110684) (lf 109960357789828) (lf 109960357789828)) (node (lf 117111747289221) (lf 9298059833138968330294) (lf 117111747289221) (lf 117111747289221)) (lf 16577781959) (lf 3359103)) (node (node (lf 188437) (lf 1144009971319816232) (lf 188437) (lf 188437)) (node (lf 1062962225558880396) (lf 9371909869724328706120) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1080995317913796782) (lf 1116987276527599660)) (node (node (lf 7046766601) (lf 7379508371979579588652) (lf 7046766601) (lf 7046766601)) (node (lf 8191327264458147414166) (lf 6051171642093026263048) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 135805189939383) (lf 918844288233209928)) (node (node (lf 64324987297813) (lf 7896161322331974303790) (lf 64324987297813) (lf 64324987297813)) (node (lf 6376054863) (lf 8560262104693537964044) (lf 6376054863) (lf 6376054863)) (lf 3408193) (lf 1117010363385823299)))) (node (node (node (node (lf 1204359) (lf 1144052856904466556) (lf 1204359) (lf 1204359)) (node (lf 991285) (lf 7822320306140008218676) (lf 991285) (lf 991285)) (node (lf 1925349) (lf 8560172038198548529174) (lf 1925349) (lf 1925349)) (lf 3490135)) (node (node (lf 918828892453707914) (lf 9371864809538799108124) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4899528773) (lf 7822320312737077985344) (lf 4899528773) (lf 4899528773)) (lf 16040943819) (lf 954848888547205148)) (node (node (lf 14899396750) (lf 105558351282216) (lf 14899396750) (lf 14899396750)) (node (lf 925769) (lf 1080980466318344270) (lf 925769) (lf 925769)) (lf 7986896947) (lf 1008913530995081268)) (node (node (lf 1433647) (lf 900814488709169196) (lf 1433647) (lf 1433647)) (node (lf 136904298930391) (lf 7305658325498614562824) (lf 136904298930391) (lf 136904298930391)) (lf 1040507) (lf 1008918473160097859))) (node (node (node (lf 13221568645) (lf 7379472334386467536924) (lf 13221568645) (lf 13221568645)) (node (lf 2072749) (lf 1080962874132250676) (lf 2072749) (lf 2072749)) (node (lf 7047258149) (lf 96768163708966) (lf 7047258149) (lf 7047258149)) (lf 3260771)) (node (node (lf 14161191059) (lf 8855446047466539712540) (lf 14161191059) (lf 14161191059)) (node (lf 119310502125705) (lf 1116998268757852224) (lf 119310502125705) (lf 119310502125705)) (lf 132507057823917) (lf 100066497314856)) (node (node (lf 1026919682161262724) (lf 1008918473160097832) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 102762974726248130400632900) (lf 9150666041026793046100) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136905641205941) (lf 1116992771199623222)) (node (node (lf 35737416622125) (lf 9298122878036193493036) (lf 35737416622125) (lf 35737416622125)) (node (lf 1827027) (lf 8560262102494514708488) (lf 1827027) (lf 1827027)) (lf 3162371) (lf 123156241842254))) (node (node (node (lf 11208351879) (lf 7896017197248293535772) (lf 11208351879) (lf 11208351879)) (node (lf 1614019) (lf 7379562420672666271798) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 135253218738246) (lf 7047274567) (lf 7047274567)) (lf 3252619)) (node (node (lf 954862087049461892) (lf 1116987273641295912) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1679437) (lf 9372081002112122585152) (lf 1679437) (lf 1679437)) (lf 69826438291535) (lf 810742501865848876)) (node (node (lf 3288670247) (lf 1080987063388209192) (lf 3288670247) (lf 3288670247)) (node (lf 65426780905495) (lf 13153894427) (lf 65426780905495) (lf 65426780905495)) (lf 136905775538359) (lf 1008911876090257472)) (node (node (lf 132504104607917) (lf 8265006131814288850990) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101305037) (lf 82472767504396) (lf 15101305037) (lf 15101305037)) (lf 3522845) (lf 1080980466318344259))) (node (node (node (lf 13624254603) (lf 7896071240443822080028) (lf 13624254603) (lf 13624254603)) (node (lf 8412670170696942895236) (lf 8265060179407863906358) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 66528037642281) (lf 89620666974236)) (node (node (lf 729111) (lf 918833285130780712) (lf 729111) (lf 729111)) (node (lf 7449731143) (lf 9298276015816687157320) (lf 7449731143) (lf 7449731143)) (lf 62129856946225) (lf 864786796906020910)) (node (node (lf 24741897609229) (lf 8264952087519248678956) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426882133) (lf 6051198663690790535176) (lf 66526426882133) (lf 66526426882133)) (lf 2039929) (lf 954873083104755784)) (node (node (lf 135801968320663) (lf 9371909855430677545006) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114603743) (lf 6125057700878335901710) (lf 17114603743) (lf 17114603743)) (lf 3547567) (lf 1144031961552699459)))) (node (node (node (node (lf 1335435) (lf 864776894657396764) (lf 1335435) (lf 1335435)) (node (lf 991273) (lf 9298059832039456702516) (lf 991273) (lf 991273)) (node (lf 1925351) (lf 127553416003606) (lf 1925351) (lf 1925351)) (lf 3440987)) (node (node (lf 11745222795) (lf 1116978477548552220) (lf 11745222795) (lf 11745222795)) (node (lf 7047028807) (lf 9150485886046581620800) (lf 7047028807) (lf 7047028807)) (lf 68727060930637) (lf 1008913529384468508)) (node (node (lf 15101075613) (lf 1080969471201902632) (lf 15101075613) (lf 15101075613)) (node (lf 7718232147) (lf 1080981565829988430) (lf 7718232147) (lf 7718232147)) (lf 2007157) (lf 1135006073083625524)) (node (node (lf 91277957943850287122169870) (lf 7896125292435443646508) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 136903762026697) (lf 7305703361494888349704) (lf 136903762026697) (lf 136903762026697)) (lf 1711436586065756252) (lf 1117004870861127756))) (node (node (node (lf 11074183301) (lf 8264916049926136627228) (lf 11074183301) (lf 11074183301)) (node (lf 4362592303) (lf 7896161325630509187124) (lf 4362592303) (lf 4362592303)) (node (lf 15906709733) (lf 127555160834096) (lf 15906709733) (lf 15906709733)) (lf 3195245)) (node (node (lf 3557007381) (lf 9372062967922403770396) (lf 3557007381) (lf 3557007381)) (node (lf 128106595131529) (lf 9150539929242110165056) (lf 128106595131529) (lf 128106595131529)) (lf 139104127590605) (lf 112161125400616)) (node (node (lf 100617059360903) (lf 1144026463994478632) (lf 100617059360903) (lf 100617059360903)) (node (lf 134704738771155) (lf 9298276023513268551766) (lf 134704738771155) (lf 134704738771155)) (lf 9298276040563618513076) (lf 900825489529700416)) (node (node (lf 7583703087) (lf 9298167914032467279916) (lf 7583703087) (lf 7583703087)) (node (lf 1810525) (lf 129751499767816) (lf 1810525) (lf 1810525)) (lf 3482023) (lf 131954482479182))) (node (node (node (lf 13356032135) (lf 7527091322972686172188) (lf 13356032135) (lf 13356032135)) (node (lf 1613893) (lf 9150449851752004452406) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 135254426697816) (lf 6912794663) (lf 6912794663)) (lf 3219847)) (node (node (lf 12282159251) (lf 819750793317302312) (lf 12282159251) (lf 12282159251)) (node (lf 7315496973) (lf 963880277192065096) (lf 7315496973) (lf 7315496973)) (lf 140203907735787) (lf 918828887084204067)) (node (node (lf 57727112241161) (lf 1117024657037197352) (lf 57727112241161) (lf 57727112241161)) (node (lf 103367511432038389123694614) (lf 5239505895649074839560) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 136905775440087) (lf 1116998271643877440)) (node (node (lf 131954281685164) (lf 7896107279136445759534) (lf 131954281685164) (lf 131954281685164)) (node (lf 16980353237) (lf 90169349013516) (lf 16980353237) (lf 16980353237)) (lf 3391789) (lf 1117009268907638868))) (node (node (node (lf 1946263563) (lf 900805692616146972) (lf 1946263563) (lf 1946263563)) (node (lf 98531217785703672605851654) (lf 1008906378532208694) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 132506789404873) (lf 878296495806578716)) (node (node (lf 729097) (lf 1008905279020367912) (lf 729097) (lf 729097)) (node (lf 6510207053) (lf 1080976068271784012) (lf 6510207053) (lf 6510207053)) (lf 7584194609) (lf 878307492533633076)) (node (node (lf 59926403915789) (lf 7896026213243641315372) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973401673) (lf 8559955857719852957704) (lf 5973401673) (lf 5973401673)) (lf 66528440295513) (lf 1008916280780783688)) (node (node (lf 135252212498582) (lf 8264961099116549947444) (lf 135252212498582) (lf 135252212498582)) (node (lf 2089183) (lf 96766553096206) (lf 2089183) (lf 2089183)) (lf 3162439) (lf 1135030264486920288))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135043456478969976) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8120705079) (lf 7896071253637961613364) (lf 8120705079) (lf 8120705079)) (node (lf 123709958095064) (lf 7305793440084505690132) (lf 123709958095064) (lf 123709958095064)) (lf 3178833)) (node (node (lf 42334217805837) (lf 918820091125661724) (lf 42334217805837) (lf 42334217805837)) (node (lf 127008023044231) (lf 8855401025763917086774) (lf 127008023044231) (lf 127008023044231)) (lf 1080992019110461640) (lf 900805692213452828)) (node (node (lf 10478164980977407000588) (lf 864791188308672552) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 794703) (lf 9150539935839179931724) (lf 794703) (lf 794703)) (lf 132507057856689) (lf 918833285130903604)) (node (node (lf 97318390243469) (lf 7822284272944942678060) (lf 97318390243469) (lf 97318390243469)) (node (lf 8120901717) (lf 6125057697579801018376) (lf 8120901717) (lf 8120901717)) (lf 1121531563521933528) (lf 1144024264971190339))) (node (node (node (lf 4630585349) (lf 1008892084880736284) (lf 4630585349) (lf 4630585349)) (node (lf 1581229) (lf 8855355988668131672116) (lf 1581229) (lf 1581229)) (node (lf 1925315) (lf 91270471270436) (lf 1925315) (lf 1925315)) (lf 3408225)) (node (node (lf 122889) (lf 9150539909450900865052) (lf 122889) (lf 122889)) (node (lf 7047159881) (lf 8855355995265201438784) (lf 7047159881) (lf 7047159881)) (lf 139104396091627) (lf 1116999920441557020)) (node (node (lf 417827) (lf 109956397858856) (lf 417827) (lf 417827)) (node (lf 14430134419) (lf 1135043453861691470) (lf 14430134419) (lf 14430134419)) (lf 112434528969722038816768052) (lf 900819985864613942)) (node (node (lf 96768768655502) (lf 1008900880974069804) (lf 96768768655502) (lf 96768768655502)) (node (lf 761931) (lf 7305793433487435923464) (lf 761931) (lf 761931)) (lf 14093884496544902529086) (lf 1144026463994478659))) (node (node (node (lf 4764803079) (lf 783712102304301084) (lf 4764803079) (lf 4764803079)) (node (lf 1581121) (lf 9298122882434240004148) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 108864805060676) (lf 15906676933) (lf 15906676933)) (lf 3178869)) (node (node (lf 117110136283283) (lf 864785690750451752) (lf 117110136283283) (lf 117110136283283)) (node (lf 1044953874296258696) (lf 8855446067257749012544) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 9298226494919463764140) (lf 136347495456808)) (node (node (lf 1035923583015338118) (lf 138546787237928) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510330671253) (lf 882780298318929928) (lf 121510330671253) (lf 121510330671253)) (lf 69827109511223) (lf 105558351306816)) (node (node (lf 62126769446957) (lf 7527091332868290822190) (lf 62126769446957) (lf 62126769446957)) (node (lf 6241820749) (lf 6051198665889813790732) (lf 6241820749) (lf 6241820749)) (lf 3408153) (lf 138551552344142))) (node (node (node (lf 9195012228) (lf 9150404801462079504412) (lf 9195012228) (lf 9195012228)) (node (lf 112713432342661) (lf 8265042165009354391606) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577847527) (lf 130857722298476) (lf 16577847527) (lf 16577847527)) (lf 3473789)) (node (node (lf 14429905047) (lf 1080959575597105192) (lf 14429905047) (lf 14429905047)) (node (lf 130305886822541) (lf 8855401035659521736776) (lf 130305886822541) (lf 130305886822541)) (lf 140203773485231) (lf 963864884029186092)) (node (node (lf 57727112224777) (lf 7895990184446622285868) (lf 57727112224777) (lf 57727112224777)) (node (lf 135804250415255) (lf 7969624018563054534664) (lf 135804250415255) (lf 135804250415255)) (lf 140204310323415) (lf 1144019869408149568)) (node (node (lf 64324987412501) (lf 954858784151945262) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510338135) (lf 7969876222341210996748) (lf 6510338135) (lf 6510338135)) (lf 3391803) (lf 1008923970718318659)))) (node (node (node (node (lf 1335429) (lf 1144050657881211000) (lf 1335429) (lf 1335429)) (node (lf 532533) (lf 9298023803242437673012) (lf 532533) (lf 532533)) (node (lf 942147) (lf 90170020102166) (lf 942147) (lf 942147)) (lf 3539285)) (node (node (lf 112711552835717) (lf 8855355975473992138780) (lf 112711552835717) (lf 112711552835717)) (node (lf 8486466154191170060422) (lf 9298167919530025418806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449976939) (lf 85767142006812)) (node (node (lf 1286285) (lf 1116992771199516712) (lf 1286285) (lf 1286285)) (node (lf 794701) (lf 9371909871923351961676) (lf 794701) (lf 794701)) (lf 132507124957360) (lf 963869287243235380)) (node (node (lf 130304007577741) (lf 9150449846254446313516) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311441764553) (lf 8781388844198808289288) (lf 119311441764553) (lf 119311441764553)) (lf 136905708339416) (lf 954875276826345539))) (node (node (node (lf 9463472261) (lf 1144000075715117084) (lf 9463472261) (lf 9463472261)) (node (lf 1482909) (lf 954862082686828596) (lf 1482909) (lf 1482909)) (node (lf 8929278100447367282850) (lf 127554355527716) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539297)) (node (node (lf 401417) (lf 9150548916650155622428) (lf 401417) (lf 401417)) (node (lf 128106595147973) (lf 963875879145553984) (lf 128106595147973) (lf 128106595147973)) (lf 130307900154029) (lf 94568939094056)) (node (node (lf 810742502000967812) (lf 112155421147176) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 64327403610181) (lf 9298122900026426048596) (lf 64327403610181) (lf 64327403610181)) (lf 139104933028069) (lf 1080963973643788342)) (node (node (lf 130853629116558) (lf 8265096202707324796972) (lf 130853629116558) (lf 130853629116558)) (node (lf 1827037) (lf 7969885227341442498568) (lf 1827037) (lf 1827037)) (lf 17114775790) (lf 117653516173347))) (node (node (node (lf 10134560903) (lf 7379508363183486566428) (lf 10134560903) (lf 10134560903)) (node (lf 581699) (lf 9298167918430513791028) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 8560262136579375169606) (lf 15369543845) (lf 15369543845)) (lf 3162487)) (node (node (lf 810733704834072708) (lf 963864884028997672) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 15772262603) (lf 9298239982621621616704) (lf 15772262603) (lf 15772262603)) (lf 69826572574767) (lf 139648916504616)) (node (node (lf 2751782949) (lf 1008923970718318632) (lf 2751782949) (lf 2751782949)) (node (lf 9003002018649834406036) (lf 891820483057057819) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 113038991888536552793096246) (lf 963875884313002048)) (node (node (lf 7583834161) (lf 7379562416274619760686) (lf 7583834161) (lf 7583834161)) (node (lf 6241755165) (lf 6051207673089068548108) (lf 6241755165) (lf 6241755165)) (lf 3440925) (lf 963886874261880899))) (node (node (node (lf 13422895238) (lf 7527136358968959959068) (lf 13422895238) (lf 13422895238)) (node (lf 8412670172896167502018) (lf 9371846809433940754486) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16577781927) (lf 3383707)) (node (node (lf 5972877333) (lf 819754091852234792) (lf 5972877333) (lf 5972877333)) (node (lf 1062970472097464460) (lf 9150593976835685220424) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1144045712696983726) (lf 1135001675037114412)) (node (node (lf 3154485291) (lf 7527082324569524437036) (lf 3154485291) (lf 3154485291)) (node (lf 9076798002144061571222) (lf 6124958618387998687240) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9372063017957968363734) (lf 109962102161480)) (node (node (lf 134152566636692) (lf 8855401021365870575662) (lf 134152566636692) (lf 134152566636692)) (node (lf 8523604055) (lf 118756651761676) (lf 8523604055) (lf 8523604055)) (lf 3473729) (lf 1117010368419266646)))) (node (node (node (node (lf 1335431) (lf 783712100156768284) (lf 1335431) (lf 1335431)) (node (lf 532521) (lf 7896107282434980642868) (lf 532521) (lf 532521)) (node (lf 1990885) (lf 107762206408726) (lf 1990885) (lf 1990885)) (lf 3539287)) (node (node (lf 918828892453707908) (lf 954848888547295260) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 57729259987013) (lf 7896107289032050409536) (lf 57729259987013) (lf 57729259987013)) (lf 130857723322570) (lf 954870333855924252)) (node (node (lf 1581213) (lf 954868679756480552) (lf 1581213) (lf 1581213)) (node (lf 925793) (lf 1117009263874179150) (lf 925793) (lf 925793)) (lf 16577896691) (lf 1080962877555081268)) (node (node (lf 61026049777679) (lf 7896107278036934131756) (lf 61026049777679) (lf 61026049777679)) (node (lf 136903762043081) (lf 8560036922513145774088) (lf 136903762043081) (lf 136903762043081)) (lf 2072701) (lf 1008918479804039244))) (node (node (node (lf 10000375941) (lf 7527046286976412385308) (lf 10000375941) (lf 10000375941)) (node (lf 2072733) (lf 1116991671688085556) (lf 2072733) (lf 2072733)) (node (lf 7852630117) (lf 118758396592166) (lf 7852630117) (lf 7852630117)) (lf 3178857)) (node (node (lf 115458788458643) (lf 9150593952646429409308) (lf 115458788458643) (lf 115458788458643)) (node (lf 128106595147913) (lf 1135012667535769664) (lf 128106595147913) (lf 128106595147913)) (lf 139104396091597) (lf 105564055535656)) (node (node (lf 8412526040113556504708) (lf 1080976068271767592) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 102762089264516544363790356) (lf 9150666042126304673878) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 136905641074869) (lf 1135007172595253302)) (node (node (lf 3288719405) (lf 9371909854331165917228) (lf 3288719405) (lf 3288719405)) (node (lf 1827019) (lf 118756383326216) (lf 1827019) (lf 1827019)) (lf 3187075) (lf 123151745400899))) (node (node (node (lf 13355835527) (lf 8264952078723155656732) (lf 13355835527) (lf 13355835527)) (node (lf 1630403) (lf 7527136373262611120182) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 127557845188696) (lf 7047274535) (lf 7047274535)) (lf 3342711)) (node (node (lf 954862087519248516) (lf 1135001672419213352) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 5167996997) (lf 918844280381472840) (lf 5167996997) (lf 5167996997)) (lf 69826438291503) (lf 864785697394393132)) (node (node (lf 26940786663433) (lf 1117015860944044072) (lf 26940786663433) (lf 26940786663433)) (node (lf 103367511432038939215151174) (lf 13154345028) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 140204444672231) (lf 1008913531800387648)) (node (node (lf 105564995961004) (lf 8855301942174068244526) (lf 105564995961004) (lf 105564995961004)) (node (lf 16980386013) (lf 6125057699778824273932) (lf 16980386013) (lf 16980386013)) (lf 3162407) (lf 1080980471888609364))) (node (node (node (lf 13624270987) (lf 8855301932278463594524) (lf 13624270987) (lf 13624270987)) (node (lf 8412670172895966150788) (lf 9298077847537477845046) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 108807751488355205487820840) (lf 107212853018652)) (node (node (lf 172041) (lf 98961281417256) (lf 172041) (lf 172041)) (node (lf 5302181903) (lf 9372062992111659581512) (lf 5302181903) (lf 5302181903)) (lf 7584211049) (lf 1116988376039227438)) (node (node (lf 59926403964941) (lf 9297969755648862617644) (lf 59926403964941) (lf 59926403964941)) (node (lf 5973401685) (lf 6124985639985762959368) (lf 5973401685) (lf 5973401685)) (lf 66528440393833) (lf 954873077803057219)) (node (node (lf 12282282134) (lf 7084369478396991160372) (lf 12282282134) (lf 12282282134)) (node (lf 1843423) (lf 8560027918612425900046) (lf 1843423) (lf 1843423)) (lf 3178821) (lf 1117015860944044099)))) (node (node (node (node (lf 1597579) (lf 900805692213231644) (lf 1597579) (lf 1597579)) (node (lf 516139) (lf 918833285265195060) (lf 516139) (lf 516139)) (node (lf 1990887) (lf 129752439291926) (lf 1990887) (lf 1990887)) (lf 3473755)) (node (node (lf 11745222791) (lf 1134992876326469660) (lf 11745222791) (lf 11745222791)) (node (lf 4899528713) (lf 9298059838636526469184) (lf 4899528713) (lf 4899528713)) (lf 68727060930605) (lf 1080949679992627228)) (node (node (lf 15033958556) (lf 1116998268757737512) (lf 15033958556) (lf 15033958556)) (node (lf 14430150867) (lf 1117010363385823310) (lf 14430150867) (lf 14430150867)) (lf 68727597867093) (lf 1135006070465912884)) (node (node (lf 91277957943850287122137102) (lf 8265060173910305767468) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 136904298930377) (lf 8560081958509419560968) (lf 136904298930377) (lf 136904298930377)) (lf 1711436586065690716) (lf 1135019267223158860))) (node (node (node (lf 13221666949) (lf 9150359765465805717532) (lf 13221666949) (lf 13221666949)) (node (lf 8523358271) (lf 8265096207105371308084) (lf 8523358271) (lf 8523358271)) (node (lf 16443580645) (lf 129754184122416) (lf 16443580645) (lf 16443580645)) (lf 3244397)) (node (node (lf 5704491029) (lf 9372080982320913285148) (lf 5704491029) (lf 5704491029)) (node (lf 128107668906121) (lf 8265105220901695832128) (lf 128107668906121) (lf 128107668906121)) (lf 130307497500845) (lf 10939383848)) (node (node (lf 127005875364007) (lf 117653516173352) (lf 127005875364007) (lf 127005875364007)) (node (lf 117112149942421) (lf 9372062999808240975958) (lf 117112149942421) (lf 117112149942421)) (lf 9150688575524852891828) (lf 900825483422752832)) (node (node (lf 35737416605737) (lf 7084360467899201519662) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510321749) (lf 130851011411976) (lf 6510321749) (lf 6510321749)) (lf 3514795) (lf 136350381572174))) (node (node (node (lf 1122313) (lf 819740899323330588) (lf 1122313) (lf 1122313)) (node (lf 97926681079912863791333380) (lf 7527172402059630149686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 129757942218856) (lf 16040927463) (lf 16040927463)) (lf 3375485)) (node (node (lf 14429642899) (lf 864786790262095912) (lf 14429642899) (lf 14429642899)) (node (lf 130305886871749) (lf 1080973869248528456) (lf 130305886871749) (lf 130305886871749)) (lf 132507192090799) (lf 94568939372588)) (node (node (lf 3288670245) (lf 1135039055815114792) (lf 3288670245) (lf 3288670245)) (node (lf 119311441748167) (lf 5460866824533992112136) (lf 119311441748167) (lf 119311441748167)) (lf 136905775440055) (lf 1116998268757762112)) (node (node (lf 3691421747) (lf 9150485876150976970798) (lf 3691421747) (lf 3691421747)) (node (lf 14832803997) (lf 6494001588452941152268) (lf 14832803997) (lf 14832803997)) (lf 3457325) (lf 1135023665269669972))) (node (node (node (lf 1946263557) (lf 7822320292945868685340) (lf 1946263557) (lf 1946263557)) (node (lf 98531217821732469624815622) (lf 1080963973643878454) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 136905372803301) (lf 810737553593761820)) (node (node (lf 1261056275651919880) (lf 1080962874132037672) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 647245) (lf 1117004865827618892) (lf 647245) (lf 647245)) (lf 7584161841) (lf 900818892459933748)) (node (node (lf 11068262641749675245580) (lf 8264961094718503436332) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8120901719) (lf 81372987424776) (lf 8120901719) (lf 8120901719)) (lf 66528306077785) (lf 1080973874818842696)) (node (node (lf 135252212498582) (lf 7379562419573154644020) (lf 135252212498582) (lf 135252212498582)) (node (lf 1843297) (lf 108861181181966) (lf 1843297) (lf 1843297)) (lf 3211591) (lf 1144037461594194016))))) (node (node (node (node (node (lf 1106053) (lf 1135043453861691459) (lf 1106053) (lf 1106053)) (node (lf 450601) (lf 8265006135112823734324) (lf 450601) (lf 450601)) (node (lf 827459) (lf 8560181044298291658772) (lf 827459) (lf 827459)) (lf 3211601)) (node (node (lf 112710479093899) (lf 7822338307344378200092) (lf 112710479093899) (lf 112710479093899)) (node (lf 1035945575462789314) (lf 9298122883533751631926) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1117020816129425608) (lf 900827138327379996)) (node (node (lf 1279072873654468628) (lf 918834384642424872) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 925775) (lf 8855401037858544992332) (lf 925775) (lf 925775)) (lf 132507124990184) (lf 107214463942708)) (node (node (lf 130304007577765) (lf 7896071249239915102252) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510288969) (lf 6493992579054663139336) (lf 6510288969) (lf 6510288969)) (lf 136905708437736) (lf 112161125417036))) (node (node (node (lf 4630618117) (lf 1080949679992406044) (lf 4630618117) (lf 4630618117)) (node (lf 1581213) (lf 9150503893848021368884) (lf 1581213) (lf 1581213)) (node (lf 1990851) (lf 8560081973902582349860) (lf 1990851) (lf 1990851)) (lf 3440993)) (node (node (lf 401423) (lf 9298113862040845713436) (lf 401423) (lf 401423)) (node (lf 5973286921) (lf 9150503900445091135552) (lf 5973286921) (lf 5973286921)) (lf 132507057873101) (lf 1134992876326379548)) (node (node (lf 1351843) (lf 1008916274136809512) (lf 1351843) (lf 1351843)) (node (lf 16309182611) (lf 1144052852273938510) (lf 16309182611) (lf 16309182611)) (lf 139104933028083) (lf 918834384642531382)) (node (node (lf 130853696299174) (lf 1116987273641574444) (lf 130853696299174) (lf 130853696299174)) (node (lf 778323) (lf 7969876220142187741192) (lf 778323) (lf 778323)) (lf 14093884496544902398014) (lf 116559171977294))) (node (node (node (lf 2617434119) (lf 7895990175650529263644) (lf 2617434119) (lf 2617434119)) (node (lf 175926223028272) (lf 9371909858729212428340) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906676901) (lf 8560262135479863541828) (lf 15906676901) (lf 15906676901)) (lf 3228021)) (node (node (lf 117108525670533) (lf 900814488306286632) (lf 117108525670533) (lf 117108525670533)) (node (lf 1044953874296242312) (lf 9150593972437638709312) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 9298240007367613317292) (lf 136352529055784)) (node (node (lf 1035927981061849222) (lf 1008922871206674472) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 134704470204565) (lf 891787497707888648) (lf 134704470204565) (lf 134704470204565)) (lf 69826975260759) (lf 107215269249088)) (node (node (lf 7583703085) (lf 7896026214343152943150) (lf 7583703085) (lf 7583703085)) (node (lf 8389369941) (lf 6493920523659648335884) (lf 8389369941) (lf 8389369941)) (lf 3424537) (lf 139648916504654))) (node (node (node (lf 109960357789828) (lf 9297978754052024352796) (lf 109960357789828) (lf 109960357789828)) (node (lf 117111478853765) (lf 8855337975369133785142) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 135256305746036) (lf 16040911047) (lf 16040911047)) (lf 3506557)) (node (node (lf 963870385950048390) (lf 1116988373152940072) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1062970472097464516) (lf 9150548940839411433544) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 140203773452463) (lf 1008900885470511148)) (node (node (lf 3288670217) (lf 8264925065921484406828) (lf 3288670217) (lf 3288670217)) (node (lf 135804116066455) (lf 8559919828922833928200) (lf 135804116066455) (lf 135804116066455)) (lf 140204310323383) (lf 1144019866924638272)) (node (node (lf 3557072917) (lf 963865983540903982) (lf 3557072917) (lf 3557072917)) (node (lf 6510338127) (lf 107761535320076) (lf 6510338127) (lf 6510338127)) (lf 3350935) (lf 1008923977362178134)))) (node (node (node (node (lf 1597573) (lf 1144052854756982908) (lf 1597573) (lf 1597573)) (node (lf 8120705077) (lf 7527172400960118521908) (lf 8120705077) (lf 8120705077)) (node (lf 106994141370981130044981282) (lf 91269531746326) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359063)) (node (node (lf 774704907278172292) (lf 9150503880653881835548) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1035945575395639430) (lf 7527172407557188288576) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040960235) (lf 107212853329948)) (node (node (lf 1237135) (lf 900825483422728232) (lf 1237135) (lf 1237135)) (node (lf 925773) (lf 8855446073854818779212) (lf 925773) (lf 925773)) (lf 132506990739632) (lf 963869282075697204)) (node (node (lf 130303739076749) (lf 9298023798844391161900) (lf 130303739076749) (lf 130303739076749)) (node (lf 136903762043093) (lf 90169080578056) (lf 136903762043093) (lf 136903762043093)) (lf 136905574121688) (lf 954875284275494988))) (node (node (node (lf 10000343173) (lf 6715389547731715719196) (lf 10000343173) (lf 10000343173)) (node (lf 2072757) (lf 963869282075787316) (lf 2072757) (lf 2072757)) (node (lf 7852597349) (lf 134151425392676) (lf 7852597349) (lf 7852597349)) (lf 3162467)) (node (node (lf 1225005487863463944) (lf 9298122869240100470812) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 110514274869385) (lf 1008911876090347584) (lf 110514274869385) (lf 110514274869385)) (lf 139104396091621) (lf 107213926793256)) (node (node (lf 1026919682631049378) (lf 954875276826345512) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933972254741) (lf 9371909876321398472788) (lf 48933972254741) (lf 48933972254741)) (lf 139104933028053) (lf 1080971125167358006)) (node (node (lf 1450033) (lf 8855401020266358947884) (lf 1450033) (lf 1450033)) (node (lf 1810643) (lf 8560181037701221892104) (lf 1810643) (lf 1810643)) (lf 17114775774) (lf 117653516173379))) (node (node (node (lf 11208302727) (lf 7527082315773431414812) (lf 11208302727) (lf 11208302727)) (node (lf 614467) (lf 9371954894725486215220) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 118760544075846) (lf 7449944167) (lf 7449944167)) (lf 3211639)) (node (node (lf 954848892909928580) (lf 1008900880973791272) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13758980235) (lf 9298276011418640646208) (lf 13758980235) (lf 13758980235)) (lf 69826438324303) (lf 139651063988264)) (node (node (lf 22542605918217) (lf 1080981565829988392) (lf 22542605918217) (lf 22542605918217)) (node (lf 9003002017000365523092) (lf 972885277557686299) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204444672243) (lf 963875879145463872)) (node (node (lf 132503030849709) (lf 864786791201767470) (lf 132503030849709) (lf 132503030849709)) (node (lf 8389369885) (lf 6493929530858903093260) (lf 8389369885) (lf 8389369885)) (lf 3473693) (lf 1008922871206674499))) (node (node (node (lf 13422895236) (lf 864776895597117468) (lf 13422895236) (lf 13422895236)) (node (lf 7822338331541218279556) (lf 918834384776822838) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15503777959) (lf 3408255)) (node (node (lf 188425) (lf 864790088797028392) (lf 188425) (lf 188425)) (node (lf 8707854107422429315212) (lf 9371954905720602493000) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1974385) (lf 1135014320024813612)) (node (node (lf 7181033515) (lf 810742496161595436) (lf 7181033515) (lf 7181033515)) (node (lf 1777753) (lf 8559928836122088685576) (lf 1777753) (lf 1777753)) (lf 9150697582724241866934) (lf 109956397858883)) (node (node (lf 1499191) (lf 9150548926545760272430) (lf 1499191) (lf 1499191)) (node (lf 8523604047) (lf 129751768203276) (lf 8523604047) (lf 8523604047)) (lf 3506497) (lf 1135024764781297750)))) (node (node (node (node (lf 1597575) (lf 810733698323644444) (lf 1597575) (lf 1597575)) (node (lf 8120705065) (lf 8265042163909842763828) (lf 8120705065) (lf 8120705065)) (node (lf 1876163) (lf 108861718052886) (lf 1876163) (lf 1876163)) (lf 3359067)) (node (node (lf 1171471) (lf 963856087936253980) (lf 1171471) (lf 1171471)) (node (lf 40136939708425) (lf 8265042170506912530496) (lf 40136939708425) (lf 40136939708425)) (lf 1941613) (lf 963856087936163868)) (node (node (lf 1843357) (lf 963875879145439272) (lf 1843357) (lf 1843357)) (node (lf 12396716473472877428808) (lf 1135023662652096590) (lf 12396716473472877428808) (lf 12396716473472877428808)) (lf 16577880275) (lf 1116991674574110772)) (node (node (lf 91276186993368266130636814) (lf 9150485875051465343020) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 123709622493385) (lf 8781397851398063046664) (lf 123709622493385) (lf 123709622493385)) (lf 14020088513050675347548) (lf 1080976073842098252))) (node (node (node (lf 11074117765) (lf 774704903049543708) (lf 11074117765) (lf 11074117765)) (node (lf 1135012671294636188) (lf 1135006070466002996) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 7852564549) (lf 127554489745446) (lf 7852564549) (lf 7852564549)) (lf 3211625)) (node (node (lf 1220629) (lf 9298167905236374257692) (lf 1220629) (lf 1220629)) (node (lf 128107668906181) (lf 1144019866924728384) (lf 128107668906181) (lf 128107668906181)) (lf 139104396091565) (lf 107215269134376)) (node (node (lf 30239724216359) (lf 1117004865827602472) (lf 30239724216359) (lf 30239724216359)) (node (lf 102762974726248130400632852) (lf 9298239994716249522262) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664330421) (lf 1135007169977540662)) (node (node (lf 3288719401) (lf 8855446056262632734764) (lf 3288719401) (lf 3288719401)) (node (lf 1728715) (lf 8781695088973470040072) (lf 1728715) (lf 1728715)) (lf 3416479) (lf 131952334995534))) (node (node (node (lf 11208417415) (lf 9297969746852769595420) (lf 11208417415) (lf 11208417415)) (node (lf 1663171) (lf 864791189248278582) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 130856380121176) (lf 7449927751) (lf 7449927751)) (lf 3449251)) (node (node (lf 1237015) (lf 1144008871808172072) (lf 1237015) (lf 1237015)) (node (lf 7315497029) (lf 7896125307828606435400) (lf 7315497029) (lf 7315497029)) (lf 69826438094895) (lf 864785690951942188)) (node (node (lf 2751782921) (lf 1135030259721961512) (lf 2751782921) (lf 2751782921)) (node (lf 103366625961301253300994070) (lf 972886377069330459) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 140204444672215) (lf 1080969474624847936)) (node (node (lf 1080969475564880044) (lf 9150449847353957941294) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15101304989) (lf 6493992581253686394892) (lf 15101304989) (lf 15101304989)) (lf 3309863) (lf 1117009266760155220))) (node (node (node (lf 111060205011083) (lf 9150449837458353291292) (lf 111060205011083) (lf 111060205011083)) (node (lf 1630279) (lf 954863182198456374) (lf 1630279) (lf 1630279)) (lf 108807456308923179341512744) (lf 774708756574732316)) (node (node (lf 5972860937) (lf 954862082686615592) (lf 5972860937) (lf 5972860937)) (node (lf 7449731087) (lf 954875276826361932) (lf 7449731087) (lf 7449731087)) (lf 7584210993) (lf 819754099167117364)) (node (node (lf 59926672416805) (lf 7379517379178834346028) (lf 59926672416805) (lf 59926672416805)) (node (lf 66526963769431) (lf 7231790284410349322248) (lf 66526963769431) (lf 66526963769431)) (lf 66528440393817) (lf 954873085252239432)) (node (node (lf 16510279846) (lf 7379517383576880857140) (lf 16510279846) (lf 16510279846)) (node (lf 17114587351) (lf 8560036925811680657422) (lf 17114587351) (lf 17114587351)) (lf 3195205) (lf 1117015865977405536)))) (node (node (node (node (lf 1335443) (lf 918820090991149084) (lf 1335443) (lf 1335443)) (node (lf 516123) (lf 7822338320538517733428) (lf 516123) (lf 516123)) (node (lf 1892547) (lf 130851950936086) (lf 1892547) (lf 1892547)) (lf 3539291)) (node (node (lf 95667109314694) (lf 1144000075715428380) (lf 95667109314694) (lf 95667109314694)) (node (lf 5973286981) (lf 9371846814931498893376) (lf 5973286981) (lf 5973286981)) (lf 62129722466349) (lf 1080971123422527516)) (node (node (lf 303139) (lf 1135012667535654952) (lf 303139) (lf 303139)) (node (lf 16309199059) (lf 1135024762163740750) (lf 16309199059) (lf 16309199059)) (lf 68727597867061) (lf 1144013272338382900)) (node (node (lf 97318524477583) (lf 8855355984270085161004) (lf 97318524477583) (lf 97318524477583)) (node (lf 1008925627905638600) (lf 8707655911099364409352) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 139104597410012) (lf 1135019264605519939))) (node (node (node (lf 13221798021) (lf 9371720694350722990108) (lf 13221798021) (lf 13221798021)) (node (lf 4228309039) (lf 8265105214304626065460) (lf 4228309039) (lf 4228309039)) (node (lf 15638241477) (lf 134152230699056) (lf 15638241477) (lf 15638241477)) (lf 3244399)) (node (node (lf 5704687637) (lf 783720896249823272) (lf 5704687637) (lf 5704687637)) (node (lf 1044953874296258756) (lf 8855401031261475225664) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 9298240007368016167084) (lf 123156241842216)) (node (node (lf 127005875298439) (lf 123151745400872) (lf 127005875298439) (lf 127005875298439)) (node (lf 134705007239381) (lf 9372081014206750490710) (lf 134705007239381) (lf 134705007239381)) (lf 9298262528114529304756) (lf 918839888039215168)) (node (node (lf 3288703017) (lf 7527082325669036064814) (lf 3288703017) (lf 3288703017)) (node (lf 6510321741) (lf 134149546344456) (lf 6510321741) (lf 6510321741)) (lf 3547567) (lf 136347495546947))) (node (node (node (lf 335881) (lf 7822239228152575868956) (lf 335881) (lf 335881)) (node (lf 97926681115943859833552900) (lf 900819986267308086) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 130857453863016) (lf 16577798375) (lf 16577798375)) (lf 3391869)) (node (node (lf 118209782145171) (lf 954858784151683112) (lf 118209782145171) (lf 118209782145171)) (node (lf 112713566560397) (lf 1117002666804363336) (lf 112713566560397) (lf 112713566560397)) (lf 140203907735783) (lf 954857689941966892)) (node (node (lf 26940786647049) (lf 1135043453861691432) (lf 26940786647049) (lf 26940786647049)) (node (lf 122610110881991) (lf 6051162634893771505672) (lf 122610110881991) (lf 122610110881991)) (lf 136905775308983) (lf 1116999922857476160)) (node (node (lf 1482805) (lf 918829986730311726) (lf 1482805) (lf 1482805)) (node (lf 16980353229) (lf 7305703363693911605260) (lf 16980353229) (lf 16980353229)) (lf 3506477) (lf 1135023662652096579))) (node (node (node (lf 3020136461) (lf 7896107269240841109532) (lf 3020136461) (lf 3020136461)) (node (lf 98531217821735768159698950) (lf 1116992771199713334) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 132506789388489) (lf 819740898585133084)) (node (node (lf 237595) (lf 1116991671687872552) (lf 237595) (lf 237595)) (node (lf 6510207049) (lf 1135019264605536332) (lf 6510207049) (lf 6510207049)) (lf 132507192107241) (lf 900818886352986164)) (node (node (lf 11068532859376786292772) (lf 7379562415175108132908) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 66526963769429) (lf 7231799291609604079624) (lf 66526963769429) (lf 66526963769429)) (lf 136905775554777) (lf 1117002666804314179)) (node (node (lf 4362526773) (lf 7527136372163099492404) (lf 4362526773) (lf 4362526773)) (node (lf 1585320401457348696) (lf 118756785979406) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3293511) (lf 1144037459110920259))))) (node (node (node (node (node (lf 1138821) (lf 1135043458626453624) (lf 1138821) (lf 1138821)) (node (lf 8120623145) (lf 8855301945472603127860) (lf 8120623145) (lf 8120623145)) (node (lf 843843) (lf 118757188632596) (lf 843843) (lf 843843)) (lf 3391829)) (node (node (lf 112711552835723) (lf 7896125283639350624284) (lf 112711552835723) (lf 112711552835723)) (node (lf 963880284776317062) (lf 8855446061760190873654) (lf 963880284776317062) (lf 963880284776317062)) (lf 1117024664621465800) (lf 918820090991370268)) (node (node (lf 1279072873654468620) (lf 963870381587218472) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 630857) (lf 9150548943038434689100) (lf 630857) (lf 630857)) (lf 1085498367919587504) (lf 954862087988478004)) (node (node (lf 11879686285) (lf 8265006130714777223212) (lf 11879686285) (lf 11879686285)) (node (lf 8120967257) (lf 7305649318299359805448) (lf 8120967257) (lf 8120967257)) (lf 136905708437720) (lf 112155421147203))) (node (node (node (lf 4630683653) (lf 1116978477548240924) (lf 4630683653) (lf 4630683653)) (node (lf 2072769) (lf 9298077846437966217268) (lf 2072769) (lf 2072769)) (node (lf 1990819) (lf 8707655926492527198244) (lf 1990819) (lf 1990819)) (lf 3490145)) (node (node (lf 106505) (lf 9371900838335818137628) (lf 106505) (lf 106505)) (node (lf 7047028745) (lf 9298077853035035983936) (lf 7047028745) (lf 7047028745)) (lf 132507057873069) (lf 1135014318951071772)) (node (node (lf 1368227) (lf 1135017065582231592) (lf 1368227) (lf 1368227)) (node (lf 8929188018558074372242) (lf 8855401042256591503444) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 136905641320661) (lf 107214598160438)) (node (node (lf 130853696299150) (lf 1135001672419491884) (lf 130853696299150) (lf 130853696299150)) (node (lf 680011) (lf 8560172030501967134728) (lf 680011) (lf 680011)) (lf 14093884496544365527102) (lf 116553870327875))) (node (node (node (lf 4765048839) (lf 9150368772665060474908) (lf 4765048839) (lf 4765048839)) (node (lf 1581233) (lf 8855446060660679245876) (lf 1581233) (lf 1581233)) (node (lf 16443547845) (lf 118760409858116) (lf 16443547845) (lf 16443547845)) (lf 3277173)) (node (node (lf 117110136348821) (lf 918828887084204072) (lf 117110136348821) (lf 117110136348821)) (node (lf 1663051) (lf 9298167925027583557696) (lf 1663051) (lf 1663051)) (lf 1957999) (lf 138549404860456)) (node (node (lf 8486322024707295297670) (lf 1117009263874179112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9003002018649834406084) (lf 972852292208517128) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 69826975162455) (lf 954868685058244672)) (node (node (lf 4362477609) (lf 8264961095818015064110) (lf 4362477609) (lf 4362477609)) (node (lf 6241820701) (lf 8559955859918876213260) (lf 6241820701) (lf 6241820701)) (lf 3375389) (lf 139646433083459))) (node (node (node (lf 109960357789828) (lf 9371765730346996776988) (lf 109960357789828) (lf 109960357789828)) (node (lf 125908377247941) (lf 9150485880549023481910) (lf 125908377247941) (lf 125908377247941)) (lf 16040911015) (lf 3539325)) (node (node (lf 1543675913) (lf 1135002771930857512) (lf 1543675913) (lf 1543675913)) (node (lf 990904631520952460) (lf 9298122893429356281928) (lf 990904631520952460) (lf 990904631520952460)) (lf 1144046262788374758) (lf 1080958479508570156)) (node (node (lf 7046832169) (lf 9371729710346070769708) (lf 7046832169) (lf 7046832169)) (node (lf 9076798002144061571270) (lf 76974940848136) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204310192311) (lf 918844280247222339)) (node (node (lf 7852171301) (lf 1135002771931119662) (lf 7852171301) (lf 7852171301)) (node (lf 8523620447) (lf 7969885229540465754124) (lf 8523620447) (lf 8523620447)) (lf 3375425) (lf 1080981565829988419)))) (node (node (node (node (lf 1138823) (lf 1144052852273938499) (lf 1138823) (lf 1138823)) (node (lf 434217) (lf 900818886755680308) (lf 434217) (lf 434217)) (node (lf 1892581) (lf 96767089967126) (lf 1892581) (lf 1892581)) (lf 3424599)) (node (node (lf 918820095354028164) (lf 9298077833243826683932) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1646665) (lf 900825483825446976) (lf 1646665) (lf 1646665)) (lf 15906726091) (lf 954852741669879836)) (node (node (lf 1826967) (lf 918839882200645672) (lf 1826967) (lf 1826967)) (node (lf 794697) (lf 963886874261880910) (lf 794697) (lf 794697)) (lf 7986913395) (lf 1008905279020490804)) (node (node (lf 1062946280693858444) (lf 7527172396562072010796) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709622509769) (lf 6494001586253917896712) (lf 123709622509769) (lf 123709622509769)) (lf 1024123) (lf 963882476215304259))) (node (node (node (lf 11074084997) (lf 7084324429206577840156) (lf 11074084997) (lf 11074084997)) (node (lf 1417373) (lf 1008905279020580916) (lf 1417373) (lf 1417373)) (node (lf 7047258181) (lf 8560081975002093977638) (lf 7047258181) (lf 7047258181)) (lf 3228003)) (node (node (lf 10134659219) (lf 9371909845535072895004) (lf 10134659219) (lf 10134659219)) (node (lf 128107668906183) (lf 1080969471202017344) (lf 128107668906183) (lf 128107668906183)) (lf 132507057823949) (lf 98966985670696)) (node (node (lf 1026915284114751620) (lf 963882476215304232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 64327135043605) (lf 8855446078252865290324) (lf 64327135043605) (lf 64327135043605)) (lf 136905641205973) (lf 1116992774085738550)) (node (node (lf 26941189365801) (lf 9150548925446248644652) (lf 26941189365801) (lf 26941189365801)) (node (lf 1810635) (lf 108860778528776) (lf 1810635) (lf 1810635)) (lf 17114710238) (lf 117660831105102))) (node (node (node (lf 13355786375) (lf 810733700068573212) (lf 13355786375) (lf 13355786375)) (node (lf 680003) (lf 9298276004821570879540) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 127556637229126) (lf 7986815079) (lf 7986815079)) (lf 3228023)) (node (node (lf 954862087519248530) (lf 1080958476085461032) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1053954476615417994) (lf 9372062987713613070400) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 69826438324271) (lf 783720896249823267)) (node (node (lf 57727112241189) (lf 1144031961552699432) (lf 57727112241189) (lf 57727112241189)) (node (lf 1761367) (lf 972885279906660420) (lf 1761367) (lf 1761367)) (lf 136905775538391) (lf 1008911880586788928)) (node (node (lf 132504104607919) (lf 7822284274044454305838) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101305045) (lf 8559964867118130970636) (lf 15101305045) (lf 15101305045)) (lf 3490077) (lf 1008922877850550356))) (node (node (node (lf 9597722763) (lf 7822284264148849655836) (lf 9597722763) (lf 9597722763)) (node (lf 8412634141899923931268) (lf 7896125297933001785398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1908841) (lf 3506559)) (node (node (lf 5972877321) (lf 900818886352863272) (lf 5972877321) (lf 5972877321)) (node (lf 1062970472097415308) (lf 9150666034429723279432) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 7584211053) (lf 1144008874291871788)) (node (node (lf 1417261) (lf 7822230229749414133804) (lf 1417261) (lf 1417261)) (node (lf 53332287348821) (lf 78074452492296) (lf 53332287348821) (lf 53332287348821)) (lf 9372058511608756486326) (lf 109964249645128)) (node (node (lf 65424633159703) (lf 9298122879135705120814) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101321431) (lf 82472901722126) (lf 15101321431) (lf 15101321431)) (lf 3522881) (lf 1135024762163740739)))) (node (node (node (node (lf 1204363) (lf 819740897712603164) (lf 1204363) (lf 1204363)) (node (lf 991297) (lf 9150485879449511854132) (lf 991297) (lf 991297)) (node (lf 1876131) (lf 118757322850326) (lf 1876131) (lf 1876131)) (lf 3391835)) (node (node (lf 5301985295) (lf 1080949679992717340) (lf 5301985295) (lf 5301985295)) (node (lf 5973286983) (lf 8855337980866691924032) (lf 5973286983) (lf 5973286983)) (lf 68726792478765) (lf 1008892084880957468)) (node (node (lf 1843393) (lf 1008911876090232872) (lf 1843393) (lf 1843393)) (node (lf 5839167571) (lf 1144030862041055310) (lf 5839167571) (lf 5839167571)) (lf 135256306770130) (lf 1116999922052169780)) (node (node (lf 91277957880799342247591950) (lf 918828887218683948) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 136904298930389) (lf 91268592222216) (lf 136904298930389) (lf 136904298930389)) (lf 1711436586065756268) (lf 1117004865827602499))) (node (node (node (lf 13221601413) (lf 7895981168451274506268) (lf 13221601413) (lf 13221601413)) (node (lf 4362592311) (lf 1144013269854961716) (lf 4362592311) (lf 4362592311)) (node (lf 6778560549) (lf 108863462883376) (lf 6778560549) (lf 6778560549)) (lf 3178861)) (node (node (lf 1946329107) (lf 9372026939125384740892) (lf 1946329107) (lf 1946329107)) (node (lf 119310502109321) (lf 7896161332227578953792) (lf 119310502109321) (lf 119310502109321)) (lf 132507057627309) (lf 109962102112296)) (node (node (lf 88859811120682653817520134) (lf 1135019264605519912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119311307530437) (lf 9372026971011221946454) (lf 119311307530437) (lf 119311307530437)) (lf 9298276040563618513108) (lf 1144014369366499382)) (node (node (lf 4362477615) (lf 9150593961442522431532) (lf 4362477615) (lf 4362477615)) (node (lf 122060556353738) (lf 127552476479496) (lf 122060556353738) (lf 122060556353738)) (lf 3449251) (lf 131948912164931))) (node (node (node (lf 13355901063) (lf 7379517370382741323804) (lf 13355901063) (lf 13355901063)) (node (lf 1728707) (lf 8265006136212335362102) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 134154915053656) (lf 7986798631) (lf 7986798631)) (lf 3187075)) (node (node (lf 5838921751) (lf 810743593928343592) (lf 5838921751) (lf 5838921751)) (node (lf 5167947789) (lf 954873077803106376) (lf 5167947789) (lf 5167947789)) (lf 110620845065368920025317422) (lf 900814494413422636)) (node (node (lf 7046766631) (lf 1144037459110920232) (lf 7046766631) (lf 7046766631)) (node (lf 103367511432038939215151126) (lf 14496235547) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204444672183) (lf 1080971125838446656)) (node (node (lf 131954281685166) (lf 900815588220796974) (lf 131954281685166) (lf 131954281685166)) (node (lf 14832804045) (lf 7969732107153134878732) (lf 14832804045) (lf 14832804045)) (lf 3326247) (lf 1117009263874179139))) (node (node (node (lf 1155085) (lf 7527172387765978988572) (lf 1155085) (lf 1155085)) (node (lf 47834058006599) (lf 963870381587415094) (lf 47834058006599) (lf 47834058006599)) (lf 136905372803303) (lf 774704902311346204)) (node (node (lf 729109) (lf 963869282075574312) (lf 729109) (lf 729109)) (node (lf 100949364644899552838074382) (lf 963882476215320652) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7584194665) (lf 864790095440904244)) (node (node (lf 59926672416781) (lf 7527091331768779194412) (lf 59926672416781) (lf 59926672416781)) (node (lf 6510288983) (lf 7305577260705321746440) (lf 6510288983) (lf 6510288983)) (lf 8121147509) (lf 963880277192015939)) (node (node (lf 16510279830) (lf 7896026217641687826484) (lf 16510279830) (lf 16510279830)) (node (lf 1827031) (lf 91268994875406) (lf 1827031) (lf 1827031)) (lf 3293509) (lf 1135030259721961539)))) (node (node (node (node (lf 1597587) (lf 85767141785628) (lf 1597587) (lf 1597587)) (node (lf 11585104751532353863706) (lf 7896125296833490157620) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1892515) (lf 6494001601647080685604) (lf 1892515) (lf 1892515)) (lf 3318163)) (node (node (lf 1006739465) (lf 7896161312436369653788) (lf 1006739465) (lf 1006739465)) (node (lf 7047028805) (lf 918839882334961728) (lf 7047028805) (lf 7047028805)) (lf 68726792233005) (lf 1116982328255512604)) (node (node (lf 319523) (lf 1144019866924613672) (lf 319523) (lf 319523)) (node (lf 14295916691) (lf 1144031961552699470) (lf 14295916691) (lf 14295916691)) (lf 66528305913909) (lf 1144013269854871604)) (node (node (lf 131403519221927) (lf 954857684640317484) (lf 131403519221927) (lf 131403519221927)) (node (lf 1117015867454570708) (lf 8781442887394336833544) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 2089087) (lf 1135019269370642508))) (node (node (node (lf 7231862348606289805445) (lf 7084333436405832597532) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8523341879) (lf 8855401024664405458996) (lf 8523341879) (lf 8523341879)) (node (lf 15638241445) (lf 7969885260326791331908) (lf 15638241445) (lf 15638241445)) (lf 3285391)) (node (node (lf 46732801187861) (lf 810742494416699432) (lf 46732801187861) (lf 46732801187861)) (node (lf 972888033719779464) (lf 9150548936441364922432) (lf 972888033719779464) (lf 972888033719779464)) (lf 8855504637150434525356) (lf 123158389325864)) (node (node (lf 819750800901554310) (lf 131948912164904) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 134704738771141) (lf 9298240000213807661152) (lf 134704738771141) (lf 134704738771141)) (lf 2023543) (lf 918839882200670272)) (node (node (lf 62125695672361) (lf 810743595673223214) (lf 62125695672361) (lf 62125695672361)) (node (lf 8389402717) (lf 135249057988616) (lf 8389402717) (lf 8389402717)) (lf 3408145) (lf 136352529055822))) (node (node (node (lf 598025) (lf 7896026204447548293148) (lf 598025) (lf 598025)) (node (lf 117111747322053) (lf 7822320307239519846454) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257863) (lf 134155988795496) (lf 15638257863) (lf 15638257863)) (lf 3416479)) (node (node (lf 12282159239) (lf 963865983540641832) (lf 12282159239) (lf 12282159239)) (node (lf 130305886871693) (lf 1135017065582280776) (lf 130305886871693) (lf 130305886871693)) (lf 132507192058031) (lf 954857684640227372)) (node (node (lf 2751766537) (lf 1144050653250650152) (lf 2751766537) (lf 2751766537)) (node (lf 135804250415303) (lf 6493884492663606050824) (lf 135804250415303) (lf 135804250415303)) (lf 140204310421719) (lf 1135012670153392192)) (node (node (lf 3557187621) (lf 7896125293534955274286) (lf 3557187621) (lf 3557187621)) (node (lf 14832738461) (lf 96766418878476) (lf 14832738461) (lf 14832738461)) (lf 3359023) (lf 1135023667417153620))) (node (node (node (lf 5167620109) (lf 8265042150715703230492) (lf 5167620109) (lf 5167620109)) (node (lf 127008023060679) (lf 1144014369366589494) (lf 127008023060679) (lf 127008023060679)) (lf 136905372803273) (lf 864780749122306076)) (node (node (lf 1286173) (lf 1135006070465789992) (lf 1286173) (lf 1286173)) (node (lf 647241) (lf 1144026463994495052) (lf 647241) (lf 647241)) (lf 132507192107185) (lf 900827139937992756)) (node (node (lf 11068532859376786292748) (lf 7527136367765052981292) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6510288981) (lf 8559964864919107715080) (lf 6510288981) (lf 6510288981)) (lf 136905775456473) (lf 1135017065582231619)) (node (node (lf 450613) (lf 864790089736650804) (lf 450613) (lf 450613)) (node (lf 15101321433) (lf 82473304375316) (lf 15101321433) (lf 15101321433)) (lf 3359055) (lf 1117024659922944112))))))
set_option maxRecDepth 524288 in
private def p19105 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfc42d64d1980a63462323c43f1999187e12d861f0c8d0d76225835c8263112c01e813086bb00f4138435b86ba0d6c1db4d458212337a6a1c43704b5350616584929a7f117c2414c8b84b6322c23a4d3d805e01a269dc43f025d04c60988229025d332e225812e8caf060c0974289809e0a2231ac02f025518ce017806285df068404e42e985d20ebc17740258cae0092228c4510c6a18cc2fa85f919960bec13c4d3987fa16c43114d3788d6050a1a2c34504e534d66448ccc9a67116c21c84fd090134c61f984029a5f0fcc696c3d1080534ae1e9859c9a53119464e4d1d8bc6171a32ac3cf0691030e1e882e48167030c0594025804a195265ec031087a09ba640c031009e019263cc349076a0b9a610c04f050d19ae1fc811080eb0b3403a46579916195a32fc45104f1195e21784748cab0b5c66545138b1a144c2c546418c8230940a88c208c83055c0b38c1e8c6311b4145462f88c61952314c0331a39034e2c780d28c4f0fac65e410581fa0412083c0fd020d040607e8100820703f4081425d849209722d1c5910b4516962c885a48b4316442d0461d8b1e31e22f8c58f190116662c7859884fb092c13e459b8b1e166a2d3c5910b4d17462f885d08c3718a431345c18c8217022d8c65f0b61087e32f821e8bc719ac2f140038cae000a206c6310819185e317840c875318741d446158c360ea22f1c615075116c630b83a8843f178c10f40038b62000a693c465050934960258d0a99f3011c67c4ce784a6339a099c1250265191e02386469977094465d4caf84a232ba65bc251196d050e09381428283049c0a042cf84aa0b3a098c125026104b6092812c825f0494097413f824e04fa136c25104d909ce12882728517094c145432784ae0c9a095c125025509be128826e84d70944135465188d219422fec0510bf9326602c8c98995b09446564d238a2615ba690c04d024e06740a14d1f809e32a268ec1091a37032c00b808c9a3311946544d17809a018a680c4431a01345611481d899ef012c0314cef80c6001c04e4ce581ca0024031465584a2144c67784e30add181e2348ce48687197c303433b86860cea0f8c22b0235051e02a812703e2051a30cc3cf0805183e1d4860f0caa186264dc0531939196602c8c9a8ca3094c02b8365051518e632c86388c7b194431e4c93887a0d0467b45e18cd6178410f428984a6117c15982888bcb049c64945d78a9617942eb4d138aba07e2138c25104e1344601680629a1f10442744d0d876a0ecc1b34d0b8056018a684c43b0909341e01580649a03094401b8d009a0b122c25045fd833a32d22eac5d50bf9340e00b800901193406171826e8ca7153421545e58bca194a0a2c1270289192e2a586430cae192a67fc45f055610f42424cfd891a13a267dc4fd08b613a267bc25119ed04de08f845703de04da67bc03b19ed33e608f8459026d33de15a827099eb001400a8447067e09c230fc5f50bf5175630f85d499e70ecc1724ccf84a60ab46674ca380b2328a678c31b06d533be2898447085533b6019810919ad33ae21d8581090933a62d684ea850b094c1424ce780a60a22649c059192533961af828499c7049401a812a898b08641098a08815f02bc06544c1898a104426046638b1e0f2404080d3093e05fc33185db8c82176a670c16b033104ce225813286770cec1db4cdf80de023266ec0811111336e24684c2828f11ac0a34cd984a20f3c1e8827299af01bc0474cd5863a145a323c45904f3092c13c427b8496011c13d463f8c7e191a669c12708ce10aa2e9c5d30c65180e2fc860295b70c0c56d4cd186621984304c6550c11333e0188270999b116c240465d8412085c52845b58cba16d431183fc84b7092412d45f98cae17e22cbc58f0b2d332e124842f053e096a049c3f90b5d024604880070125332606783fc998f0f5c12f82e6998b0fd42b385ac998711fc2864cc18a9a16b265fc239048932f62c885410b41034e24f859a819f091431386290bd901b6067800901a501ae036800500d532ee01d826c851b015c1464cb98cd218822e2c6550b890a36129836508d20a3265bc43d04d532d60938461028532ce299858899630c6c1db4caf88860b841394cad889600f413745f78c3e17da655c45f19510a1e12982869953094c1444ca788ca11b40d24ca384a6328a2cac58f0b29329624684e6994711b41444ca181fe046a062c0c50182008264fc3d706913276129828c9937094c236828c9933049c23681468bff19ac2ff463b8ca218ea64bc5130a6d32561e882e68beb19642fa4c9388da0512648c6210c1b19ac30646018b92188a2dcc5b90c01176632f85d8991f31c431146118c5218422dbc5b70c1d32361ee82ec991717d432c86348913123425e4487890e103c2444c89881e10442734c878b761992637c591099231ba642c2cd076d17be2c785ee9907163c1e68c818a3a166263fc5e90b93197c2e44c7d84aa095c1db4c7b862e0d5a63cc3cd0936166a63bc0fd079a041263acc710bd117be1e685988ba7195c2e945bd8b7a17ba316c59107da169a2d9c5b30c5a10322efc66b0bbd31ce18d834a98e3197c32e46698cd619a2637c23b07da169c1228c6d8cd219ac2f345cf847203f40d8824500fa17b408385bb8b76173a635c5c90cbe16fa634c0fd07820412633c2cb05c9) (ReplayFast.packedGroup 6 0x6f40e489b4916726dc03e88b299630f5c6584e6f9a1600ac007808c9b13362449e4cdd80fa3372308c61106a50c8e19183b69cbf08ac72f4e6d8a3216326ddc47f1b753826704817e9cd7090c08d4e6984760912733c38d18e5268e26489a29ccb01240314e6387ee0442730c47f0b19397e110811a98eb31d41224d898482025c6c44e5d87ae0b9272dc5cb0b8a03ea6a9c0bb1aa539661fb80e3022119be2dd866e9caf382c6e94e559c1205ea729c161185d38e62e88e389ca301f46354e4f937201f445a4e4d82d6176c0bd4e4b9c9606cc0da88cc9c9723840de89649c8f0fe463e4d6388d61612612ce47184a358c5cd4e479c8e05640b18c1e9b9b0f1c6e64def8466046a4e8cdef122e06d44e84e49974230c40a68c289c8f2e140a78b8e9c8b02ec1d34e43883a108c2734e41801e04fa71fc3210a9e14a428b4deb809637aa718c0771c6138f65d08c0101ce303a70cc3cd1c3138ee0758b7a9c73199c2ca409f813e2e8271bc46b00a2050a2d5c481199a11742d54d5398ee17446a94c6b9ada31ac0564e359c66055c0aa8bb69c672e5c0af8c229c6316ec6b64cef809233ba717cc1701da2eca716c04b00920442672c04b19c9168e26385a29c57084c35e4e2980d62e8263dc37318f5389e2ae80e303ed0b661e482d90b353896002813e9c47017402f89249c43084c1008908813f2f7c04f8bf8830b024c26c81849c3f31fc6df4e1d82d6375a6acc3ed1ab1384e2e481c11c25386e27089569c33166c6438d6c9c2f0eac6b74507898e141a70ac9b51ba622c2709c5e90489379628c8de49c230f3470581049bab026c6ea4e0f94ae081448b4e0d9a4a0442705cc870bdd38262ed85cc9c0f12dc2824e05812a19aa65fc1d31985015602a8142832b08e465f816b032a179a6bdc16b1af6374a701c53703d531fe63f82449bcf0f5c6f34e0184be0ba26f2c4950b2d0b2618b82c89a1f103c6874dd581320082331cde5161a198c4da4daf87ae097c6ea83469af735ec2e34565879a36bc6e945618aca15826ffcded000a00c464e82c29bfb071c0e088cc9a7700d469d414580a205126fdc1c10cc537e627f80929bef11fc2854df584a2094c15e4df38826103c2b64df185860af40188cf69bdf071c0db88e09bdb0b1415e804f193937ae024866a9bd302845ef4de784be0b926f2c1cb038226d26c2cdc11b0a024a6f1c3f90b513786291863f08191396272842a9bbf06dc65f4ddd9bba28122b0c5610855377610b8a489bb7025c5174dd98aae3702331c0d30cc6199c10d85bd0489195e01a86569baf025c0cc4dd5876a0b926c1c4991b05374e1e68d928c3b18741e68c871b25370e2158d71027607d26b8c5510ab610aa30fc4db09be10aa228c3110c3d0e8e148845085a70e8c1694025853e0092265c241099535461f18dc2852b010c14a4d43847e3542665c0291a8532f61e28d708c0f094c3034345888e0d1201ec03d199518c615c8cbc879701643184133807a04ca041c3cb010537461e083870c030ff43008da29b9f0f146e6c0bb020935461f58d509b9715442ad8da89b930f1c6c94dbf879636fa6e3c3e707f937161f183c107f91386270809299730ff465c85a49b870dbc63d4dc187f216b2164c2c907860ea26aec1a5034e01bc6ae4d6d879a041a19dc03b067635b26dfc07f020d194e2a98652830b0fe404985ad09ba194a017c02f03090b8616d82e1076d0d1601d83449b7b23940db891a9b770e4c2c5425b8bea096a6dcc005195136de12f82c484b710bc12d412f806a04ba2b3c03d0309063627f818c833f159c0fd418d88ce067c67e412f888a06340974db58a0610e425f4d3f8a0610e469f4d8588c613a20c2c1851b0936ce01680cc852b0a5413c453b867e14ea6d8c3cd0b3536be2e886670b3533ee2468cfa8987149428b44218842130a057c03b015d36b62468cd29b571064261498f906201fc4c740838106041a6d4c4a5095e10aa6d3c3f70aba038c1b54da589220eda6d1c3c11aad036e06d80e10041368618d838b0691367e128825505c9367625684a30855150e1f3854319720ff26cdc41b081e14ea6ccc2c5057e117c64e4d978782364a2a1c23f0a8536561e08d930c020ff213fc47904fe0af26c9c07d020d0e9e18b837306690b4e1d382d3066536462aa83f50b59363e25982e49b1b13842d74d8b8a7e07d26c4c4d50331361e63685a4832b177c0ca4d7780a204fa328c6510c6207d2238cd770cc106fe23881bf18713616222812e9b070f242cd4d8180aa04fa6bfcc29187635f6222812c8bbb155c2d641038bba16ec0814d7b8bbe06622a1c3e70a85034e1e480d29af30b1c12c82e49aef182419a4139827207ca6bac4b1094e10aa6b0c3eb1ac135ce11d85a489930fb42644d538cce354a6b8c5210b31132e26585a69adf0ecc1754d6d888609c26b5cc750b3535a61da82ea9acf111c1374d658cd2169a6b1c14d185d182e2e8860a899313242d34d618a8216926afc31b06d1357602880209ab7146c28e8a109ab313542d34d57817204126aac3c50a3616626a9c51b0bdd0ce619c83b69aa315242d245438a8616920edc1db0bc13226644845b09051846308866e9a3f11a468f4449889204b201cc0390255353e21f812c9a9b015c1434d4b8a76352611685368c3f0c14186861e9a8f)) (q (ReplayFast.packedGroup 6 0x17962ae85e49b1300447414d7f87a233cc2014c73879e0e246394d6b8c4617246388d6d1b6201dc75141c3838609122bbcdc715ca188c63885770b3135966b582449abb12cc10f44a9843e37042548e1a9ab3090c4a84d3d88be0a121bac3e306ea0ff2238ccbd0a4211c268dc0511969338e1208ae499bb09046ac4651834a357202bc0570ca1099613280b3004130be1f38c2f07f9272611d8239046e272265ccba5053e2ec2641c0170199111e2e48dce84e7111c13940d3990e034a63fc0a5013d2d6605580a916b131d6007800501192ab6556834c987b103c1454c2f9aca18825eec3e71ae5259e0db81c112cd02c605880cc958f0b041288261085502ce18f80b292af2b1c4ab4b9b877e0eec3ef4b93995a09ac65d844703d52d2621e8270967f08ec4504b2f87820ef41dd888496531aac0e086b295cb0f9c65c4ac782ce05940a88b928843104c2104ac387be0b92556ccad03d526de2078daa936b0efc1e083bd111d0cf61c38377070a2b9219cc33d0671268e1df83c1077622920cac1b10329261e221826a92c3013c69e495792ae30bc0b48b8e92af05540ab8b9a92a30fec08d48b380fe20ba2cbc597116522f61df83bd154d22ce45981b50366230a459c961037a236a458c41b081e14da450cc750b31198e1bb838706fe2ca22cbc1c1036e071c45e448987c60d4a224c5271d110bb663f8082843f0f6468d41e9807a35f467182e8831f17246388d6d1b6201dc0c741e3887212220efc3db069105f66ec8d9101c900e60be8e5f0072376c6ee4039807205f472f8dd903be0c1455641df950e2b0c0fe8a4682fb044c0be402b8056335a0dfc007190505f656380391bb23a340ef417387b20d1a0b8c4410a7900e601c89571cbe083c5264039807208c472f8171148e23e40e48d890226397c0b88a4711f207246c48e5f17ba23e20b8c039045e3aba099c0b9114104b61fb8cf08073397c4db8987048636244c3812d007208cc72f824303b200e409989b7047609142f3866903be268c0948c291d52353c0df88b2826726dc4da81711d5201f411988b0807326dc11d82450bd231c42f38669048607642c88e5f00723852096c987025a08cc099417192a204a44da4133936e08ec12285e918e2179c334824303b2164472f80398266268c5a4817112aa04a46148d7f1d52112401c8173187a30040f1821e82e331c45a4849b1afe165c0f4817d180205c40848bde8267090c0ec89b71cbe25444da8b3f0252198c65e8c29165e11246be8ce3026600e4176412d930e26dc11d82450bce19a412181d91cbe077c70a89a3025230a4754812d0972337270ac243136e07640ef823b048a17a42e485e70cd2397c70a89a3025235fc754849b1c9d385670a8b3e930f261c7474ac783be397c74e4987936e397c7578113122e07645618987025235fc24d8233158d3abe10781de9d5b14fc2c14e9f817a0e9a0bec5d9043e07840be4e979d2e31da725c0170022027211ec5551c95063e24a818e83b708f40ed4325864a145a691c58b1a46163274dc017011d3a660db8e1e921331dc2f780b51211228605e88a09d233a546438cbc83bf046c11181de9cf302740884e4b871a33c2711c4b30b39386e32984b987ba12e26edc20b04222b120efc1df023536265028e91148d077e11381de897312e4295859c9a3714b42ce4c83800a0272484c5191ccd1afe0198d1a8c5306840ea42e399063a620efc90912aa208c1e688cd1b2617242f485c70bbe397c47c81df035a0b8c73c81cf11c205ac3148d8912ad18a66ec821112a50b8e0d681d3122e07647348e1a83bf24244aa8823079a23346c985cd0bb6171c03e858f1cbe03f40ef8e7910460f344668d930ba2199c72f88f91d362334411893d05f624c409c807d0d7e1af472f8e2705c618a423f8cc3092a372c71c8b618a321612314c94b127a01ac4928e23050e09dc5b042e391f2208c05c86291cde376c23f8cc305c6142c16084df1939376e4a5893d124a388c143827716ed077e46688f911c2392c0b5817b0422077c4a985e11bb209044ab4bdd9bb62f740e7820f1d1d2f7672f8e9f1212376c111820f1cbe214c4b881bd00fa017463580951cb204e40d18a2f02760bcc64e8bdd1cde2e62755c52719a93aa65ef8ce318513a9e24a8cc29d4b1254286419b837a39420cbc19b0436065a751c49505d13a8664f83b5198d376e72f8ddb1d3f083c5254ddb9cbe376c1078852990717443338c829bb7088c725820f1cbe27044b8805d1bb6394274ec20f0432292274dcc8312a53a661e68d56828b11840a24e9783d217ba74ac3c7017e0412749c02d0195360e6df8c871b0524267468e5f12113a466378a2e9d1f397c5238305145d3a3672f8205041e27e2484c8f903fe2422745c0090022018a744c52f085538e61e68e391ad93a1e12b8251068d268e4d189b49d0b08ec26444e589c61392741c00501993a0600d800d01190bb61eb82ed076a0d32556ca7904022ab2665c28f199539e673c89509cff055c5cb4e7d85ea02b273dc3ed05ea169a73cc61d104530de1798c369cef0e2c18d8c9f84be327a09cc0df0271388673b89869c1f38847074e77837a245a6b1c4771ac5069609381a49ceb0c6c1c58e7387ae097c1a34e7181be03640104035806600d40f549b7936e23340e28950936f) (q (ReplayFast.packedGroup 6 0x5945c4434d9bb6056c5ce425582d205845c642518c82056c0a58e52803f11fc2c5400d897e11d408b853504aa094421282e705d2331c20a83b907be0f7424a800d069a1f7c00f83fd0c461724638859b1b9a1a9a20ac25504a20b9c20a82e8869b0f9c1a644bf897e045c1878534897f045c37f853488eb045c34c8534884b044c74044238b6a166a20ec3c5062e02f4238401b80360cae29a832b0f7d0b4e18b80bb05a6178a00dc01b0d310df61cc8e88869b0f943e442fd82ea2f62149c3e70b41094e02f8ba905262eba00dc41d04aa0944305801b1586094a16ac5a718da39a2129cc7d05aa0d3200fc36d06fa3a2400f401b883a182c24a801b1d6231f200dc41d00360d34089800d0cb619a412983030f91094e26383e70b4e08ec388401b883a13f425b860b05aa107400688110dda0f9c07f825304a2006c3c082bd06da365200dc2fd0035107620e8535084a390a20ece430b761072149c293176d1056211841508ea12fa2ddc4011c8d12f60bb8106883b1efc20e853488eb0f7425e442987b63a1a184c00d1c8e10a41ee8308885300342148113088e0b542dd4447888e1a72214c3131bb200343ab82010e591096006841d86261ee212bc313061e1dea00ac57f1b81003600a800d046600343a2800d04ae0c2c3cc879f1c8e0f6c3c6837d1aaa199430d8788873f0ee43fa8688801b3564006401f8d460b54403401b8d1a0b543e14015803e005400d83f909c205f473c4257877e0ef43cf400d8d321ea438882570852108c20e8253002a00342128303061e1dbc23f8063158d095e0ee8257198a07fc3934257844e0fec0898415084a14e400f8015001a09440658257073e0cbc23a80631b310d36181868c84af094412b83d706991ea638882210e091c9e18187268e0b0c0c382474587be391a388c3030e891a661858eb68d130f041de86888c170f743fa43359d2a182c19a45358e2214d43d481130d311fe629f81f68f531ea411387f88f53164c3d44753978a2f0c0f381750b2914d6105875283bf094412b81de87b3094412b853507b20d323c4c3fd07ca1e2263ec3030f851f7e3ef82d50d252fae11d8ae48f730c0c3dc4be58c4631c465e47bf9ad61efa3fac25504a2363a3f5c3d31a611f961e987cf87e2100a3dfc32f1a620f4c1ea878105aa1a123d7c3ef06d11ea616a87f88f270f4c1f7840282e714b4128825702e516ee1898800888f0c04346432f84a6094469d432b87fe100463e42d585aa094c19582a105220cbc5d7432b84a6094462182d5051e094414d832b17510cbe147832a81a7034c041432b802a003403242f9888e188a16ac32b079a35ac16a82f90f5216ec1978eb517d50cbe1e68d6b05f21ea42dd832f0f251ea61b6839307360e643f287a90f9d16ee17c832f0b762f943e745bb9ad60be419787af072a1efc33285bb1b7d1efe1e685f10e211ebe3fa83950fb10cbe6b582f9065e0db41e68d530fd61ea618b87799b9a02ec1c5c5cb0c120cca197c38f07161fd46a987ce85f335ac1b683cd065e0b4417c82d90c461ebc1c9838b0ef2354c3d4432f9ad60db41e68eb90c46367c3d783930f7d0b561958d6b05aa0cbc5f58793079a367c3118eb998e236c412885c91ada01dc24a82e91d6f0c0c3c44d9f86da0ff43d783e507161ea25f5cd6b072a2fac3c647938f9e1e4c1eb8d9e865f0b541958d6b06da0f34748832f0c463ad43df83930f5e1c423dfceb51ad60db41e68d530fea0ff41f287be8f5f1ebc1fe4eb59ad60e6c5f58d530f312f9600680ff00362fac04782510f1a01fc16a8be49ad7094412982bf002a003403147119cbe1c423d7c3e507c61eba3cac37f070e1f6216cc5c918e20b646b643098f2a1e2418487b88f2b0be418087948ef31e6417c87be8ed3094412982bd070e1f6423f87d306021ea237fc3030edd0cae19587791ad60f3475a86230ede0f9417c83fd0ed21bfc3bac37f0ee93ad612885c918e235b46d8807705b21254174876885ab0b5c16a8e18865f17246388c77065e17ba195c32b17d61da270ac519016a38425f5c3d11b3d0cae6b580ff001a094400d82d100fe36fc04785d10cce17bc28c8e150eea2f941958bea9c2b094412b8e149ad703fc006801b06da35ac3b4808f00fe36fc2e886671b62094416a8be49ad735ac6cf83d10ef20f943b74d6b879a09446cf83d10ef235ac1fe4d9f84aa09446cf82e7092a397603b8e1886570cac1968e108dff0954128825707ae0d1c72e82e70a32125403b8e3888eb1e043ba86851d221bfa12ec32f04b910c621884749d67126c758c3bf0b35359e1a48d6706952416487820112093abe15c806a9d530e542014ea386062bea337c66f19b93a762778d049d1f013c3194e8d87320e544a9493192620c0c4954e8988fe37d2235c46b0ad53a0e32e8a6704022a621b0c3611a9915de11d83bf0aed393e25b85089c6738cc5d980f716f538ce07c80f3180d377671981551bb934ee69d8c43053a31326c3c1e503ce3022078c0f1170134ee14b8291188d183e0a58c308307060c69d43598c1e0d6213dc45904f5249e109892694c329842ae855715d12986530855514d5281e11d83eb1b0e39a247dca07042623ea70dc5c918ed38561e783469bbb052c5c643af876a0ebc1a343b18762100a6edc16502be309a6d5c3d7068d) (ReplayFast.packedGroup 6 0xd1e28c85e9068e07aa10ac2130d95080e20f84270ad6080c093867b03f1080e10182010e5d080e10182150d611a8e1f88d2c8d3f0fc46c64671842619c21bacc8f06e91a761df85988d332ecc60b80e7180d067e09380e3033d0f761ee8e228d1f0fbc1c484028cf30efc1fe4675816a31ca307c3030f8914e603e8100884b0dfc24742fd870e1eea0fec3bf11410346068868f0e0d079e0fe8755038a1b4a0bbc6a30dea082c3904175824e04943078c2880d3089c0ba817700d2079c373422589de169a0f3c22103ce1ba403286e506021b6a0f3c6eb0442105c21385710d3a14e40f34069844a08843758417084e01a429c869f03cd01a623f8068844b049c092867883cf088436882250cea04947088c2d016a361a034c00b002601a20bbc22503ce1094092817705fa2f7c0bbc12502f205dc614442580160064046417583ce08840ba86ab041e1b420bac225001600642128699011a05d234cc127024a05e40bb869882eb049c092868d02ea05445e9468d824e04945ed8b5f029a2f52212c2250442002c00c86710d8e0f340468d930d1a17443338671079a1abc005801d024a032c21246938d26200c38c851f0fb51a4e34987070a361c52362c29f19151a665c28155183d1a4e28e85210fa9079e1128221001600740928019011a079c34980cb0d321a3433886af0d8e1aac6b683cd0172174433387528d33007400580cb024e04940de869900ba2dc40a48b7283cf08940058019011a088409381250d261b145ea8bdb029619c435786c703ce38e2362c127024a1a340538b8502962e3a349c00b0026018a347c0b90d1d19ee0938013003a07d407241fd8382072c3734065822e01940fe86c90dad063e64f8109198d019608a80650d26063c0fec1fd04161d1c1cb83a7879e34c2177c0130032138404e418f803a004c00c867b0dee1c2c1d380e50dea035c0c7871d0cd6024c177809d09c21c4c0e58c0e831f08dc1e681250a92180c0c786d0874f0f3409381251bb21c7411d86030da2362c0c7c3eb140e35cc0d6818f0cd907f603281270d8a04541d381fd1bb21b24105867b0e161c746e683eb0b8e19a46c58d7283fb01943628115074e07f436685210daf1a8c37a46cd80ca1b1408a83a704161c620fec6cd0e3207f439946cd8416384433d43a786521bdc33f875f0d4e0f1c29085cb0c120e9c3a586c90d461c82364c12701c6344a362c11501a11ade1e783970805034605d80bd0cf501963f5839b0016004c03286c5083e0e441458397082e09c400e80d10d6e1bec36480bb046619ea35bc39b0016004c032841f07220a2c1cb841704e2049405e86c90d9a2dc411886d702521ada366c39b07220e5c20b800b04e2004c20f828b00ca02f4364805d0d6d1b26364829b0542300a364cb7705222dd2362c7eb072e007400580d10736004c383877100ca017c08a868f0d6a02e45ad807d04621b7235ac00b003208c404646ad87a634b42598d6e8d4f19fc74a8746847b0fd411e46a383fe080437b469f8dd21a76368851d0dd51a6636880b90ce91a4e38c820b0ebd1a36355807d0ce11a2610b869f00fa1ba2342c45f1935027e04f8c7f16b106960d381a50c1519e612886aa811f003c002808e86930f3c12f8c95072a0ed41a446738b92373232fca7b022a0c0c543465381e603b45ff465186ee0ff22b1c3e3091d157e2b1855f07b119061bb8dc48c0701f470981068b530f9c1dd85b519790d2e2e48c7112110d1e05a8e1a815f0d2c0578346866b0fd42d440bf878e02fc19a444785320c54301865e8833106420d840f088d155e2ab8d468953014c14340c78736031a247c3bb07f901c62478071059d003600684a884cb00341324449801a112230fc00d1ce1139600684e48c1700346ea4185801a06122b0c00d0ac116ee00686508b1300343294533801a372a265c00d1b5911c60068d74888f00346e14431801a187a215c00d1ae1036e00680da885300346ce4423801a36a2062c00d018910560068cd287b300342154021801a00821d1cca908320b3a1cfc459008e11441d1843086fb0efc1f38422865f00cc6a2432b878a11c2184c03104d9095e69b81f7027d077e1f28dd082e70c6c1c48346819f033c108820b1235033e476821711f9006e0e08244801b0cac305801b06da0cbc0068685070e1a8c6fa847f088d003600d836d001a10a406740c788fe1622006c01b06da00340b98795018e077a0b9c01b0a66033e2dd8414801b003410587048037006c2b882190995006e00d800d801a1c4200dc0cf02e6006c40541738612084c36640cf87b208ec1f380cf0c82070425f8cc907760c4c187837d073e1f4c0b98256873f08cc1cf437d90022e6c1be87808c8319cc32086ec8ce7182c11986788c8312fc0e386ac819f033c0e3822f0c1619ca067c3d90476182c32080cf1b8e0eec18782330d2605cc3424641897e084c36444bf84760f9c1df8cc887b3190440383d90fb20eec11d83e7097d190611d83e7077e12fe66481c70d890f6630586a307b212fa305c3fb001a32822ddc37f06da1da21ecc0c707b1168626a8c2e8a6b0fc42d44173873205ca265c00d0d6a085c36244bf801a12fc3ae820b0e2d12fe006821704221be200dc01b012511d61f384ca801b088c006442581721d4a20ac36d065e1dd21a6c34d184e)))) (q (q (ReplayFast.packedGroup 6 0xd2428384e50b620fbc2c48403075a369c2f2458987de16222d8c1150d2a182c35483eb06920dcc2c78249049e092c1268c4d188e2d5c15685b1176617a40558e688c170d241f8855708060f542f2c2010cf916261ea84028ac30dcc1c5441787d21e9a1d7c25f082e14646d783af092a3974663453788620d22299c2170fad14b61a482170891141e1e683c509cb04543484449822a1a82218c213042e1b0a1a4c34907e2045c08a868108621f943b084490c321d22238c5190b3612546d7444987160e0c1b9875b1b221d321c5c3cd0492093c05d838b1b9d10c608b81150d020924127836d072a1d24215c3c70ef10d2608b84310ec21d943a1842b07da0d2417d873e86930f34127824d0b1e03f42f185c705a20f346b6810500ee02d405d83488863045c3a181170eca16441f683f3049e0934118867b0daa04543a48681078e372407e8d1c88570454340442998ea3662211c2fb0f810d263a483490e7d107e124824f0a360f146688d548663146c1e283308833085c4ae4155976e055461a441787ae38442f780b50cca38c463c43a588fe0b12195c37f197a0cac33283a50c3610921edc0331d360332112c5e70cd208ec1f38225033d0f663348e8486970d2c05c80bd10f50d2e42580bb1421002e00583da868f002c29642fd801614da177c00b08310036005800c84cb002c13242ed80162b1a10ac00b08910796005861e8377002c27241858016182a0bcc00b030905de005856082eb002c2c44165801614ca0aec00b08e1054e00584308297002c21540db8016036a09bc00b085104d60058422818b002c0624127801618ba068c00b07b100860058020808b011409b4069892a141a033cde7076a327a032c15d172d00760a98b8c8017059400e800b02e901861f78c9c803b007403086b30c1e179435e40618016088c0344019829630d2009cb6702f22ee2005c01901a2019c0308065039a00740d6800b0026183c0318127003a183c1818e2a824f1b6c3e287b11bf612fc3c2836d070a0bf41bf876b0f4a11fc6db412587de0e44696401980c201940e781cd0da61acc00580130032049433f808d00fa018c02e8b66824b018403281cf03ca018403281cf068d034603084e100c9019e0308065039e007410a875e80cb06ec01c8065003a091c03340658072091c0328127001604946ee8cf703e608a40bb40678c1e1aca032c01d048e0454068867f0da61d5430e875e80c3091c0eb80610ce2074409386890de21acc0328721026a0bbc1768bf680cb19c40e8868900c208bc33f82290dee00743af811b0aae0b8c3ac40618ce2074400e80610ec608bc068841680c319c40e886890de208bc0e8801d0ebe018433f83cd0e7a36fc2e8866706161d3c11480650dee17c43ac406183a200743af867f079a1acc20f800b0026049425b868d0cda17246388d6d00ee08a437b86a70be23a5c1eb8e010eb20d2c033873919521d043a5806104ee2e1a346ccdd0e811a2600e860f0ce2074408d822f0ce119ee1e78ea88ce3002c00980190ce219ec12386d30de21d3c08a867f011a01f404e8741012e2f0233dc247068e19c612181d28c1f045406845e586061aea2c1c499079208ec6b2456b86360e241b5455f86360e3467885e506d10f6e1ed80c51ccd1236285848d0a1914ee2a881f68a5b14b410f84ad0946160c23b8cd507b10396004800501c905f60be8da284bb009c12e42df879e1a3a0f1c4fd03c505ce1e7817280e30b7c038453787ea157c2d644278606250a0f2c1150e9d05960f28223084e049c0058013024a1acc0a8815b02ca018c5c1442783ca08c421380ff0486034408d4427845e19c20f2c1ad00d2079220bc60f0ff50076113801c868f0c0c3a042ed812e1d0200ec01d1bdd079659481c7037a1b4a0eac3d30805007608a8117003a07543aa83050e81075608b801d0d6a08b40ea873d05f61d020eac1d507a6105c21384b30d5a0ba429d859c803b1ad40ea8231045a007400580cb024a1a2410b8bd91792079438a41d5845a01920ddc31306061ed20cfc3bf1ac905f62e486230c810346005801d02fa067c1c480cd037603441c883890d26105c2138537181106ee0be819f07120e440dd419f833e085c10986c08377105c005801d084e04940668e02833f05f4338806504520754375819f03760bb43cd83ef1a5906ee37581bb0d8d075603281dd068e084c0ea43478ce205f4032822901a601941f781251b220d1c2b581bb1a5a1ae21a3cd2d068d19d61f68d72833f08ec11b880d033e1cca314c5190ce90d1e3d080d30ddd080e1e68245068e22820f3c3c70c05075635782290d5505f6101867103aa05f41e6820b042e1c5411486e903ce18743ff41e78d3e024c37987bb098e08e40b581b11b26171c2ef8dd682fb080c0be83f10bba004c00e82ef01ca19aa0bec20304860194114809307e2177433881d50016004c00e8019011a079c0be866b0c521b2403182370cf61ac403e868c8d93090c0f3800b079a004c03186030cf7049c0928e490d5507560ea80650e32083440141d58452075410b880283ab080c3f68013003a155c072873303aa035c37586710016006404681c100fa2f320eac243012619ac0d082ef03a9080e101821584261b1a101c2150476080c03282290ce20f3410986030d5515ae1e68b3f1cd2) (ReplayFast.packedGroup 6 0x40410e87f7044e328400542f784723a6210ec101043a1fcc6c887e301263704263853f0f66002c1e6858f01fa093c125824d07d2185419885b901aa381417b433180160f342c780fd049e092c1268358843b040410e851d091d08760058e0b0202002c1e680db9aae123a005c10100160e02044c3f701b60442005c00b0779021604280890041070e1bf83870fad063e1bf83770fc236443e540e78f7a0ddc6c887ac8017039c00583770385039e005836d070a0dfc1c3854106060c6c1a487bd0eda0c2c3c3852d04be063c293852f04fe147a005c0e70862002c1ce84890226155429983bf049e0f9c1fe862306860cc412685911a720df410e8ae5185e102c20384bf0402152c326864f0c7218f427883bf07fa18ac2de8407080a10246ef835509ae0bec25045558aaa15843a44555877e15541f383fd0c4631c42cc85190ac20c2c39f8e75061e1cea2b0c3bf049e09342c883e71a720ff43118c710b320874572840b080e101410585770402192c291455587ce044c3a6822f06aa1b8a224c25f08911226073855509121fba2aac431022612243b082170402201471387348a830c0c3d343df87da1eca005c0e70862002c1ef453787ca1f02244c23308610f7e24487e907be0834115870c8913122440481130eca0834115871e8913122429b81130a6514de10b8201198a1cc2296c7870f4e39d43b6448982021fcc08987511cbe0834387400b8862039c119800b09110f7e089874c8017002c11ecd910fdd002e296800b1b22070e18187ac801704043c887e31cbe1c3c2aa83f507be04046f181c30f9a0c6c11e838d06ce36941db80e108ca0854166800a8a5b04046c8830b0fc5122608084890ff9141e080811a8863040434b83bd86061a2a1b2cdc106c60d946264355877e163c127824d038234e410e8cc883870f1428340e7873a070c06a80d701ce19f41de8681044e1a941df8354877b039c0808e6a81cf039c1ce81c302260ef42994375877e0dd42f843bd81aa035c18583bd077e10c2244c3030f8d10c6119822b04161c6a1dec3e3077a0c3c115820b0492093c12687030dfa097c2448d3908622d32244c249169e10c61cc843088930924127824d16a62d4469c43bd8e520d561f1824f04960ff4310860d0ff212221a4c31306061eda0e1c39d0496093c1f183550b6e18941fe83bf01ce070c11983030f81070e125824f07c60d542db86250c2616f41a7869108921a0433c86a50a5a1aa41a4823b1b8e1a841de86870462357433b81c30d3514b61f1824b049e0d542db862508921a0433c86a507fa0ef4343800d08611126125824f07c60d542db862507fa0efc11386a4873b04041c040e78202039c1c0c6970202044c1a9c4490ea2082c38740e786a60fac194834f0202092412583bb070214b45a68b4b073a0ac40738b428a5b0d4c1c083bb07d60ca41a78101049614dc1ce8b550a5a039c5a3453786a60e041dd83eb049614dc073c3fd0492093c12586210c4618341a1835501ce0cca29bc53716aa0adc5a2453785520ab45a3452d809e30f4667438187760fac2c8824f049a34e21a9c101049e092c12683530d2e1aa41f1852d0ac614fc3108de30bfe1834263835501aa19ac04a82f70d150d4e119838106a514ce18187428a5b093c12584891922158a1c0c3c50a0e0924127838106660d0c31185630202123e224870e87030f142838101049e092c224870f07c60e02224c1011cbd0d4e080824f049609343fb880f07c6123c31085ff0c1a0d541a980d50a7e19ac6f18095098e0bdc3e04381891e188430684488203045c08043318492093c19841018702040439d82ff0e85147e16580d086931aa41a4869489cb31c42e48c770c5217ba1c0c2170701108e1f7856a870714940a9438187020db41c183970845112607483548847040408a84230892139417f868a88930bfc3d3438382021df417f87bc87030e0c1f983811a5a1e5a1c0c3f30706040469687670a3e1e3c22483810f160c6c6d382010e4911261c181010ece017c224451f87060fcc69681010ece017c1bc84498492092c224442388461dca20fc285050e103c002826e87070e0c1e7841f1a6111265d98c47190231321c1c3830891141e124824f197a14846684383883e0404283838307020dcc3bb8d31075a369c10087228a0f0404183877287070e041c1877c883f141c1cb8217083d141e1b6844982020c1c3b9811508471394341441f82020c1c3be43a78396387a080c3f3020207541f98101074e100c1e884230f390d2611d841e82030e9c1a4836d07360e3c1ca84490a0e040411d841f09ca1f2a283c4e50fad105e28f80be8203093c12584e50fba1f843e583f10b5a08c4116853f0dbe1c2403e80b90202171c306841706a51396124824f085511261cd852c883f093c12583eb0a8218446b043a7874e0db41cd83950a0e139420f84488a0f0e541cd836d06920e2c29943a7869214dc28383a70b1208ec2b0847f1a5e182c3c580bb1cda3842305c07f1c3e38640d68ea48ac30d242b087d1039631bc3d345618c16158410087e71c4e1caa305c1cb1cd216c633985e88b1314dc28383a70b1216c43d182fb0f8d179624a85048b6336442d885610f160bec3d345b18f1e0bec3d6458987a21f3c1a487e107160dcc3f882011c4e1cda283c3a70a6e)) (q (ReplayFast.packedGroup 6 0x241a001c09309b2131c6e080db036e08e425b84ed02de0f441688ddf0bce17a42ef85c918e20e041e681070416373463b85ef1b6201dc03c807b016e10cc17582e9059a080c1038097032e066417f811f02da128431b85f9000609ec020809d17f5081e5878b1b04ce05dc103420387e608f40bc8a390896080a1c0c11507e6225417f887d081219ec1c083c5113d0bde005843105ee01a22a5c21716350bde17b89eb13ca072c63789f10a96154a17bc11505ee15840db8ddf0bce17a433485c91b9a15dc2b584070b132c3c6378b2c8aef2cdc66e8b188ad70c441828ad88ac3045417b8ddf0bd217241e6810700ee06dc11c8d65092a0f4417582cb1b090926124827085ef225418288a8801710c417b80688007002c00145558016185a206c00b0819150e00585b28a6b221c6fd883685ef14d41f9854305ee2c1c57b8d53160219ec17f8ad485ef0bdc2a9c21713d9150e2a189df15ee06dc2a98b0b1cd231b466e45538aae080453745439b7e17242f4854305f627922a5c557040227122a1c1b705f639a41008b1f0aae29da1c0c11504520e0229ac535022a150617d88948a6f2c146fd89ac8a6b04544434533822a2112296c8a9061a221a218c4490861092e286849502ca092a28fc9af1aa626a228ecdd31b9e26a228bc9a119ba26ca288c39b1cc1141e30e8a8289af2cdc6c18b0a891f2a0c6c18a6e89130f14290859488e305ac0d9817e8893045c0344431838601a443883a508622afc6a98ab715560bfc2038a9288630e94697839b15260bfc55543a5874a2a82205c2ff152510261e8839b0f9d101e1ca83ae87c32af41828aaa874b0bec555436588fe031c6f2850486ab02a45e041e1857a11a46f641c3822a01a2085c25f07320e92034c10b00d22aec72f820b1479042e1b283bf038601a40f0835506060c2c187810b15ee2b6411789a10382138458f83e7047639a459f819f0bda146424a861b080d042e187830b06060f840b781c113ca2bdc56c82391bbe067c2f4849518e21024587810b1c0110266aa8cbf1635101e33c842506da36bc58744059bbe39a44f843e1860608bc4d043df841628fa1a4c20b14890cf6109894e83c301a41818aaa8387046c034c0691cbe0d22034c069038613841aa41c386ca070c089833d044207820e1c06906ca044c0e1833d867a0c0c1118b1f163626841f383bc867b22bc1f382210679070e11081cf06060c2c1878895145a2bdc56c8e9108fe2c3c1cc825f0a16137c6f6406986ca01a408981c287532ccc1718a3e871726bc30e8b328387070c11083a907160b8c1818a2c875322ac1088850840f24ec1038a7687170c0c58d41c386aa0fe42d68553012633040bc84d901b611ec181830b061e2bdc56c813504c20bb41748deb1a1501a61b281c300d20d56181835480d3044c1d4830306160c3c034838a867b0efc4558381070e16d2034c89513ca07441df8241067a2c1c56a83870a86338c0348a6f0a7e11e40fb805503e90cf61ef836d0cc60ebc19e43df801609040b783e709da0efc67183fd185e0df431184d3099e31c42cc84330a1e341431b87ab0b650e2e1f388950716266458383bd870e36521c5c3e71342395c2b28d950a3212541b686631b5e0cf21c0c38111550786189830b061e28fc4548b0515c63a445938399075d070e11181c30716044c0f0438b862626b20f0c38b07ce22bc30e8b368387044c2b8858f07520f9c181830b061e225407e81c31ba6395c2b2807d1b2a171c2e685190866125424b836d06fe176c09189df13b236bc4f44123801619a40d9824102d617842d385a502f6048c28884d303c237820e1c9630482070a1d4c303163d070e1f383bf1332264c23f83a9084a0ff40e189a887531884311866918e2169c2cd84c70bc90e76238859887170c4c4548e570aca034c6ca830f0a321254582836d06fe2b8c6d78b26870317c4428436586062c721aac31316310d4e23f8ad4869328f4107894a849f0e1c1df8224849b154c29a424b96c21652124c009064d08f61cb8d2c80d30efc1be8069185d08962da85f083870db41d7418f879a171c32d84bd1b6103060608c9e81cf089473440db88d20d4a005c00b01b603fc28340db86aa036c0058227038609241b6818f01ce0ddc1c287f10f060c6c11e87a31cea385464f40e781b60c0c12480db070e039a124c24b0492036c00583c1049e093411381c30b1e03f469c83e507c61e9c3d68d531b221ef2125c2490016089c0e1835507161f82124c0db00160f04127824d044e070c2c780fd1a720f941aa87c7044e070c06d800b0782093c126858f01fa34e41f2823d07c60f843c387ad06920f5c18d83b7059a0b2c124824b1b1a0d9417e811104ce02740298c42847b0c2c06d41c386aa036c407823d070e0ddc0e1423d81b614dc00580db07820ff431185c91b9a1f746df830f0f3a11243bf41c3847a20120c7c35501b6063c0e1435581b60f9c00583c1049e09342c880fd1a720d542e880f718d10d6623e850c86ab002c06d83c101fa093c126859107ce0ea21a9cc9d051a014c33543438b0a11ec198c51701a1087610f838d068e12b425181018ab2153c06840db82020d4c080800b01b60f3411387f681b70404126824f043a1ff42c8800b01fa0cc42f185c70016040406d4331820208741ef87fc843b) (q (ReplayFast.packedGroup 6 0x12e611c823b13c1020e04189808957085c57d44a79c7e14c406844379c5a10da250cd77011339647208088893b098c160448f870e22e2224c255176d09f622c827c873f0e7c1aac0ab014a2dba1a4c34906aa2fe21d5c3ab19e510de688863303d5103616182bf087a3332044ce591c4a02221b4c14706d10e2e111838a8013005c0048e4b0111055e2c682bd058600c413940198032055c0b08c2280330064615408f811e341a205c50b091a13aa204c303061e2a3a17cc2f90849101e1818313155d101615e803105850fd61fa8d8c82bb142c284847702b90f860e581b7038e238a1efc51b11410f666368dde875339d470a8e76874f0c6c1c68da6874b0e340968101871a156408043a384d2022c174439f97f2028c5d0438b845e254203ac075010e00821c0c313061e2b6a1b5c20114f90bf625384b105f90d9648d82091205055625d84ab01a101d603a8020818b0b34062407980f205521a4c0a51bd10cee173833b05d50cf6189830306162be201fc06b007d0cae187830315c10c86190836a864f02f4195431f86160b5217bc3a3076d0b561818afe840f0c0c103427b881e14f42c241018636085408082671b550926187830306162b4a0f3c30303cd081e1c3837f1625079e105830b14350666181830b153d065e1818b2282f30c0c5194175860628da0b6c2fb122102de4fe82fb13fd01960328c228083054c284400d800609ec00680b702ea08b4020816c82eb0f4c1f98403046212cc2ce84b90a4a1604286850502a6074a0b6c3d307e6100c1168aab140605b41cd840a82db084455f40b7800602dc1188199032d02de13d83f3016e0b541d28003046205d433d8179161608ec0b6417982f208ec70f854082f30bec58f417582ea2b5417f8af682eb08b4183820b142505b64cc8b0103ce221a05bc00d074a000c13d87e5045a01046e081790afa12b46954029805210dc1cf400d82da0f840018b19001a2cdc11d83ed046202dc4d682d5115201f412285e70bd619a42e085a71cfa01744a6416d87c2000c0068175039605b4637820b045a28b20bac00304f60f8416a800d02ea070e1e983971a6105d60e5822d046216240ba83c703860cf430141c3936631bc4d04175912a31bc457400d800609ec10382d5001a08b402083e0801b3704049846307a608c41f984b9081200340e1854d02ea33f41658da504920c9c6818c8c840f000c1d28207045a0102103c3a5000608b41ef8003074a072c16a82f7040e08b418f833d84760d2218fc31f06910bde13d800305ee0e9218fc1cb18de0e9c44a42f78aae08b417b42d5822a09ee08d82330005070e0498dc10972070a103cb0b18de2bda0e1c54d0375030618f80c08333071c0de8984832f232c0e08914816f02dc0e081c5157902de4c281cb135901ee05b8d0480f305a473f400380d2000c03c8117032e2b0203cc00308922b04034819903862cd434f8b3d047601ec12285e90b9201e41f9823d022a2cac6e688ac8387000c2248ac1163a31bc59e80790006112456080690aae0804542419980d20fcc00189ef033208e408a88ad048a17a42e48dcd165619ec57382ff163906660018449158101ee0018449158201ec0cbc1c11362082c1148a4280f7000c2248ac1161201a40e188ad1c3e08ec11b8b3d150a155c03cc2171671002e24e8bec800701a403d800b000610c416a833d022a081c2f385e90cd217246388dd3115e08ec0cc8079112a09ec29f8197098e0d9417f887c840f0704103433d85a21b844d9823b022a20dc19e85e70bd219a46388db10bde268421983ed0992169c6b984cd09a2341428780b6867b39a40e388ca85ab1a7c16a81150402085c19e8557071622aa19ec50710bd0b5616a8557042e26ba16ac20112f101ee0058003086201a403d82d50476045429a83cd0c06266417d89a085ab2c2c6fd89b280f71a7c29b81150a6a18746c189988083085c1058a40801701a421880030016010403d84c705aa071c114820b11ed0b561058229145a291411d83ed05a9081e734833c80f7081c03d820b070208a451f4381845228b46378a4485ef082c10089f684f722bc3168894833306644544207896e073428442038866148c31f840c833322bc742889480f322bc33a889480831a7c08a80410452065c10583a91482354c1888a39080e284a020c55704260102005c003086201a4005811500f2071c49d82fb125d05b610b8b3a80f31a7c03c820b02da08ec1148a4480f31504443400b80d20454218807900f6002c26b823b1cd2387c2f38b0507b22bda03cc0790416085c1148a40832f085c45540798aae065c0e58078832f155c08a852d041605b411b848e82db387c1148a1e80f7072c0e3894c80f30804541400b910e22a42c188ae800710c4034800b000601e44b181c100f610142f485c91ba614ca03dc115108a0f343018237042e27142ab89ec80f301ec6ef85e70bd219a42e485171ba6045403c407b8126131c08a81b70472377c2f385df00f605b41e685cf0a3e268420382ff132505b644a8e1d106d01ee2f485c9022a0fc411e84090a3a21f417f88948007002c218806905ee000c03d40b78c76155203dc21311bd000e001811507e6377c2f385e90cd2172403c8dcd00f608f4203854b19ba0bfc574407b965a33745874079915e337444a40418402) (ReplayFast.packedGroup 6 0x8a403d823b11d101ee1f183bf1992259c0e08ae5185e1b3c2a38545091601ea08fc11d077e164c1fd8ddf0bda186c29a8e2700d10476100811d1b220fec2c98069077e14d431585bd1bbe084c46c411d9392080410988d9016a0b442b881b71bbe07f40cf85e70bd217b433485d90c3604741818a7e823b10cc1f385a717ba109426984cf0a1e148c32186450a8618ec090811f023a3a740ca81b1014205ea18fc15917e10c6665c830b853a0a8c1528ba6807700ec13743019bfe09ca134c3eb0a81097617482eb04d20b34010424d862e0dc420b422588f6054a0f3c47b0962143205fc521017d05de0bb8d4681cf039c14241a989ba09320ccc07d1785039e2548465194606a205ac1e7045a004c1fd812300d20c2c0738225016a0974100819884bb0ddc1f18a7314a619e431585bd1bbe270c27084de844b044c05ac0e7061613ac05a8205126d02d618580e709d602d4102881c816b0fec09180690616004c07381e709d6035c1f18377136a14d4310860d07f208942d6853f06ae0c646a885710c4631c42e481dd18ee36c42f780b50866146429181eb0c9217dc12e820501e610dc4968bb317520e6465642258616039c2758209040a24d20f3c3f501cf039c009830b1bb2085c0f340e78332044c073822d01ce004c1858123044e12f46ec83c1044a14d431185c909ae085c2684225943e2c1c6e883e515ed02f6112884d017a2212112c0b901762872073c9510442004c6ec89b502460c2c00185350c46172426885551aae08644784013863e039c1198301044a039c009822d06160d4c1e084bd8a0e21aa1a9c5350c42188c33485c909ae082c11d8a230992286a180c0130616048c582830115ed089611380e78616039c1a988bd136a0efc112435381ce044c4da40e78026048c00184bd09aa0c2c278830b0a6a0ddc3118c710a2e3acc073897f04520c2c1a989fc8a2f2a8c105822b1445135608984bd82460c2c00980030a6a188c1bb84d5097a13c628b8aa6897b31c42e484bd1d66039c26b822912fd12f6551888b041612f45118229133913560098123000614d4311830b06261724445822309a9039e11d80e70b3613c46174225841608ac51341e7842624d2009c225002608ac0f34517842624da112c01304560c2c112811306a7083c4874225822627f2101c3870449004e185801304060f041a989b48a0f082c4264353841608b4426420382460c2c0098203045a141a101c20304262072101c3530406084c49c42038a6a188c2e48d571b9a0ddc10b8beb042615142a38c71047630bc28b8229126e08ec617837d097a166424586d90405145e3808a2706fa1664245820286a72c2c5848217160e082c50f83e705f22c0411d82291332145c3348bdd0a7e12f41b6838506a632ca25ec23b07ce33246e3837d0c46172425e40138616004c1e089b5044e21aa16ac54b0b8d004e299830b0a6a188c2e48013045a089c26b40138a6614d431185c906161574009429380fa25da009c5330a6a188c63885c90c4219a42ac83770616135c2a98891111e21342d4888506fa166411184950a320b54009853f19c60a4c42084c70a3d004e04885870b0a0e646a7887700d6017c0098b8c8ab30c2c29985590a6a188c2e4822110d608a46c9897e8abb08844358aa70452374c4bf45598ab214d431185c90aba134226bc4d710d5157629a86230b920ddc1f1855d042221322aecd571b2a08c44b545598a6a188c2e484d10aaa355c2a989fc8aab223c1ba884c8aa7355c51382231ba60b52299c30b024614cc550454b8c1a31ea169c5c705a6172a041c08310d9152652a827714a106be0d78e4c8a83035c2a48c7a85a7182407e82d28a6f148474f453587c61942299c1230a63089c001452d8412295228fc1cf0a110d1e10889fe843f087c1a384ad0946052a0fbc58b03ee07d423b80548a3b19a44ea8acf19ba2ac228bc5e7031e091226fc3130cbd048e185812309be08ac283c213041623c2275c30314d9048e091819889bf048c4a844d79aae27f2091c123067913566c9899c8247044c0918e2704420fd6181830b143607fc536412382460fd418f838b07ce0c2c181899715f60ef444144d1911a355c51242d585aa20ca266c1ff10c91316040882c892f137c266439395660c9c5544369819e083c262432386460082124c39309ad048e185812306062772091c2490616048c1e0830306d10b566ab896a82470cf41858123092e364416a44978616048c1818aff15f633141048a6c82470e2c18582490246134408984d506fe0c0c57a821d15f9048e18584eb07ce16441c5824909a215c408984d506fe0c0c44180fd1b26395c2b2807d0b8e173421984970bb6048a275c38b0606265a26bc55d003d135612083e7185e13544cb8d951105134626883871d45134612083e7071630bc26a89971b2a0da6089888286cf0da41b344cd88f2142a1b7c36f0ac510c62c98430883b0dcc20e44c38aa2130a25dc2ad190110d60248d0a84bb10d412e44b9885e1b12124c249061612e425d839303320c0c4ee8afd047206dc1df8ddf067a22842f3847f1b2214643348aff1d5a2f7225cc30b0332133411984b8899b0c2c25dc199060612aa25cc4b9041608b450d44b99b2212e418084bb043a08b4597820b143a26f4514837f0b4112ee105822d1445))))) (q (q (q (ReplayFast.packedGroup 6 0x406089807a80d30024034407b80a2082c03d800980a207740ef81fd0b220f9c1208013060608341898227043a04041b6837706fe0e141c580030012043c09083d70636064c33685a50a7e04b40578519021621e456f8e571321042e64f8e930215064e0ef80130b9231c46d1835310f20efc115412191262b5c4cf80fd1b4609240b585c703b629d2087c37700060e141c381df0026081c1ba82571645040610e820d044e07f418181df00260144087839307f6000c1fb831b071a369c6588121059630cc1d28101021a0e045fe819318a90fee0be820f103d0e4e1f383751ba236541c589a486eb226c1018898821f0f9c08784eb07f90c4e10681fd06060f9c028821d06ea10941c9836d073a089c08f8313067a225a1c9c3fd07820d5a1bac6210c4619a42e48da3082d0876089820d83fa0c0c0ef801307ce0144296837507260fec187820d06ee0e1c105821c841b0ff41e083bf10da11246ae820c86eb0dd429681fd00a208cc105830303be004c559820315621026042840886eb0c0c028837506fe082c554437583fa0c0c1f380510466043c1ba83fc89d7188431186690b9233746d184eb11350876555886d15622a3c10e83a915650fee1f38393084a082c554852310dd0e4e31086230cd2172466e8da3041621b21bac6210cd23374105839283fb01440ef801307f6164c193853d06ea000c29b81fd06570ea419541fd83be07f21bac327077e077c009837502fa14d445c88a7113a188c63882ff0456220229ec1130a79109e0ef84268a7b01440ef820b084d14de0ef84de87f70fec0ef82270a670c0c592452d80a2082c20343fb87f6046c028823303be082c56845238cde368a28bc3a913ad13ae193889284070efc1f38202886722740efc1df08661384028443383e2077c09e438199620e341658d0d08ca33a219ec33d0701077e10581df09d60fe42ee843289d7084410581df07330c0c55841df83e2077c1cc813c83bf089c1cc811303be364428b800283bf044c05a83990a2e000c66284eb032e077c104886483bf0c4c0ef451782fa0d5a0efcb4103be2c82275c357064e0b8c187831316620ea4577411f8626047a1ccc113044e0e642708dd91b22000c028817d0a2d0e660f8822709c201441cc8211060622621ccc4e100a205f400181231b4617443338399061e0c0c56e8b23075213aa1ccc21100a10316459897e818301042938e74810b11fc085825f0732030415e804f010a331c0628ea0835f06bc2e6451f82d6395200fc47f0732097c0f0801e8a2f145c181881e8a2f0814262c30310b50a4e14984c4886707fc21940bf862e02fa06dc0db1b8109761eb825c895f0f1c7224359895e0d62283c3c50a6d13c602889c087bf0f141ef433d875e0cf2262c4c510b113ae5198cbd16250dbe5f2836e89cf219465e885c8107020c54f420d841a226226fc303162d1126181889a84ab06f4415415f8892057c12a8c2a89ab135446844d786a22eba209c33f082513566cb882689a726dc282429380fe0a4a268c13b03f5133e70481068993319c27344bd826a054c6a044a1873239ca245c2e10a19104e01e834103d5102e14d8c4a87c70eb46b443bd8b0207aa1ddc1c1119d07de32981f686d730dc5fc4041892e04d41ac804086cf0c4c4124339842e0daa13dc413081e15ba12bc3a915b9091e0d98ce082f7350406841478a12142c23b8134828704d4633412199320d9a087c3bf07762c52034c30313c50146034822100a20482070c303108501ee18189cc80a30144111806983e201ec23a4051821e02d40f8805112a201a4113813f060628cc51a8d5302560c3c1d48a0e80a301ec0f8805101c20fec6c8811b00d30fec113806907c60ddc09f8d95060625b209fc303109d01461c5805103e2043c0ba83e7060604fa0a0c8551b2a25ca09fc84f12da0ef4519405183e2014409ec31302f504ae1818a2a821f07c403d80e1822611d2065c2510c6a255a028c07b03e211d4111807b03e211d4113805081130c3c0a3405183e2014404480050916038432c8cb5028634dc20d840f1ac6162c29e833f073201ac1298146811307c403d847502260224725810d0196399424581b5048e38f2044c1f10256122c044806b00c611fc0268018811307c4245812b002601ec23a81131bba02240878141027e091c205813d04ad07de5c080e916f5051e1818a0e827f04fc63a8247013d050623b8cb5028231d429d81351c2d02260888d81028e01540f2841b081e358c16681f7067214f2028c051037e07c4044848b01c3038431a806b08fe0062070cddd1a9e01e2028c0e1021a0fdc0f88e650256122c6ee8d770abe38dc68d8051028614ec13d40e187ee04440708e5903e2128409580631bba122e18188f288eb0c0c4ff42d585aa37320f8c22107f607c221bc52d156110ce1818a54882f337420b442786062ad220bc475112d0fd618988b6873b0c4c588437181b202ca115c399073901ee115807b02f3085c0bc435786260c0c44b4353934e365c44d422b845635620fec303113906c611d8602832b1544755407b862601ec12183fb1bde06520cfc30313cd0656109842682f70c0c518411f86062c8208ec303146901ee08f811d1bb201ec090c303137d01ee05a82d1077e164c1fd8e2700d214d41bb862318e23ac434e82130866) (ReplayFast.packedGroup 6 0x5760f3815302b901a612a8326807301a401c439986de02040cf4255844e095472f81ff03f90be6089812a82930be417d810a823b0e741cc83a517550196032820f04220472032c3d7032500760328e49029200721ebc219040508be117811a8103020403e812c82df05bc1b7807d10ed03161b780c500fa21aa1c3c38709de13cc62d43c18402082c181425f841a07fc12f43bf8112082c124403f9afa00fa10ec0bb04390dbe03f8081027d0c7e0d9836e80cb0194618416384260864564414d82c62db45fa814d17e5058e0b18b6b029e2da20b1c163063d0ea624882ea874b0e7414c8bb0873b0e64151829717590e6615382a508150e2e1588c2086cb0e2c1b24393842608641028a58871b2414109820514a50e2e10b82130402242a1c3cc6309ee3172073c3871546045c0734387842624ca1c2cd550a36198430484ae870330ec27b8c3886ff215c6e68a5e86fb082c09941cf822a04fe09f81cf042e20ba09fc13f10760fcc41a837d106634b41cd82ff10610df617d8834839f045c09f417f86fa073c0094103820605fa1bec17d1cbe083c2784377994a13221bac91d11da244c748881886df06d40bc42418482085c1088e5f04190906120820b1cbe080a1b3c43d0886143215cc2b9006209c21abc46d1a410cd619a828486a715a4268420787e60e440ea4133840e045c47d4009801204ca19ec009088d0cae0048e8c864f002470743198012274218ac00912c90c4e00488b4861f00244e3430b80122182181c00913f10be60048a7084ff0024531425f8012295a12bc009151109560048a8a849f0024540424980122a52120c009158908fe004897084570024510421d801228ea106c0091409081e0048a468407002452441fd8012292a0f8c0091499077e004897a83b700244dc419f8012266a0cbc0091355064e00488f882fb00244704179801223320bac009122d05060048954827f002441c413d801221fa096c009111104ae0048852824700244a241218012208a08fc009124904760048952821f002418a410b801229e2080c0091279039e0048b0c81c3002451740c180122bb205ac00915d502260048a14810b021443b82ff1105021618382fb10f101ee21f848080d300246fe405186320c2c15382a1188900e60048e20803f126c24c897e802700e4004c1f1003e00240348085039e01ec1f380b500a2004c1818d950aca0e1c24a8a3319860222009c051010a090c0708431016a01ec1f382f903be004c1c5801f12de0ea406040e1816a01ec1f3805105f2077c009838b003e0ddc3208d9506fa188c4b784950b9235b403b8e0101830c3c4b4405180f60f9c1c58085048601a400f80510012077c009822702820dfc1bb8385070e0c0c0018a190182293a05ac01f00a204fa03dc01f03be05d2034c13d003f038400f8069016a039c08083770006042c03d83a906060c3c7138a5d040a248a03dce9100120e146d1820b0ba201ec33381cf060636c424a8cc315ad042e070801f00d202d4073810106da0cf474883030739040600483770006047c1bf838504160c0c56f80c1962a2acc0e780c081cf02d403480e1003e01441bb80030242039c1c2830310f1039e1b6800906fe039c12f8e7504fe14bc29384bd0429039e0288303112502be69482bc80d3038400f8069016a0e1c1bb8003040e065c1d48303061e2b72034c05100d20c0c1ba406983be123a00fc0e707ce042c07383e700d2038400f805102020efc1fe862318e2166428c810f000602d418d83d7023a0e34057820f102e08fc572853f025904761f38101077e0ff43118c710be201440ff8862821f038400f80e702020efc1f383fd0c4219a40288d430989040602884cc81cf01a4070801f03be0404073817d00060cac091410180a2077c080401f80d2038400f810f02fa064a087c3c1023a043c0ef817d0006048c1d482e3061e2bca08ec3c101ce043e1f3860081cf077c299401f81c201a408780e7003e064a073c0850012073c08e401f821e01a41a781df00260144004811d003e039c035820f103e206c02f8277175d0476107805106cd043e08e83bf00d20384042812b07ce0ff43118c7100a217c411185c9021d04760708051023904ae02881df117604ac45c817903270e9c001417980a2077c45d83bf001214d43118c710b361254111883d07ea073c661888100be0954714412b80a2093c1f28432824301441ab410f841e1352034c10f07ce042c02880e11346043c1f383fd0c4631c403481ff09cd01a602880e11346043c1f383fd0c4617246d1810f07ce0144070806900060484452824f1c4e228a090c0e100a2043c2d4811d841e20a2034c0e1041e01a2087c0e1021e077c08583e5164a0c9c26f410f80a2077c45383271175042e1e08600820307fc43340e1844e0216028895080d30144410836f105101460f881df002601a40708051020202140444101820207c4028817881c301440f880e106fe04aa070c0e1020208bc02881f10466047425f81c7038222fa080c11300a207c423a40e183be01440f8817480d301440f8813c80a3082c08981df0026101c0348051040601ec204839880f70c9c1818aa880d308cc107891c80a3044c213400983be0144004801300f603840be8003033e0c9c18783030a2e01a2070c0090202038203dc22700f5)) (q (ReplayFast.packedGroup 6 0x6a11cc2a7003508de151801a821f329c0874001853200020aec1cd02b900a614c802880f7118403d422b887a0ae210fc3c305a500a60a78028843b084c10dc20b040223aa106cc211a7a0142104c29d003504ce0998acb1d2221ca06ec531001902ce2a7832080bf017c00d406181ba02ca02cc46d00b20182103c0891a32142a0f1c1c703c507c60f888c70382243a0f8c1bd038e25fa0f1c1c9036a274a0d9c22906d1014602882c5003504de09b8abe834b0dec580419382c6246410b8958821f196464d81a281c309dc00d4001821e0cf4302800104b501de65082231cbe08fc07081a503fa0f34009807d00ee086c650819300ba06f463584cf05fe025c24a801b02fe330c03241a5844e328203bce5f194201dc11381fc80ef004c72f81a5047e06cc0f180ff01c20bec11584b703e219b42e48d6d18ee01dc0048e0104070bfc00d41f189e233740f841a59cbe06cc0d281f08367328472f81e309e20fe42d784c701c2025c0d98223047d06ce0d98d7a83c7078c1118ca083c7397c00981e309c207c20f1ce5f047e06966e985cd0b82171c334807d032606f402e80ad1cf603820bdc1b31ca1059600d82ff041e040209ec179041e08fa09bc37b06e62ae207ec0fd022e047207ec241022603f208ec39306c903f672f820904ae07fc10140c19cbe019205ac2c3023a006a039c3b700e60442044c2c104a6006e00d808901fa2a7405a8a93198a364474140b58036022405a801b01122a3c1f480c1027a092407e8a9d07e2155c11b80d71b8214fc16a86b7152103f607e801b011209245478d2f0036022417d8a8c81fb03f4044801b04920e5c05ac0b50432243207ec0c1027a022400d8165026e2a4c1f5824907e62a442c880fd1b9a1744696820c82cb022400d813704920e840b2817b041e24320b2c0c1027a022400d8a91049202ec09b83a108020db4549831707d60f1c2c880fd1536373c2e385cd0b9618342f185db0c1209a416384af0a0e0ccc11b851913f609641038229152e25f403e821d151a0b9c1728035092a059404684710b0a005c4e5850303c6069210ec089003604dc5498a91018204f46e7836d07d60f1c2c882d2840f030409e808900362a4409b8a93083a18744fd822912f904de00d8089040e02d409b821113f504de1168136840f04dc044801b040e092209bc0890036087c4be8a9b026e087405a41378036022409b8a8d024a092209bc0c1026d087e060813d0112006c54d8a911d2208a44fd421d8112006c54880c11aa604f2044c1170111070e458821c8113397c04440c1822a006c0898248803708e410f827f0036030209bc0d30279006e11e801b0426231200dc21f038608ec00d85e90b92374c09b41c38386249a11ec20b038608f41148a18847b087c09b82290416070c11d821f11de071c70f8245141a17a412383f30b9202d411e8302859312dc28642478476087c12185e70bd219a46388d610bde00342728d5a8387087c0e18239842e02d210fc2431cbe0efa10ec21f18be0874632421f843e15cc2bd8c58843f31842ba8c52843b15e462b40b5816a04f411c8af3043a2a6411d821f132a091c301421f843a087c54c40b5822a02d2123c3cd15e208b41058a16847308e4577830515b908e605a869f13b6087454c823901262b7426380971bbe179c2ef8247132a087e1058229142d087608b80b4841b2a3454982c9151d070e121820b02f7070c1168a1113f604dc01f822d026637342e386691d0a283a09bc115027903060608137022e2a720a5c3730176396c6e64137842624a2065c3ad076100fe0658593007e01a411681370736045c18040cb819612cc0bd41378b2600fc3f5806880ab083c10289f2807f087410f83d3041a12b4251814b096a12cc11680cb07e604540368091069611fc23b8db5196e100c09b803f0b020c940fa853b034a01521a5c21d041a12cc1168117095a128c0a5858b07360c061808213041e27ec18389fc86030c04478830711dd0c06105890d060e243a0bdc17b0a0908360658505041a08cc065847b08ee0344113811b07a634ac24985810766100a106c52509860eb42ce417b88ee11ec06583dd0a4a05ea08fc11f0426083c106411f82ea082c0c940898112083c08f40cb81960876119839c8013002410e812a82df0c046f640cb87a634c406584fd0b0234aa065c3970736081c118822d01960f741198d2b00da13fc6938383069605bc048806b16b602ac5e24383872e0e6c06583dd1a56261c1d240cb8706032c113823103a5032e103839b0a4a14ac6938397046208b4246850d082a12cc4c380cb074a248417d8922874b01ac129416f82de263a1cec22702350e0e2958382843f0e5c10f413d873a21a408b813c873b084c40d437f87b2337213fc557040208de11b8a51022e09fa11bc237073a299a11bc23707ae296a11bc3a514d2297411b837f060a29921bfc59f04fe3704530854d0126118c1e883f10b1e1a8c11e813514ba04541b68a5f07d2215c1bf83c5062e03f42e3842b1af2178a11bc27f046e045442b83cd0416180c4fa822912e90f5e17d8a5c874b09fc08b8a51045a082c4fa439d84861972185c4fb18b50c0e07f834b18ee286211bc237047629aa031c06300d6013c15e420984120c2c72f830305c601a212ace95190e12220f3c0531a51) (q (ReplayFast.packedGroup 6 0x199c037829b0b2900e603a81c700e6045401c8229041e212201cc075038e026411482310071026611480351b9e17443338073022a01d40e3809b0132125425b8489016d026e01a859300ea07240e38132813300d41948073022a01b403a805d038e06b405d8e911aa62824661806b16f501d603980350652026403a8115046208a41ba40758132071404d80751239026e01a80991186026c40c8dc90b96182403981c501ae354c48d8e27001a12bc28c85110406244204dc11500e50266039803500a6035c0e0809904ee071446a81cf047602ec1e38dcd0b8e172c2e886690b8a199c10b88d1007e234c2cc8e2705de146400681390a220fac1b9806b00be0a2c2d284d701f50266114807300a6072c01a81ad06fa045404c820b10290266118869f078e37342e385d10cd2199c105890111fe23cc11d83ed0b4e166c26384950a1100d603980350132026c114820f03d1026e04c8035013608a40e38203041e27fa04dc3f30cf502661f98035037a071c4c1867b00df080c4c04039841e282a01ac035007224741188075038900e601a81c100de00e44698075845a00fc1b4403980720fcc01a805301ae06b41188949128601d41d38397001a043c33d806b048e017c06c4075806a08c420c406f839600d40e2823112b500e601a80390462050201ac03500c3397c08f4035806a035c1f98061074e00341cb867b00d60512030c91303822324114820b03d100d602980d7006a003403a807303820da402980d700c208a4464406181c60d4c72c809901360fdc1e783891abe01840378ce680eb396404c809b01c60fdc0ba8913123604541e783891abe108c40c856905c6339c476806100df09940c280c91b4100d603781751226246c01a81c500ea081201ac175006a045440c4035835a035c02980b9118605d434f891f0aca0b8c72b80d3031e1254476851903e219a41b88627098e04e412e80350b7502e60ba8115103201d617180de80e708bc01c406f8382085c468820b045223f2029c31907e601bc02982710d6e085c14e405380a6003403781c70632165c11881b711ce04544098373017e08a446b405380de071c18c8597046206dc47380d7022a204c02982711b9e17443338d551c4e0a72037c31901ae165c08a8231052201d448e806f001a014c4898dcf0ba2199c03983911aaa0a72039c31901ae0454037800d00a6396472581bf19de0334719405381c639641f983cf0712357c18d805300e501be18c83f300de0dcc1bd82710d6e0a72037c06f0b2e01d411480ce80df01d418c80d70b2e0fcc0dc81ad00de04440b6890f1a5a0b2468d857f03e901be18c80ab0b2e0454148823100ea247406a806f0172243c16c85c281730c642cb8115052201d407d80b901bf08a447640d981c22eaa03ac597036a083c11489ba80df165c0dc84b701ae035406f80d9029609c41d1825d03ca01bc03a4205822a20640e4887281af0c9c10d811d0452035c0d6859702e207120a2c2470207017c5d940d785460a8408e832700d606b402f82a50722003414b83550952040c06b82c902a208140a285491721040e035832705460a5c1aa811d054a086c0d6859705720ffc0814147828e089410a410382060ed4165820708ee11ec2bf8330840f0ed4245820682070f4408182a6857316042948214854f07ac197833a852f0a841018296854b0a8c69783268547006c1c640d7864e04741508903024a003406b806b06aa017c0868b808543071c0e08201118208a410dc055038e086a02ac055120607fc4764215840e142c1b3815282e300fc34f839b1bee11fc28884971986136c6918513094e08540b8429f87e6383214ecdbd038e06d44ea429b8a32144214ccb63046e2d9214bc91103922aba0bec31f02fa06f418a417782ee13642d74291903206d441f428f8462262a13bc1c50d3e165a138c277036e071c46e41b987c206e20e2c1c5038e07240de8988838b09c40e281cb118509c61dd891883d328040e388f483bb0b7c06583ef05c2261a0edc04f1a15074606587ae835f01140f785d6833304246c44179800a09c2031c06300a104b6719834500a104a608b8066820700f4061812f1929019e08981af03b607740bf812d03a206b4094812102f20a3c1e6816b00fa374c08185d1092a199c0b2819900ce32f40914067835a04840e8817900fa076c0d78165079a05fc0b58103092a04b403382110655066635f8e0100d904a60cc81db03ba0744094813c80e701cc04e4199835e076c0ee817f025a07440d681e9052e0a447378e8b1d26083c0908179051e066214bc0a700ba04840bc851f1ba50a460ed81d1041e07740908179051e01f45b886bf16b90a3e05c812083b7397c0cf41af83a2089c0ed814102fe044c189807d035d04b60e881ad025a044c08b817f1cbe0a3c0fe8e5f007e0192147c19f06de0f24147812102f202e40b5849f02050a3e107819e83fb050410781fc833f01dc17c412d822604b408b8930825b07441478117033e0e6409681af80ee02e409481af0a710a3e08b817e84ff0e6c6964279871e1e4a0f1c3cf1acd06e613c81e30372236a13cc1e3123109de4e781b5122509a6147827880370c1c00d425b8622006a12bc2a10035094e14f801a84930a9400d424786f2006a122c29b0035090614c801a847f0a5c00d423d8522) (ReplayFast.packedGroup 6 0x2a7c00d8ab10652354c0418ab28137000c04d80f1153d026e001801b01e22aa407a8144806b03c4042800300ae2a7c00d803f156603d40a28aa901a63a444c0822913fd000e02b8035001e00fc00180f502d606f403580be806b021411d8243013e12aa001c0850486015c00780cb01ea051404d80031b4e03646e685c90bd2090c01a8e6881b3080453a409b8476026c57a809f806a387a04dc34f08fe003c04d825903c2162a041c1150b22015c01f823102fa0594006836d07d6027c54f8aa9043e020a04fc3eb0b22085c57d8b13043e36fa042c11500ae021406c889b01e2027c43640d981e221b411d888301ea051444983c3006a39a46b28b3f07be179c24a8519113219a4063847f0a7e168c282409f807e085c44c405781e2067c10981af05f60c3449f4045889e11cc2e98044802b03d4088400f813e044c080800f1a7a005406b400f802a0404089811900ae02241b0800f01d203b40e28287022a362202bc1130716015a05ec2531831027e080806a80af040400a805680ab080c00d8afe802b040408c8179002a0c2465b8b931976037c08a80bc802b05e4080801500d6060200ac1190456324c0fb8055002a040408c8b49006e10f411580f1021a3224241846101b2027a02ac477020204645a48037045615fc2c080c100aa04340a38503013d051e17583e305960d0a02ac0f11926040408c835d077a08ac2bf807700aa07e4088853b1a3617f40a34179822604640808178838b2dd41298b78807700ec60a41ab81820eda010c2cb059a0344141802082ab048408780ee823f055409c40df81be047c1228c04823f08e406f40d98356075a02bc1c9047a094c627400981e20022007c00f04720362004c057023e045c69e8117001201ac06b40578012045c0358119023e022408e83cb00ae07ca004c0f102320474004811700d6072c0c0c1c5030209145db41cb823e045c1e586071a9a07ea0c0c2410389002608c818100120da20c0c119067e073c1a081cb030207460f58368839704640e541cf8232045c243843d090a116c72781cb88260da20e4cc43048231220e3c4f9174103262b980c882f30a1c142840f02f107166278239175d070e19c8436838307045d9824518990706124823f175d032628780c8837f2f8c11e8be6807708f4609400f96fa094c5bf4007837a107c18d812102160edc007826f0076001400341bd996e09ac184826d081e36e405a419580de32da0bac175032906e604c81b781ea03ba0dac09905ce0ecc0774081810206d45d2823d175506d61228257187d06be0738305125505d611b823f04123102003c10b02ea001c17b41a9813232120cfc19f01ce0c1454f419f861a0bec55741978882325a0cac195187e09046224195847a094c625411b91623422004c11b001106460ee8008831f0a7c004418583a200220bbc177001105fe13f800882fb09e4004417b8f5e00220bac1e3001105ce32a800882e305c4004405980b20022092c1250011030e06180088197032c004416d8f2600220b5c6b7001105960ea8008829706a400441498a2200220a2c67b001105063518008818f031c004413f82e6002209ec7e5001104e66bf8008826734b4004412b99b20022091cc95001104861f78008823f0e240044119872e002208bc3950011044e1c88008821f0e3c004410b879e0022080c39b001103e61f8800881eb0fcc00440f1822e0022077c403001103062008008816f0f54004409987a2002204bc099070101de1ff800880e7002423383d109960ea4068406f85be0022036c00907a2116c67d8c6709d101a600483d108b60dda033ce2f01f203c2032c69900ca38ec5c0406581ea03bc5ff4061809e34a202fc1190011004e01e8c248013018408980b700ee07fc00980090406042a009c0610226002402f8013016e01dc09083cd1aae03042e8866700ce330c24a82550b2a14640ff824f0292010418e84a080bf397c0328e5f00be01cc036405f8012017c0308e5f00dd017e009806900c2043c080806703be042c0b58113012e02dc1e6807d02f6133c753805e821f05f4080c22300c101ce08080b7022607b4039410183fe01da04dc31706e610aa040c249047e08245d1406d80120c3a01cc2330981002672f806500c2089c08f806104460184087806d1cbe00240c8817f0226026c0ca8dd300261744333819f010206f401c81010082080a087c06100da004c089809b1cbe374c0cf85d10cce05f4040c129079a02040b2847f049501b672f813c8013004c090810f016e397c004806d00c204a47088c01033e088c2908197037a048a090c061044e047e72f81fc82370f3c1ca8341066e0cfc5564115822a043e72f81150226047a02ac21d00a9032622b81ae808f011c13e400f881e03240078ca881bf2de41208b7681b3095c60840d781ae08f41228ba881af2ebc12b8c42819f366c67540cd930626141c2898a8193104413382ce817b006c05e40bf817e311c12b8bb2817f08241248ba8817332ac0e18ca8816f046c04dc2210256083c0904081825202040488bde813313e4185407585620abc71a40738782097a037c1ff033d00e60de810105f624c201ac1ad006a01cc03a81c7037a00e40e2806f131a00fc10c828e80df026424a8115027e354c4c58cc300dd02661e28115027e354c6e7898b0ba2)))) (q (q (ReplayFast.packedGroup 6 0x4240cc83db01620b441db84b91a5201c41c3401981ba0384003401399f21754023401183720064008802d011203c40258261005a006400e8013008200f432b8e0700e601e2020c02d0032057a009c2610032010428582c90a1a165c2658012803b012c007801c809700b400c8011030100b6078804d005a0024041804b001e014464981d080a3013401680110032035a025c00f00a2121c007804a80a3002400c8011005a0d7406b402d856a00b2026c00f090e012e078801d80ba0064008836902c6012c0268d15003a119c0288d0f19fa333404b405186d20064008804b009a345400e846702c601446e08d35194a025a028c36900320044025804d081a043c68a801d08ce058c23584e305da34cc03d81c7069901360b183691a2a013417884f5173101365cf815b02ce05445c58bb500f62e52025c21304322ac200ec9570c8e007200cc01901ea33bc088801919de01ac67b82631a4a0ba407880110096001c25b81d30b2e0daa025c01919de349407881d7069100860078020805b00d423c847d00fd006604c806b02aa00b403580f5009a03c40c781110096339467b863304c60ba40288055026a04ec00c405583120762028c2bb0369013607a806b00a200b40248633033a0062018c09902a900b601680311a2e39940d1402d81e200b41748435031d00b6016804d00aa0124319825080ab068c026c04d1a2218cc0358011005a0af4004800f00aa07ac2208d4a80ab003c1b4402d9d5e015401681a7086a048c1d9805100d5015603584390756014615d8132805b054c0dd80688023004401682a9037100b60088051005a015403a81b480ab02640aa865880a3076c0088051005a016c016813300b23772028c0510022026414482ab055e017c02a407f813203440a1848080bf017c0aa842880ab004415782ab08be0144016809900aa034463384a503b201fc02c813280ff0a2400e4055855e0aac21c813880a3004402a805108be0abc08f405183b60154016801100a2016e087805a80ab12ec016801105560264045808705ba015402dc6591c6901560908281064500b6008802d0132117c155843f01a20b2c633812f024500b6008802d0562043c32c8078805b3a3c0988050802300440168ca312c201e2016c011194601ac71a402180120e82008cd3d08be0484010843f0021008602d8484802301546558005002234f403f8d3f01860ba40168021090e10ec094813f0332074203fc2891946007202ac0551a7a04840404055810a026402a807f08960d7432b80091c2e03ba03fc4bb194638d202ac09905b601fc25d8ca30ace34040c884a900a9021625d8ca312ad020602d8cfe80ff003c004835b0741016e0078132807f0afc040400d8406001e01f80f1000e08b410b8346800f0454078800700de01fc01f400781e2045401f800d010a21b40038aa900b6093411689fe810b085c01f40078012001c01f80f5022a03c40a2816500ff085c02d4007807e15c400380f100fe061407181c280ff001c0378121026606f40b6803f017e15c40278d1f0171001e01f80071a7a024c0dc8081042e0454078808f10da2a7c03f80848127001c07a80ef0266026a003c0f501de04cc0858007037a30840ba403f80c6027c0498035001e00fc0dc81bc807f00fc0314093806a003c049409f806a3644092800281270834035808080c7018c0788ab080c7084c4a0405b95522acc6a9886c800f014400380b4805b003c09c401780c6045400b80f1005a03e4056402d895a12c411a401780c603e40a2803500b6043c0498dc11bf208b406d84fd032e02cc0bb83590886111404481eb0126136408a802d1b6602c400b809e816708a407c8063006a08b46e0809309fa137402d810f01b637e42708df30ada02cc28a8099076e0b840d48071011237ac04e8348816703e40bb8421136e336c2b68de280b703e40778063028a02cc04982fd09ba13f402d40b3828204f403189b701f2051401a80ef01e2024c27e805b198a0472031c06301f211f4056c177006a03f2031c50d00c604a401a81b2813f03e416781aa80c7143409484e103a500d6007847f006a03e40a08d91029605ac0b7814880b737fc6578dec806b0524007803501ea05ac09980cb1b4e11fc04f403f81ea05aa01ac47f001e018c063803f00a200d4032403f818e0494067800f0242018c059815d02aa02dc0488185050211fc01f805b025234440628bcf17d203ac5e3405b82e2033a01fc00f00c6031c0c28125019e0484059815d02aa02dc14083b908fe00fc0b8805b012206b409486331a22398c04a81a10a0a125406280ad01a616fc0b085c918e2041c2cd882881a72f0c5eb80eb1795031e063847f001e033c06c81e104f600fc06981cd0292348c09384d281a711fc00781e1092e37fc06940d988fe003c2c540c781ea05fa031c47f001e037c07280f5026605ac06c80c704e6018a06cc27b01b2078206fc47f001e36ec1468df081b30394069c12b036d033e00781b7001e11fc2c5810b0132055c1468469029205bc0678e62818b03141008292819f003c23f814919de04b204fc58b0ab605ba02ac0550299026e0858cb6810b06fc11f820917c1020e00780cf045a046a02ac0a101460a6201ac125068a0522001c0550406000a00dcc51048a2efa001c003010a00d404d80f101ea) (q (ReplayFast.packedGroup 5 0x4c5d7835f00320cd400140199a3214041cf401384ea00640ca80d6800b00945db8067000a035c64981f6800b019c0078025176e121c0028cab1a7a001c673806f16de0bd45dd84fd05d206640fb40118836118422d845f08ba00445cb8bbb175e006c0f782f106a2004a012c0ed000100760e080bf003a040c11b8249176d007669e812100de03bc04c8cb6800300046098027003a0094318802d00cd00760008c13004e00b400e8c15016a1014014800705e639945f7401d9832009c0008c13055a2e040168065003a029c5e84029804a015a013c027004b00046098025005200ac60a82451d5e2e02015c029004a00046098005995634f4002806f169100a601280011826306411c82411702320460a40258002304c01681b880030094000825904ae00ec1448b80804b00a45c0800100560abc60a802f183a003c0128259006e0bcc5f780330a0206840364037805e3074021802505a2000412c800700d201b401b8c0b199617cc2fc8269014611640558bef181a06746074037800210fc2d540338156303a017c02505a200041788455052a02ac05385fb181e2f442fa81831996302a015c02917020094018800104b200fc34280a317dd00a60128001057606e2012c057007a0004013802500920aec06582b302f6305c12c80351a22342c5ff817317a20cb416b81a51605009e035803c804b2fbc1598c1505e6001c02b40019832009c0238c0f004a2fbc0508bd1000213b427b8c1b031600e2012cc19004e00f40148047181e0d5c6068453009e015c01584ed17a218cc012814f181500a6013803d182a015c276800700020bc41798bd1183a2fbc0548c0f034233ba013c0bd183209640138bd105d2048c05380a901420ecc1668b81181e2fbc099802f0562012404e8c0b182a06740148c0c804f02f40188c19085e096400084f709f613cc60d8c0f183a062c0198bff004e06346068451182a079c0308bef01462e02019c10918ea008c08b80ae804700cc641808c800302f460c825900820b4401880011702022401180a317de079c60e844d0972196401b4001808206e402082d1183202f41588c1500020bcc21a8bee808302f401e804d0562015c0038c1505e60102026c03d017a096460b82bd009e03dc6888bfe808f00f40548bd1014a01065f7802b822a00aa01ecb81014e2f440518bef19da03cc5ff40398072024201bc159181900b615b8b8105520ad4016849d014e028c0558bd117de303c08a818719bd00b615b8b8101462fbc5c080a717a200dc08a8cd6803b019c5c08239021e007432c8c0c803b08e41548c130046045c087803302d211bc22980c100ee) (ReplayFast.packedGroup 4 0x5472c85c501aa04dc07d4009800200d41b4400781e200440068017000e085c48f4007802e0004006801301ea00240b280070032085c46d401985f6337433685c91b9a085c48e8913075e243a00bc00d003600444af88e50032246a006c2190036084c0068aa505f6001a006c01301ea00240b2801b002200341098acd075e005c55c40138026006e01a80008027004c008811510ea211c45c801986fe001a009c217022a086440c4009822a00240098819001e086443a40098026002402981150032006c48980bb1aa6247411881d31186300403e802317bd006e10c8019802600240078ab90022005e05d83c7020a14742e340138012003c0098217042623944a385b11bbd004e0078115042e084c413400180d60074000800f0042038c08e4011802e3704035801d00020d8c010400592be084c5674003819a2632000c06b00ce000400180050472094c5d4846f0302003c00883a106ba0d3c1af8bbf194632a471a8b9719ea03245de401180de0a12002c00300ce000411c846f030211a4236846508362eec5cb8bbf04a613cc5d48005177a10b42b98045009632b471a4005881e106c007833f1a92366a001c067000200945db800308be004406b8009196d000e0128bb700ce003c243800500262ebc69e8025176e0014033800f090e))) (q (ReplayFast.packedGroup 3 0x3fc048807d0c3a002c00740058012004c4c18d531319000e0028013000e096c18280310006187455940078012085c0048219000d004e10b80088023045c0dc400f80262a9c4bf886b003e1592005c98d00160042004c009000b001400781b88013018c18280f1001100160028056802f00142604015800a21ca009c00501cd00460028aca801b045c1d74009800a064a003c919000b03c4004822d000e0004004822901ea051401a811509c200340088005104e251c468891b078e06c2008c217122620646a9891c801b0454000803501ea05140048229023a084c10c805d159a21d44c58ab90336373405d80950b96) (q (ReplayFast.packedGroup 2 0x21b2000c009042e002400082110005000611680008007001c18289fe8003002410b800115660c1400340018012001c6c1800100060b8c11489fc800300240038d53000200341828aa88007001c07f8013000600146c1800f001a096a002c0030026001c4c6800b00220002001c013000e0014001800b802e) (ReplayFast.packedGroup 0 0x788009042e04540008015060a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19105 : (runProg 6 (evenMask 217) (s19105,get4 s19105 0) p19105).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h28 h40 h64 h72 h76 h79 h80 h84 h94 h103 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s19105 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4716,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5601,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u80 Z2474 80),(R (R Z7237 u64 64) u128 128),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3684⟩,⟨⟨(R u8 Z263 8),Z5156,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1800,Z5688,Z1800,Z1800⟩,(R Z2676 u84 84),Z4147⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5351 u84 84),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u40 Z2038 40),Z5796,(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z2873,Z4433⟩,⟨⟨(R u94 Z1132 94),(R Z5456 u103 103),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u12 Z2257 12),(R (R Z6778 u64 64) u128 128),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3092,Z4584⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5081 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u94 (R u93 Z1527 93) 94),Z5620,(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,⟨(R u113 Z2515 113),Z7495,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3758⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z5173,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨(R u40 Z1831 40),Z5719,(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z2757,Z4179⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5373 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z2121 109),(R Z5833 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2965,Z4470⟩,⟨⟨Z1184,(R Z5482 u103 103),Z1184,Z1184⟩,⟨(R Z2292 u76 76),(R (R Z6828 u64 64) u128 128),(R Z2292 u76 76),(R Z2292 u76 76)⟩,(R Z3232 u64 64),Z4618⟩⟩,⟨⟨⟨Z88,Z5106,Z88,Z88⟩,⟨(R u29 Z1568 29),Z5640,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2553 113),Z7735,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3830⟩,⟨⟨Z492,(R Z5315 u84 84),Z492,Z492⟩,⟨(R Z1867 u104 104),Z5741,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2784,(R Z4302 u84 84)⟩,⟨⟨(R Z984 u84 84),(R (R Z5394 u84 84) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z2177,Z5869,Z2177,Z2177⟩,Z3005,(R Z4522 u103 103)⟩,⟨⟨(R u8 Z1215 8),Z5516,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u45 Z2333 45),(R (R Z6900 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3395,(R Z4643 u103 103)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5133,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1750,Z5666,Z1750,Z1750⟩,⟨(R u113 Z2605 113),(R (R Z7842 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3876⟩,⟨⟨(R u79 Z556 79),(R Z5335 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1967,(R Z5767 u103 103),Z1967,Z1967⟩,Z2822,Z4345⟩,⟨⟨(R u28 Z1004 28),Z5420,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z2224,Z6722,Z2224,Z2224⟩,Z3038,Z4547⟩,⟨⟨Z1316,Z5558,Z1316,Z1316⟩,⟨Z2382,Z6992,Z2382,Z2382⟩,Z3589,Z4671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4727,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 (R u12 Z1423 12) 28),Z5605,(R u28 (R u12 Z1423 12) 28),(R u28 (R u12 Z1423 12) 28)⟩,⟨(R u49 Z2500 49),(R (R Z7291 u64 64) u128 128),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3710⟩,⟨⟨Z291,Z5160,Z291,Z291⟩,⟨(R Z1814 u103 103),Z5699,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2680 u84 84),Z4156⟩,⟨⟨(R u80 Z708 80),(R Z5358 u84 84),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u40 Z2044 40),Z5805,(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R (R Z2890 u104 104) u128 128),Z4443⟩,⟨⟨(R u94 Z1136 94),Z5460,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2269,Z6801,Z2269,Z2269⟩,(R Z3102 u92 92),(R Z4592 u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5086 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 (R u93 Z1531 93) 94),Z5624,(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,⟨(R u113 Z2520 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3763⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z5179,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨Z1846,(R Z5725 u103 103),Z1846,Z1846⟩,Z2768,Z4187⟩,⟨⟨Z894,(R Z5381 u84 84),Z894,Z894⟩,⟨Z2136,Z5840,Z2136,Z2136⟩,Z2976,Z4487⟩,⟨⟨(R Z1199 u95 95),Z5488,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u45 Z2312 45),(R (R Z6847 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3258 u125 125) u128 128),(R Z4624 u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5116,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5644,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z7758 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3848⟩,⟨⟨Z505,(R Z5320 u84 84),Z505,Z505⟩,⟨(R u45 Z1873 45),Z5747,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2795,(R Z4308 u84 84)⟩,⟨⟨Z990,(R Z5401 u84 84),Z990,Z990⟩,⟨Z2184,(R (R Z6489 u64 64) u128 128),Z2184,Z2184⟩,Z3018,Z4527⟩,⟨⟨(R u8 Z1220 8),Z5531,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u45 Z2337 45),(R (R Z6916 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3452,(R Z4648 u103 103)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5138,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1756,Z5670,Z1756,Z1756⟩,(R u113 Z2615 113),Z3880⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z5339 u84 84),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R Z1973 u104 104),Z5778,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R Z2836 u103 103),Z4358⟩,⟨⟨(R u28 Z1009 28),Z5433,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z2237,Z6734,Z2237,Z2237⟩,Z3045,Z4556⟩,⟨⟨Z1327,Z5566,Z1327,Z1327⟩,⟨(R u45 Z2393 45),Z7016,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3615,Z4683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4732,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 (R u12 Z1429 12) 28),Z5610,(R u28 (R u12 Z1429 12) 28),(R u28 (R u12 Z1429 12) 28)⟩,⟨(R u113 Z2507 113),Z7356,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3722⟩,⟨⟨(R Z297 u72 72),Z5164,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u40 Z1819 40),Z5710,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u113 Z2719 113),Z4163⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u95 95),(R (R Z5365 u84 84) u103 103),(R (R u79 (R Z776 u77 77) 79) u95 95),(R (R u79 (R Z776 u77 77) 79) u95 95)⟩,⟨(R u40 (R u8 Z2049 8) 40),(R Z5819 u103 103),(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,(R u49 Z2908 49),Z4452⟩,⟨⟨Z1148,(R Z5465 u103 103),Z1148,Z1148⟩,⟨Z2274,Z6809,Z2274,Z2274⟩,(R u45 (R u29 Z3121 29) 45),Z4603⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5092,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 (R u93 Z1535 93) 94),(R Z5628 u103 103),(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,⟨(R u49 Z2526 49),(R (R Z7577 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3771⟩,⟨⟨(R u65 Z441 65),Z5183,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1853,(R Z5729 u103 103),Z1853,Z1853⟩,Z2773,(R Z4266 u84 84)⟩,⟨⟨(R Z933 u84 84),(R Z5385 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2157,Z5847,Z2157,Z2157⟩,Z2987,Z4503⟩,⟨⟨Z1203,Z5497,Z1203,Z1203⟩,⟨(R u109 Z2318 109),Z6863,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3317,(R Z4630 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5121,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5653,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),(R (R Z7796 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3854⟩,⟨⟨(R Z509 u76 76),(R Z5324 u84 84),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1924,Z5752,Z1924,Z1924⟩,Z2804,Z4318⟩,⟨⟨(R u28 Z994 28),(R Z5408 u84 84),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z2209,(R (R Z6565 u64 64) u128 128),Z2209,Z2209⟩,Z3029,Z4535⟩,⟨⟨Z1242,Z5537,Z1242,Z1242⟩,⟨(R u109 Z2357 109),(R (R Z6931 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3458,Z4659⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5142,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1762,Z5675,Z1762,Z1762⟩,Z2646,(R Z4126 u84 84)⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R Z5343 u84 84),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u40 Z1983 40),Z5786,(R u40 Z1983 40),(R u40 Z1983 40)⟩,Z2844,Z4378⟩,⟨⟨Z1101,Z5438,Z1101,Z1101⟩,⟨Z2245,Z6750,Z2245,Z2245⟩,Z3052,Z4562⟩,⟨⟨Z1406,Z5576,Z1406,Z1406⟩,⟨(R u109 Z2411 109),Z7082,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3620,Z4691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5077 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 (R u12 Z1433 12) 28),Z5615,(R u28 (R u12 Z1433 12) 28),(R u28 (R u12 Z1433 12) 28)⟩,⟨(R u113 Z2511 113),(R (R Z7387 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3737⟩,⟨⟨(R u79 Z340 79),(R Z5169 u103 103),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u40 Z1824 40),Z5714,(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2748,Z4172⟩,⟨⟨(R u80 Z819 80),(R Z5369 u84 84),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u45 Z2095 45),(R Z5824 u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z2946,Z4462⟩,⟨⟨Z1172,Z5475,Z1172,Z1172⟩,⟨Z2282,Z6820,Z2282,Z2282⟩,(R (R Z3181 u30 30) u64 64),Z4612⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5097,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1555 29),Z5632,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2549 113),(R (R Z7677 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3811⟩,⟨⟨(R u12 Z471 12),Z5191,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1860,Z5735,Z1860,Z1860⟩,Z2777,(R Z4278 u84 84)⟩,⟨⟨Z979,(R Z5389 u84 84),Z979,Z979⟩,⟨Z2165,Z5860,Z2165,Z2165⟩,Z2994,Z4514⟩,⟨⟨(R u8 Z1211 8),Z5501,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2329,(R (R Z6877 u64 64) u128 128),Z2329,Z2329⟩,Z3335,(R Z4636 u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5129,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1712,Z5660,Z1712,Z1712⟩,⟨(R u49 Z2591 49),(R (R Z7832 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3868⟩,⟨⟨(R u79 Z550 79),(R Z5328 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u40 Z1940 40),(R Z5762 u103 103),(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z2815,Z4333⟩,⟨⟨Z999,(R Z5412 u84 84),Z999,Z999⟩,⟨Z2215,Z6713,Z2215,Z2215⟩,Z3033,Z4542⟩,⟨⟨(R (R Z1253 u72 72) u84 84),Z5545,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u109 Z2361 109),(R (R Z6958 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3528,Z4664⟩⟩,⟨⟨⟨(R u8 Z249 8),(R Z5149 u103 103),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1788,(R Z5682 u103 103),Z1788,Z1788⟩,Z2660,Z4132⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R Z5347 u84 84),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u40 Z2032 40),(R Z5792 u103 103),(R u40 Z2032 40),(R u40 Z2032 40)⟩,(R u40 Z2856 40),Z4428⟩,⟨⟨Z1114,Z5448,Z1114,Z1114⟩,⟨(R u12 Z2251 12),Z6758,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3060,Z4572⟩,⟨⟨(R (R Z1410 u89 89) u92 92),Z5593,(R (R Z1410 u89 89) u92 92),(R (R Z1410 u89 89) u92 92)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R (R Z7117 u64 64) u128 128),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3642,Z4704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4722,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z1420 28),Z5602,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R (R Z2482 u104 104) u128 128),Z7248,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3689⟩,⟨⟨Z267,(R Z5157 u103 103),Z267,Z267⟩,⟨Z1811,Z5694,Z1811,Z1811⟩,(R Z2677 u84 84),Z4151⟩,⟨⟨(R Z693 u16 16),(R Z5352 u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u40 (R u8 Z2039 8) 40),Z5799,(R u40 (R u8 Z2039 8) 40),(R u40 (R u8 Z2039 8) 40)⟩,Z2879,Z4435⟩,⟨⟨Z1133,Z5457,Z1133,Z1133⟩,⟨(R u12 Z2258 12),Z6793,(R u12 Z2258 12),(R u12 Z2258 12)⟩,(R Z3099 u128 128),Z4587⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5083 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u94 (R u93 Z1528 93) 94),Z5621,(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,⟨(R u113 Z2516 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3759⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z5175,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨(R u40 Z1835 40),Z5721,(R u40 Z1835 40),(R u40 Z1835 40)⟩,Z2762,Z4180⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5374 u84 84) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z2122 109),(R Z5835 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2970,Z4475⟩,⟨⟨(R (R Z1195 u85 85) u95 95),(R Z5483 u103 103),(R (R Z1195 u85 85) u95 95),(R (R Z1195 u85 85) u95 95)⟩,⟨(R u45 Z2299 45),Z6839,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3233 u64 64),Z4619⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5107 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1606,Z5641,Z1606,Z1606⟩,⟨(R u113 Z2554 113),(R (R Z7740 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3842⟩,⟨⟨Z495,(R Z5316 u84 84),Z495,Z495⟩,⟨(R Z1869 u104 104),Z5743,(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2785,(R Z4303 u84 84)⟩,⟨⟨(R Z985 u84 84),(R (R Z5395 u84 84) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z2180,Z5989,Z2180,Z2180⟩,Z3006,(R Z4523 u103 103)⟩,⟨⟨Z1216,Z5523,Z1216,Z1216⟩,⟨(R u45 Z2334 45),Z6903,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3433,(R Z4644 u103 103)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z5135,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1751,Z5667,Z1751,Z1751⟩,⟨(R u113 Z2612 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3877⟩,⟨⟨(R u79 Z557 79),(R Z5336 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1969,Z5775,Z1969,Z1969⟩,Z2828,Z4347⟩,⟨⟨Z1005,Z5425,Z1005,Z1005⟩,⟨Z2225,Z6724,Z2225,Z2225⟩,Z3042,Z4550⟩,⟨⟨Z1317,(R Z5559 u103 103),Z1317,Z1317⟩,⟨(R u45 Z2383 45),Z6994,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3591,Z4675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4728,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5606,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u49 Z2502 49),(R (R Z7319 u64 64) u128 128),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3715⟩,⟨⟨Z292,Z5161,Z292,Z292⟩,⟨Z1815,Z5700,Z1815,Z1815⟩,(R u49 Z2682 49),(R Z4159 u103 103)⟩,⟨⟨(R u94 (R u80 Z711 80) 94),(R Z5360 u84 84),(R u94 (R u80 Z711 80) 94),(R u94 (R u80 Z711 80) 94)⟩,⟨(R u40 (R u8 Z2045 8) 40),Z5806,(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,(R (R Z2891 u104 104) u128 128),Z4446⟩,⟨⟨Z1137,Z5461,Z1137,Z1137⟩,⟨Z2270,Z6802,Z2270,Z2270⟩,(R (R Z3103 u92 92) u128 128),Z4595⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5087 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u94 (R u93 Z1532 93) 94),(R Z5625 u103 103),(R u94 (R u93 Z1532 93) 94),(R u94 (R u93 Z1532 93) 94)⟩,⟨(R u113 Z2521 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3764⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z5180,(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨Z1847,(R Z5726 u103 103),Z1847,Z1847⟩,Z2770,(R Z4254 u84 84)⟩,⟨⟨(R Z930 u84 84),(R (R Z5382 u84 84) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z2150,Z5841,Z2150,Z2150⟩,Z2983,Z4499⟩,⟨⟨(R (R Z1200 u85 85) u95 95),Z5489,(R (R Z1200 u85 85) u95 95),(R (R Z1200 u85 85) u95 95)⟩,⟨(R u109 Z2313 109),Z6849,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R (R Z3259 u95 95) u125 125) u128 128),(R Z4625 u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5117,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5645,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),Z7776,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3850⟩,⟨⟨(R Z506 u76 76),(R Z5321 u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u109 Z1905 109),Z5748,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2796,(R Z4310 u84 84)⟩,⟨⟨(R u28 Z991 28),(R Z5403 u84 84),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z2185,Z6533,Z2185,Z2185⟩,Z3023,Z4530⟩,⟨⟨(R u8 Z1221 8),Z5532,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u45 Z2338 45),Z6918,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3454,Z4651⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z5139,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1759,Z5671,Z1759,Z1759⟩,(R u113 Z2616 113),Z3881⟩,⟨⟨(R u12 Z569 12),(R Z5340 u84 84),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R Z1974 u104 104),Z5780,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R Z2839 u103 103),Z4362⟩,⟨⟨(R u29 Z1044 29),Z5434,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2238,Z6735,Z2238,Z2238⟩,Z3046,(R Z4558 u103 103)⟩,⟨⟨(R (R Z1357 u89 89) u92 92),Z5573,(R (R Z1357 u89 89) u92 92),(R (R Z1357 u89 89) u92 92)⟩,⟨(R u45 Z2394 45),(R (R Z7021 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3617,Z4684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5074 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5611,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u113 Z2508 113),(R (R Z7361 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3724⟩,⟨⟨(R Z299 u72 72),(R Z5165 u103 103),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1821,Z5711,Z1821,Z1821⟩,(R (R Z2731 u85 85) u125 125),Z4164⟩,⟨⟨(R u80 (R u79 Z806 79) 80),(R Z5366 u84 84),(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u40 (R u8 Z2050 8) 40),(R Z5820 u103 103),(R u40 (R u8 Z2050 8) 40),(R u40 (R u8 Z2050 8) 40)⟩,(R u113 Z2921 113),Z4454⟩,⟨⟨Z1167,Z5467,Z1167,Z1167⟩,⟨Z2276,Z6812,Z2276,Z2276⟩,Z3158,Z4604⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5093,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u94 (R u93 Z1536 93) 94),(R Z5629 u103 103),(R u94 (R u93 Z1536 93) 94),(R u94 (R u93 Z1536 93) 94)⟩,⟨(R u49 Z2527 49),(R (R Z7617 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3793⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z5184,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨Z1854,(R Z5730 u103 103),Z1854,Z1854⟩,Z2774,(R Z4270 u84 84)⟩,⟨⟨Z934,(R Z5386 u84 84),Z934,Z934⟩,⟨Z2158,Z5857,Z2158,Z2158⟩,Z2988,Z4506⟩,⟨⟨(R u8 Z1204 8),Z5498,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u109 Z2319 109),(R (R Z6868 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3318,(R Z4631 u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5122,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5654,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),(R (R Z7822 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3857⟩,⟨⟨(R Z511 u76 76),(R Z5325 u84 84),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u40 Z1925 40),(R Z5753 u103 103),(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z2805,Z4326⟩,⟨⟨Z995,(R Z5409 u84 84),Z995,Z995⟩,⟨Z2210,(R (R Z6567 u64 64) u128 128),Z2210,Z2210⟩,Z3030,Z4536⟩,⟨⟨(R (R Z1248 u72 72) u84 84),Z5538,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u109 Z2358 109),Z6946,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3498,Z4660⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5144,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1763,Z5678,Z1763,Z1763⟩,Z2650,(R Z4128 u84 84)⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R Z5344 u84 84) u103 103),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u40 Z1984 40),Z5787,(R u40 Z1984 40),(R u40 Z1984 40)⟩,(R u40 Z2846 40),Z4410⟩,⟨⟨Z1105,Z5441,Z1105,Z1105⟩,⟨(R u12 Z2246 12),Z6751,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3054,Z4563⟩,⟨⟨(R (R (R Z1407 u89 89) u92 92) u95 95),Z5587,(R (R (R Z1407 u89 89) u92 92) u95 95),(R (R (R Z1407 u89 89) u92 92) u95 95)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z7089,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3632,Z4699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5078 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1474 29),(R Z5617 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2512 113),(R (R Z7391 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3738⟩,⟨⟨(R u79 Z343 79),(R Z5170 u103 103),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u40 Z1825 40),Z5715,(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2749,Z4175⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z5370 u84 84),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u109 Z2110 109),(R Z5825 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2958,Z4463⟩,⟨⟨Z1173,Z5476,Z1173,Z1173⟩,⟨Z2285,Z6823,Z2285,Z2285⟩,(R (R Z3182 u30 30) u64 64),Z4614⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5099,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1557 29),Z5633,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2550 113),(R (R Z7681 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3813⟩,⟨⟨(R u12 Z472 12),Z5192,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1864,Z5738,Z1864,Z1864⟩,Z2779,(R (R Z4282 u84 84) u103 103)⟩,⟨⟨Z980,(R (R Z5391 u84 84) u103 103),Z980,Z980⟩,⟨Z2171,Z5861,Z2171,Z2171⟩,Z2996,Z4515⟩,⟨⟨Z1212,Z5510,Z1212,Z1212⟩,⟨(R u45 Z2330 45),(R (R Z6880 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3337,(R Z4638 u103 103)⟩⟩,⟨⟨⟨Z141,(R Z5130 u103 103),Z141,Z141⟩,⟨Z1735,Z5663,Z1735,Z1735⟩,⟨(R u113 Z2602 113),(R (R Z7836 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3873⟩,⟨⟨(R u79 Z551 79),(R Z5329 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1956,(R Z5764 u103 103),Z1956,Z1956⟩,Z2817,(R Z4338 u103 103)⟩,⟨⟨(R u28 Z1000 28),(R Z5413 u84 84),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z2217,Z6714,Z2217,Z2217⟩,Z3034,Z4543⟩,⟨⟨(R u29 Z1255 29),Z5548,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2362 109),Z6959,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3531,Z4666⟩⟩,⟨⟨⟨(R u8 Z258 8),Z5150,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1789,(R Z5683 u103 103),Z1789,Z1789⟩,Z2665,Z4138⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z5348 u84 84),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u40 (R u8 Z2034 8) 40),(R Z5793 u103 103),(R u40 (R u8 Z2034 8) 40),(R u40 (R u8 Z2034 8) 40)⟩,(R u40 Z2859 40),Z4430⟩,⟨⟨(R Z1116 u30 30),Z5449,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨(R u12 Z2252 12),(R (R Z6763 u64 64) u128 128),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3066,Z4576⟩,⟨⟨(R (R Z1412 u89 89) u95 95),Z5598,(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,⟨Z2435,(R (R Z7144 u64 64) u128 128),Z2435,Z2435⟩,Z3644,Z4706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4723,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5603,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u49 Z2493 49),Z7259,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3690⟩,⟨⟨Z282,Z5158,Z282,Z282⟩,⟨(R Z1812 u103 103),Z5696,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R Z2678 u84 84),Z4152⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5354 u84 84),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u40 (R u8 Z2040 8) 40),Z5803,(R u40 (R u8 Z2040 8) 40),(R u40 (R u8 Z2040 8) 40)⟩,(R (R Z2887 u104 104) u128 128),(R Z4440 u103 103)⟩,⟨⟨Z1134,Z5458,Z1134,Z1134⟩,⟨(R u12 Z2260 12),Z6794,(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R (R Z3100 u92 92) u128 128),(R Z4590 u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5084 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u94 (R u93 Z1529 93) 94),Z5622,(R u94 (R u93 Z1529 93) 94),(R u94 (R u93 Z1529 93) 94)⟩,⟨(R u113 Z2518 113),Z7506,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3760⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z5176,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R u40 Z1836 40),Z5722,(R u40 Z1836 40),(R u40 Z1836 40)⟩,Z2763,Z4183⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5377 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z2128 109),(R Z5837 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2973,Z4479⟩,⟨⟨(R (R Z1196 u85 85) u95 95),(R Z5485 u103 103),(R (R Z1196 u85 85) u95 95),(R (R Z1196 u85 85) u95 95)⟩,⟨(R u45 Z2302 45),Z6841,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R Z3234 u64 64),(R Z4622 u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5109,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5642,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2555 113),Z7748,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3845⟩,⟨⟨Z503,(R Z5317 u84 84),Z503,Z503⟩,⟨(R Z1870 u104 104),Z5744,(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2786,(R Z4304 u84 84)⟩,⟨⟨(R Z986 u84 84),(R Z5398 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2182,Z5993,Z2182,Z2182⟩,Z3011,(R Z4524 u103 103)⟩,⟨⟨(R u8 Z1217 8),Z5526,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u45 Z2335 45),Z6905,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3434,(R Z4646 u103 103)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z5136,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1753,Z5668,Z1753,Z1753⟩,⟨(R u113 Z2613 113),(R (R Z7852 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3878⟩,⟨⟨(R Z562 u76 76),(R Z5337 u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1971 u104 104),Z5776,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2831,Z4350⟩,⟨⟨(R u28 Z1006 28),Z5426,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z2235,Z6725,Z2235,Z2235⟩,Z3043,Z4551⟩,⟨⟨(R u28 Z1321 28),(R Z5560 u103 103),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u45 Z2384 45),(R (R Z7000 u64 64) u128 128),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3613,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4730,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z1426 28),Z5608,(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u49 Z2505 49),(R (R Z7331 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3716⟩,⟨⟨(R Z294 u72 72),Z5162,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1817 u103 103),Z5708,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2708 113),(R Z4160 u103 103)⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z5363 u84 84),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u40 (R u8 Z2046 8) 40),Z5807,(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,(R (R Z2892 u104 104) u128 128),Z4447⟩,⟨⟨Z1140,Z5462,Z1140,Z1140⟩,⟨Z2271,(R (R Z6805 u64 64) u128 128),Z2271,Z2271⟩,(R (R Z3104 u92 92) u128 128),Z4596⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5090,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u94 (R u93 Z1533 93) 94),(R Z5626 u103 103),(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,⟨(R u49 Z2524 49),(R (R Z7565 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3765⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z5181,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1848,(R Z5727 u103 103),Z1848,Z1848⟩,Z2771,(R Z4256 u84 84)⟩,⟨⟨(R Z931 u84 84),(R Z5383 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z2151,Z5842,Z2151,Z2151⟩,Z2984,Z4500⟩,⟨⟨Z1201,Z5495,Z1201,Z1201⟩,⟨(R u109 Z2314 109),Z6850,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R (R Z3260 u95 95) u125 125) u128 128),(R Z4627 u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5118,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5646,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z7781 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3852⟩,⟨⟨(R Z507 u76 76),(R Z5322 u84 84),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u109 Z1906 109),Z5750,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2801,(R Z4312 u84 84)⟩,⟨⟨Z992,(R Z5404 u84 84),Z992,Z992⟩,⟨Z2187,Z6541,Z2187,Z2187⟩,Z3026,Z4531⟩,⟨⟨Z1231,(R Z5534 u103 103),Z1231,Z1231⟩,⟨(R u45 Z2339 45),Z6920,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3455,Z4655⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z5140 u103 103),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1760,(R Z5672 u103 103),Z1760,Z1760⟩,(R u113 Z2617 113),Z3882⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z5341 u84 84),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1975,Z5782,Z1975,Z1975⟩,Z2840,Z4364⟩,⟨⟨(R u29 Z1057 29),(R Z5435 u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2242,Z6742,Z2242,Z2242⟩,Z3049,(R Z4559 u103 103)⟩,⟨⟨Z1360,Z5574,Z1360,Z1360⟩,⟨(R u45 Z2396 45),(R (R Z7030 u64 64) u128 128),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3618,Z4686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5075 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z1431 28),Z5612,(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u113 Z2509 113),(R (R Z7369 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3733⟩,⟨⟨Z300,(R Z5166 u103 103),Z300,Z300⟩,⟨Z1822,Z5712,Z1822,Z1822⟩,Z2734,Z4167⟩,⟨⟨(R u80 (R u79 Z807 79) 80),(R Z5367 u84 84),(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u40 Z2051 40),(R Z5821 u103 103),(R u40 Z2051 40),(R u40 Z2051 40)⟩,(R u113 Z2933 113),Z4458⟩,⟨⟨Z1169,Z5470,Z1169,Z1169⟩,⟨Z2279,Z6814,Z2279,Z2279⟩,(R Z3179 u64 64),Z4608⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5094 u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u94 Z1552 94),(R Z5630 u103 103),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u49 Z2530 49),(R (R Z7622 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3794⟩,⟨⟨Z459,Z5185,Z459,Z459⟩,⟨Z1858,(R Z5731 u103 103),Z1858,Z1858⟩,Z2775,(R Z4272 u84 84)⟩,⟨⟨Z941,(R Z5387 u84 84),Z941,Z941⟩,⟨Z2159,Z5858,Z2159,Z2159⟩,Z2991,Z4507⟩,⟨⟨(R u8 Z1207 8),Z5499,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u109 Z2322 109),Z6870,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3331,(R Z4634 u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5125,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5655 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2587 49),(R (R Z7829 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3861⟩,⟨⟨Z512,(R Z5326 u84 84),Z512,Z512⟩,⟨(R u40 Z1936 40),Z5755,(R u40 Z1936 40),(R u40 Z1936 40)⟩,Z2807,Z4327⟩,⟨⟨(R u28 Z997 28),(R Z5410 u84 84),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z2211,Z6573,Z2211,Z2211⟩,Z3031,Z4538⟩,⟨⟨(R Z1251 u72 72),Z5539,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u109 Z2359 109),Z6947,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3505,Z4662⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z5145,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1765,(R Z5680 u103 103),Z1765,Z1765⟩,Z2651,Z4130⟩,⟨⟨(R u12 Z580 12),(R Z5345 u84 84),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u40 Z1987 40),(R Z5789 u103 103),(R u40 Z1987 40),(R u40 Z1987 40)⟩,(R u40 Z2850 40),Z4422⟩,⟨⟨Z1108,Z5444,Z1108,Z1108⟩,⟨Z2248,Z6754,Z2248,Z2248⟩,Z3055,Z4564⟩,⟨⟨(R (R (R Z1408 u89 89) u92 92) u95 95),Z5588,(R (R (R Z1408 u89 89) u92 92) u95 95),(R (R (R Z1408 u89 89) u92 92) u95 95)⟩,⟨(R u109 Z2420 109),Z7101,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3633,Z4700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5079 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1475 29),Z5618,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2513 113),(R (R Z7394 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3741⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5171 u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u40 Z1829 40),Z5716,(R u40 Z1829 40),(R u40 Z1829 40)⟩,Z2750,Z4176⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5371 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z2115 109),(R Z5826 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2959,Z4466⟩,⟨⟨Z1180,Z5477,Z1180,Z1180⟩,⟨(R Z2290 u76 76),Z6824,(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R (R Z3205 u125 125) u128 128),Z4615⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5101,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1564 29),Z5638,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2551 113),(R (R Z7686 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3821⟩,⟨⟨(R u12 Z475 12),(R Z5313 u84 84),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R Z1865 u104 104),Z5739,(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2782,(R Z4294 u84 84)⟩,⟨⟨Z982,(R (R Z5392 u84 84) u103 103),Z982,Z982⟩,⟨Z2174,Z5862,Z2174,Z2174⟩,Z2997,Z4518⟩,⟨⟨(R u8 Z1213 8),Z5512,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u45 Z2331 45),(R (R Z6882 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3339,(R Z4639 u103 103)⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z5131,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1737,(R Z5664 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2603 113),(R (R Z7839 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3874⟩,⟨⟨Z554,(R Z5333 u84 84),Z554,Z554⟩,⟨Z1957,(R Z5765 u103 103),Z1957,Z1957⟩,Z2818,Z4342⟩,⟨⟨Z1001,(R Z5415 u84 84),Z1001,Z1001⟩,⟨Z2220,Z6717,Z2220,Z2220⟩,Z3035,Z4544⟩,⟨⟨Z1307,(R Z5551 u103 103),Z1307,Z1307⟩,⟨(R u109 Z2363 109),Z6973,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3533,Z4667⟩⟩,⟨⟨⟨(R u8 Z261 8),Z5151,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1791,(R Z5684 u103 103),Z1791,Z1791⟩,Z2666,Z4143⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5349 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u40 Z2035 40),(R Z5794 u103 103),(R u40 Z2035 40),(R u40 Z2035 40)⟩,Z2867,Z4431⟩,⟨⟨(R Z1117 u30 30),Z5454,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z2254,Z6769,Z2254,Z2254⟩,Z3081,Z4579⟩,⟨⟨(R u28 Z1414 28),Z5599,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7157 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3649,Z4707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4724,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z1422 28),Z5604,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u49 Z2497 49),(R (R Z7277 u64 64) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3708⟩,⟨⟨Z283,Z5159,Z283,Z283⟩,⟨(R Z1813 u103 103),Z5698,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z2679 u84 84),Z4155⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5357 u84 84),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u40 (R u8 Z2043 8) 40),Z5804,(R u40 (R u8 Z2043 8) 40),(R u40 (R u8 Z2043 8) 40)⟩,(R Z2889 u104 104),Z4442⟩,⟨⟨(R u94 Z1135 94),Z5459,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u12 Z2261 12),Z6797,(R u12 Z2261 12),(R u12 Z2261 12)⟩,(R (R Z3101 u92 92) u128 128),(R Z4591 u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5085 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u94 (R u93 Z1530 93) 94),Z5623,(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,⟨(R u113 Z2519 113),Z7507,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3762⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z5177,(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨(R u40 Z1837 40),Z5723,(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z2764,Z4184⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5380 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2133,Z5839,Z2133,Z2133⟩,Z2975,(R Z4484 u103 103)⟩,⟨⟨(R (R Z1198 u85 85) u95 95),(R Z5486 u103 103),(R (R Z1198 u85 85) u95 95),(R (R Z1198 u85 85) u95 95)⟩,⟨(R u45 Z2306 45),Z6842,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3235 u64 64),(R Z4623 u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5112,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u94 (R u80 Z1646 80) 94),Z5643,(R u94 (R u80 Z1646 80) 94),(R u94 (R u80 Z1646 80) 94)⟩,⟨(R u113 Z2556 113),(R (R Z7753 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3847⟩,⟨⟨Z504,(R Z5318 u84 84),Z504,Z504⟩,⟨Z1871,Z5745,Z1871,Z1871⟩,Z2787,(R Z4306 u84 84)⟩,⟨⟨Z988,(R Z5400 u84 84),Z988,Z988⟩,⟨Z2183,Z6001,Z2183,Z2183⟩,Z3016,Z4526⟩,⟨⟨(R u8 Z1218 8),Z5527,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u45 Z2336 45),Z6911,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3451,(R Z4647 u103 103)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z5137,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1755,Z5669,Z1755,Z1755⟩,(R u113 Z2614 113),Z3879⟩,⟨⟨(R u12 Z567 12),(R Z5338 u84 84),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1972 u104 104),Z5777,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R Z2834 u103 103),Z4354⟩,⟨⟨(R u28 Z1007 28),Z5430,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z2236,(R (R Z6730 u64 64) u128 128),Z2236,Z2236⟩,Z3044,Z4555⟩,⟨⟨(R u28 Z1322 28),(R Z5564 u103 103),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u45 Z2385 45),Z7002,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3614,Z4679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4731,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u28 (R u12 Z1427 12) 28),(R Z5609 u103 103),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u113 Z2506 113),(R (R Z7342 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3719⟩,⟨⟨(R Z295 u72 72),Z5163,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1818,(R Z5709 u103 103),Z1818,Z1818⟩,(R u113 Z2713 113),Z4162⟩,⟨⟨(R u80 (R u79 Z757 79) 80),(R Z5364 u84 84),(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨(R u40 (R u8 Z2048 8) 40),(R Z5817 u103 103),(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,(R u49 Z2895 49),Z4451⟩,⟨⟨(R Z1144 u85 85),Z5464,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2273,Z6806,Z2273,Z2273⟩,(R u45 (R u29 Z3115 29) 45),Z4599⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5091,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u94 (R u93 Z1534 93) 94),(R Z5627 u103 103),(R u94 (R u93 Z1534 93) 94),(R u94 (R u93 Z1534 93) 94)⟩,⟨(R u49 Z2525 49),Z7572,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3769⟩,⟨⟨(R u65 Z434 65),Z5182,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1852,(R Z5728 u103 103),Z1852,Z1852⟩,Z2772,(R Z4262 u84 84)⟩,⟨⟨(R Z932 u84 84),(R Z5384 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z2156,Z5843,Z2156,Z2156⟩,Z2986,Z4502⟩,⟨⟨Z1202,Z5496,Z1202,Z1202⟩,⟨(R u109 Z2315 109),(R (R Z6855 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R (R Z3261 u95 95) u125 125) u128 128),(R Z4628 u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5119 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5650,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),(R (R Z7786 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3853⟩,⟨⟨(R Z508 u76 76),(R Z5323 u84 84),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R Z1920 u103 103),Z5751,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2802,Z4313⟩,⟨⟨Z993,(R Z5407 u84 84),Z993,Z993⟩,⟨Z2189,Z6543,Z2189,Z2189⟩,Z3028,Z4534⟩,⟨⟨Z1236,Z5535,Z1236,Z1236⟩,⟨(R u109 Z2356 109),Z6926,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3456,Z4656⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5141,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1761,Z5674,Z1761,Z1761⟩,Z2628,Z3885⟩,⟨⟨(R u12 Z574 12),(R Z5342 u84 84),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R Z1976 u104 104),Z5783,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u40 Z2843 40),Z4366⟩,⟨⟨Z1095,Z5436,Z1095,Z1095⟩,⟨Z2243,(R (R Z6747 u64 64) u128 128),Z2243,Z2243⟩,Z3051,(R Z4560 u103 103)⟩,⟨⟨Z1380,Z5575,Z1380,Z1380⟩,⟨(R u109 Z2409 109),(R (R Z7067 u64 64) u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3619,Z4687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5076 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 (R u12 Z1432 12) 28),Z5614,(R u28 (R u12 Z1432 12) 28),(R u28 (R u12 Z1432 12) 28)⟩,⟨(R u113 Z2510 113),(R (R Z7382 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3735⟩,⟨⟨(R u8 Z310 8),(R Z5168 u103 103),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u40 Z1823 40),Z5713,(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z2743,Z4171⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R Z5368 u84 84),(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u45 Z2084 45),(R Z5822 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z2942 u89 89) u125 125),Z4460⟩,⟨⟨Z1171,(R Z5473 u103 103),Z1171,Z1171⟩,⟨Z2280,(R (R Z6817 u64 64) u128 128),Z2280,Z2280⟩,(R (R Z3180 u30 30) u64 64),Z4611⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5096,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1554 29),(R Z5631 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2532 49),(R (R Z7659 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3810⟩,⟨⟨(R u12 Z460 12),Z5189,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1859,Z5732,Z1859,Z1859⟩,Z2776,(R Z4274 u84 84)⟩,⟨⟨Z960,(R Z5388 u84 84),Z960,Z960⟩,⟨Z2164,Z5859,Z2164,Z2164⟩,Z2993,Z4511⟩,⟨⟨(R u8 Z1209 8),Z5500,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z6873 u64 64) u128 128),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3333,(R Z4635 u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5128,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5658,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2590 49),(R (R Z7831 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3866⟩,⟨⟨(R u12 Z522 12),(R Z5327 u84 84),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u40 Z1937 40),(R Z5761 u103 103),(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z2810,Z4330⟩,⟨⟨(R u28 Z998 28),(R Z5411 u84 84),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z2212,(R (R Z6649 u64 64) u128 128),Z2212,Z2212⟩,Z3032,Z4540⟩,⟨⟨(R (R Z1252 u72 72) u84 84),(R Z5543 u103 103),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u109 Z2360 109),Z6952,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3506,Z4663⟩⟩,⟨⟨⟨Z247,Z5148,Z247,Z247⟩,⟨Z1770,(R Z5681 u103 103),Z1770,Z1770⟩,Z2659,Z4131⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R Z5346 u84 84),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z2003,(R Z5790 u103 103),Z2003,Z2003⟩,(R u40 Z2852 40),Z4426⟩,⟨⟨Z1111,Z5445,Z1111,Z1111⟩,⟨(R u12 Z2249 12),Z6755,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u28 Z3056 28),Z4567⟩,⟨⟨(R (R (R Z1409 u89 89) u92 92) u95 95),Z5592,(R (R (R Z1409 u89 89) u92 92) u95 95),(R (R (R Z1409 u89 89) u92 92) u95 95)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z7106 u64 64) u128 128),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3639,Z4703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5080 u84 84) u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u29 Z1483 29) u30 30),Z5619,(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,⟨(R u113 Z2514 113),Z7489,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3756⟩,⟨⟨(R u8 Z354 8),Z5172,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u40 Z1830 40),(R Z5717 u103 103),(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z2754,Z4178⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5372 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z2116 109),(R Z5827 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2962,Z4467⟩,⟨⟨Z1181,(R Z5481 u103 103),Z1181,Z1181⟩,⟨(R Z2291 u76 76),Z6825,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3211,Z4616⟩⟩,⟨⟨⟨Z87,Z5104,Z87,Z87⟩,⟨(R u29 Z1566 29),Z5639,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2552 113),Z7734,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3823⟩,⟨⟨Z478,(R Z5314 u84 84),Z478,Z478⟩,⟨(R Z1866 u104 104),Z5740,(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2783,(R Z4296 u84 84)⟩,⟨⟨(R Z983 u84 84),(R (R Z5393 u84 84) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z2176,Z5864,Z2176,Z2176⟩,Z2999,Z4519⟩,⟨⟨Z1214,(R Z5513 u103 103),Z1214,Z1214⟩,⟨(R u45 Z2332 45),(R (R Z6883 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3393,(R Z4640 u103 103)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z5132,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1749,Z5665,Z1749,Z1749⟩,⟨(R u113 Z2604 113),(R (R Z7841 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3875⟩,⟨⟨(R u79 Z555 79),(R Z5334 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1960,(R Z5766 u103 103),Z1960,Z1960⟩,Z2820,Z4343⟩,⟨⟨(R u28 Z1003 28),(R Z5416 u84 84),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z2223,Z6719,Z2223,Z2223⟩,Z3037,Z4546⟩,⟨⟨(R u28 Z1309 28),Z5553,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u109 Z2364 109),(R (R Z6981 u64 64) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3536,Z4668⟩⟩,⟨⟨⟨(R u8 Z262 8),Z5152,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1799,(R Z5686 u103 103),Z1799,Z1799⟩,Z2671,Z4146⟩,⟨⟨Z671,(R Z5350 u84 84),Z671,Z671⟩,⟨(R u40 (R u8 Z2037 8) 40),(R Z5795 u103 103),(R u40 (R u8 Z2037 8) 40),(R u40 (R u8 Z2037 8) 40)⟩,Z2870,Z4432⟩,⟨⟨(R Z1119 u30 30),Z5455,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u12 Z2255 12),Z6773,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3086,Z4583⟩,⟨⟨(R u28 (R u12 Z1416 12) 28),(R Z5600 u103 103),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u80 Z2468 80),(R (R Z7187 u64 64) u128 128),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3680,Z4710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19105 ok19105)
