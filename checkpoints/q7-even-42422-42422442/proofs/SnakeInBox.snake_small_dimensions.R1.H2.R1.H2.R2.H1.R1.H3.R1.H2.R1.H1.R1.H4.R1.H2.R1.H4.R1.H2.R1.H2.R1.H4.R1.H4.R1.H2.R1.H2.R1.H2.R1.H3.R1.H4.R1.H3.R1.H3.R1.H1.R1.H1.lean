import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s39820 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249067233) (lf 8707746005082144538672) (lf 57349)) (node (lf 6510092313) (lf 1144001175226966046) (lf 6510092313) (lf 6510092313)) (node (lf 4094074925) (lf 7527136372163099492404) (lf 4094074925) (lf 4094074925)) (node (lf 1810587) (lf 2097403) (lf 1810587) (lf 1810587))) (node (node (lf 13356032135) (lf 3424567) (lf 114362497499206) (lf 13356032135)) (node (lf 1044936280432214152) (lf 1008923970718318659) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 97926090784102505085681668) (lf 10403020812) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876163) (lf 6789194529629104635916) (lf 1876163) (lf 1876163))) (node (node (lf 10134659219) (lf 3211625) (lf 10134659219) (lf 10134659219)) (node (lf 8781442908838841073806) (lf 117659824472116) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1925323) (lf 140754333909014) (lf 1925323) (lf 1925323)) (node (lf 1908937) (lf 1153022669609173012) (lf 1908937) (lf 1908937))) (node (node (lf 6715326495144419672198) (lf 13690830883) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968320663) (lf 9371909843336049639448) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101206733) (lf 16845832248) (lf 15101206733) (lf 15101206733)) (node (lf 13724904574675183108148) (lf 1153018272636338212) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1204363) (lf 3514795) (lf 9003074054247129382960) (lf 1204363)) (node (lf 15369347237) (lf 900815593925050414) (lf 15369347237) (lf 15369347237)) (node (lf 8523358271) (lf 9371900858127027437632) (lf 8523358271) (lf 8523358271)) (node (lf 6241820749) (lf 140753864188020) (lf 6241820749) (lf 6241820749))) (node (node (lf 900803497552822404) (lf 3473729) (lf 129757942218856) (lf 900803497552822404)) (node (lf 59926403964965) (lf 139648178307096) (lf 59926403964965) (lf 59926403964965)) (node (lf 1630279) (lf 1130504671069667342) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 17181016076) (lf 7047258181) (lf 7047258181))) (node (node (lf 83417800140907063963435012) (lf 3449251) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282405043) (lf 112163608428616) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114947084) (lf 882796796832153638) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900154029) (lf 6125057705276382412822) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3825410057) (lf 17046683715) (lf 3825410057) (lf 3825410057)) (node (lf 106115288719541) (lf 7084324430306089467934) (lf 106115288719541) (lf 106115288719541)) (node (lf 64327135043605) (lf 1062957274601717828) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 127554355527716) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630814725) (lf 3277079) (lf 8560226100085774745656) (lf 4630814725)) (node (lf 11745419399) (lf 1144021519816441908) (lf 11745419399) (lf 11745419399)) (node (lf 17114325151) (lf 882790748243132424) (lf 17114325151) (lf 17114325151)) (node (lf 8523604055) (lf 7305658325498614562824) (lf 8523604055) (lf 8523604055))) (node (node (lf 9887797121270128132100) (lf 3244363) (lf 9003074085033454960744) (lf 9887797121270128132100)) (node (lf 97318390243469) (lf 100066161770526) (lf 97318390243469) (lf 97318390243469)) (node (lf 40136939708425) (lf 140754333843470) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 8707655914397899292686) (lf 15369543845) (lf 15369543845))) (node (node (lf 117110136348821) (lf 3539327) (lf 117110136348821) (lf 117110136348821)) (node (lf 64324987297813) (lf 6346382606463792283672) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117504253868195217548) (lf 1130538757541249062) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773452463) (lf 7231952421693516349462) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269907) (lf 711654507528044572) (lf 1269907) (lf 1269907)) (node (lf 12953526425) (lf 7379562407478526738462) (lf 12953526425) (lf 12953526425)) (node (lf 1098999269653250196) (lf 1062958374113345606) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577798329) (lf 7231952430489609371686) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 4764803079) (lf 3162407) (lf 9076689904751377694788) (lf 4764803079)) (node (lf 15637733513) (lf 1008911876090257472) (lf 15637733513) (lf 15637733513)) (node (lf 1153027620096901296) (lf 1130538755527983112) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 141302345490641) (lf 130851011411976) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 25840603750407) (lf 3391835) (lf 25840603750407) (lf 25840603750407)) (node (lf 26941189316623) (lf 123156845821996) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035269) (lf 792718756635082774) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 1153052356020912142) (lf 15638257831) (lf 15638257831))) (node (node (lf 84022336846697872777953286) (lf 11678277678) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857885867424645268) (lf 7527055291976643887128) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16040681615) (lf 1130533260654116912) (lf 16040681615) (lf 16040681615)) (node (lf 1657385142991847472) (lf 135249997512726) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 86441664369572064459407374) (lf 774708756708950046) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564851) (lf 8265042159511796252716) (lf 1564851) (lf 1564851)) (node (lf 999917328870719638) (lf 1071971070926241872) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 208914994659388) (lf 134151559610406) (lf 208914994659388) (lf 208914994659388))))) (node (node (node (node (lf 548871) (lf 141304291655872) (lf 108863462883376) (lf 548871)) (node (lf 1351843) (lf 819749701120606252) (lf 1351843) (lf 1351843)) (node (lf 499757) (lf 7822320306140008218676) (lf 499757) (lf 499757)) (node (lf 1826971) (lf 1130534363923857512) (lf 1826971) (lf 1826971))) (node (node (lf 9740205143286557491204) (lf 3211577) (lf 130855172161606) (lf 9740205143286557491204)) (node (lf 3154468875) (lf 85772107743256) (lf 3154468875) (lf 3154468875)) (node (lf 117111747322053) (lf 1062934733606715404) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 8707691942095406694412) (lf 1892547) (lf 1892547))) (node (node (lf 14161207443) (lf 3375473) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 109963377180726) (lf 1450033) (lf 1450033)) (node (lf 44535388921925) (lf 891802896575283236) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960523) (lf 1153030366190682132) (lf 7449960523) (lf 7449960523))) (node (node (lf 7896026205551489900678) (lf 14228414548) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076626847213796245654) (lf 9371657643955939688476) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728595) (lf 1130537659237564472) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 8560118002699601379364) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597587) (lf 3260681) (lf 1153056756349190192) (lf 1597587)) (node (lf 99517413499013) (lf 954870335063883822) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 2056219) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 1152999579059339272) (lf 6241755165) (lf 6241755165))) (node (node (lf 5033517067) (lf 3195205) (lf 17181769832) (lf 5033517067)) (node (lf 59926403915789) (lf 98966515908636) (lf 59926403915789) (lf 59926403915789)) (node (lf 12027736542807803314182) (lf 1130512367651176462) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564549) (lf 6051207674188580175886) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516071190675) (lf 3391869) (lf 99516071190675) (lf 99516071190675)) (node (lf 16308953267) (lf 139651399532616) (lf 16308953267) (lf 16308953267)) (node (lf 114912724082829) (lf 936839992360697894) (lf 114912724082829) (lf 114912724082829)) (node (lf 1067481769849749676) (lf 90170020102166) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 101715094446217) (lf 774708756306296856) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526455) (lf 8264916051025648255006) (lf 12953526455) (lf 12953526455)) (node (lf 102762974726246480931749908) (lf 1098986071620747332) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577781975) (lf 135250937036836) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221568645) (lf 3522845) (lf 129754720993336) (lf 13221568645)) (node (lf 100617059360903) (lf 954863187500105782) (lf 100617059360903) (lf 100617059360903)) (node (lf 11806208975238779568176) (lf 936833943771676680) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843423) (lf 8707655911099364409352) (lf 1843423) (lf 1843423))) (node (node (lf 112711552835723) (lf 3440973) (lf 1153055660864077932) (lf 112711552835723)) (node (lf 130304007577741) (lf 116558836432926) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874309) (lf 1130500273425743892) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986815079) (lf 107761669537806) (lf 7986815079) (lf 7986815079))) (node (node (lf 7822230218758660702340) (lf 10939990040) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322573461) (lf 6346391613663047041048) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707854109071898083468) (lf 882802294390292528) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976937) (lf 8707691947592964833302) (lf 7449976937) (lf 7449976937))) (node (node (lf 4093878285) (lf 810737553593761820) (lf 4093878285) (lf 4093878285)) (node (lf 499763) (lf 7822338308443889827870) (lf 499763) (lf 499763)) (node (lf 12618104422856248672326) (lf 1098987171132375110) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248886969) (lf 7674728331454972461094) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 2617434119) (lf 3309863) (lf 8707800059272789360708) (lf 2617434119)) (node (lf 12416491657) (lf 918844288233209928) (lf 12416491657) (lf 12416491657)) (node (lf 614467) (lf 698139315498287116) (lf 614467) (lf 614467)) (node (lf 140752589668572) (lf 1153051256106614792) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 1215997190170861574) (lf 3318163) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 61026049777679) (lf 105564793733166) (lf 61026049777679) (lf 61026049777679)) (node (lf 936859236700815496) (lf 891797948437413910) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577781959) (lf 9002686729286012026900) (lf 16577781959) (lf 16577781959))) (node (node (lf 118207768879251) (lf 12080144436) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772698647) (lf 8264952076524132401176) (lf 31339772698647) (lf 31339772698647)) (node (lf 1071978771065159878) (lf 1130537658700693552) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16577896691) (lf 1153056754604359702) (lf 16577896691) (lf 16577896691))) (node (node (lf 999903581552459926) (lf 810734798842003486) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1466539) (lf 7084369475098456277038) (lf 1466539) (lf 1466539)) (node (lf 9076798001593970114710) (lf 1130538760359821392) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720444884563640414) (lf 1153052357631524902) (lf 1720444884563640414) (lf 1720444884563640414))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 127555160834096) (lf 1138821)) (node (lf 1351717) (lf 900827139401121836) (lf 1351717) (lf 1351717)) (node (lf 12953559197) (lf 9371954894725486215220) (lf 12953559197) (lf 12953559197)) (node (lf 2056395) (lf 1071986461069115419) (lf 2056395) (lf 2056395))) (node (node (lf 1188989885655097348) (lf 3359035) (lf 127557308317776) (lf 1188989885655097348)) (node (lf 15772000427) (lf 98966247473176) (lf 15772000427) (lf 15772000427)) (node (lf 125908377247941) (lf 1130537656284774412) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 108861046964236) (lf 1925283) (lf 1925283))) (node (node (lf 15944596496403) (lf 3195253) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362477613) (lf 123157516910646) (lf 4362477613) (lf 4362477613)) (node (lf 59928551710733) (lf 1044925283906158628) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943787) (lf 135249863294996) (lf 16040943787) (lf 16040943787))) (node (node (lf 13745439023113) (lf 14362632278) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558581) (lf 8264916049926136627228) (lf 35737953558581) (lf 35737953558581)) (node (lf 14295916691) (lf 1130512371275055172) (lf 14295916691) (lf 14295916691)) (node (lf 69826975260759) (lf 1153022670682914852) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1409359877) (lf 3195149) (lf 8707746009480191049784) (lf 1409359877)) (node (lf 30239724199943) (lf 819754099167117364) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575599) (lf 1130484879457419272) (lf 12953575599) (lf 12953575599)) (node (lf 15101304989) (lf 6124994647185017716744) (lf 15101304989) (lf 15101304989))) (node (node (lf 11476787339) (lf 3162439) (lf 17181802604) (lf 11476787339)) (node (lf 90673421238059478307651596) (lf 112160655638556) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13490512007) (lf 16845488142) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 7305649321597894688782) (lf 16443580645) (lf 16443580645))) (node (node (lf 86321931657349) (lf 3506557) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339638579237) (lf 139651667968076) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306155323589) (lf 1044926383417786406) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 9076536757075279380502) (lf 1957999) (lf 1957999))) (node (node (lf 828746454143238280) (lf 819738699561877528) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1515703) (lf 9371729702649489375262) (lf 1515703) (lf 1515703)) (node (lf 134705007206597) (lf 140754334285892) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310421687) (lf 9003074047650059616292) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 11074183301) (lf 3211553) (lf 8781695115361749106744) (lf 11074183301)) (node (lf 12416508069) (lf 1144014369366499382) (lf 12416508069) (lf 12416508069)) (node (lf 106115557171377) (lf 1044920334828765192) (lf 106115557171377) (lf 106115557171377)) (node (lf 17114587351) (lf 7674728314962298044424) (lf 17114587351) (lf 17114587351))) (node (node (lf 112711552966797) (lf 3391829) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936768500368374268044) (lf 95669054717996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12101424440460528091144) (lf 10403086356) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7449927751) (lf 108861181181966) (lf 7449927751) (lf 7449927751))) (node (node (lf 47830433718291) (lf 10469531676) (lf 47830433718291) (lf 47830433718291)) (node (lf 103915996881045) (lf 7379409281792660979736) (lf 103915996881045) (lf 103915996881045)) (node (lf 14966988999) (lf 936845489918836784) (lf 14966988999) (lf 14966988999)) (node (lf 7449747505) (lf 8707745990788493377558) (lf 7449747505) (lf 7449747505))) (node (node (lf 846763051944411276) (lf 864776894858919964) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516123) (lf 7084360466799689891884) (lf 516123) (lf 516123)) (node (lf 103367511432038389123694614) (lf 140750777180230) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140753999036600) (lf 1153029267886997542) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 10134560903) (lf 3457325) (lf 129755526299716) (lf 10134560903)) (node (lf 15637881009) (lf 954875276826345539) (lf 15637881009) (lf 15637881009)) (node (lf 1663171) (lf 747682759690207244) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 6051198665889813790732) (lf 843877) (lf 843877))) (node (node (lf 11745222795) (lf 3514795) (lf 11745222795) (lf 11745222795)) (node (lf 97318524510375) (lf 117659421818926) (lf 97318524510375) (lf 97318524510375)) (node (lf 1044949476249731208) (lf 16845553686) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1908841) (lf 8707601874500905631764) (lf 1908841) (lf 1908841))) (node (node (lf 100615582834823) (lf 13087719478) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424633159703) (lf 7822284261949826400280) (lf 65424633159703) (lf 65424633159703)) (node (lf 1071978771065127054) (lf 140749300785200) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16577880243) (lf 91270471270436) (lf 16577880243) (lf 16577880243))) (node (node (lf 4362330141) (lf 878307491057238046) (lf 4362330141) (lf 4362330141)) (node (lf 2056363) (lf 7527136368864564609070) (lf 2056363) (lf 2056363)) (node (lf 778315) (lf 15838961772) (lf 778315) (lf 778315)) (node (lf 14093884494345342271550) (lf 8707691961886615994416) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 135251742343216) (lf 1138823)) (node (lf 10773348923200854310916) (lf 1008900885470511148) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1564735) (lf 9371810780636921724982) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 140753326931995) (lf 6510321749) (lf 6510321749))) (node (node (lf 10268778629) (lf 3522875) (lf 135253889826896) (lf 10268778629)) (node (lf 8633859947400709554314) (lf 112160387203096) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7822338331541218279556) (lf 747682759824424974) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 127552744914956) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 46731190542357) (lf 3211639) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953460909) (lf 116561118134336) (lf 12953460909) (lf 12953460909)) (node (lf 59928551661581) (lf 140748495478820) (lf 59928551661581) (lf 59928551661581)) (node (lf 893005) (lf 9003074038853966594068) (lf 893005) (lf 893005))) (node (node (lf 31337759301641) (lf 15033172035) (lf 31337759301641) (lf 31337759301641)) (node (lf 1405158271937331252) (lf 7527172387765978988572) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 8929188018558074372242) (lf 13154607172) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13798732086116386390070) (lf 108862657576996) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 2483134469) (lf 3293455) (lf 1153029269094957112) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 900827139937992756) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12819292319) (lf 747682759421771784) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 8707538817509052563464) (lf 1826911) (lf 1826911))) (node (node (lf 24740957888523) (lf 3342663) (lf 135256305746036) (lf 24740957888523)) (node (lf 97318390292621) (lf 139648446742556) (lf 97318390292621) (lf 97318390292621)) (node (lf 8486466154191170060422) (lf 1130533258372415502) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 91268994875406) (lf 15906676933) (lf 15906676933))) (node (node (lf 117108257235077) (lf 3408255) (lf 117108257235077) (lf 117108257235077)) (node (lf 64324987412501) (lf 123159664394326) (lf 64324987412501) (lf 64324987412501)) (node (lf 130306155323533) (lf 1071947981182058534) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718443) (lf 6789194535126662774806) (lf 17114718443) (lf 17114718443))) (node (node (lf 253979) (lf 954846689523949592) (lf 253979) (lf 253979)) (node (lf 12953526453) (lf 8264952079822667284510) (lf 12953526453) (lf 12953526453)) (node (lf 990909030104334484) (lf 13288824902) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577896681) (lf 7231916401692590342182) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1105927) (lf 3227941) (lf 7674737355146901635140) (lf 1105927)) (node (lf 11879637129) (lf 918839882200670272) (lf 11879637129) (lf 11879637129)) (node (lf 9445602264933595545776) (lf 1071941932593037320) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17114587295) (lf 114358336749576) (lf 17114587295) (lf 17114587295))) (node (node (lf 918828892453707914) (lf 3424599) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8707709974640019669132) (lf 109962706092076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 110514274869385) (lf 1071941933398343700) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 135249460641806) (lf 6912794663) (lf 6912794663))) (node (node (lf 30238650327059) (lf 13087522846) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424759972) (lf 8264916047727113371672) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14966988943) (lf 1044931880975925296) (lf 14966988943) (lf 14966988943)) (node (lf 7047094321) (lf 114359276273686) (lf 7047094321) (lf 7047094321))) (node (node (lf 8117414155484147122316) (lf 918841536836894748) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548467) (lf 8264952087519248678956) (lf 1548467) (lf 1548467)) (node (lf 135804653068487) (lf 1044949473161969744) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056427) (lf 8707800042780114944038) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208351879) (lf 3391797) (lf 17181474884) (lf 11208351879)) (node (lf 1044936280432230564) (lf 963886874261880899) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 42336097181701) (lf 891797947766325260) (lf 42336097181701) (lf 42336097181701)) (node (lf 106994141370981130044981282) (lf 8707601870102859120652) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11745353871) (lf 3260771) (lf 11745353871) (lf 11745353871)) (node (lf 105015105872015) (lf 105565196386356) (lf 105015105872015) (lf 105015105872015)) (node (lf 12175328511995280900106) (lf 1130534358420930582) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15638257865) (lf 8707655917696434176020) (lf 15638257865) (lf 15638257865))) (node (node (lf 118208171532435) (lf 13087801408) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730988573316399126) (lf 7896107267041817853976) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5436448841) (lf 1130512370469748792) (lf 5436448841) (lf 5436448841)) (node (lf 7852679253) (lf 6789194542823244169252) (lf 7852679253) (lf 7852679253))) (node (node (lf 6510092319) (lf 963857187447791646) (lf 6510092319) (lf 6510092319)) (node (lf 4362575925) (lf 7084369478396991160372) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 16846323828) (lf 1827037) (lf 1827037)) (node (lf 9445881521099734106334) (lf 1153022671488221232) (lf 9445881521099734106334) (lf 9445881521099734106334)))))) (node (node (node (node (node (lf 155653) (lf 17249067201) (lf 9002893910262034235440) (lf 155653)) (node (lf 1297089473536032792) (lf 783720904101576748) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 4094074909) (lf 7896071253637961613364) (lf 4094074909) (lf 4094074909)) (node (lf 1827027) (lf 1062977065811017832) (lf 1827027) (lf 1827027))) (node (node (lf 7305658333200028598407) (lf 3506487) (lf 8707800060372300988486) (lf 7305658333200028598407)) (node (lf 1400875) (lf 1144031961552699459) (lf 1400875) (lf 1400875)) (node (lf 97926681079912863791333380) (lf 16845471756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 7674638245168773726220) (lf 1876131) (lf 1876131))) (node (node (lf 12013707411) (lf 3309929) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715651726) (lf 123157382692916) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1663115) (lf 747687708499165220) (lf 1663115) (lf 1663115)) (node (lf 1925227) (lf 107762072190996) (lf 1925227) (lf 1925227))) (node (node (lf 7895918115861830975622) (lf 13691543628) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7010591510958326464662) (lf 6346391615862070296604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101206729) (lf 1130531062167699512) (lf 15101206729) (lf 15101206729)) (node (lf 16443662549) (lf 7231952429390097743908) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1335435) (lf 3547567) (lf 1153051258790969392) (lf 1335435)) (node (lf 12148056197) (lf 900827139535339566) (lf 12148056197) (lf 12148056197)) (node (lf 4228309039) (lf 9371909865326282195008) (lf 4228309039) (lf 4228309039)) (node (lf 761941) (lf 76974940848136) (lf 761941) (lf 761941))) (node (node (lf 1138699) (lf 3522881) (lf 130857453863016) (lf 1138699)) (node (lf 26941055082509) (lf 86871887822876) (lf 26941055082509) (lf 26941055082509)) (node (lf 56630687899719) (lf 882790748645785614) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047258149) (lf 8707908114877520871436) (lf 7047258149) (lf 7047258149))) (node (node (lf 83418980840616371656237074) (lf 3187075) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12148170899) (lf 116561655005256) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939107644646129676) (lf 1130511269750145062) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307497500845) (lf 6493992586751244533782) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 84122774184073) (lf 17047249022) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639157) (lf 7527046288075924013086) (lf 12416639157) (lf 12416639157)) (node (lf 12544308438262509879364) (lf 1130533261996294212) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17114783975) (lf 129753378816036) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 9463472261) (lf 3375389) (lf 8707800052675719594040) (lf 9463472261)) (node (lf 15503581351) (lf 864791188510081078) (lf 15503581351) (lf 15503581351)) (node (lf 9371810785588483047582) (lf 1130511267736879112) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6376054815) (lf 91268592222216) (lf 6376054815) (lf 6376054815))) (node (node (lf 81000834017453136196747268) (lf 3342667) (lf 1153051262549065832) (lf 81000834017453136196747268)) (node (lf 130304007577765) (lf 105563719991326) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874311) (lf 1130494775867523092) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074085041038983332) (lf 1153018271159943182) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 6641530511650192507012) (lf 107212852977692) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 6641530511643681980440) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707800064226900869260) (lf 140748629696550) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 7674674279463350894614) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269899) (lf 878288799225069596) (lf 1269899) (lf 1269899)) (node (lf 1581241) (lf 7822284265248361283614) (lf 1581241) (lf 1581241)) (node (lf 1761367) (lf 1130533262130511942) (lf 1761367) (lf 1761367)) (node (lf 17248985321) (lf 101166210285606) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1543626759) (lf 3211559) (lf 1153030369411907652) (lf 1543626759)) (node (lf 12416589989) (lf 1008913531800387648) (lf 12416589989) (lf 12416589989)) (node (lf 1597507) (lf 140747891343368) (lf 1597507) (lf 1597507)) (node (lf 141302345474257) (lf 134149546344456) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9961448981879698046982) (lf 3440987) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 61026184060967) (lf 139649520484396) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912455598217) (lf 1130500273559961622) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 6789077440436839301140) (lf 16577847527) (lf 16577847527))) (node (node (lf 84023517546404981246148614) (lf 11677491246) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 7822203197156533583896) (lf 1499191) (lf 1499191)) (node (lf 16040845511) (lf 1071953478740197424) (lf 16040845511) (lf 16040845511)) (node (lf 1657384043480219696) (lf 17181098006) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 105014031999119) (lf 878296495940796446) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564843) (lf 7822338316140471222316) (lf 1564843) (lf 1564843)) (node (lf 1108007568553951382) (lf 1130534362313244752) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 208914457788476) (lf 135251071254566) (lf 208914457788476) (lf 208914457788476))))) (node (node (node (node (lf 155659) (lf 3162371) (lf 1153030368069730352) (lf 155659)) (node (lf 1368227) (lf 864785690951942188) (lf 1368227) (lf 1368227)) (node (lf 499741) (lf 9371846808334429126708) (lf 499741) (lf 499741)) (node (lf 1728715) (lf 1099005862830047336) (lf 1728715) (lf 1728715))) (node (node (lf 1188989884648439812) (lf 3277113) (lf 134153707094086) (lf 1188989884648439812)) (node (lf 7181033515) (lf 86871619387416) (lf 7181033515) (lf 7181033515)) (node (lf 112713432342661) (lf 1130533258238197772) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892515) (lf 107761535320076) (lf 1892515) (lf 1892515))) (node (node (lf 14161436819) (lf 3408241) (lf 14161436819) (lf 14161436819)) (node (lf 35737416622125) (lf 112162400469046) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928820162635) (lf 1130512369127571492) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040960235) (lf 114359142055956) (lf 16040960235) (lf 16040960235))) (node (node (lf 7896026205551422750854) (lf 14227767363) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651826838) (lf 6641602571436743295004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839167571) (lf 1107986673805738040) (lf 5839167571) (lf 5839167571)) (node (lf 16443416757) (lf 8707691955289546227748) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 7158066364012550996100) (lf 3293449) (lf 7305793459875714990136) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 963865988708352046) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341871) (lf 698134917183275016) (lf 8523341871) (lf 8523341871)) (node (lf 761885) (lf 6789068426640514777096) (lf 761885) (lf 761885))) (node (node (lf 9597722763) (lf 3227973) (lf 130857722298476) (lf 9597722763)) (node (lf 90671650296583557193433100) (lf 100066027552796) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 98531217821732469624815622) (lf 936833944174329870) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 6125057700878335901710) (lf 7852564517) (lf 7852564517))) (node (node (lf 117108257235091) (lf 3416479) (lf 117108257235091) (lf 117108257235091)) (node (lf 16308920467) (lf 116561923440716) (lf 16308920467) (lf 16308920467)) (node (lf 130305886871749) (lf 1130517866820010022) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307833036972) (lf 8560027923010472411158) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 828746454143238280) (lf 783715955561054232) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288719513) (lf 6715398556030482104350) (lf 106115288719513) (lf 106115288719513)) (node (lf 134704470319301) (lf 1130537660042870852) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781943) (lf 17181212708) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000375941) (lf 3359007) (lf 130854232637496) (lf 10000375941)) (node (lf 127005875364007) (lf 954870335600754742) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115691389105) (lf 9127026696) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114603743) (lf 1153018270757289992) (lf 17114603743) (lf 17114603743))) (node (node (lf 95118293049477) (lf 3457357) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460010125) (lf 117658348077086) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535120437257) (lf 882790749048438804) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274567) (lf 8707745986390446866446) (lf 7047274567) (lf 7047274567))) (node (node (lf 7822230220957683957892) (lf 10201096216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702859493557) (lf 6641539518842936737816) (lf 134702859493557) (lf 134702859493557)) (node (lf 14027415751) (lf 1130511270421233712) (lf 14027415751) (lf 14027415751)) (node (lf 7449976881) (lf 7305793441184017317910) (lf 7449976881) (lf 7449976881))) (node (node (lf 85837127663780156267462668) (lf 810733699330375708) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499755) (lf 7896125284738862252062) (lf 499755) (lf 499755)) (node (lf 12617996332616565440534) (lf 1130537660177088582) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140753999134952) (lf 107763280150566) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 4764917767) (lf 3326247) (lf 8781587035567761784900) (lf 4764917767)) (node (lf 15637880997) (lf 954873085252239432) (lf 15637880997) (lf 15637880997)) (node (lf 680003) (lf 1130484879725854732) (lf 680003) (lf 680003)) (node (lf 1153045214564942032) (lf 1153052355618258952) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9961448981879698046982) (lf 3375457) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 91276186993368266130636814) (lf 109962840309806) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8560226109437932765320) (lf 1130512368188047382) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 6125057704176870785044) (lf 16577781927) (lf 16577781927))) (node (node (lf 87421443301511) (lf 13087703092) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424767508519) (lf 7084369463003828371480) (lf 65424767508519) (lf 65424767508519)) (node (lf 999913480043151502) (lf 1107982275759226928) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16443662547) (lf 6494001601647080685604) (lf 16443662547) (lf 16443662547))) (node (node (lf 999903581552459918) (lf 819744752982736926) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1466523) (lf 7379517380278345973806) (lf 1466523) (lf 1466523)) (node (lf 778333) (lf 140751448268880) (lf 778333) (lf 778333)) (node (lf 1720444884563640382) (lf 7674674293757002055728) (lf 1720444884563640382) (lf 1720444884563640382))))) (node (node (node (node (lf 1204357) (lf 3227907) (lf 129754184122416) (lf 1204357)) (node (lf 55528894341157) (lf 918828892922937388) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685058221) (lf 7379562420672666271798) (lf 12685058221) (lf 12685058221)) (node (lf 1663131) (lf 1071986464089030764) (lf 1663131) (lf 1663131))) (node (node (lf 10268778631) (lf 3391803) (lf 129756331606096) (lf 10268778631)) (node (lf 11745452171) (lf 100065759117336) (lf 11745452171) (lf 11745452171)) (node (lf 117111747289221) (lf 140747891376140) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 1153030365653811212) (lf 1990851) (lf 1990851))) (node (node (lf 29139004465171) (lf 3277173) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702701) (lf 139650191573046) (lf 11879702701) (lf 11879702701)) (node (lf 59928820162629) (lf 1062939682415673380) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 17181081620) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 31337759301653) (lf 14362001475) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772813337) (lf 6715398554930970476572) (lf 31339772813337) (lf 31339772813337)) (node (lf 16309215443) (lf 936856485035114564) (lf 16309215443) (lf 16309215443)) (node (lf 69826975260727) (lf 7305793448880598712356) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 2483101701) (lf 3244301) (lf 8781532985775163473976) (lf 2483101701)) (node (lf 56628540203047) (lf 864790095440904244) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575583) (lf 1130485978969063432) (lf 12953575583) (lf 12953575583)) (node (lf 14832804045) (lf 6789077433839769534472) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624270987) (lf 3211591) (lf 134156391448686) (lf 13624270987)) (node (lf 90673421238057828838834188) (lf 116558702215196) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 118210990497927) (lf 1044920335231418382) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 90169483231246) (lf 15638241477) (lf 15638241477))) (node (node (lf 99516339658901) (lf 3539325) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325255864371) (lf 117661971955796) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912724033677) (lf 1130531060959739942) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735147) (lf 1153011674626949142) (lf 8523735147) (lf 8523735147))) (node (node (lf 101165338640520) (lf 864774695835664408) (lf 101165338640520) (lf 101165338640520)) (node (lf 12416639129) (lf 7379508364282998194206) (lf 12416639129) (lf 12416639129)) (node (lf 121510330671253) (lf 936857584546742342) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310192311) (lf 9076861023945032040484) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13221666949) (lf 3293473) (lf 1153049060304551992) (lf 13221666949)) (node (lf 11208532105) (lf 900825489529700416) (lf 11208532105) (lf 11208532105)) (node (lf 141300197728433) (lf 1130531058946473992) (lf 141300197728433) (lf 141300197728433)) (node (lf 14967038111) (lf 107761266884616) (lf 14967038111) (lf 14967038111))) (node (node (lf 774704907278172292) (lf 3424597) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707709976289488486564) (lf 98967589650476) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 99135754491495030974873608) (lf 16845537300) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7449927719) (lf 127552879132686) (lf 7449927719) (lf 7449927719))) (node (node (lf 30238650343447) (lf 13087506460) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702859460757) (lf 7895918115857467949080) (lf 134702859460757) (lf 134702859460757)) (node (lf 16040730823) (lf 1130517867491098672) (lf 16040730823) (lf 16040730823)) (node (lf 7315726417) (lf 8781532967083465801750) (lf 7315726417) (lf 7315726417))) (node (node (lf 990878240020267148) (lf 878307490923020316) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 417835) (lf 7379508371979579588652) (lf 417835) (lf 417835)) (node (lf 135804116164807) (lf 140754334302278) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753864818872) (lf 108862791794726) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 11208302727) (lf 3359023) (lf 130855037943876) (lf 11208302727)) (node (lf 15637815433) (lf 963882476215304259) (lf 15637815433) (lf 15637815433)) (node (lf 1728707) (lf 792718755963994124) (lf 1728707) (lf 1728707)) (node (lf 827427) (lf 8707529812508821061644) (lf 827427) (lf 827427))) (node (node (lf 96217938911367) (lf 3162467) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221927) (lf 123156980039726) (lf 131403519221927) (lf 131403519221927)) (node (lf 1663051) (lf 1044920335768289302) (lf 1663051) (lf 1663051)) (node (lf 7047274569) (lf 6789194534027151147028) (lf 7047274569) (lf 7047274569))) (node (node (lf 118207768879239) (lf 12885426211) (lf 118207768879239) (lf 118207768879239)) (node (lf 93694038668630720082395158) (lf 7896071238244798824472) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1071978770662473870) (lf 882806692436803640) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16309182643) (lf 8560036937906308562980) (lf 16309182643) (lf 16309182643))) (node (node (lf 6509813789) (lf 918821190502998046) (lf 6509813789) (lf 6509813789)) (node (lf 2056347) (lf 9371810776238875213870) (lf 2056347) (lf 2056347)) (node (lf 778267) (lf 16846258284) (lf 778267) (lf 778267)) (node (lf 141304358953199) (lf 8781478938181588418608) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 17181311024) (lf 1204359)) (node (lf 10773348927598900822020) (lf 1144008874291871788) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592311) (lf 9371846809433940754486) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 140754334613612) (lf 6510321741) (lf 6510321741))) (node (node (lf 110511187370117) (lf 3350935) (lf 17181573200) (lf 110511187370117)) (node (lf 1417261) (lf 116558433779736) (lf 1417261) (lf 1417261)) (node (lf 8412634141899923931268) (lf 1130494775464869902) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 129751768203276) (lf 1876069) (lf 1876069))) (node (node (lf 46732801155093) (lf 3252619) (lf 46732801155093) (lf 46732801155093)) (node (lf 105564995961004) (lf 117660629778496) (lf 105564995961004) (lf 105564995961004)) (node (lf 100344827939109294114947140) (lf 140754334023716) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 892973) (lf 1153051256911921172) (lf 892973) (lf 892973))) (node (node (lf 1677893641) (lf 15033983072) (lf 1677893641) (lf 1677893641)) (node (lf 1405154423445291032) (lf 7822320292945868685340) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1744981) (lf 16845930564) (lf 1744981) (lf 1744981)) (node (lf 13798700558169410289718) (lf 8560181053094384680996) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4630618117) (lf 3358995) (lf 108863999754296) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 963869282075697204) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 17114325175) (lf 1130494775062216712) (lf 17114325175) (lf 17114325175)) (node (lf 6510338135) (lf 7231862342004387381256) (lf 6510338135) (lf 6510338135))) (node (node (lf 42333143932939) (lf 3375433) (lf 17181868148) (lf 42333143932939)) (node (lf 95119232770189) (lf 94568603549726) (lf 95119232770189) (lf 95119232770189)) (node (lf 1646665) (lf 1071941932995690510) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 1153012773601722382) (lf 15906676901) (lf 15906676901))) (node (node (lf 117110136316053) (lf 3441023) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638464533) (lf 139652339056726) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306960629957) (lf 1130534359494672422) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773485231) (lf 96767089967126) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 221203) (lf 963853888912908312) (lf 221203) (lf 221203)) (node (lf 12416622745) (lf 7084369466302363254814) (lf 12416622745) (lf 12416622745)) (node (lf 1098999269653364884) (lf 16845946950) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577896633) (lf 96768163708966) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1006706695) (lf 3260709) (lf 108864805060676) (lf 1006706695)) (node (lf 15637815463) (lf 918841539252813888) (lf 15637815463) (lf 15637815463)) (node (lf 1153027620231151800) (lf 1130534357481406472) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843297) (lf 8707800026287440527368) (lf 1843297) (lf 1843297))) (node (node (lf 7527046286980775231620) (lf 3490135) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488437388) (lf 112161729380396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035271) (lf 1098963531162615828) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 17181032462) (lf 16040927463) (lf 16040927463))) (node (node (lf 47830836371475) (lf 11544059948) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857885867424759956) (lf 6641611576436974796824) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16040730767) (lf 1130531061630828592) (lf 16040730767) (lf 16040730767)) (node (lf 1657385143260479568) (lf 127553416003606) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1302559) (lf 954848888547205148) (lf 1302559) (lf 1302559)) (node (lf 1548459) (lf 7527136367765052981292) (lf 1548459) (lf 1548459)) (node (lf 135804653068439) (lf 1130531063778312272) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852630077) (lf 127554489745446) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 13355835527) (lf 3424565) (lf 1153051260133146692) (lf 13355835527)) (node (lf 1044931881714614408) (lf 1008922877850550356) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 46734143692805) (lf 1130512367516958732) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892581) (lf 1153011673955860492) (lf 1892581) (lf 1892581))) (node (node (lf 783713206178758790) (lf 3309923) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403384938639) (lf 109963242962996) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679563) (lf 1130537656955863062) (lf 1679563) (lf 1679563)) (node (lf 1908967) (lf 1153018271562596372) (lf 1908967) (lf 1908967))) (node (node (lf 100615985488007) (lf 13423108168) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107859607) (lf 7822338305145354944536) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510223437) (lf 936849887965347896) (lf 6510223437) (lf 6510223437)) (node (lf 7852679221) (lf 7305703376888051138596) (lf 7852679221) (lf 7852679221))) (node (node (lf 4362313753) (lf 1008895937332641822) (lf 4362313753) (lf 4362313753)) (node (lf 4362575917) (lf 7379517383576880857140) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 16510050422) (lf 1810643) (lf 1810643)) (node (lf 9445881521099733975230) (lf 7674728336952530599984) (lf 9445881521099733975230) (lf 9445881521099733975230)))))) (node (node (node (node (node (lf 90119) (lf 141304358772929) (lf 9076680886557006659632) (lf 90119)) (node (lf 303139) (lf 878297596391964716) (lf 303139) (lf 303139)) (node (lf 499765) (lf 9371810779537410097204) (lf 499765) (lf 499765)) (node (lf 1827019) (lf 1130533264412213352) (lf 1827019) (lf 1827019))) (node (node (lf 1122313) (lf 3522871) (lf 127556637229126) (lf 1122313)) (node (lf 3154485291) (lf 1144031966183538774) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115941660810297348) (lf 1044920335097200652) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 8707655913298387664908) (lf 1925351) (lf 1925351))) (node (node (lf 14161191059) (lf 3244399) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715618958) (lf 139650057355316) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15772246155) (lf 792723704772952100) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 1153029266679037972) (lf 7449976939) (lf 7449976939))) (node (node (lf 7896026205551489900690) (lf 13690830915) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651925158) (lf 6641539521041959993372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709085556937) (lf 1130533261190987832) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662517) (lf 7305739405685070168100) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1597579) (lf 3178761) (lf 9003083061446384140336) (lf 1597579)) (node (lf 15369412773) (lf 918841538044854318) (lf 15369412773) (lf 15369412773)) (node (lf 4228309023) (lf 8265105225299742343240) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 1152998479547695112) (lf 6241820701) (lf 6241820701))) (node (node (lf 1006739467) (lf 3547567) (lf 134155988795496) (lf 1006739467)) (node (lf 59926672416805) (lf 94568469331996) (lf 59926672416805) (lf 59926672416805)) (node (lf 47833655336967) (lf 1130511268139532302) (lf 47833655336967) (lf 47833655336967)) (node (lf 7315693637) (lf 1153051256375050252) (lf 7315693637) (lf 7315693637))) (node (node (lf 83418980840616371656237060) (lf 3219847) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16308936883) (lf 117661166649416) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939109294114897932) (lf 891803996086911014) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307833233612) (lf 6789140491931134230550) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 101715094462613) (lf 702645109250031640) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107974297) (lf 7822194193255813709854) (lf 101717107974297) (lf 101717107974297)) (node (lf 12544200348022960848916) (lf 1071964473856475204) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17114783959) (lf 130852890460196) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 10000343173) (lf 3391773) (lf 8781587028970692018232) (lf 10000343173)) (node (lf 12282290311) (lf 900827140072210486) (lf 12282290311) (lf 12282290311)) (node (lf 1581121) (lf 891797947497889800) (lf 1581121) (lf 1581121)) (node (lf 8523603999) (lf 1153012773199069192) (lf 8523603999) (lf 8523603999))) (node (node (lf 95118293049483) (lf 3375437) (lf 1153052362060709992) (lf 95118293049483)) (node (lf 103915728511117) (lf 109961766567966) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120453641) (lf 792714901499109396) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 101164599672846) (lf 1892455) (lf 1892455))) (node (node (lf 7822122132367603810436) (lf 107214463729699) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93091568025196665124454420) (lf 7379400274593406222360) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8707854109071898132620) (lf 140754334040102) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718383) (lf 101165136543766) (lf 17114718383) (lf 17114718383))) (node (node (lf 1286173) (lf 878296495806578716) (lf 1286173) (lf 1286173)) (node (lf 12953526425) (lf 7896071241543333707806) (lf 12953526425) (lf 12953526425)) (node (lf 65427317907527) (lf 1071965573368102982) (lf 65427317907527) (lf 65427317907527)) (node (lf 17248985273) (lf 1153022670817132582) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 2617368583) (lf 3227943) (lf 114362363281476) (lf 2617368583)) (node (lf 11879620745) (lf 1144019866924638272) (lf 11879620745) (lf 11879620745)) (node (lf 565315) (lf 140754333794312) (lf 565315) (lf 565315)) (node (lf 1153045214564942032) (lf 135249057988616) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1215988393071165446) (lf 3473755) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 61026184060943) (lf 98967723868206) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595131529) (lf 882790749182656534) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 82473304375316) (lf 16040911047) (lf 16040911047))) (node (node (lf 87421443301523) (lf 13087653934) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772796967) (lf 7379508360984463310872) (lf 31339772796967) (lf 31339772796967)) (node (lf 14966907023) (lf 1130534360165761072) (lf 14966907023) (lf 14966907023)) (node (lf 1990771) (lf 8781713111068560949270) (lf 1990771) (lf 1990771))) (node (node (lf 855771350710796430) (lf 783715955963707422) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564827) (lf 9371864818334892130348) (lf 1564827) (lf 1564827)) (node (lf 1108003719927611542) (lf 1098992668690514000) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1711431637323710524) (lf 17181229094) (lf 1711431637323710524) (lf 1711431637323710524))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 114361021104176) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 878307491996762156) (lf 1400995) (lf 1400995)) (node (lf 12953559221) (lf 8265096207105371308084) (lf 12953559221) (lf 12953559221)) (node (lf 2056403) (lf 1108013062084804712) (lf 2056403) (lf 2056403))) (node (node (lf 9740205143286557491204) (lf 3309881) (lf 135253218738246) (lf 9740205143286557491204)) (node (lf 11745468587) (lf 94568200896536) (lf 11745468587) (lf 11745468587)) (node (lf 117111478853765) (lf 1071941932861472780) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 8707745985290935238668) (lf 1990891) (lf 1990891))) (node (node (lf 7748434236364146507923) (lf 3457393) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719405) (lf 116560447045686) (lf 3288719405) (lf 3288719405)) (node (lf 59928551710789) (lf 11007123492) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 127553281785876) (lf 15906726091) (lf 15906726091))) (node (node (lf 1253401) (lf 14228676692) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 7379472334386467536924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430150867) (lf 1130538758749208632) (lf 14430150867) (lf 14430150867)) (node (lf 1103514964915290292) (lf 8781478931584518651940) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1089541) (lf 3326217) (lf 7674728341350577111096) (lf 1089541)) (node (lf 8412526040113556504708) (lf 1008901984982138926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341855) (lf 698136016694919176) (lf 8523341855) (lf 8523341855)) (node (lf 15101305045) (lf 81372987424776) (lf 15101305045) (lf 15101305045))) (node (node (lf 11476770955) (lf 3293509) (lf 134156257230956) (lf 11476770955)) (node (lf 90673421238059478307651620) (lf 105563585773596) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12027736550504384708614) (lf 1130517865209397262) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6778560549) (lf 6493992582353198022670) (lf 6778560549) (lf 6778560549))) (node (node (lf 99516339626131) (lf 3441021) (lf 99516339626131) (lf 99516339626131)) (node (lf 8929043885775664726162) (lf 117661435084876) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 112713566560397) (lf 11141341222) (lf 112713566560397) (lf 112713566560397)) (node (lf 1067481769849749676) (lf 8707601875600417259542) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 84122707067016) (lf 810737553325326360) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953526455) (lf 7084333437505344225310) (lf 12953526455) (lf 12953526455)) (node (lf 117112149942421) (lf 1107993270875504708) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 8707908128071660404772) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11074117765) (lf 3408159) (lf 135252279214136) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 1008906383028650038) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197744825) (lf 10402988040) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321375) (lf 101164197019656) (lf 15101321375) (lf 15101321375))) (node (node (lf 112710479093893) (lf 3490125) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304812884133) (lf 123155906297886) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259970569) (lf 891797948303196180) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 8781532962685419290638) (lf 7047274535) (lf 7047274535))) (node (node (lf 7822230220957885309060) (lf 13087473688) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 6715326495137909162008) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040730827) (lf 891809493645049904) (lf 16040730827) (lf 16040730827)) (node (lf 7449944145) (lf 7674728322658879438870) (lf 7449944145) (lf 7449944145))) (node (node (lf 103914386137229) (lf 819744752848519196) (lf 103914386137229) (lf 103914386137229)) (node (lf 516147) (lf 9371909846634584522782) (lf 516147) (lf 516147)) (node (lf 12618104422856248672278) (lf 1107994370387132486) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140753999134904) (lf 8707745999584586399782) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 4765048839) (lf 3375405) (lf 9076734940747651481668) (lf 4765048839)) (node (lf 15637717129) (lf 963880284506996808) (lf 15637717129) (lf 15637717129)) (node (lf 1614019) (lf 698140415009931276) (lf 1614019) (lf 1614019)) (node (lf 140752589668560) (lf 1153055654153191432) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 96217938911371) (lf 3408225) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957943850287122169894) (lf 112161863598126) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1044945627757707400) (lf 936833944711200790) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15503777959) (lf 90169885884436) (lf 15503777959) (lf 15503777959))) (node (node (lf 100615985504407) (lf 12215148598) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424767508503) (lf 7379562404179991855128) (lf 65424767508503) (lf 65424767508503)) (node (lf 1071971074081079438) (lf 1130538758212337712) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16443662515) (lf 6789149506826970382372) (lf 16443662515) (lf 16443662515))) (node (node (lf 8191210140077751713934) (lf 819741998096760862) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056371) (lf 7822239238048180518958) (lf 2056371) (lf 2056371)) (node (lf 761931) (lf 15570526312) (lf 761931) (lf 761931)) (node (lf 1720444884563509310) (lf 101166881374256) (lf 1720444884563509310) (lf 1720444884563509310))))) (node (node (node (node (lf 1335429) (lf 3260675) (lf 130853695766576) (lf 1335429)) (node (lf 10773132750418740527108) (lf 918841537910636588) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12685058205) (lf 7527136373262611120182) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956932425629850) (lf 1130534364192292972) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110511187370119) (lf 3440955) (lf 130855843250256) (lf 110511187370119)) (node (lf 15772016811) (lf 105563317338136) (lf 15772016811) (lf 15772016811)) (node (lf 125908377182341) (lf 698140415144149006) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990819) (lf 114358605185036) (lf 1990819) (lf 1990819))) (node (node (lf 46731190509587) (lf 3309941) (lf 46731190509587) (lf 46731190509587)) (node (lf 106114751783085) (lf 109964048269376) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535388872717) (lf 1071946881670430756) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 8707908119275567382548) (lf 1941613) (lf 1941613))) (node (node (lf 1677910025) (lf 14362894422) (lf 1677910025) (lf 1677910025)) (node (lf 35737953558553) (lf 7379508363183486566428) (lf 35737953558553) (lf 35737953558553)) (node (lf 14430134419) (lf 1130517868833275972) (lf 14430134419) (lf 14430134419)) (node (lf 69826975031351) (lf 107763145932836) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4630585349) (lf 3162383) (lf 9002893914660080746552) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 864790088998453300) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 17114341567) (lf 738675560167014408) (lf 17114341567) (lf 17114341567)) (node (lf 14832803997) (lf 7305586267904576503816) (lf 14832803997) (lf 14832803997))) (node (node (lf 7453250302387237781643) (lf 3227975) (lf 135255903092846) (lf 7453250302387237781643)) (node (lf 90673421238059478307602444) (lf 117658213859356) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15503909063) (lf 1130531059349127182) (lf 15503909063) (lf 15503909063)) (node (lf 15638241445) (lf 8560027918612425900046) (lf 15638241445) (lf 15638241445))) (node (node (lf 117108525703317) (lf 3359103) (lf 117108525703317) (lf 117108525703317)) (node (lf 29140480991253) (lf 123159530176596) (lf 29140480991253) (lf 29140480991253)) (node (lf 130306960662733) (lf 1062940781927301158) (lf 130306960662733) (lf 130306960662733)) (node (lf 8523735087) (lf 6494001593950499291158) (lf 8523735087) (lf 8523735087))) (node (node (lf 101165338624136) (lf 918817891968114712) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953526453) (lf 7527082316872943042590) (lf 12953526453) (lf 12953526453)) (node (lf 134704470204565) (lf 1130517868967493702) (lf 134704470204565) (lf 134704470204565)) (node (lf 9372058511608756486326) (lf 1153051257985663012) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13221798021) (lf 3178789) (lf 1153051259327840312) (lf 13221798021)) (node (lf 15637733541) (lf 900825483422752832) (lf 15637733541) (lf 15637733541)) (node (lf 141300197695665) (lf 1062934733338279944) (lf 141300197695665) (lf 141300197695665)) (node (lf 2089183) (lf 1153029265873731592) (lf 2089183) (lf 2089183))) (node (node (lf 918820095354028164) (lf 3359063) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8707655931444491223180) (lf 100067101294636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455614661) (lf 1044920335634071572) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798663) (lf 129751902421006) (lf 7986798663) (lf 7986798663))) (node (node (lf 47830836387863) (lf 10940039198) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322458773) (lf 7084324427007554584600) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027382927) (lf 11812429872) (lf 14027382927) (lf 14027382927)) (node (lf 7315726385) (lf 1153029266813255702) (lf 7315726385) (lf 7315726385))) (node (node (lf 990895282651873428) (lf 900827138327379996) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11584834534455200006170) (lf 7527082324569524437036) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 118211661586583) (lf 13959913552) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089211) (lf 8781541983078813581350) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13355786375) (lf 3408175) (lf 134153572876356) (lf 13355786375)) (node (lf 15637880969) (lf 1008918473160097859) (lf 15637880969) (lf 15637880969)) (node (lf 1613893) (lf 828747552983023628) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 6789140486433576091660) (lf 942183) (lf 942183))) (node (node (lf 10671480967) (lf 3195235) (lf 10671480967) (lf 10671480967)) (node (lf 131403519221903) (lf 139649654702126) (lf 131403519221903) (lf 131403519221903)) (node (lf 7181279307) (lf 1130531059885998102) (lf 7181279307) (lf 7181279307)) (node (lf 7047258185) (lf 7231916391796985692180) (lf 7047258185) (lf 7047258185))) (node (node (lf 118209782161559) (lf 12886237248) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855654) (lf 9371810764144247308312) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1712209) (lf 1130511270958104632) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 8707610890496253411364) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 4362330137) (lf 918841536971112478) (lf 4362330137) (lf 4362330137)) (node (lf 9224227824150015983770) (lf 8265042160611307880494) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 680011) (lf 15973179502) (lf 680011) (lf 680011)) (node (lf 141304358887615) (lf 9002839867066505691184) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1153049059767681072) (lf 1335431)) (node (lf 12148121765) (lf 810743601377476654) (lf 12148121765) (lf 12148121765)) (node (lf 4362592303) (lf 7822338327135587500096) (lf 4362592303) (lf 4362592303)) (node (lf 794717) (lf 1130538762373087342) (lf 794717) (lf 794717))) (node (node (lf 13490004101) (lf 3375425) (lf 8707908152260916215888) (lf 13490004101)) (node (lf 26941055131685) (lf 117657945423896) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670170696942895236) (lf 792718756098211854) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 130851279847436) (lf 7315726437) (lf 7315726437))) (node (node (lf 29139004465157) (lf 3277175) (lf 29139004465157) (lf 29139004465157)) (node (lf 1466419) (lf 123158187999296) (lf 1466419) (lf 1466419)) (node (lf 100344237589254090412032012) (lf 792724804284579878) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315497005) (lf 1153052356423565332) (lf 7315497005) (lf 7315497005))) (node (node (lf 3825410069) (lf 17046683683) (lf 3825410069) (lf 3825410069)) (node (lf 1405158271937331224) (lf 6420241643651337650206) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 64327135158341) (lf 1044942876092203076) (lf 64327135158341) (lf 64327135158341)) (node (lf 17114783987) (lf 8707755005684329529380) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2483200005) (lf 3391763) (lf 1153030368606601272) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 1008905283517022260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819226783) (lf 828747552714588168) (lf 12819226783) (lf 12819226783)) (node (lf 8523620447) (lf 90169080578056) (lf 8523620447) (lf 8523620447))) (node (node (lf 42334217805837) (lf 3408201) (lf 17181884534) (lf 42334217805837)) (node (lf 130303739125925) (lf 95668115193886) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120453701) (lf 1130534357884059662) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 7231916388498450808846) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516339626117) (lf 3473791) (lf 99516339626117) (lf 99516339626117)) (node (lf 64325255864357) (lf 139653010145376) (lf 64325255864357) (lf 64325255864357)) (node (lf 130305886822541) (lf 1098969578946330662) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943791) (lf 8707655918795945803798) (lf 16040943791) (lf 16040943791))) (node (node (lf 1286299) (lf 1144003925751349272) (lf 1286299) (lf 1286299)) (node (lf 1515701) (lf 7896026205547059920926) (lf 1515701) (lf 1515701)) (node (lf 1098995421161226388) (lf 1044943975603830854) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249001705) (lf 9076590809066900946982) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1543577607) (lf 3309861) (lf 8707755023276515573828) (lf 1543577607)) (node (lf 12416508041) (lf 954868679756505152) (lf 12416508041) (lf 12416508041)) (node (lf 1153027620231151792) (lf 1098963530357309448) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6510338129) (lf 127552476479496) (lf 6510338129) (lf 6510338129))) (node (node (lf 918828892453707908) (lf 3539287) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1433647) (lf 116559775957036) (lf 1433647) (lf 1433647)) (node (lf 114912455614601) (lf 747682760361295894) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 8707908115977032499214) (lf 16577798375) (lf 16577798375))) (node (node (lf 47832446984211) (lf 11543273516) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002839869819446395028) (lf 7084333434206809341976) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16040681671) (lf 1062946276330831899) (lf 16040681671) (lf 16040681671)) (node (lf 1657385143260479536) (lf 129752439291926) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 2080563215) (lf 1008913529384468508) (lf 2080563215) (lf 2080563215)) (node (lf 1548443) (lf 7527172396562072010796) (lf 1548443) (lf 1548443)) (node (lf 135804116066455) (lf 1062963871671484496) (lf 135804116066455) (lf 135804116066455)) (node (lf 208914994790492) (lf 129753513033766) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 11208417415) (lf 3359031) (lf 9003083072441500418116) (lf 11208417415)) (node (lf 1044936279761125512) (lf 1144030862041055299) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 55531042086981) (lf 936833944040112140) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925349) (lf 8707610877302113878028) (lf 1925349) (lf 1925349))) (node (node (lf 1204243) (lf 3342691) (lf 1204243) (lf 1204243)) (node (lf 7010555477762724118670) (lf 112162266251316) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15772262603) (lf 1130538756467507222) (lf 15772262603) (lf 15772262603)) (node (lf 15638241481) (lf 101165002326036) (lf 15638241481) (lf 15638241481))) (node (node (lf 118208171532423) (lf 13422362691) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669463) (lf 9371864807339775852568) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510223433) (lf 1130517868027969592) (lf 6510223433) (lf 6510223433)) (node (lf 7852564533) (lf 96768029491236) (lf 7852564533) (lf 7852564533))) (node (node (lf 6509797401) (lf 1008913529518686238) (lf 6509797401) (lf 6509797401)) (node (lf 4362575901) (lf 8264961099116549947444) (lf 4362575901) (lf 4362575901)) (node (lf 1810635) (lf 16846340214) (lf 1810635) (lf 1810635)) (node (lf 9445881521099197104318) (lf 107763951239216) (lf 9445881521099197104318) (lf 9445881521099197104318)))))) (node (node (node (node (node (lf 155655) (lf 17248821441) (lf 1153029268558086192) (lf 155655)) (node (lf 319523) (lf 810742501865848876) (lf 319523) (lf 319523)) (node (lf 4094009373) (lf 7527172400960118521908) (lf 4094009373) (lf 4094009373)) (node (lf 2056415) (lf 1071984265065775208) (lf 2056415) (lf 2056415))) (node (node (lf 1188963496369373188) (lf 3178809) (lf 129755660517446) (lf 1188963496369373188)) (node (lf 7181017131) (lf 1144037461594194016) (lf 7181017131) (lf 7181017131)) (node (lf 97926681115943859833552900) (lf 1130531059214909452) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 1153018271025725452) (lf 1990887) (lf 1990887))) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959233624260750) (lf 105565330604086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1679437) (lf 882795697320525860) (lf 1679437) (lf 1679437)) (node (lf 7315742795) (lf 108861583835156) (lf 7315742795) (lf 7315742795))) (node (node (lf 7896026202252887867526) (lf 13691805772) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925142) (lf 7379409283991684235292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159329734856) (lf 1130534360702631992) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443547861) (lf 101166076067876) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1335443) (lf 3211529) (lf 1153052358302613552) (lf 1335443)) (node (lf 15369281669) (lf 954858789453594670) (lf 15369281669) (lf 15369281669)) (node (lf 8523341879) (lf 9371954905720602493000) (lf 8523341879) (lf 8523341879)) (node (lf 761933) (lf 78074452492296) (lf 761933) (lf 761933))) (node (node (lf 5033271307) (lf 3178821) (lf 135255500439656) (lf 5033271307)) (node (lf 59926672416781) (lf 95667980976156) (lf 59926672416781) (lf 59926672416781)) (node (lf 12027736550504451858498) (lf 891797947900542990) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315693605) (lf 1153055654421626892) (lf 7315693605) (lf 7315693605))) (node (node (lf 86321931657363) (lf 3375485) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282388627) (lf 123158724870216) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082885) (lf 1130512369261789222) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307833233580) (lf 7305649325995941199894) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 101715094462601) (lf 711652308504789016) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639157) (lf 7895981169550786134046) (lf 12416639157) (lf 12416639157)) (node (lf 12544308438262509879316) (lf 1130534361507938372) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17114783927) (lf 134151425392676) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11074084997) (lf 3490077) (lf 127555697705016) (lf 11074084997)) (node (lf 15503515783) (lf 918841538581725238) (lf 15503515783) (lf 15503515783)) (node (lf 4362543153) (lf 1130512367248523272) (lf 4362543153) (lf 4362543153)) (node (lf 15101321431) (lf 96766150443016) (lf 15101321431) (lf 15101321431))) (node (node (lf 112710479093899) (lf 3391821) (lf 1153052362329145452) (lf 112710479093899)) (node (lf 130304812916909) (lf 112160789856286) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729259986953) (lf 792718756500865044) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 1153022669206519822) (lf 7449944167) (lf 7449944167))) (node (node (lf 7822230220957885309074) (lf 10200834072) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 99517816152213) (lf 7526974227183351070744) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707854107422429315212) (lf 1130504673351368752) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144045712696983726) (lf 8560117995003019984918) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1946329101) (lf 878297595318222876) (lf 1946329101) (lf 1946329101)) (node (lf 1515673) (lf 7896107270340352737310) (lf 1515673) (lf 1515673)) (node (lf 65426780905495) (lf 1130534361642156102) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443580601) (lf 7305793449980110340134) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4764852231) (lf 3260711) (lf 8560226106682844512324) (lf 4764852231)) (node (lf 15637815461) (lf 918844280247222307) (lf 15637815461) (lf 15637815461)) (node (lf 581699) (lf 698136016963354636) (lf 581699) (lf 581699)) (node (lf 123709958095056) (lf 17180983304) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1215997189164187654) (lf 3490139) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 25841409253391) (lf 100067235512366) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044949476249747652) (lf 1130511268676403222) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040911015) (lf 8707538824106122330132) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615582834835) (lf 12080930868) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772796951) (lf 7527082313574408159256) (lf 31339772796951) (lf 31339772796951)) (node (lf 16040648847) (lf 1098975073886666779) (lf 16040648847) (lf 16040648847)) (node (lf 7986913395) (lf 1153051257046138902) (lf 7986913395) (lf 7986913395))) (node (node (lf 999886538786652302) (lf 810737553727979550) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 2056383) (lf 7822230230848925761582) (lf 2056383) (lf 2056383)) (node (lf 1108007568553853078) (lf 1130537660848177232) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2089087) (lf 8707908129171172032550) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1106053) (lf 3195139) (lf 8707800048277673082928) (lf 1106053)) (node (lf 1466531) (lf 900814488306475052) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 8265105214304626065460) (lf 12953559213) (lf 12953559213)) (node (lf 1728667) (lf 1130538761970434152) (lf 1728667) (lf 1728667))) (node (node (lf 1188989885655097350) (lf 3326265) (lf 17181491270) (lf 1188989885655097350)) (node (lf 11611234443) (lf 95667712540696) (lf 11611234443) (lf 11611234443)) (node (lf 125907571875973) (lf 1098963530625744908) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925315) (lf 7674737324360576057356) (lf 1925315) (lf 1925315))) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 4362477615) (lf 117659958689846) (lf 4362477615) (lf 4362477615)) (node (lf 42336231399437) (lf 16845668388) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 129752305074196) (lf 15906726059) (lf 15906726059))) (node (node (lf 1677910037) (lf 14362001443) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 7527046286976412385308) (lf 1515577) (lf 1515577)) (node (lf 16309199059) (lf 891820488761327684) (lf 16309199059) (lf 16309199059)) (node (lf 2023543) (lf 9076626836764408348708) (lf 2023543) (lf 2023543)))) (node (node (node (lf 872488965) (lf 3178765) (lf 107764488110136) (lf 872488965)) (node (lf 1368103) (lf 1144009973803499566) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 698139315229851656) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 8707529810309797806088) (lf 15101305037) (lf 15101305037))) (node (node (lf 13624254603) (lf 3342661) (lf 135255768875116) (lf 13624254603)) (node (lf 90673421184014633310388236) (lf 109961632350236) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14430052551) (lf 10403037198) (lf 14430052551) (lf 14430052551)) (node (lf 15906709733) (lf 6789140487533087719438) (lf 15906709733) (lf 15906709733))) (node (node (lf 117108525670547) (lf 3473789) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 123158993305676) (lf 1482805) (lf 1482805)) (node (lf 121510062301381) (lf 16845684774) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307430383788) (lf 8781388851895389683734) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 101165338640532) (lf 810731500307120152) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416639129) (lf 7527055295275178770462) (lf 12416639129) (lf 12416639129)) (node (lf 134704470319253) (lf 1130538759554515012) (lf 134704470319253) (lf 134704470319253)) (node (lf 140204310421719) (lf 8781695104366632828964) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 13221601413) (lf 3490079) (lf 17181376568) (lf 13221601413)) (node (lf 11879637157) (lf 1144014371850010678) (lf 11879637157) (lf 11879637157)) (node (lf 141300197744817) (lf 16845438984) (lf 141300197744817) (lf 141300197744817)) (node (lf 1827031) (lf 8707691939896383438856) (lf 1827031) (lf 1827031))) (node (node (lf 112711552835717) (lf 3375445) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 139648580960286) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874249) (lf 936833944576983060) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986864231) (lf 1153029266276384782) (lf 7986864231) (lf 7986864231))) (node (node (lf 1237015) (lf 10940022812) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 7084261376612771282968) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027415695) (lf 1130512369932877872) (lf 14027415695) (lf 14027415695)) (node (lf 7449944113) (lf 107762206408726) (lf 7449944113) (lf 7449944113))) (node (node (lf 121506572181645) (lf 819740898585133084) (lf 121506572181645) (lf 121506572181645)) (node (lf 516139) (lf 6641611587432091074604) (lf 516139) (lf 516139)) (node (lf 12618104419007622332438) (lf 1130538759688732742) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 135256306679992) (lf 9002893904764476096550) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 9597689991) (lf 3391789) (lf 127556503011396) (lf 9597689991)) (node (lf 12416589961) (lf 1144024269602144328) (lf 12416589961) (lf 12416589961)) (node (lf 1630403) (lf 738675560435449868) (lf 1630403) (lf 1630403)) (node (lf 140752589652176) (lf 78074720927756) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 10671480971) (lf 3490145) (lf 10671480971) (lf 10671480971)) (node (lf 91277957943850287122169870) (lf 116559910174766) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1044949476249747592) (lf 10403102742) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9076870068535266164902) (lf 8560027921910960783380) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 118208171548823) (lf 12214362166) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424633258023) (lf 7527136356769936703512) (lf 65424633258023) (lf 65424633258023)) (node (lf 1071978771065159822) (lf 140749299908635) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16577880275) (lf 7305658340891777351716) (lf 16577880275) (lf 16577880275))) (node (node (lf 2080612377) (lf 864777994370547742) (lf 2080612377) (lf 2080612377)) (node (lf 1400987) (lf 9371765740242601426990) (lf 1400987) (lf 1400987)) (node (lf 761883) (lf 16846225512) (lf 761883) (lf 761883)) (node (lf 1720444884026638398) (lf 8560118009296671146032) (lf 1720444884026638398) (lf 1720444884026638398))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 134152230699056) (lf 1597573)) (node (lf 10773348927599370608674) (lf 954870334929666092) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12684992669) (lf 7822284278442500816950) (lf 12684992669) (lf 12684992669)) (node (lf 1810525) (lf 1130537662727225452) (lf 1810525) (lf 1810525))) (node (node (lf 13490004103) (lf 3473723) (lf 134154378182736) (lf 13490004103)) (node (lf 15771984011) (lf 109961363914776) (lf 15771984011) (lf 15771984011)) (node (lf 8412670172896167502018) (lf 738675560569667598) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1597603) (lf 8707800028486463782924) (lf 1597603) (lf 1597603))) (node (node (lf 29139004497941) (lf 3162487) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460911) (lf 112163071557696) (lf 12953460911) (lf 12953460911)) (node (lf 59928820162573) (lf 1130537657895387172) (lf 59928820162573) (lf 59928820162573)) (node (lf 893035) (lf 1153049057888632852) (lf 893035) (lf 893035))) (node (node (lf 3825410071) (lf 15033720928) (lf 3825410071) (lf 3825410071)) (node (lf 35737953542169) (lf 7379562406379015110684) (lf 35737953542169) (lf 35737953542169)) (node (lf 16309182611) (lf 13153894427) (lf 16309182611) (lf 16309182611)) (node (lf 65427854778423) (lf 1153029267752779812) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 1409392645) (lf 3244303) (lf 9076680890955053170744) (lf 1409392645)) (node (lf 10847144912193109418018) (lf 900818892459933748) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12819292335) (lf 1130493675550572552) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 82472499068936) (lf 14832738461) (lf 14832738461))) (node (node (lf 1155085) (lf 3293511) (lf 17181818990) (lf 1155085)) (node (lf 97318390292645) (lf 123155772080156) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430036103) (lf 1062934733740933134) (lf 14430036103) (lf 14430036103)) (node (lf 16443613413) (lf 8781388847497343172622) (lf 16443613413) (lf 16443613413))) (node (node (lf 99516071190661) (lf 3383707) (lf 99516071190661) (lf 99516071190661)) (node (lf 64324987412517) (lf 139652204838996) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510062301325) (lf 1130533259983028262) (lf 121510062301325) (lf 121510062301325)) (node (lf 13503584176538450182190) (lf 7305658333195195957270) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 237595) (lf 918841536568459288) (lf 237595) (lf 237595)) (node (lf 106115288703129) (lf 7896017198347805163550) (lf 106115288703129) (lf 106115288703129)) (node (lf 1098999269653364932) (lf 13288128539) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17249001717) (lf 6789194543922755797030) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 7231862348606289805445) (lf 3195173) (lf 1153052358839484472) (lf 7231862348606289805445)) (node (lf 12416589991) (lf 900827140743299136) (lf 12416589991) (lf 12416589991)) (node (lf 869299194305118384) (lf 1130533257969762312) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1826975) (lf 108860778528776) (lf 1826975) (lf 1826975))) (node (node (lf 918828891447050372) (lf 3408215) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707709976289488486540) (lf 105564659515436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147973) (lf 1130533258775068692) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798631) (lf 130851414065166) (lf 7986798631) (lf 7986798631))) (node (node (lf 47832447000599) (lf 10603749406) (lf 47832447000599) (lf 47832447000599)) (node (lf 6936804533563976614036) (lf 7527046284777389129752) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16040845521) (lf 16845766704) (lf 16040845521) (lf 16040845521)) (node (lf 7315529777) (lf 108861718052886) (lf 7315529777) (lf 7315529777))) (node (node (lf 990895282651873420) (lf 918820090991370268) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564861) (lf 7822230229749414133804) (lf 1564861) (lf 1564861)) (node (lf 135804116164759) (lf 16846028880) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056435) (lf 114360350015526) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10134610055) (lf 3457327) (lf 135253084520516) (lf 10134610055)) (node (lf 828759099600830600) (lf 1144026463994478659) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 46734412161093) (lf 882790748511567884) (lf 46734412161093) (lf 46734412161093)) (node (lf 843843) (lf 90169349013516) (lf 843843) (lf 843843))) (node (node (lf 11745222791) (lf 3228003) (lf 11745222791) (lf 11745222791)) (node (lf 131403384971407) (lf 100067638165556) (lf 131403384971407) (lf 131403384971407)) (node (lf 5167996939) (lf 1130533258909286422) (lf 5167996939) (lf 5167996939)) (node (lf 1621353597059760200) (lf 96766955749396) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 100615985488019) (lf 12885450816) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407855638) (lf 7822320290746845429784) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53331750395977) (lf 891813891691561016) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 9076545771971115532324) (lf 2007157) (lf 2007157))) (node (node (lf 6509813785) (lf 954849988058832926) (lf 6509813785) (lf 6509813785)) (node (lf 1548349) (lf 9371900848231422787630) (lf 1548349) (lf 1548349)) (node (lf 12765570287955020955674) (lf 16846274670) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 140204310388927) (lf 9076626843361478115376) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 8781713125362212110384) (lf 1597575)) (node (lf 11611185285) (lf 819750800632234030) (lf 11611185285) (lf 11611185285)) (node (lf 4362592287) (lf 9371864829330008408128) (lf 4362592287) (lf 4362592287)) (node (lf 6510321693) (lf 140754334629998) (lf 6510321693) (lf 6510321693))) (node (node (lf 13490135177) (lf 3408193) (lf 8781713142954398154832) (lf 13490135177)) (node (lf 24741897609229) (lf 123155503644696) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670172895966150788) (lf 828747553117241358) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 135249326424076) (lf 7852597349) (lf 7852597349))) (node (node (lf 46732801187861) (lf 3342711) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 139650862661696) (lf 3691421747) (lf 3691421747)) (node (lf 100344827885064449117683724) (lf 1130504672680280102) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315497005) (lf 1153055654958497812) (lf 7315497005) (lf 7315497005))) (node (node (lf 31337759285257) (lf 17046986878) (lf 31337759285257) (lf 31337759285257)) (node (lf 1405158271937314840) (lf 6641602572536254922782) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 64327672045637) (lf 1130531062973005892) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880279) (lf 114360215797796) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4630683653) (lf 3277077) (lf 114361557975096) (lf 4630683653)) (node (lf 12282355879) (lf 1144013272338382900) (lf 12282355879) (lf 12282355879)) (node (lf 17114325167) (lf 1130504670667014152) (lf 17114325167) (lf 17114325167)) (node (lf 6510338079) (lf 1153011673687425032) (lf 6510338079) (lf 6510338079))) (node (node (lf 9887652997285959254020) (lf 3424585) (lf 8781713156148537688168) (lf 9887652997285959254020)) (node (lf 103915728511141) (lf 98966650126366) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259987013) (lf 1130538755930636302) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 96766553096206) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108525670533) (lf 3506559) (lf 117108525670533) (lf 117108525670533)) (node (lf 64325255864341) (lf 5829873772398985314328) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898132676) (lf 1130537658029604902) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718439) (lf 9076590800270807924758) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302683) (lf 1143997876692082712) (lf 1302683) (lf 1302683)) (node (lf 12416622745) (lf 9371765731446508404766) (lf 12416622745) (lf 12416622745)) (node (lf 9003002017000365523092) (lf 1130531063107223622) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001657) (lf 1153018272770555942) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 2617319431) (lf 3326245) (lf 9002902928456405270596) (lf 2617319431)) (node (lf 15637880999) (lf 963875879145463872) (lf 15637880999) (lf 15637880999)) (node (lf 1153027620231119024) (lf 1130537656016338952) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1585320401457348688) (lf 129751499767816) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1171471) (lf 3359067) (lf 1171471) (lf 1171471)) (node (lf 26941189349415) (lf 117659287601196) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595147913) (lf 1130494776001740822) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 8781713106670514438158) (lf 15638257863) (lf 15638257863))) (node (node (lf 47832447049751) (lf 13087637548) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 7379481339386699038744) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 13624729743) (lf 1062946279485440048) (lf 13624729743) (lf 13624729743)) (node (lf 1657385143260282928) (lf 134150485868566) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 6375596047) (lf 1144000075715338268) (lf 6375596047) (lf 6375596047)) (node (lf 2056381) (lf 7822320301741961707564) (lf 2056381) (lf 2056381)) (node (lf 1108007568553951430) (lf 1130533262801600592) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 208914994790460) (lf 130853024677926) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 13355901063) (lf 3408183) (lf 1153055658179723332) (lf 13355901063)) (node (lf 1044936280432230536) (lf 1144030866671910996) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 46734412128261) (lf 1130517865075179532) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990885) (lf 1153012773467504652) (lf 1990885) (lf 1990885))) (node (node (lf 82814444134824463330082835) (lf 3178857) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8781505959783715651750) (lf 116560312827956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758980235) (lf 140747891458070) (lf 13758980235) (lf 13758980235)) (node (lf 1908965) (lf 8707691946493453205524) (lf 1908965) (lf 1908965))) (node (node (lf 118209782210711) (lf 13423370312) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968418967) (lf 9371900836136794882072) (lf 135801968418967) (lf 135801968418967)) (node (lf 14027432137) (lf 12349300792) (lf 14027432137) (lf 14027432137)) (node (lf 7852433461) (lf 8707655926492527198244) (lf 7852433461) (lf 7852433461))) (node (node (lf 6510092317) (lf 1144003926154002462) (lf 6510092317) (lf 6510092317)) (node (lf 532541) (lf 9371765743541136310324) (lf 532541) (lf 532541)) (node (lf 2056413) (lf 2097307) (lf 2056413) (lf 2056413)) (node (lf 9408965512754617893054) (lf 8560172052492199690288) (lf 9408965512754617893054) (lf 9408965512754617893054)))))))
set_option maxRecDepth 524288 in
private def p39820 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49a64338841920e21021b0c7a50f4e06121aec36107b20d72933c64f095e177a932c62d24c7191c333526182de194c2f1525f826a18d42dd515d8c9219aa5e8c43f22b906261ff840917a106160c4801b0309497627d856aa4b704040a1472f8c5a199a395c021018e43fa33ec72f0cfa1caa92cc2b124af24bc438c90f10e1495636586f6a4a70a1417752518d8208b2927c38106fa09e2926c5ad0c2924a6494892b10e9492e385874683d70f741eb864d03d54926077802aa48f1cc42b4424d887210f412650e38e36438a922c4370705490e34a802aa48304040c1523f8cf619f43a3523d900e19b2914c6b90a7a1cba84ad09521221d2484950eda1da0bba437d22910dd48ee35c9140a4731b3403692378dee48d640688fe8433081401c82a9043148ce0808148a4630414867522f815603ea916c64f0c2948ae05580d6a3b30f548ec8926a45324ac49c5119837e446430a5213825e484a913c20b244b1bac12652218bf24882911c6490cce48862fe8568a43f11b4316862f093d48761e1845e8cdf0c6422e466d8cde17e4336521b8c6246e290cc94111330f544528898a42f0ddc90ac93b1103248444052138c6a433a908c8010e8e457e21e915e83af06f40eb520f8786115a3fac7f5241b10c43a3520b8c9a199a904c53d0e49481e05580d4a40b070c0de80d4922324944885203841a0a3c01551e580c24792900c36b047547fe2188456a3fb2094406c80d116212a28fdc01d0d3147e636c84a988ce12a28fbc85b1227241c48951f586420fd28f9c3dd07de0b428f8c20b0dce1a628f7c23b23db43cc41251eb8116215e42b91e9924a209a8f3d0f311fd479623384a923c7022c4588923104947862d191df925a234e49088d2a3bb012424e51db8d321f5c3b78614a3b324dc44851d7883a11228eac3ff0fbd474e30e87dc8907119424144a788ce129a8e8c855239f248c45851cd8c02184c2a051cb800a03025cbc20504312e1e5cb8b8703ea2d128e4c07101413b8e0cd819503423b8a8e3ca8b03e22a528e2c06f00ea15aa8e1ca9d1526057c54551c1880a1f7a3b5c7d70ed546fe23286a10992120a8dec83310b146ee27d8540a3731924333476b8ed618528dbc33b0d4600f410d51b5840e01a41b4823923670e6c8d8c8611246221a8d7c28d016203ea8d6c1010289037632c84410ff9036606c801101b943e621c90f8a35718cc24485408bdb10d43ea879d10061fea292c4090e3e1f8a0f4c1bf03d1118632584608a3f147c2f68524a353186432f51a78c4e1c6487144618faa20140a6c4350ff9051e0a380130299117e23083d708bd46960298498902316542aa85e0901f0034408880e8a5302bc29480d6a347436c4755131862a44c28d0c43f0ffd467e3598496a33b1a8c10c519b87661f422d8c3870bc60c842c6814a8b5716ac2d88614a3330ca41fa519788de136c36f84b8a32b0c841c2519380a605228c8c85f1111463e49188fea31b0a6c18d518b8202061a3ffc7d50ffd222e483888aa31311b410480550055461e2c68614a30b1ae429d8496a3071ae429d849e922b18cc30a4819903224528c0c54b0aa2175430a517f997a32ec30a517d8d82015424d517b91d222b242fc92510ad206e40d885e816b070c05a51798c5e13ec2c08540a2ef087c01551758aaa154c18151738faa093437386eb0ffd45c6105824ca2df04040c0516d8b0a199a423c631108d45ae1468313060545a620b81d4a2cf04fc097802aa2cb04ac09c802aa2c70a3418141d58c6a07528b0c6330b71457e32b81bf01f207aa8a7c1bd229d45763ea86550e8a1ff28adc20b0dda09328acc40f08b522ae4558833923620ca8a6c1bd229920fe483883ea2af18bc2a0488d911a0e7a8aac9251151235649b88d4a2a724ac43748db91e2236a40ec81d11b1454646d88f11105453e31b914d8822075a8a5c31708b1452645688e910b9434631b90d0a28f0f1c0da40098012000435084830dee451645489251201450e1878aeaa2831c2c393513f862e44ba89ec9350ebd44ee43d8921125944e614682fea26f20844984935926a24dc4845135a21a1c6c497890d8ebe207e40f890ca21b101c8865133a1b6249a898c40f08ad44be1e08456a25b0edc86a512b87d20c1a894c0cd03ad449e106820f07e9449614682d6a24705d40d650fd883643f2422c92b108944868828448a23f104c1468313043a447429c82d2a23b087420982d0a23703cc0f55119821207a243cc89f125621e288bc47108e6185288ac97f12f600aa889c58b0b994446067822905b143868708762a21f1c6c158510d8c561c6c3f1510b86424426146841307e9441e1888ad8a20b437c44f5103882a04cc8675101952e07ec55750ff83ae074c20a8148a1fb0c7c1bb50fb8c561f8287cc1bf02da07a287bc6bd093943d642a90f392462182451c9410892208e41188a291e720344798678a1db43b43f750f1812643be0b881b2a1db24f443bc90f10ed21ce49b8872a1d7040401550e9837e07aa873c58d0b754396111827ca1c71d7c3f190e19216437e4958928909724dc42550dd927e213e478884ea1b724dc49a50d987b20e1286bc3b521ab103422b50d388260b4a868c1bd01a2211e20b81d69043208442341d5837a04d40ea50cf837a0752866c09f0369432e38983ef0c29) (ReplayFast.packedGroup 6 0x1c47cf8029004e041c084910f1efa463c936c261233b1d647d0518f9efa3e7c13c91290ada1b6c3ab8fab1f461abc38586990f861ef43ba51738dda12e2894c6df0971443e12c827302ce059408381c11f3e443c250930b0ada44a488d8fa11ee2343c36584c306d647e47d488b9158a2c9c371886b03f208e458a8fab05ba114c22787f307ea1c443a351299f3e3e842618b08a21f01c4887511ba37219248c7510f9f3e3e847cc90ff89721b943a68fa4893b11b424e41618d9a058287ec05f24d9432e2639278926f06f487f492b8da24a2a492c05f2591248e105917292431f64865491d8812443a48dc46d260d243e02d92e0920f0dac95d48fd80be4b3247dc05f252119ce034867291f311b493e48f788ce49ea478c06d258523be102919c91d318dc8944217840a085a10ac2050429086e102821a839706dc0e5448188ca1202243c465090d239e1c890fc83c306e40f0423d840e08f211ac207046912ae23384aa8473081c11c4237840e08da452c43d223512b623384ac910b22944424849914a212244bc8f1112d233647888ee913723c4466488f9136223a40bc8e9102d22de47488b690a723a4429483991d220e2465c90f119522fe49088be90f7248443d48959256225241dc92b107520564958814918f24ac46348c1926e230207fc93701fd21f649b887c91cb241c48e48939236224a418c9251061202e491880a8cf323f433c48e391f619e2470c8f90cf1237e47b86788bef238c2fb48c391ca17da460c8df0bed225e47385f6912b23842fb44f9918613e2449c8c109f10f5644a83d4907b225c1ea483b91260f5207fc83b01fd205641e80fe801b2054006481390260032405c80b0019205e40b800ca61f1a3439352b5837a4ad2951c06725454c36318920aa52701b4949438b88de0e2a126c20b04994946104925084331a9c10c51f980da47e28d2c46d234944c62189130829b1f540a6518588da46128c1c46d2305467e236919e908f06f4423410d838204323bac7d70ee90a6610682988ff31f543fc47fb8faa1fea3fec7d50ff907460de81d083a706f40e941d9837a0762116c209045912662368498893f11b424f47138fb21c4a25cc46f09710cb6107832c8b3311cc2cc41e7837e079a0f6c1bf03d907960df81e4a1f7102c87d449b88da126a24bc46d092d4b6632a92d8a5a71ba496940dd8faa03728adc08122b545f6236917ca617019c0368eaaa613081c95e8238a60f14cc24d530587d20f8c1c253038b1a177a8f3c165005508ee366820723ce08ea980c34907e90b6e281861485ab0b541ed82daa5ff17f42b752fd8f5a178a97dc0a501cd4be62fc918f8bfa15aa430c6cb10c2463c92a52a78d724a9a885c437221521ae44d886aa5ef0ef40a448b18bf6177a430c20708ce2184458823b09560d8c2e18186a5eb13ec2a251dd8d964772979c65123414bc6222839ea46b1b2c91a51e7a3ce1bda91bc6a10d9648da977c64f0bc54bb632b92eb89f615a2395c6370e55234649588d0905723a4415808ea5d314043925229859248a2926c1050c2916ce2d9924ca5cf081c1748238890b119424252e5840e08ea957c2070d9a4aba945c20725460ba494552258d9647f21c0c07d04160e0491252e381e200aa940c207250123662fb88d91242238a970c6cd25214b7e0578614a5bb1c3430a52db8e161c9296cc74523414b5e8f68086a54b176495252d590d619e444d88fc8acb159430a52d388de01fc2ee84b8a5a318cc2dd52cf923a241c4339200893b014c24e849b0b6615c295dc05f25754b360cf833f259115c627d86148adb15b43028570a5971aa42d08780a5930dac8d99200906b248c41a490592362412448c93711220f52963c6ff0d312d7e5a892c716bd4a461039290a58f10f40f252c58d5e0242961c36925254b0638080a0a51f01b49479292a57f011405052bda4e6039a95dc6d724021d9c47ac79b11ea21aa2e0c7ad071116f62de85fb0b814a3e947886aa57311b424e52b781ce20dc45a52b58c6a074a959c60b0c0a177a958c3db05f919ce3398671255f0da411d52ad8c16177a953c46d009e4a9a416c061105a0232900c20724014aae344868b00554aa623786af009e135c953c53d09354a962e98614a5471b4425452a18f3a1a6294fc6550ffd4a7633891e491eb226c48f48ad924a23d433c4819903222b248bc923122d4a6e103805f24031b5c90040918e161ca2047c08f0002024294cc465006a12128c5c1a523154a5e36c91e4a3d30a541fa48a9a3d222a294ac2070dae0dc411d5293840e1b6411d51ef840e06641b491ef011d4a461708238a51722dc9458238905b20b4947c89b117247e2946c4410cb207a2934c7670f350b1616282b907e922ce8aa88b2a3bb47744354161840e065c1b4816124d208ea945c8e910d14a263468746a50f0b2429e80d6a50b1a7437b5283a39e23fa940c2e30471477644d88b90951179e23784d923b917962f286030bcd49fe2c685e2a4fb1da435e8698a1ef11b487b416380ba058c001808ca4d70dc4935527b8daa171c2555279a4aa0184481808d24ef23a4415438b8dd201d425c438987120f841c55275808648aa8dbc205236d49ae103926aa4e7219441bc91b106d49c6009800f030149be0078182a4db081c11c91ed011949ae36680690475)) (q (ReplayFast.packedGroup 6 0x3f47d04b4d8c5a16e207ec0fd1f3e1d647be40fd9f423acc07e80371ee22d347d7806309760da44538f94969b09bc25d84d91f0e018c9578869116e47e47cc40fd81fa3aca45ad1cf23f103f67948037116a03f427349478cb243a2495c6a10ded03f645a80fd006e3e841378097013e027425d8f9f12563e147b6928f06c6061c01092870ea63e2a495c4bb12563dbc03386cb0952473c47f928524523dd2495cf9b012e027c25d892b06c6251c0c3492ba45224aa4a3c09d09760084943892b06d6251c47f86f7250a1a7c7d98fb10f6e3ed24a3cf9f239e47e43a98f9c9257019411d92e50d3a21a47ce88b723f122d607e8037012e027c04e84bb09b23e7c7d08f7100ca1b347ca86a1114e0d8c0c386f70042040448088b51dda455401f91be91f318bc29f48b58a0e144c06b82c91f4503f601b80fd0976027c7cc8f71116a39da45cc70b11f122d603280a523f24a3c45a8363106e06140ed80e481fb09bc01b8097013e3e7c26c80fc914f1a8411d40fd81fa4c64776819d1f0d03f68c78947129603f40808f9511723bac7388eef00ca029401d88a691733e544a3894b007e3dc473b8fa100ca4d1a01bc0371f3e4d4445c4037917209847cf8e75006e2d3445c8bc704ba09644954eaf8d3e1bda495cf9f1d5e24ac0cb87591f1124ae0ee892a9d5f3de40ee8eae9d5b00ec98f4bc784b23c8a45cc8b91d652d7e3548484917322e45e38e75006e2d3413a8b5f26923ab413a8f6d26563abe0cb892a9d5b019c96193451ef12d7e13a93251ede3dec7c282e11a123c9c0ee819716bd2f1e13988b991722f1c75a8ead1d571d647cf4ea9a1e64b925e3c8b91d6a39d45a68f9f1d523aac75b8eb104de3aba45cd2cd169a00dc73a88b91f3e4d2c0ee927b12563ddc5e38157251e3dcc3ac8f6a92573ddc5a848b9a59a2d3473a8f9f265e09bc7938f2b1e423c94033892b23f24a3c36c8f2f11723cc4371886b04720b743a98f331e5a4d563f9924aa68f029445352cd9f3e39d401b8b4d00ea4c2c9668a97164a055c0aa93469d6f01d49858eb6a6774cec0735337809249ce359849a81d349cc0744f9b8d9a1b647cd530985c24c22966cf2b0e9a3cba5a6cf9f259a2d3475952cd80e645cc13092cc969b00dc5a68f9f266e09d49665337a66e4d4e024807501412d367cf8e75006e2d347c38f2903ba3ca40cb92cd151609cc0f28f7d0866111c54a4b4d87160e247948f711f0e0da47bb819703ba2d329a8c2611d6a09643ac8eac9d5f4d147575347958a4d1c584534f8822433a9a6c43303c900de01b8eb2a693019c9a48f209e473cac3ac8f22a65b171c7d44037806e4cb29a5cf2100ca3c9c9a4d2c31e454d1e21c81e4a68b0da49474eb78e9a3ada9a1cb0902be2c92991c323021900de7cf93371d6639d401b8f2903ba3e7c73a8f7722364c8a9a0c327021900de01b92a71f3e01d48948fa10ea63e8a99fc63703a54cbe0ee932e914f229c98f533d8ce2120a99dc837102500de01b8eb2a673181433340379f3e00dc9969337a4fa01d48948f9509923e8201bc0371d654cd61d98388a667126c24c86bd0b754cc632681e6806f00dc996ce75265a4cbe7bb8ac4a65b077479453298d724bd287bc5b521ed00de01b8eb2a64b01d48944037812600dc02486b3093639d499253278cb207b2992cf9f22523ca40ee925d2236195c991c57d159900de7cf803700ea4b3227fc4ff01693e3e6848d0b0c293dde32b81e6806f3e7c01b92cd097245cc3629322806f01247cf92cd09724c2c33d849b09f63acc2b78657009239d425c838b26161b14345867b2572126c31984fb0ade1954324825904de01242368037005602d41ed8f7703ae4c9a7bbc38915962b0456787951f1e3cc47bb403784de096407e812b07123dc47768e77014a00dc0329329264a3c941b88f8ea64f0e24993932b1e622c440f98aaaa6570774790532980ca3cc4992532783ba3c92798c36906d63cc2992c20712de4b9487fc81710d13e3628a84829f0701c48c748a79016229a73ac0711cea004c04c918e9ceb01c47c6912921fe3e7c139826104ea3db47578f791f0a1b64170806504724b0c43284bd106e3e0c07380a51cea4a9c3ab8f8aa6473df47598f7100ca0b8411c8865106e039c0528e76a5c3019497053218d9a08e2985c6e509713e3687f8f8d26423e64985825d1f0d4c2e7cf92cd26154c8687f8faf84de3e1a7c6d0ff00e23e7c25c86e51f1a09bc7be87591f5d3e367c6874d1f11436686c8458a4e749cc11a531f8a2a46fa3b4c7d30ed21f42985d30b1d663df49618f70a63b019c96152bba57647e298dc6b909354c66080918ea62f201c22f53159272437c88653138c9a43a2988c8010cd94c1e31881d2a59b3e642618fa0a58747e436c82e1257722e44358238a51746e432492fe9f5f1d447d7527d9f3212f47ca50ff80e243fc050527b9ef61d647cd52798c924972936c657088243a28c7c183030e10e488ac65721d143fe1c780711f3e43fc7598f7d24da3df413c8f7122520b840328f990db208e43ab886510d23e8c41b88b701ce12a405284bd1cee4a9c7ca510f8f86117a87fd10f00e23e7c13982591d663e847b880650d9a43fc972920106c63ea40c5838b0cae3e642b584c30a06445287fc6cd00ca21a445b90ff1f32130c254510f871e) (q (ReplayFast.packedGroup 6 0x189c292545789f614faa2ac31f28a71dfc9f4545188920f341a1544f91a6169aa26c2492489512e40b88e2a89310843f64f2b885e3caa98bc3c5262d511e202877f0fc124364868ac4a88b4f142e654438752115aa20c735234d2d4610e832306ad24364868b51162950fe38c87e496a307c45a88aaea87b08741ab543b8e6a1fbaa19c32106b550be28485a2a84b1ae495c4b6d912e24c25a8c1f1082e50dc3188b87219e50cc0998b6d16a22c2418f8391285d2d465a89437170e105c318897b12fe43c4a125439a2421f82a1bc1f9164d50d6122838296a32d441e38b86a867105c31890cf02662beaa18c449220a1f8aa17caaf15f6105c86891690c62433c5908b23021e18849f44b6d955e2bec8b4877f16452d464868b51078e2db2a16d3c30a3550ae90a87eca85318c4a1254278e32146aa12c847219e012c06281270055508e18f93e9880a4fa43f054218d7a126aa0fc631219d504686d87eea7f31644086490da7f22434a08541d8c624feaa0dc3c1282f024c0d95411965210d44019410a1c343843ee5411881e50261e2845a921b4fe4a0494112262505c184890ca8332c9c0f98aae921b2c9c322842d03e62bac557873521a21fbc590893d0af61c644865417a2622bac207845707c2191421687350fde24e486f8b2703e6505ca0c941b0e322c82a0dcb27081e115c1f0861d23a61f8c3bb8405282a2beaa0cc7350fde24e486f8b990c3a1c643f191d3080a1ddca098b94a82f07cc8688aaea82b04cc1ad5413843a0d62a08c3c527f14f66207831527b1503e2c685e0a81b12d434c540b878a117aa04d3f9100e5012a03c581164150161e2831908bd500e09d835aa8031cd45e053a98b324ea29dcc67f27714ffe31893fd900e4fee3248668a7f32d4454b53f79262233432f521d900e48729fac8070772117a9f9c77f27d21f8a9f1c435227b200c22e4b5183ee07bc0fa8aaf164e2c5486886310c922c845a88309062a2bac89e8b29100a19a289ec4290c62191439a88070cd615d438c8bc1a27a1fba5a8c1ef155e07dc593818d16a207d458a864927c62ca45e0873515d610c4403845c97834f8c594863121a22c84403866b08ba117c2ba8431085e0e3c5758b0902a6191421686270e321fbc49c893b127a24fc86f8881103e213c3f1875f03c20f241708372970f2b140fa8a9696a3103c20b8b87178207ec0f88b5097832db40f78bc0a7e3193487c53efa4ae0ab29f6c87705d94f6e3ca831f27b54fae21783ad08b54fa689d8342a7cf0fa416953e5816e072a9f1c435100a11729f0c141219d4f7e89987e0a7bb225c49f53dba4321fc29ecc43108b94f5e2188302a7ab18c49a753d38f2a1fb29e8c807278d4f3e18f8890a79b191c33445658aca146a9e5c4010c4202f49e4c11f03954f1e3168668a78b236c49f53c3913624c29e0ced303ba3d6a9dfc2d1277b0a4439253bb80a64c6a9dcc68d0e49435621783a121a94ede21681e10fda053c3c78386a76b08fc17e4f378c624532720c63103ad38d621783ab08b538c679b8e3500da01ac7184e359e6e39040348e349e6f017402f80611e6d4ece3569318a763068c920532589be4c929d7d35b067a4d1a9d6c05b010d4eae0cf930910ae023a9d4c04b029606f40e78614893b1acc24e53a7904a43cc47850eb80ee43aa9d2c6d904714e8e8f59318a74319c411c539f82060cb29cec29907e94e6e03c8f2ea73300cc8f59376a72f194c0f45395884620f6177887710792d7e2d08b5ea72700d4865539191e20da48d9538f8d9a1bda9c6c1dd15814e2e0ac880ea713224443682b0a70f224449387dea70b13344955383889e0fd29b5c6c126d54e063558341010e215c10d537f8ca643a23b6c76d06594df646b85c8a6f7013c24c5379898e47929bbc6a326314dd63608055093d0a663888298a6e700d40465371820a16629b7c02f00b6022a9b6c02f01154dae02a92b8a6d30ba4990536789aa246a9b2c6b309c2246a87bc05321ed246e027891aa6c714842b2c8cb1185157e2af8564a5031b4c94053618da623ea9adc33d26b54d7e283935d8d5a120a996c6d3005e4cb29adc6ab04353e363568f8ca6b31b449abc02f23c94d4627e8712a6970c841c3534984364d1e8c8839aa65f1b4c02f932d85d2022c8f68238a657135c24d48b38a0e12a44598482a63f0194966531980720a8c5cb5309807e0cec10d52ef80d20da497252cd814a4c2295bc18d255f111c1cf5229808212fc914821aa50f17e42f1527b82d20432916c43121ad48a642f890124a946762c6922c9f6716349774faf8c06199a7cec33b236e46441cf4f9b808e0b527c4cb25152e05545624f8586162a327bdc40f08ae3dce1f182d69edf48643f548139066204a7b6c64f0bbd3dae32b81e8914f0da44534f338266105431b90ce8a9304cc20a8537219d150e2a185fd0a913cc636c806d05c64aea797c2fb0dce45c2794d32d1e513cb6015817701f53cae1d584569e4f10bc22c4f2580ce4a8c17292b69e470c841ab4f218c12184c2b54eef8d5e4b6a776c5b5093d00de7cf803704c209648ce8f7c9dd71a143924eb788661172455c6a5014a00ec15380c11156120a75ac5b702913ac621991149cef10ec1fa4e758d721c92738d2f922b908f6434823c978f01a495740fd859219f201bc0370e02) (ReplayFast.packedGroup 6 0x95468648ab8a3222aa5ebc5a106822f5a644cc8900aa012461a4c899882011c6834c558e9637d2512cc77098228925abc5551bc1289663b8c790996155463e4a0d9a0e13046844a058c261824300860f03364eb4043917f00c215546e249c7837a271a4f1c11916ad271e0e38b8e901b07040e1880d140a08248c48c550056278c4e382a729a1271e30086130a8e0fbc0de83e51912384c50682ff1a6a0b8c51280bd138d283612a874f1c05278e1ee83ef05ae28140e181c1041200ac340822d037a0f940df89e3138a435c0f88a0c940b20341ee83ef05ae07041f281c31abe281417f820b0056344c4af4a059a2628146ee8613038218240e194d7041600ac2378572a9a31d2c6464d139a2653446444d1385460a9c68954d7a9ae0b941708d38a9af184c30486010c1e3264171917e9bbb070c0df80fa9abf20341ee83ef05ae184c0e083e50c02070c0df8d5f18e6358c6828ddd0552151c236802b04160bfc68e8a0505d203ec64e480d87ba0fbc16b8613038218040e1880d1abe31cc62a8d05055237742a3846d29ab256c0154ddd9a0a0aa40e081c31426145c28c8d511a9211b4015820b0d06126c27184e104f531566398d5f0c26070430081c30412462401585471a9214644c3480d87ba0fbc16b861303820f9430081c329aa315440682fd1bba08248c4802b0a8e11bca6b8c7118ce31dc63c8065258612fc2608c8504da30aaa6bc2a729ba28126eec3e507ba0fbc16b94d5101a0bf462a8613038218040e194d7054e3774502802b08da151ca6eca130a32536e69082e11945535e6388c6718de0b841528a049bbb0f741f782d718aa0a9c4ad480d98aa0f741f782d729aa184c300855b0a8a159c2ad81c1038637741538a131b42145c23691891a5236cc0158f9f0db201b434182190936215425d880c9bbb156c3ab8c7c9b8347b40454a138382070c5098a15005536866d085170a2631da6d0cc7d0a32364a62ac3dd07de0b5c0e081c318aa00ac64482091a2632de151895a98ab0f741f782d729aa34d464486130c0211b423785471b42370401d86d900da315468982a30d5a28545cb851510aa377487992910ab632da62acd3508de370436c846d1b4200eca6b8e0304da315426091e4a9af34d42378dc100da1b642368da1097e535c45b84a8a9af01b436c81c3037e21a49708239196e0b7407d54d58382070c105802b08da11bca6a8c891b42370401d94d71a26094c12a8c551c061334a6cc6cb23c9535e151895ea9ab1804309846d0a8e5354300861308da151c15287191429535623694d5054e285428c8d0704aa1d546ce54d598de09543aa8c84a9a732343a78c72940b07040e18a05140600aaa68c2a518dd533e11f83af04fd5336239846f0bc1532e35c86b70b6d5326106820b05f902ce31a80b3015618541ef81d6a98f07fc1008a88a98b05e40be802aa9870d54a5954c18872194c0bf81e8984718ec31e8c22a97f10e40b681e4a97b194c0b781e6a087194c0b781e8879710e40bd81e4856b182c30285e2855f0ad41e582ae970f2ab40f98ac2921b24345c39042a97709141c45043a0862c52a5cc6230efe1f948ef94378b16169a80fc30d0e6a407a86ec42d21b924368218ac5121a50dc58a549d87f60c2ca4e54b78d6e1c9ca5ac68d0f1952ce35f822ca963090413b43058f4a19443fd4301860a0f8c18054af8c9e05a42f154ad826a4ad2a2ec41528b952ae3d292d88a4b186c9fb8524a93b0a14158490da086243458a549b847e0e22486cac52086526c486949c96db2db43f1549d8c62516c594490d958a107ca4f83c7121a191457d8ad907f2486c2ba858116425274883947b17822bac39886270fc6249c499884b21b6208c3f684490f1e0e4458494a9847e10dc1c49305060e529e0a780df03c1529609a85b8a94708fc98282fea94305cc0d9549f8c62440aa4ec71d1641526e55781f11629526621a8805291951be05b81d0a8331dfc1a153fd8b2a0432821d46f158a24349fe9042a27f10c489f5043a83210440dc83c5164e2b6430e871b08121f8c493892f10e252645758429061a0a14a2f8891055a02dc0e8914f0266161c33e8b2115f615ec1989042a9330f14a0c84110862523aa4bc42f2921525640393cca7fb243456c871b292a4ff2a49c43129255256318862f01b219f45578b21100e02f47525493882252461e29490a8c70f14a315491900e116aa47c31708ad51de322842d0f2a51daa46c40d076e116aa45d2d322e60e12a27d44f1259522639a9487885a19143f754858c9619a2a41c5030169517609981d0a7971c642bd8bc09093101c9e5877f109224cca2e52898d0e4a22a40c42f08ad51fe31387e2a7130a149c4547d8ede1662a3dc30d280151e6206845aa42b48543f8547782be1fc486ed0dd03c151be562946f100e51da436c89110da0ab2a3bca9703ee2c9aa37d46f08222b1448693eb152e07dc56c8b2716120f0c3188f37279a109422f845b016e2c941848317086a190c5758b29050a1cd43ca87f11272454c48e5475886251ce1dc845aa8df51bc56254718f4e1feaa37ca9703de2abaa36c335039544dea2e9137039551ae31693cca8d3200c5e854678a4217c432f5465821e0742a31c41108b551862bd865ea8bf0a1418682b0a8bb1c7c31387e4a8b7192c4008668a8b3)))) (q (q (ReplayFast.packedGroup 6 0x483a61cc6130c1215ca617cd5517cf2f9c187830d15ad2f9e5f38ad0985b19f40024be786222ba25e7cd55012200143578c2b0cfa1c9c38181c303821a44347802b179e1f0c63140c1a37a03025e7cc4118b20fbc1f28be7185e30b418182e5179d30be2838555188a1b4412a8c5d0d5200ec2328c35040a4c6442a885d11e645ec3bc8486979f31741ee83eb04aa097c61a8c3d06b20a8c19e8bce97cf310462e86a918b20fbc1ee83e50c020fac3078c3905fe0b8c6ee8c2d00ca336c028826b185e16fc1ad8be71879336e61c8c35263243d49404be78b420cfc5f349d5874e0d6a048c0050e16275462a8090947300cc0178c6e812300144ea94d1017e35546428c511b3a00bc0488d1127661ab442e927714724e8c9b7806129e528e62608a38812353ac35d8cdb012153ce6de94f18ace32caa61c0512985336e0df857f121927561f783dd05a22754a7581c3038246240df855309da243251cc5531b79275636d80050e160f741f782d129d618241f28a3913aa1fec12a8cda93ab183c36d81c303820f741f782d12312001435d82090e1618041f587c30b6e1dd434c80170f860fbc4ea4cdb87de0f943a38a6b8ab60bf251cc3dd07de0b44a7581c30382462410486010c1e1ee42db821f0056275688e81c1037a052c3808a6b1472336c4ea54ed8e02151aa75c1c3038246242a994e7989a28166cc84c11b7102fe00283ef03820f740e180bf140a539ca6f918905a25342a6fc55329d6133426394dea9d7311425f8c40a9cf0014502870b017e35541f781c107ba070ca7086b923120b44a738c2b186a3124151803926ee130c42c8c451066159c61681110a0e1cb2a73c0bf29cb133c6ea54e1a9c213342678d92a9c331242648c40940b281405f8d5529c2133ca764a05817e12ec6aa800529ca539c2668c81005e1d3c68a8da526ee14c49dd885d19b249dc50254e5817e3554a7294e0a9d302f456854e5838607048c49399899a3662955d4d9128902fe05f8f2f9aaa1d3c6fa49458e9e371205fd2ab1e5e4e64a72802f038607048c480050d7608240de870b29d2537c23286a10ab6154c65380a500b64dbc413915510621214241859b0a0e1ca414d821f043a02fc015814b199a045408f8945101d53a69558f2f273253a4a72c1c30382462463b94e5191a00d4a7553999e5e3554955874f273231bc646803329d7154ca6c8c78a9a31ae4a6853999aaa4aac01793991aaa53ac6864f2f9aaa3cbca77c75918f93cbe30986010386070479791890a82001435d92db1aaa1d64a76c74f1bc13cbe6aa92ab29d23cbca758eab1aa94e66a6c8f2f8de2184c30486010c1e3e3c9cc874f00be016c02e8dc51a4a329c6748f2f06f60a02a75d3990e9e016c6fa8567195d53a601794d8a9cf3164a72c74f1aa9538e30986090ad14aae6aa92ab29c31d3c62c4f25814a3c92955d2ab18823554a708759189153862a98c450ab648dc0338c2ca55730ac6aa81c10386462461a93770e9e217c62c8901038607048c48c350d46495495554df8aa6363aa6ec05324b553462988090a55731143ac85531891490e38591f09b9337346e887b71b913796104820b04f13686236846f09d934d635c8c8e9a331a843518d4900aa3412689c6c90ded324e0e081c30d26490a647c5310935322600286130c0211b4340868f0a821c92634c6af0e493156357872697af07040e192aa97171a1439649e3843e1ca24e3c5310cf922ae42b8086800b00146aa480d8a2a2b6a2a3c1bf121900160028df081770f740de83eb171e2f8c08f854717aa0eec1ab4005901a0f741f782d718aa001405d88aa8a8f278c5c740bb8c02012402286130a8e02ec1538b8b0a32271c6684b8b8c1e180402480450b720a9c0168c8919962e2c6d08ada97171a9c10282a70aa6363c98c846710aa2164419855b1946029403380bf15ba045440548ab800a3132088c0a5018102ee6158049008e01146898755190a02ec3e18c92817731a46378c7707ba18041f5860f191e0d7c2df8bd6800b320462a880d000a02ec5c581110eaa156c659411180c2119c153802d014a1d544558d9d00aa014c6888cd5040a086442a885910ba202c4199277017e044404348ab898222aa5c5c5530eaa36f228bc4cf0ace36f205dc6130c02151400282a707ba0fbc16b8adb0a2e1d546ec4005854e3154406802d07ba0fbc16b8613037a18041f58d1904220814353931910aa217493b94d129ba1514002846700c24e8c04384c1098a364c6f2805306be333c1a08b8b17aa02ec088880a800b184c30085450d4e4c6442e927710b220cc42a8205054e00b41ee83ef05ae0014043802d037a2b6c552895d0a2e368405d8053101604446674005800a016c06085171a69537668c86a72632217493b8c55101a00b42a994dd27464dbc030855b194d5376353931910ba49dc0168db900c213040438d9900a633446ff819f0f9235faa68c7c31bfd384e6dc84c51ba934d665585671b653466153880d005a0f741f782d70c26070430081c31a6a34648c48051044609ac2a38e1329a214646b98d211996067c02f8087104a43cc90087b91b5953460de8b8f17aa18043078cd1023e16e45f14e138c02184c2a381bd0c1e16fc38c8bd5171e2f8c66dc77f023e336a68cc08504ee1f2468c4e038906357e454808a9a6b) (q (ReplayFast.packedGroup 6 0x1d646424a6787ca0fbc17e8d5518e2319c1708960941b322425083dd07de278c16880b90112355400286130c022834a718a5b14d2150453384c3097a3672533c1bd14ce2e6604e8b8d96422abc05e8ad894cf07040e18a6694d307040e1804914cf00ac65b87591a21296e002870b07ba0fbc4f182d118a9283625086130c121d6464280bb0ad127d61518d0693c7070c0e091890c2618042a08089000a070c0e08209008e00ac34789d98d761c924dbc46f01120f740de83e5037e31e46c7851513b227d40e381ef03e233344db8a5b0352115a05fc209008e00aa05cc0bf1b6602e4409c3ef07ca070c0df80fb0ace0bfa246c2d10e51122e25f890c817f34a404481c1038606fc05c80fb05ba02fc8c48d930db201b411c886904da22dc6ec84bf23f102fe36c806d18fa02246aa83ef03820f740e182d11f3e0a8c4ad895f047200ac431804910be4ecc6c940b99a5231f40448d5507de07041ee83e503860bf465582e112ca2584015804705a22f3c7cf40918942538a044c091017231244098db300c212346aa8c7d017e022430986090ad2122c94b8d2904aa278c7cf448b8122204c05c8db31892355405f8089000a0fbc0e083dd0386130405d8d9323120b4205cc0051aaa02fc04888130112184c1f781c107ba18240e180b90a0e122c2468569258a0b448c48a0504aa283428a8d8f14274a5c6904a0d98f24a5c638448d8382070c51c91891449122e05c85071aaa02fc04888130112001430983ef03820f7430481c318561454620918905a2299a05cc0051aaa02fc048881301121abc30981c10c02070c05c848b186a46242a092db29c5122e40980910c2618242b483dd07de08441688d55000a02fc0488813011202ee3579140817300146aa80bf0122204c04486af07de07041ee81c3017213142658d8f23120b4405d91411b8902ee3098609248d02e66aa8091017e204c04480b918f201840e081c3017631bc8c48a2518ee0456045882722aa4a7424140bb800a1abc6aa83ef07ba084416887512282323205ccd55017e02444098089000a184c1f783dd0c0200bc08a8211185a0b4405c85411b1e4b149ac8da4817302e46aa811507ba0fbc10882d11026122c5098bdd00a6123405d8a0d1999122e23683dd07de084416881c1038653541ee83ef04220b446aa802f102606f4029848b09262e345ef8a0d199a046408f808f10ae0852506c02f00c2278a08acd55012202fc4098089000a184c1f783dd0c121804307811505a23e3c3579359173104560178d55012202fc40980890382070c8c481151b1e09541358d251aee017c0458827104a4554879848324021aa46e44115805e01848f180610122070c0e09189005e355405f88130112022c413915504aa47e4254933d1a4102e608a882521e63554151829b0122001405f881301121abc05c8a0d26b229a45ccd1411a2929a614d86130382182430081c323121504533d2c50ad12836151829b0c26070430081c31a1246242a092c51b8a4a04454c2551a4902e66aa8091017e204c05c8088822b35541518091017e204c044936d0173018402f8d2504aa3422044c613038206f430081c3190a31446ec8dbd005e13142338061141a02241518d11041246242a084eb1b3a2e645338a69017200ac0288cd5022a1206413808a822b45544078115090102266428c511bb236f45068061098a00bc30981c1037a18040e18c631a2208248c4854109d636745cc8bdd14d200ac028822919aa301c08b811f011222a42404c6380c2131401789e2941b0184262802f0382070c28a8d9d231234444f1d29d2745204e04880bf1aaa318c6ec88130ea2381a409cd55012202fc6318c511bb232140e181c108de2834105802b005a00143098601102615046ce8c2d1a221c2c35d89e2985b132c6164813800a1c2c05f8c63190a070c0e0846f141a082c0158d5507de0f7435c918905a2344410282a30e5a014c66a8c51190a00b40de85070926159c6598add154a257402d80a5022204544094c63941a00141f783dd0d5e318c385825505a21c9a631cc63012253b462694eb9b32132c6ea51bd85a219f27c6c7ad070d318e6aa8091141a0f741f781c3038246241688c8103860704237820b0056014c8c483dd07d6318c7cf8ccf0546097c1ab8d7b19b70cec5694c638ea237d262ec6af07d6183c38586990f8e1f043ba4c3d811647b49404a0d88de283461e8c6318ba37d2631c3dd07de070c0e0918905a235541f2856705fa09dc1e18be698bb0fbc0e180910c2618241f281bf0e62317261ec0910c260fbc30483e50c02070c0df8541187a317617f80fb0add31163a88d92987b001435783ef03820f740e1870b0e520b4410f8209005530b69d991491f19283604880bf1aaa07040e18c8518a237646988a0d0ea2381c02f802f0a2a132c0458827104a455487984830ce223eca784bcf85462b42048c0bf012237b2506cd9d231209ea048cbcf07de02441ee8a0d05a230b461c4c2f98e234e46928f25193130b610481c1038611bc8bb4bcf87ba0fbc50682d101220f9412a82ff1bb92896017803518ed28360488005138e2f3c616857f1aaa0fbc1f28c2f05fe0c0c12f8c3d0aaa09540de81bf0b0231145128a0d05462b8462ccaa503e62aea622d107162930f61ee83e508ad30be61783dd07ca) (ReplayFast.packedGroup 6 0x53c47b80831c1a1b9c8f888b905ba1ebe38586130c121d1c392856b0afe1ec43d7934301c922e665d8059005e022c412883525f5091e620800500b237c451c88a10116209c42f82471171251612082fc917336f46a68a6711de3422123ca391be2310445094d9000a021413d824700fa016451c8df1188222840458825239e209c42f801d1ab234446428cb319e64ecc9d18f2511ee36743558e071c1a22e470548a1a3e6228465d8dbd099e13346d98d8f29a2251265dc4c71bd932de64b92a31a2932764508d4d1ab2358c36391e4988300140428081188209ea649c4d51a69323e6ac84cd1a9131f6369928104720ba464e4c41800a01ec040807f00b237c46208553191231f46b18d491a3a32746ac8c73099a4cb263ecc7d191e32ec3a78cb2991f27c441290f313c6243c9b08e069913135463b4c7d9be212ec63b93991bd931060028c89188253946f64c4180f601fc040805918fa32146798cb31a622f746204c7d80b2020403f807b0eb2038e6558ced18fa34a44f8802f014a0b8407149f1811e4dbc4f84c8987ca001403d83ef01020bf403f8df11a3a32746ac8c7319c2354401784cf265e4dbc6b188250e161b94879926b1ad61d1c3f98d7098ef14c48be4c6f9a520b846554c2f8e4a15fc2b54a63985e34724fec2c90a72036240cc819259527c60ca8c6c93bb05d40d749d393a607c40fc89dc93a7274c0f98a62938727c44e181ff13f9318e29c920498ab471c544448d8382070c2464c518382070c3478691005531263098609238931163428726988300bc9b780a501c7038c4124c3586d24eba616c2e103320da49d691ed046930ae1f783dd037a070c06a80d9009a0b4a5efc1c10386082c040802a90171ab402091eb172d19de0cc808e82b3017c04540bf8382070c05f40e3840e20d48798239046a038c33b8159101528361708aec8a2f131428b409d837a06fc04e81bd037e28325cccacd03de2ada52dcd511bc24a0469449f58c56102c3f148a19ab2131c6a6448b90e2228205cc15519dd027604e8aa303f22ada04ec1ff03e22b32044c6130c1215ba002c089000a027c04e81c1037a070c0df80b9005625544a781ef129102e60448005013e06f40df894d12a607bc4ac4005800a02241f783dd07ca122c05c82d10442087c390820904d22f5c649869908ae0c0a05cc005011207040e180b904121aec023822d00560f9486b8303837a06fc4a9895903e225e205cc08901720c0c6aa82a31a190c0e0e081bd038606fc4ad8abb154a257c01581ef01322a3205cc1bf121a296c00280890172138c1f783e517320c0c17f855513e92e6600280890172138c1f783e50ab6154c17e89f584c227d252dc0891aaa0f741f28ddd18ce296c1708c7104ba29a622b8be694b707040de81c3037e25945538abd12c207bc0158099151d28365c38b1c93eb31dc64284bf18f1122e00283dd07de02242458047237920366cc8ded097e36e2245c1c10386122c246c6810d0600aa245c00501120fbc0e083dd038627d4015868f091609b4246448b838607044fa802b0d1e0014394848b038607044fa802b08de001404480b909c6355430983ef07ba18241f282d104a609a452d8a0d1b1e3484365806d101a138c690855b259a328a52dc46f1a6236f436c806d14b6156c9668cb294b711bc30983ef0c120f944064a0d88de0fbc1f28a0d05fe3774a6b8a23097e2512506c46f07de0f942ad82fd141a12fc6928ca70d9a4c7a506c3dd07ca288c187845714ad122e0e181c113ea00ac347846f000a022405c84e307de0f740df8c7718f21ca4168826d091632124fac00507de0f7410486910919138e35c804909c6323a406c2ff1bba15ca05cc0890172082c5cc880d000a296c38586130c0215046aa83ef03820f740e1825d04a60b4450689f500561a0439449f59f3e35ec1ee83eb008a333c1ab8cda901b184c30080890172082c5cc85411aaa0fbc0e083dd037a0fac0e18a6904c2097412982d117be11bc0158045013a02641ab8b8d101a13244fa8ccb154a2a3408b8ad2901b367468882a310192f7e3ac8d9d1a2236f428a803b05461ab45cb84bd2292120a534c089017235541308a6894b7355452d8bdf190a1d3c6464bdf9aaa022405c820b1732296c1298c2d07ba0fbc16886130c021504304856904a6082c5cc81c1037a070c237802b013a2e34615880d09922f7a616cde10e9e3762615cc451b49301e237856897bf0a8c6884a5b8112098405c4a0d98fa0a8c7cf49f593ea31da4dbc3b302ea3e3205dc11b297102e61f783e5038606fc05d80b905fe03ea05cc0bb1aaa02e45068a5b136d299e30986090c02183c63c82a31f1d278e698874f1a7126de2b387591b7902ee1ee83ef13c60b4405c8d55000a299c4db94d701762f3c5ee937710ba45ec91d8ead29b52f7665982e11a612f3e68182e1192d26de1f783dd13c60b4400289b70d061a4439349b78172355453383e507de0bf41ee89e305a2022400286130c022e642a089b7179e2b441518d07099234425e7c6130c122f3a5ccc1c1038611b4024802a936f02e453383ef141a0f744f182d10112184c0e081bd0c02070c2a089b7173200aa5e7d2c50add299e1f78a0d07ba278c16880b90112355400286130382182430081c318f211bc2b78a67005601242a092c514d3))) (q (ReplayFast.packedGroup 6 0x243c2a38ce511f63252044c005003a007c6f88c5d0111243e6b98c9f11f71454506454787ca0fac1c78369185a0e0c65185151615038e02c801f1b662f7c03f807b01c50bee002801d003e35541228df101061abc1f783e50a8e0bec36f8bdf00f60bf457594d7115f1c2c3a388fb0d310bee00280911aaa020c6f888a105f5151e8e6800500b202446aa80831be2135c63c802f0116209487982fb0db6243c03c80771a4a33a46e888af252a373217dc7511b890246048802f190202440198d0d1be2091408ac1bd03860b3c06940e5806600d40de81c309c22894683853901c902461228df10a8e318c0488547094237c404186af0c121c2c39287270a0e14e429e829b059e045492e82fb00c2202c50942fb838606fc17d807901f5045603081151a0d1ebe00f91fa8a8f00146f880830942151c3d7890f00f24a5c696490f8d5e1c2c3098609185d1ebe030808b104a473c8798d5501061ebc48791e50ce21b4464693a304aa32da3d7c00500f21eba487c4a114c6535c9d247afa52e1eba450c01d003e1abc1f783e50e161b6c34c88fb0e8e22842ad894491f718241f283eb0c1e1e743fd87c30ee92286309860911421d1a45ccdf1037a070c06a80d30a0e0a6c1678d050d5a22ce2419149172d22be309860926aa228607b856a89c3138469a44818a0e23ea122cd55048a120404188a10c2618240df856907ba0f944868583013a11743e484569143003c002804f140912066f8848101051ebe69c86d123c9120600784810009091e36c92ba848b003c0028083010a09141178247009e366402794eb00be01340168df10116209c412915521e64a043d784831a1a37d4283880b05364b123d7c04d1be21ab468a84818d5e1c2c39280cf0e4d0916041800f000a01341228d2d009e120412f8d991a1a35fc35693aa8a2f1ab498444eb89d62a4408c8aa889d7047c08d8a888903003c002804b19a1091e0078005009a0704304860f037e465c13b83c70f820ec40c085e2848b34b4041800f097644a4002804d0096013c1f783dd07ca0faca7585530aaa45d48ad825f0f5a0d5c1c38caf1a1a33446fa8d7f02ea0b9419d819f16b5020e0428df10106091425d92a7191e37b426694e129be1eba122cded010602146f881bd03860914237824709d600b401a803300622f7c450848101b6145c1678f9e8f5f1d3c6d245178d724d9a275c517048e091427585531a52017c3d785530ace32ac6e0890e89d7145c1238245010602142758d510f62013413d47b198c637c2275c7b129ae13ac02d808b104a43cc99089e28f63037c275c74f09d5145e041824508de2f7c02582470a2e331c667874f0aa6336228bc24508de2f7c041804d048e37c40de8517104e455442f87b11e5e154c7cf88ef053603623d7c5531aa1145e0cd808e89d7184c30486010c1e2d5c8bf4247848e020c0278575010a06fc278890c848f091c122846f010637c40e081c317be13ac283853d0a2e22bc0458827104a455487989f1237e341c6908209121e00ac03d87ae915f07040e1805900be00ac1048d028a2f09142378bdf010a084413d44eb848a11bc5ef8083010a37c40de81c301b60b3c13d4247810637c43ac82468903341c66586bb059e08b41a6827e848b020c0428df1037e091428b8481005a00d401988af0aea22cc29e84ea916706f40e180db059e341c27792a6915f22e46f844819be206f40e184810eb2035463180d30f620a6c16788af11663e7a3d8c5070f622282275c4eb121912066f8800f14ce28e4283848122aa1ec43ac88a094cf013400786130c121804307829b0902217c47794d91f1d120624081c3037e018402f805b1a4a329c17d80fa947306f406c45178a2e35324f8c5070a7214f46a891bf1a91091e0de81c3048d145e0308df1037a070c1238df1037a070c28b80d518c6034c283853d1aa20a6c1678d49237e341445788b3903623ba28bc6cb037a01346828517009e352468c86cb1165145e06c829b11de474425442458106145c12292aa91f70a6c06d48b9a40a228629c853d1b2509166f8802d006a00cc3a781bd038636941228d148f5f06f40e18ca3048a325a28bc0831be206f40e18c9d048f00b401a80331a923414122c53d01cb0b3c06d4083800a020c03c80e5048a278c68e4245800a020c03c80e51be2310412282470a2e00bca6945178d9a001402c808b104a43cc990851705c647946a645178d9a47946e24247800a01646ac8c851a62381c0178c3c848b22841228cbb1b79091626388b881cb020c2ad8005010601e462080e5048a36f46428d31005e4a5a122cc410106039412286cb23ca00bca778c72848b31046a687591b65039628b8dd9098e36ca041cc41000a016400f8df1048e1aec0418dbd1a9a329c63c80a511724dbc41290f3106a4b84692807d19d2039407382dd05ca371438586e723e2091438580590c261824307856b0f5e1c942f4857f268522e62678db30976133463b8d8e8107001402c8083098e1b2c45c807d26ae1b2c2638c6723fa27c245cc4c7000a016445c802f18e6319c9618c7091731b2c9bc47b18d42120a041c00500b235646428cb3005e32ec045882521e6020c679807d1a621b6447d40839be235646598c85000a32ec7928e070e160164017808b104a20d48e780a5048e1aec620801f010a) (q (ReplayFast.packedGroup 6 0x278e21389e2915f192445746718caa19c22a2c62f0a89027632d809c988301049ae4c3d80da4e9261cc623288d2d7e01f8b5e985f01c49d84bdf8c6a4f8247bc06b11ed2f762199312979f44848e048e9837a23a2452c1bf11492d6e20881d489af195c4a243498d76135a081c34902050bee35e82fa96af11bc5ef44e589ca4cda533c08122e5298e02a925094b710cc8214a39a2fa4a9c1684a25a19e075c0559166942704fc0ec49d5864205044ea4a0d885a1fb24f8c23f2489278e32093d29303192c21d87fa928b10f407c81ec8a834ca42a0490f882e50a247dc439064205b41d288b98f4e0e1a459cc8319021852457c62f0b021992454c321082650f21b7d0db0fde1fac2f9836f112122862b785fd0cc9209621b93b49027196422087fa901705b421c83828f6343a448647a387d20f6410e82d28edb104c1de821d27ce504a338c73f0f461fe22a2c4fb0b021512304c079244d14ae295856e8a8f18dc0eb453b8e721a62295d22f00f615a228ac7a32541136e220932689af0134167822c890713ec30a852f0add1206295853b0c29093612681e88207040c3b6430380be4c8217dc0531dd9091e992864f09be1acc2f393370c6616342b842458d66135c9958081257244a408ac63309f64672071c0710202068c0c340db83de07dc55b40b98682086a04bc57f24b902461b4823a811314c4392408380ee062a01bc083189a136c6f881c1038602240028c63240a14f401b820b005611bc1308480806f136c0e181bd01120014069829b1be2481429e8507022a00dc25d81bf012248bc40982dd048a038c12340918112001426d8df1022a00dc25d92050a7a036c0e183ef03820f9417e8091179e25844b2802a812300dc25d8df109b602240028c63022a4814283853d038606f4069829b01b6120c07184df05f63672044c097006f355401b800507ca01cc1f7806f05fa02e404480750c12183c03885e11be206fc5ee80910606024c7c4430399ba0b8464a4091901a138c04884c31b7102e603a86090c1e01c42f081bf15e22af404980b9151d022601b800500ea37c44508075011100de26d8df10c12183c6318115254e0c0c5eb807500e601bc03885e1006e120c40686db1871120e0e181bd01a60a6c90285071be2045406d80e309050c0e6f884db254e045463183030a2a0284240846f17be0f1c13c4481a40a37c40e181bd01a60a6c2838115101a036c2408d111b3a038e35680e28a2b136c6f88c6318910c0e26d92051be2070c0de80d30e42318c28a83031142538a181cdf109b6318c08a92a7240a070c0de80d30e42145413a826103820f7430483e50c020fac30781bf0142151c01583030f861ef42db83590bbe0e140a58613831606ba181c3dd07ca1164181454787ba18241f286010a8e199422c809c8a8f070430483e507d6183c0df87bd0bbe0e140c5896d19de34b41b483711b151456130861307de18241f280750972204c17e856f0e8e1e943fd88011006027226dc00f00860012241cd8f1a424c746514481837a070c06a850701a60a6c17d86a101c63aaa17dc7591b25091e6c780e51a41091630986090c02183c7c78d0301cb01b412340e3808222ca06dcd051a92010445c409198de3542045c0410d5a2e5a044c6130c1201bc2b940839be2020c1228089011628142708e12811709140418df10c260fbc30483e508de2f7c045800500f60bf42a3856f08de09145ef8d2d01063554237824517be022c002807f00f637c41f283ef05fa03946578059012209ac1e191f317cd02466778c2d1afd022e04484bb1be24a9c045855529d5022e04484bb1be24a9c045855329d5022e30986090ade37c4237824517be020c04281bd038614e406d82cf04ee1f246ff4089810606fc044808b09b62432045cdf10106091404480e5012235543d8800500b2022c41290f301c601e469292810ab63712071c60901221804309860f1be2020c122808909c2363c3d88c791aaa039400280590116209c42f93b31f1e209487985151b8a31f445440898c261824071856901c602446f8808301121abc38582fb010a06fc23a84e912190bee9048d8e81c709142378bdf05f6204c237824517be038c02f805b1931038e1f2846f048a2f7c1f782fd1aaa070c0e082fb0056314404480831be24aa40718ca31a420b843808a2081c708240418df1255211bc1228bdf1aaa00d40458827104a455487980e30902141c9ae8483179e4e82240c08318d237c2071c1bd0386340c071848110150bee04480831be24aa4237824517be35541f781bd07ca070c02c807f00f60bf42a394d705f60b3c13580db0a0e23ec01a808b104e20948aa90f3090622bc33887c30472350a47dcce51a4236946b986d323dd22be01a84830ce21aa411c8d3c8a8f007436f846f0d5e22ba17dc2fb0ea2364c52d80351b810bee0de81c31a2a3694019880b01160a6c41380db22aa4d7a071cd031a4200cc6af935c811302241228d550122001407182fb00b237c404186af18f200bc045882521e63c8403c8d2525024b6c6e2451591420012044c2451aaa024400280e305f6016400f8df101061abc1f783e50dbe2f7c03f807b26560bf4512808b104e022428a8c7118da319c6168c748a2b0fac1f28383037e151c6908cdd1932119428a80a513022b1c9c58b0a8a8f) (ReplayFast.packedGroup 6 0x30f2a83d5071049543621d87a72a17200c3fd5509845e037c17e550787d227c2a82c0992965540e19389f085ef0bd418d429985ee0a629edc4230e6a19049ed5501808e52caa7fc4270f2a485c4f142f185e24c12a7ec73520ad53ee35a82d4a9f31ddc3e654f782ea3ecaa0cc11f283153d63c38783197553ce3c387d2a8a718ac08f9452a9e301140a154ef8dba1ed222cc431062a1162a76c7870d3153ae011801501a95396239846d0b6d538e026804b06ad53861fd82ac99771cec65d51eba9aa47ac06b54df8ae612bc2c342b187f60ac2a6dc70d0ae553660078144a9af0d6c0288358a9ab006400780d6a9a7009400b80d2a787147c9e19458a9a345bc86754af8526031c27f54a58d6a1ac41ae51618b1a12262449160a8ff1adc393547b80fa0c02a38c2932905512e280919c8fbf495c3ef54478ca21ffaa1fd257056550f635d8726a8771e543f8424b86421e243c2824aa3d31f648f454358e7a1d0c34c542982f605dc01551878c66461a14cc0b1053150562ca86149bbb105409e8ddc9d5b195c88b8eaca82708bc1c14cdd97be10540de86371e6623a43958cdd1909503639a8e14a7cf15bc2b68501281945ce21c9172a7c319043ca89e30b16055ca2253998f1618d49cc53d3887651c29dac3570d7e0d6a9d8c7770fa53bb632b8eeca757105409e835d009a07429d2c40905624e8e92b87e4a7430c848e2c439238932ae1908caaa7330504873538b8c4e50fa9c0c279050201cc8b84dd98dfe09f22f5c5eb0fc50dbe215887306dd08ce09b8dd8846308cc118944aa6f301dc0c05369850a0aaa9b3c80323794d862118890a6bf200ca4651638642458a9aec42b26b31cd41775357886643a22f5c5eb0fdd4d56329817f03d94d0e32b90f8a67b037c88a5337924e436c8c44d49818a0b246a4802aa65f16542f0532d851a0c4c169532b82d63dda994c2c106ad4c9e037807305f94c860b8944ca613104c114917ea5f710cc22d52f38dce1d1a971c3e108b5181630292cd818a02d2965cd711eed4b163bb8358a587164c3cf87851a094aee06e87bf198d4aae1908382a553195c951c1e900ee43a2950c413027a032c0e8529d924e4a5e86d89e2a523477c3ee525d8bf217f42b94f6f80e206021b2c3651edd494625792498c9e15a2923c3e905a1491602180a0a477004407d52378b32185229dc6550ce214ec3fe4e0ba512382a914c34707e93dbe211836b05ce3dba904c29119dd381e32b81e91c0e43a2902c413045204f41ab51fda09e3d8c8fdc1991ccd47de19087a7070947ce0388186a3df010c16851ed886a116a8f5c013030d479e18c90d6a3cb405480887492025478e25d86f6a3a30a0413c91cd80e6489a8e3c04506b947160bd9434a37f1e3c39887ea99d310fc67451bd8f4e204a8c4c64118dd45fe06582d0a2e71eb48b1c17f070d45260a98376a213053c0f44eab8642369488587d71d553e3e7c481869f1b47dc3c049238cb211044914f89864604041ab4f2f87fe1f82792c7b30ffd3c863c78a0c9ddb0f841918ead9ae243a2755c321221610dc3ec824a9c2705bc0d74e0d8f160d7209dc78b02760d72705c6e30f6933a63a0873b19d1381e0b28d709beb1e24112835c852b0a546774de1895e13a26eec22306ad3766111835c9ba30f8c16c4dcd80de01dc0d644b382e612cc2f2412588ee147a091c1250006048a6e4c20f19d937160b784d69a071d146814dbd826650f26d9c7d905220fd26d2c41304561e241ac436f86de0bb26cec16b23cd364e38d8285055933960688ce49b1f08ac3c4835c9b171ddc6284d7b8f4e331a6bbc16527f135c607a92489ad71ddc6b1c58d24bd357e86f87e29ab303dc9714d5583820c8c8844d518dfa1e243e74d1581e634526a6c229026e0d726a4c27900e60a026a1c21106ad34f63bb8ce09a7348bc007922a9a6b196487c4d31825a04f40154d2d82da135a665c6331995251e05b949c9247248c03c89469a531c043e74d2585060fd268ec21d06b934661f483db06b13456076802a9a23027c1404d0d84820c1a684c1e92232061a682c3250ee9206640c8b5e9a0710fc07c916a99e71e949794cef8a021c4a676c323005533a62099109224e0c9434c4ca38c66122465185b699cb18dc0ec4ce18276325266ec12d0055336e2c485cc99b3433c0eb804b01ad33560eb90cf009648aa668c43f22c5323e647835e980f11c46034ccf809e127a666c021030d1dbe3b786989997122429f4cc78cb211043ff4cbb8e821a62512c635144932de3a4907299671e9c96c4caf8afe46aa655c43907e9329e438949c97bf10545ef4ca38c1614fa64fc71928fd327609d85bc99330c8464bc23f0709325624485bc896312c42b6424b8d321e841258384991f0fa416c4c8d868e0b623d5c7010fa51e863d087ab0d31321620a90ce99070ef43e94c818c9e15ba63ec4af0bc931e6215947a98eb00f49c040e980ca03a2616c05f185902ce0de80b298e71ab49144c71897e48da0b0c06902c11cae008872a93ab1e2c4ea4c6f885650ea2a0c4fb0a812d5e31d9112848b2d5c1224c6d8d3e344a05cc6ab017102ee20280ba98cf1654a574c638b1a529262ec4152829314620994129893017c9b441bb80ca4a4207fc1bb01fd20560dd8814912711a444944f988d213e2506c6451419))))) (q (q (q (ReplayFast.packedGroup 6 0xa8c74b55d9a8b22aeaaebd17d092e469435e835cabab18f429255c9ab921262ae9c6b325715746111805306b950ae213942b06f1573e8ad827cab9b2b8c57a830b163d323e02a8c8e81b7036c54581fd1545036e06d81f31511572e56781f71541572620a813d009e0742375c4151b920d6c1ac82091a610e0631b853e849b1bac1c0824cab770824add55c78936005434c55c58e3e0a149d24ba7974e1c7c5e5527b864649ea5c5c67b1715570e024849aab83004400780faab7f2c540ff8aaeab7b1954663844125a607a2addc20b04ed56e68409091098e3962adbc6b9092d333e35c8cce800b30ac0024c35807230d273bc7d5064239daadac137025235c2a63d4c7155a07f454a4c8f8826013c0298c8e8f471e8c1dd8c50ab6712e43438598ab6304a409b8d58ab5f0c8cad7455f8ba6157aad7c129021956760b785e080f301dc03c92aa970f2e1c0ff81f91545552eab085b8a9db10540de8ceda24e33b41fa4fdf85ca0b847ef501585d240529e9cabb06162af2825cfbb06d23cea7e1cfed1f860b8c8255159a2b207dc1008ac2a2b32a2c0fc8a949d6f182c2b94dd98c761492666c01919992ea65aa945916dd2d66321815f03c11e0e3c194ec90ff15bc30a858f286921bea2f886f18dd21d620e864506220fe41428c6f127225048a99555104653841988448907b10149ac466fa2ca06d228acba903de2d621eac71d017a0aba1bbc8750caa10d45e88b0315e64f4c588831f0846145456681b906ee0e4c54f9463156e19bc5708285061a100c315871b112221b4493833d2aa50dde9e98b11160610d43fd814d0e625674566878f156e19bc570830d050a100c0dc8423063e0f5441e888103ba0dda28ac65527a62c44581851510fe0a6614c8eb68a2b266c4cb8655029a1ce421a87fb07262a7c6ec851490ff2c0c55b865527a62c441e18bd115e6266c4cb8655086a1fec3c7814d0e720c1428a8b3910fe2a7c6eccdd9044e381a43fc1b708460c7c0ab837710fe55548ac8ae090eb0f0c43a54fd98de4d668998c9e90eb21d422f5355a2661f8a43ac3c310ea2b3418c831716060c2459e8af308561cd4570871b29fa552c49c948690eb0f0c2198319062e2c0c1848ae115e60a1459e842b0e6a100438d94fd2a9624e443a8c6f23124d6417685f31672037c1b29355162156b635b94b5a96a1c92ad5c17104920e22a3cc43528f1318e31a8c62ab5318d40eb559387520ed41965413a826564c34c523b80de48ec05055a7876208fc9828824ab4b01dc0c155a380fa45c2ad0c6fb0fa1567e531822d0d7614fa041d59501054de6aca9378ab3b104421a9546a73b0084193939cab371a043924df5877a37d28bfc21f22fd566631a85b8ab2f032c09881d086ff11048de8305030d041e1bf81068533204c20892fb088219640f4837d254649b406e81bd0faa041c1fa8299058a0744182918a9bb3204c3ce83c70cb243e406e926d27361104703853b01323762acac021003603ea3b7d1170ede1852ac9c7af004a03eaac8c6550aa60532083c1072b19563e1dd8223013209daac6c7710659562ea89940aab130a149ca55878dfe0264113827cab0b03dc18053c988064f22ac1d15f06354f2631293c8ab03047c78e557f8d6e1e32abec77f021e4fa2ab3c6370262559aa81c1672a05228e45189e2aaf70ffc1c88c392af344148eb51098cae4422abbc78b28054f6e14293daaa9b057ca7f5479876a51e2a7ed4fd2a9a4152abac17300de06caab9c0430355339620b8ce4942718d420b80cb142550262199408aae310cc7b5543b884e50eaab7c40f27d54e1e329927e853f100414f833d06624e1aab6c53d0b7955ae1748fbe86870fe41a1556987b2075aab3c0cd03a555961939550a5ab081c96a8236aac70ffc3f15561809e48aaaafc79f0b26177aaaec6352339556ea6a9244a65735c4995802aa3b71ba48ed55598b16555e23b85a2aaab0a14200883a9d6f104475b5149863e0e4c8a45553880a1f92aa8c3b113e1537e32794df1901553e1c98342866f454c41d83370559552e38d840921be552c2f787e2aa9b4504385951caa970a14204915310760cc46c955498ed61e32aa3c3c308b5551632b81bd224e18dc47484fb22323ab2aa1c7312a61550611f953f875e202a97ac55b25e954f61d88384aa77088413c49d985a21c2c4ec54138046007407d42eb87a60c74a0982ea8fff1e9c3ff553991ca1e62337c40f0cdd4f8e1c983768b7f103c18c93e28a5b18cc30a852d0b7d54de21193ceaa6b05c41c155338ee61654196432986520e1297fc5f925fd54c6189823f086e44e23bac4dd0141165e2cb8774a42f109ca1d879502ae485a90ac427242a0de2a64c43d01f25322960d2c104ed54be010801301a954b601080d4aa571dfc311811b27d154a6189828d01f22092a21c42f288550ee320943aa9030ec420783192901549e25784eea7634ec487d54f9a1f61e3ca7c5525880a327aa91c21f01320a02a90c7ad0fa1033e10f80cf05a9547e02180d4aa3b19ec3a3512f886644baa8dc3190866103c907551982ae53fa692cd251121545e193838691cf1e5447350ff88ce43faa80c2792a0209faa8ad4870e620c1aa89c0dd05ea49b2150c2a124313c9621d8f24aa231b7c34c4cc5998a20eaa87c65707ae43a287fc06d21fe) (q (ReplayFast.packedGroup 6 0x91e25d96390f721ef42418551048e42ec7f2826104aa59147338fab25a63d8c122819900ba014c63a8f1287bb09b412a8e44848f120c3de909b0f7a120c1238dff2c8a139437f84bb00924ae4319827304da1544b1c87b92176423c7d5901b067a1aac240885510b643cc445929311e20d8c7b183dd0b76439c2c892b723e50f761ee80e28903085c98c82a51d424a9c85843dd8f7a1ee485d826d1f5658e419e82730b360f742ed8f63032e13821eec5ad09ca1204b1990b0848f1ef46ff87bd0f72120c2a890bb07ba12ec9698f632c72091c733909b1f5606649b582670b36406c270833f1e2616b424e85630ea242da270c3690736221c27e90f30ce50f76b1c87bd0aa212ec9698f6306d21bfc19e86ab09c20f7412387fd2572166c27e91fb073513f64448887122243ccb1a44e18f7a1b743dc87c10dfe12ec2a8822f042258e427084fd06d2174a27ec46d2ba20d74af983591fbe4ae424d85ad07d61dc4319869909fa18542ec853b0f69174eb1c833d09764b4c2a884830dfe1f043de85d3264a1ff495c849b09f622bc33a909b17722da42d983eb07ca0e0a5b4d643036215f45b44bb98afa195c5dc8c0f02aa06cc5b4467597fa15f484d45d3ac720cf42a8848308da12ec37f87b90dba1ef43cf87ad0ba6176434c8675048e1ff495c849b25a213f42d947fd805a014cb2193ae8ceb18046f586650afa2ff2270c21125a6083c00e801509724ae424d87ad022a0f747108cff06b20cf427045518f7a3802270c3691461120e23684bb0dfe1b743de93650cea15543fe848307ce0f7c3eb83f10fb233042a986992b8e387c104820b0a620b6468d8d45060e386c15482e91405120e3de8dff097619d424184e086cb1cd41b244e1848a1382241c675097615442aa87b90dba003c02985530972174c241919f2c32161a3fed3650f7a3a82270c55125a61bfc3e087b90dba1ef495c849b09c214bc29385b321ce465c00e85530ff919d69b296390dfe1f043dc87bd1c4a19d4136827309c60b548058ea71d2639ec7438ea51cfe0cf435582a5042e21548798c3d08be0c3c56b500b8cea4d94271826d04e60b54b1c87c10f7a406c223845f21623eac1548ad69c530cf49ad885b11164aba33ac7bd0f721bfcb1c8e2526ca38a48058fe500be3a8401792d720161ef49b28ea10f721bfcb1c8e291c4a19d40178fe500be42ec25d936b1f5620c6455935a8ceb402c3de93651d4200bc3dc86ff2c7238a47128fe50cea141c02f90bb0926021c41388291062217c445935b1f56099c80d9281255e0cbc116829b022246ce76d87658ab642da33ad0bb08da12ec36e919f093645f42cd802d00a63eac9d7935b1e3e57dc355836310aa216c87989130f0219d43b295c700be08e416e85870c9258643da873901ba57042b9500b8f7a399a735d1b3252538a63de8e292c7138969b284bb04c2095412d8fab2176591c029849b09c2141c7128e298342399a712ce2500664d6c42c885d106649dc7148e6980c2021a714c03320163a4c15191cb010d38967258e251cd20864151803910b24ebc4198363022238a49cd874b1cd5591eb218e67211e3c4c0308c74ac8b399c84784c52135590e733819f1e254d469a8908e9e3f0cec19e8f1eac8300d47f2901b185a3d8ab1fce6720f2132c84d563d9cce130483c5351a0f212f484d47fd8c664b4487386030c1a163c3b7935107d20f8c1c187fd0f6958ee03780a0ac731ef43e0904e91b323642e85637867a0a9410b56358f0219d497756338eae406ab18cfa3209242b4020935aac5f0cf483a562d89823932b15c44103d158a649c90df13e956a620895a8ac4f191ca075625a5f62432b11c6330b6d58862be8b20a9b3006ca6c561f8982066484792d31ec5587620695f308b549a67d48f2924d12f3e1fc83110e362f3ab0dc63103b1586631690e6a9970044007809b0cdd4b76a6587250fb24b72a8cc31f2a31585e2c191b8a8070c841d29402ac2b0c642078f2aac2710f432c926d03d2059468a561186221122b07d15f170d58361c88448a4330a1490c8c6ea89f30e43bf944eac1710b40f051f7874e47da395c1bd0e552d662128b58aa070ebca814233877608caa38c41125f535de0958d7693ab10544ea40b9807a02e22cbc0f128e10cae1958596852b1cf414a43ef87de00dc38a83dd05ad522e0198f9e90c301b443053b78c8a4eda5b6c3ff16d93cb603b8f2ca55701fca454dc9882a34c46e4835ea02b109c5f44fdfa32a4b4c9554bef8842107420d8bee9daf394c2648e5c9d733f7c75c8ed705c63afa7efcfdf202a3eea09dc3bf027549ee094927a979b18f431f863b1799582635e849eac0f18f431f8aceac0b110c1fa56038c9e178275bc6031d6d580603f84b8abff1bb434c55fd809e126a667c53d199d0e0627d8380852f0a5c3894c8f991e1262afdc89f0891578eaf08e532bc63972afcc67b097157de30585fd0b7557d61f090e8abe70f841eb8358a55b4ab42b955f18042004c06b55e78412579aaf7c94d040225e22b4c6070c2215a28ffc40d23fd036e32d80daabdb07f44a955eb899a4192655c1bf195557a669890ceabc3578483784c12109579e10682d2abcb578472995e3897e395aaf0c4c7099a416aaefd2d30f9d57763bb87dca4f7165493d55db8c3618645954e97854a) (ReplayFast.packedGroup 6 0x2fac1b48c3319ea33ac263923519852fae36292e521e623fc433888b0cf6099c00487d91b76330c5f582dd06261c9c67d8c0f18a6316c3a48c5699f71b140048cfb18a64a1462b4cfb8cf61b140cc90fd19f60e6a5f5c6c525ca43cc47f826700122fac6614c0f80120664263839b181e0cbc5314cfb865e00b41164cc3986633d42638eaf1a021edc67d4beb97d612ec9a24beb8c0e0f9c5f58cc318b6382426385d299871f5439a8cad18352fae5f58cad9bde131c6274237801209fc37d820907da0f9c1c1800904fe1ad411b87d90fae386c34c846f14ae1c04303860d08de17a41f683e707061f545228a6d14de1e546c68d4106d233f252bcc4f1b7613046cd42378fb21f5c30387d50dba1ed4a6686988013094c1328269001236ac52b8237195a1ba470d8cbf0aa6328265fcd9b0992375a656c3ed07ce0e0c3eb86070faa18342f087b50dc6328211bcdab001209946568236997b2e1c5668b1d03e22ada65ac5531b29295e00484bb14ae4b4c656c46f1b5609a4132826d0fb21f5c10487cf0d7e1a643728ca19aae326e3a78df694d31d3c6f14a5784ca002411b8daa92571ea42ef44a78eb236d211bc2351b76130c6ab8755198108d66dd84bf1b35038e3a78e1e801309b4004823501c636fa11ac00904da389412988b51a65038e004826d1c4a43cc1348d8304a634cc1328d5b01c633d43eb87d5046e32d41708065037608d490086c506c6326c707423784da094c13282690012356c2378e2521e6360c69987d90c220fcc30385ff0412159c70486d305c608dc253836b23b6383a253ce091ab61aec3a58e0481c701a44788369250236fc11a8cff1c11002671290f304d2002407186cd19e24bbc6c040e384a634ba004c25304ca09a46ab892b1202455400486c50d9a038c6f5400984ca38946ab90f30fae1f5400484a725c24b941b18a5714d21ba464dc5dd0f6929a68e790f325024b941b187d70faa29a43da86e323f2371a534c5c3095636ea52bce2521e64a041348a571942361c2b388b51af1295e71290f32502473c9008cbf1c3a159c254d1f91b9d129e00482531c4a473c25384a91a4d129e129826904ca355c495890122aa038c3728d4481c7094c23780470fb21f5c2ff860d0412386c34c8d230d7e089469f8b5f1986068c0808eb48013094c13282691c4a355c87987d90c221f5c1f986070bfe1f54104800901c611bc37485dd23b61ed411083631a5e08dc16e83df07ce29a2071ccbd04a609a41328e251aae473c02383f107ce082469380671936038c71082fe81c7038c6938cad07be0f9c22b844714ae019c64d80711afa565425381829afb111c0338c9b02ee25e46b840e39a4e32b41ef83e708ae111c0718a9514af0f9c04f890d14ae381a004c253001232f469740e3833a330c07184a78b86129a65ec06d1b7532b66bc806d1a3d0026129826904ca355c0048cbd195935163a78d3a9a571ddc38a87dc997b15546a28555197a1d646be4cbd86d632e63ac8de8995b0024129826504d238946ab90f3195a4b8465f836b194132b630383e70eb234ac26e87b0801311bc1f683e704a609a41c282651c4a355c87987d907e21f5c1048e3f05fa2b9c72292e105c632f43728e1b0d32329435d8553001232e42898cac9c8b11bc3ec87d70412326c1728d3b0dca386c34c8d230d76154c0048d370a2634aa71fc2531c4a43cc71f82371a5d38fe1298d2f04ca355c17185671bed38961328e251aad38a63a68d4f0dca3592712c25304ca09a447f892b1b55386e3ec87d7041211b436086989b5709b46f74cff85c2159c65a4c9385c61c1496a492b808e1f643eb820919fe11bc49586c10d321b943aa874f0eb238546498de2925711bc3ec87d7041236ac34c86c50dca24ac3a78da69b571aec35f8d1b0d9a1d5469b4d1b8eaa3abc70b4cff87e20f9c67f8d1b1b560b7417e8e1b1c431d642ad8d2a9c3703946dd4dab9b5635e468f87591afa156c98e8ca09bd71b2c3668d269b571f643ea8dab0dc61d1a6d5cdab1bfa0dac9c786a1251e36426d5cd270cea348a6a2c7591a55346e3aa8759198133fe67f874f1b8d33fe3a787551c2a19d46d384e319d31d646f14cc19be6138c6eb4c759a5e355c9708cb0981f36fc6cf84c118a52ee6350869f1b552da636c81bb21ea022a48ac2a5172d1ff674884bf1d151dc635e96188ceb1a8425f92548ce710440e845db8db61b9c13d4347868e4e7a2ecc7d519d1174e0f4890c8ac711049af44fd886a542a270c64d086607a2240c4fb1229091e3de8481048e0f761308fe4848f091c25d96390f7a0f7483c961f1ccd0f763de8247090612041ee825b1fc9120eb1e908e87bb1ef43dc9639048e1204b1e963f0906155427083dd1cda392c71f80411c51138601a8edb21763f949d68255104e3eac42f935a890741fc7e88e5520c609542aa8f971d9e00cc9d6885726b512063de87b92c72091c240822f097641e485d909b090658f4733908f006a587c96985551ec63b6c1b49641093b4ebc1338faa890709b41398fab203601049ad885521e6120c969908f0db201b40dd92812365120e9ad885521e63d8c478836900d2423c11a855505c23b6a240c4bb0aea58fc9a8826d04e609849698fe520f242ec7d5901b1ec601041b4806926b621548799281046a42dc17085671db5))) (q (ReplayFast.packedGroup 6 0x9546f7405f8062093c3ec87d70d96131c02f846d0d8247c404387d9250a0244071874f1bc6022470a40e38fb235840448d5281231d643a68d6480bf01846388d9a806334bc0048c4f012208dc01884c700be4772018c23721e623fc434927710c64554048803104c6038c0ac823b1c3505660ac80e381c609ac6ab8bb9271e13343a7882a84d71f5c1a786bf0f1a166c3e28db102c71a84266929881c715d423a816301c609aa0b1c4750aea058c071cd570f8a038a0b1c6cd094e058c1a484d51a9d129e8f18c768693058c26a87551b85058e36083f107be17fc306936b123616ec16b8162847708ec3ac8e288477354c6da86e514d105660ac84cf099a36520acc1591a961d646ca423780be02440188263046e1334263823a81c7038c4208dd284d71a7434f8e171bce32246e5423b9aae4a044154237812200c411b826b0f8a36c401a823a84d7024411b8349120649dc1358159806a0562135c05f0062098c048823704d623fc94092e11b4e32942b388b51b210d265dc938e84d71b3402f8d4b006a1a8411d8d690dee1a84480890322aa49dc94c8b5f0956166c664818d00a20d340a48101032a338a11dc6a10fae0d3c35f878d0b3612148a2938e846f00c41318d5700be0244940823719d208dc0488e1b00be00c4371823b244a4db465c826b0eaa31b4253853d06921d6463f453d8eb2377a253c6c10fb20d3c10e8e17192214f4396426b8122017c11b92350477386c37284a6846f017c9408e1b012200c41358263046e1b8c6fb42378eaa017c9408e1b04761b9411b423b9c361bbc6448e14846f386c377855b18e9058e1a68a62812300c41358dee806302440188dee81cb063491940918df6082435a805504ce058c04880090fb21f5c70d869901ca364401a8a57047608da160c64521b908ee3de8dd2846f349c02f8dcf1b824a6a072c60707ce1f541f6860d1b3613042a8838501ca1c045378a450f2a177c53640e59a8235b41f883e70e02039417f8e1d05c6288a0b1c031012200241048c530d6a1bec70d8c4300aa058c63087bd18c9058e6238c3b06d64a3c23a8a5680ab1f643eb846f2a2100c60188674809b0134160922a806300c400486f104fe01540308c71098e1b2c11d8087898e018491a405580620024378827f0122021c10482371a46364402f8055253643cc47f86c5099e36542a98da70e92058a362c6cd04774a140b1c1631b4501566c887d70faa36bc02a85dd0dd24b4c34d87b509760d8c11d4237899a1a8411b927712064e3c6974237812234bc02f81a1095501563ec861107e6181c2ff8daf1b2211bc8ed403181220024378827f046e19d402a80870062040469786c510521a7434f81631c2d20a601784c7271e432c481818d24ee21849b780771961015601885b500a91b1600486f104fe1b1470d869d0d3e324470b82c10a7a2e2a362c2370cea34bc2639238806334bc5f5882d0062334a02ac4c700c2128470d86c50d82015437880090fae127c9b5878d09de0cbc10e83550a66229c697882917d7067c6694829811a43f441482dd11164bc418d482d898e20b2453c02f006231aa11bc0090de209fc0b1847510561d246f94091801202446ba8e1b046e35e436f86e504fe229c6c14237812235d470d82370df6360a11bc0911aea386c0048c3f1a3e017c37884c704fe1b140b18d85246a4a12048cd1f012235e411b8d83001230fc02f8c70846f002461f80911af2130468f82671a8e2fac36d823697d7351c68f80e5046f3cc46c340e58fb21f543a382dd01c902463ec87d7041211bc0488d830d6a5442048cd1f0412021c0048c3f00be02446c6846f0de209fc11b86e5114f361c3a481631b0908de35086d7001230fc232805f040e1f643eb87d504121a6435d86bf1b0a36249c28767120223fc45690f30e0a08e46c382dd0e8d024623787d90c221f5c1f986070bfe1f5496985dd0dd2476c25d87b50d361bfc1b1823b1b05021e6c0823704ce024433a88a71a6633d402f929b033221a493b8beb1b3e00d40434beb84ce34cc94d886924ee06645f58a63065e24925f5c2671a66017c16088f7190d229e11b8091114e058c5f587491a6d2fae0b1867500be4a6c43492770e9233dc0cc8925065e2fac2558da297d7058c53182c1191623de0178086914f024411b86750d92058c4538d3719be34ec34e875300ba066460786f711fe240c8e7927711ee12ac5f54c0f899a131c5f5c8411a4d229e0b186c900be480487988ff114e33e467b92850ea61334263884119d5058e3ec8162914f017c900886924ee0664047819900be480443492770956131c41548418dca386c65a482b9b76366c6fb86e51c3519d60048c4e82c70b0ca1e4091846e099c0048163189e34bc04886e91bf912ae2669372812311bc3ec87d70412386c34c869b095637bc02f809119e112ae6f784cd1b35058e11b826707da0f9c1c180091056386c52b8e310956058c6298c3b114e310a0b1c4ab02c62faa255c7d70faa33d467e8ceb19ce37ac3da85c309564a0c33a416386d206640b188f1178e36fa0b1c7d70faa219c434884124ee058c04685c3006a1ed46d74beb9a66337c6938d2303321a849c9482b9a5e002411b826717d61b8c7078c6119fa373c2638bc7033220ac4344beb8d8a0024718823704ce0fb41f383830dde) (q (ReplayFast.packedGroup 6 0x421a354c46f08da416c053826d210a1324840826520121a5e25d846f1b7636e43a787552112423c843869b0b0e155c2e2c535222d167e80684bd1ff91676237846d24fa3e7a2a8c55120ca12fc8484551898612f4837439fa116130483a40a788da11bc05395e10b3e1aa42e287c30f7a0e7c3f3855104b61674401844712f11676053846f08da3ff426090088aa3029c237846d0b3a42348458fd30ece4a6c1b586d70aa11676260907720ea3f2c36a876725360dac2a8d53910cd0e7e236846f014e57842e287bd0f86167c354872d0aa21a5c01a84c1211a422c2ce8fd304aa0e7c7cc459d88de422c94d836b11fa219c783888b0b3a0cbc1cc844510111676014801708da11cc2ce469788da11bc05395e10f7a1f0c3548029003e005c239905b20ee41d434b8f9504aa3f2c48388fd0b86171c7818f4f030e060c21c91950b3b16740a4469788da11bc05395e10f8641d4354872d00660e7e9ad833d10b6222c404844503420e7a2a8c46d08de029caf084bb0b8a1f0c38b872d0d2e15442c346978b8a1cb4404818d08da11bc05395e10b8a1ef43e1859f0d52111434b8363073a2224443885f21e61b1401a84c1211a422c94d935b1fa609547cc46c588de11b482d907525263f2c12a8f9500664d6a34bc18d08da11bc05395e10d1212ec2e287bd0b3e1aa450287170e5a295c34b8029003e005c0d981b50e0e10cc8af8ead0b0e45c431b814b065e1b14260908d124a3f4a383c46d08de029caf085c50f7a00a400f882d03151b1683b89251f951aa6053846f08da40ec260902e8b8b11b423784828b3f11b423780a72bc21f24241459d8b6e18d40a140a788de11b405395e51082397227cc65509f9029e481868908de007c23695e51cba029c2ce836309f2154424182470f923934732879506d629fc72192d922e11676053868f0d0216745258551148e1c9438c8e5e8b3b11b423795e51cba091c236846f2bca39741d88e4d014e229c73186a91206395c25284a31cca1d9c2ce87e70f32246448f891110d61e04900833d1c86095471e459d88de0ec43e68e57120639942e280a70e2e15d439684f90aa229ec53f88090c3a10bc32f88eb11da436c86f918904d628a450b823f062e54c41468a6a89f312ec38b872d0b0d029e25d87170e5a161c236846f0906029c73188a70b4238b42cf859d08f6166c344846d08de579472e86a91206395c25284a30e2e15d4625872d0d1e118c3e487bd1c9a39943b385c5133646a447588c109f20cbc3838e3d040a4d6c3628855223e23cc3a387091cc11c1e13382551c8e390c1b5920110ce222c22383988d8b1a04231820526b6215447987090e0e39848a08e5e89f31a040148017029605240c690d1045a38f419e93af0f2a2902053c72d1336229c731859f0b3a168423b84bb08da11bcaf28e5d0d52240c72b84a30e2e15d462586c50e5a295c31d8483048e46a43e48e4d1cca23ac3b388c10b0e38b42cd84630052005c32a91170a6a18dc29b8e5f028a052c7118707031a0cbc05384f91126223c46f839f03fe250a481c99508da11bcaf28e5d08de11cc32782470bbd229e2368e5290831f0c241482d88de11cc7b6482b86d639aa414c5390eaf1a3cacd47538a720b2406b472d88da11bc52b86c50e2e1a6c241471788de11b438b8e531cae12f472c471788de11b438b84c50996416a38bc46f08da419426090808d8b11bc23694e68d831c5c47946b58c92301a34dc47108e619843318614895711b42554677a1ea4d6a33ac62b285a27d22a8c63329c914f6237846d09ab1c0404f84ec8957366c6cc9116894f103422e44858e02139a1f9c7d50c96445a091c1c7033a048a1a7d0190b8e3cea046c05d006606640464349834e47ca179c64d0cd109ae204871b0c3a1f8a131c411144908ee2dc94210b7508de4e989c2844f1c2ca8e872482c7010424241598cce2022072c7d90faa0bcc97940918e32261a047c0db17322a7a044d159153e2c740fa8acc810f531c54f8b1d03f62ada02fc20721fd00c66dd8def09863302004c00900620954043805f0dda386c6cd8def099a313a02fc05f1b75021e044805f010e36d4018824f1a9e09546df87d90fae1d543a78dc31b8e1aec39292430afe25fa043c2090062038c35d8089049e09540438d5b1ac2354c3a485531ac9021e104803101c61aec04482550122023c04340919bb61d546ef408f8eaa1d3c2a98e148113017c018824f04aa082404486bf01c605646df40898cea00c412882550012082404880890dda038c70d869b011e1d4c6cf8cf5006a144c02e8e02811f15d427895de8113024438a80890cea017c0188251049e09546bc8dbf1a9e023c68d4091811219d402f803104a2082404880e50d82038c6bc8dcb1d5e023e48192770342023a072c091011219d40188251049e08dc35d8227044a36146d18d611c2e346c480890322aa49dc0b18b5f0cee023c2cd8cd701ca33da11bc09100be00c4127820901c605663ac8d4e81c71f643eb846f2bfd024602f803104aa1f643eb82091b7e381423786ed0d761a62044c03104aa093c044805f0062093c3ec861107e6181c2ff820901221d643648d4f1ada358423786bb23b5024602f8031049e09543eb8d5b1b7e38143a8846f0d76490c70440898eae1d4c6ad405f8012313c02f80878062) (ReplayFast.packedGroup 6 0x11c423680250b06585c274856b0d6a18c431787310e4a03542ce80fb05ea1d1433b859f130d19de13682d48b3f118c2cf892721b62564a4389a28b3f27d4a2c89c48b3b1a3c2c1866d0d6a1a24908455985e624322abc55b0cd90fce0de863107e5154686887268a73381470a874f1ac114de053897f08de11b42c184e68a6b1e343e944bb881a1e32231c7190e3628521a7c34f20110f76219937e873325640f98952854f141c2434237ac2a45c210cc64d022318c433440a78a7211b405381110aa2098411b8fcb00da09d410c826d0b3a11bc153935108da1f0c3de907520ee0cf4900836b23620e62153c46d014e14e4088855104ea086413984470b3d08de23685390222029c2a88275043209b42ce826108de12f40208fd700da4d4412387c3213214d484b4219a05e12f481f41118432029c088826d1f5614e41ee806d054e086411b846d20f242c42ac84bb10aa3b6c87992810ec90f7610c80a707ba0442153c219014e0444139901a8433029c088827504c209b4139853908da1f0c3de82191ffa3fb47be8fbb202e4064020806d0a69086608887bd0f86029c13a826104da09cc11b853908da0a9c36c821900da14dc2ab886310be118c7ca902f20ea1a9cb1b4463814e0444139826104ea1ef429c823704da1f0c15386d9043201b42ab886310be11b429b84630d4a15647598f871f4e3ea43b3836b0ab6324c7d24559854a022a2abd281047215249008fc30ab63b122a4d0b50ab63b6229bd0711f4642bc82490ad008214d633b9200843314e411b80a7022209b413082750f861ef415386d908da06ec431885f043258c483842198a7208dc053811104da098413a87c30f7a0a9c36c81bb10c6217c23682190d4e0a9410b84bb2c5e40ba10cc539046e029c088826d04c209d43e187bd054e1b640dd886711ca222c06f8029003e3e1c7d38fa906d649a43b3879b0b86111c10c918e89770a945b442a788c611b47e58f711fba3f847f182050d5a010448a87670daa1b0442a4219831a0e72088c2190a72029c25d868108de007c00b846d004a028408886cb097e3b24153829b0a6a3e541328253045a3ff47e5931f0ffa035c2a494d28a6b0a9c14d823708da14e408884bf20e21aa4237880d002e11c4239802505521ff406b85370c2a155c65b42a78a7211b410c8111097e3b24033823720e21b2c00b84bb003e029c05085351f2a15644778855239e12b442a90f30a72019c11b846d097e41c40c680a70b860a9c83b85c71e9e069c0d1902f1e0648047ce8fcb088e1a6a2acc46d1d92000c01e8f03034606a47a7902f03ba05842ac469b84b23ff229ac539097e029c23682650a690a9e23682a70ab33f2c12c85358eaa3ff2153c85521e6019c36586890d2611b411c929305d20d8c83987b50fe641e2088c2190d5211b4237880d046e14e405386890052007c349906f1da6428403386a502224044137826504b2411c7d08fdb00821b641538b9710aa43cc8e792ef252648042568f5b06c6429c2e1818b24da1ed2153c6d908da41bc02082050d4a019c231801708e211cc012829b05523a6406b85370c2a155c851870505d230f4431886510d2217c4568905116e4d6c39b84ad214a1e4485487b7214d044611b90a104323b4c29a8e99054e044229ac46d046e428425d86a908de20343a590a32152155c34d91170a6e161a088c3090a72019c850846d20de029c74c803b0a320294088895f105e0b5441a825301ce0b847ed42198a6a08642ad90a2843311b429a906f046e428435280a70d5211bc40685390976118c36887050e964044854826f04ca096434d90471f423f6c2c38205008201b42ac8507222e14dc74c821910aa217487988f322f6480424390a70ef21edc85246978f6e037229ac539097e11b429a855b20e514d611b846d0a7212fc3a49070846f20a411b44ab8bf2433a11bc4710eae14d423987150d2e029c25586c50c2a19242ac8657046e1c1c9e089588e0f3a6400b84bb003e029c05081a31e1a074c0e38952846f029c13a826d04e61a3c34087270e0e0b441f181d708ae08da383c417081e32f2362c68f0d020f7c1f880091bde1c9c13982d089571d5c29a8539014e11bc23684bf0ffa12ac3628ffd04b23f2c036855720e6156476480a505d24af461e46c58a6a14e425f84ab08da1d3c2ab90728d5311bc23682351bdd1a5e053846f08da203413980368a73029c23785391fa609648048261210a11b482d84c90d2e420229cc46f08da416c3548f990082029c29c9081099242141398275201240ec223908f048e1f0c846908b06d60cf49ad91910731171687a91b68a7311bc0538539210a09d481d86a91f3212ec00f801701420634847846f08da416c02087c30f7a422c846836b275d14e62378dbb1b7212ec29c855b21121d24843908f0d36161c2ac85c48a73005c053846f0d2e4024137903b08da416c3548f99008236ec6dc847108e6009476886c50e0e218c42f88ef0a2e0a6c78394d301ae073c29c8615210e1d242ab90888e0f0194366846f0d1e1a2411c920105ba0ba484690890e8e1fcc84746c588de3b44032801f0d9a1aa47cc868f0d1200a43628863178e08e497292011eae0b741748363211a42243a3926d0fee1fcc182818a8d8b11bc748846d20b60104347868110be23bc10c829b0e4e)))) (q (q (ReplayFast.packedGroup 6 0x44a42e1868e8d3f0dac4b64693806620c2347cd811bf237f44838d2e895337bc25487d701021f64344c0172b76095a254cdef0102380400483df07da12a43e18358895338040408def0f7a12a43448d57088e3602344c3e707be115c51987d5180a181c1f6860d0d12177c6018dfd0f2a2fe4130953c8d131bfc02a45158fb231a2254c7c3001236046878303867a37e212bc6fb258d05662238af8810321ac0408257061200243478159010a09ea0acc25702b212a418140fb81f614545c844a98aa6326a1bdc075078e4912181c25702b20c0c62785750eaa330411a430384ae02043478e010f8a1efc34f86c911fe473c18184a91a810c0e34980090d92240447f885f21e60c0c6858d2726ee4b849358c7b195233ac021806f0d110c0e45a8d2e81030974627815904ae0c24040830306f502061f883e722ea02021bdce010f7e181c1f385d300fa0dec37b83e70c0e174c30683c70bbe2de48c5819b19a51bde1f386070ba60dec1c787d5077a0f1c57d8b291612546454b4303898e36ea12bcd571c020564444883508aa1f1412b83030dee09bc62746f7898e00cc2668dbb1b36154c6fb86f71892155465846f790c6217c5cb87490536271c6f943038d9a181c1f386f7120223fc42f90f306061ec42e9807704de317c05c8c31020206944308555188d0c0e019830311de22de16e918c84af095c69748898012343a41ac7c50d3d0566700883502b121ae3478dee82b305646ab469f80121a8c34f8d168d934e3c37b86c91a81210662784cf1bad056630385ff0faa11540ac47578bfe1834999408181021bb43ab48358d1e37bc406c7591bad0a9e2cd82a68eaf0ec48b846938612002413d468f8f923802344c1a7014114e602280710346028229bc10522320f5c86744738b1a16da237c01705ae0b4c055917688db102c05e913687e70fa41ed835687333b8c715818f1c650dfe009926e81f703ec5c181fd169103ee0f981f71681005e29b899b002e0e644b54017802e20341bf80fb07e611cc4ca853908da263430c89a3220611bc2fc865f21f223ac94b897087330e6407d8539131a005c406837f07e611cc4ca858b08da18644d18c39289e249c08790db2892278c3c7897108720ecc87c816d0bf20e1c1ec90ce88df15d407d837f10d611bc91091028d03234c46445398eae0dfa1ccc01712f10dfe1bf853713350dfe00b95ee814f1e3c5ab40918afa11c200fc64b0ff1005e29b899b002e0dfc4d140178732007c34786810e4a029c4b280910a6e266c48a8433002e103c31e873508562f04184920e814f005c2078840803f0e6448a80170a6e266c43590d10c3a029c1bf801f14b6268c29c846d12ca11c62cf8c6e873314dc4cd839908e2005c31b80d1123d11c64ac80170a6e266c435868f0d121a0423784710d2622244c3861b106a007c29c941312ca15cc32a89a30e6a22da48ac537133621ac237857525da2222488c42b2801229e2078319225d21064539130805310bc01442378c7a31ba00fc017081e44fc00b8689003e08da29ecec32ad6409a29cc431062a44e2231c40f227d005e00b80fb8a7a14dc4cd80a7abda2532014c3a12695009618b8892802f005c231853713360dfc4cd80a71229005e00b83170a6e118c4cd837f0aea250a00bc41112fe14e4208853d0052007c00b8025122219cc0a483b923fe115c21980fa8a7314f431a81bd0a72445c29b899b0cae21024bfc86b08de009492e8cd88a7f10ac90c446d8c7a18ec542446388c61a3c340847108da14fc435846f244124662088f2a88c71a3c34087291232118c849495f85520a8c80749538862452a4a1c9871346257c4b2863d124b1c7463c491f8a6e266c8a68398923314dc444899a8a7321ac23785690faa14dc053899b0a7224562ba857f142229bc31e871b18f224348af8a228a7314dc34786810e4e2454435846f08da118c29c8dc31b4638142c38da104b231c40368d36922b1c042ba80a707be0f9c3ea8a1114de14dc4cd863d07861c6c63c948f1445244600b802501ad237e1f888de8aa31544392490588425042481c6230b16046ca2748a7886606fc0148693114e0a34ac983f48e6f103439b48fd881e44ba479c40910bb4d54a4343f387e62172472c725265914fe393853e91bf002416948a780120fc41ef831505a521ae344868f10d61d1c29b899b22be229c420880d1173104489f48b78c7a167ca43480d901a25e2453c86b0a6e266c34786890e8e457c1cc48938822115a435c53710bb266c1bfc029003e14f442e8659088221ac401837e90d721ac4bc488f833e3b92444c57b130d221e1ff8c9e90d714f4100894c90cf0ec4a4d485d8a7a21064ac883583ee253229ec0a70a7a25fa416c435105920be2bd9620905b200ca31437f86fe07a2414c37f2c5520360fc89588ffb110418247f78f1632723abc1350ead11ce23784730d811e6611f83b104f11d9615181ca8eaf11b423995988e6f0e8479346b5881a1ad2396c44120851c5e64f8719125e232c28f4709864210ec45c470787fe50e236ac405224230e2362c5c71ebd1b06329959c8d6b0c841d0835a8d5310cca3946a7877a3472352d0df18711a6e21d91f68cef18f4a24459fa346197a29bc0a70a6e25fa2cec747281915ae3178581237114de32485370d1e1a04237801f002e) (q (ReplayFast.packedGroup 6 0x19249e84c03834206547a24bff8d221a0c106820929d61c9416c43cf97f62ffc4ba81f518050ac6497893310e2208c15883cf0891301623b87169807259c318945b072e27364cf8955084227325ffcbff17f520a6400882897ff25d40fd894e97f727244a44bf98c62585a414c01d004e19344144beb829e53fa5eac6910d06434420b87252bcd2f4e8c092ac96bf19249e349c98d221a2c34189c917a60f1c0da8b5f28b6267c4ba8807262e501418b895b0e4e25843a3871b0e6a431a5e9c9c90d061a544ba8807078a4c5c91e9405062e09cc2ba895b12c21f4c38d8a4b0c72192c63c899e96bf0054013862d0c62052a4e4c9c912aa4fc44b6841b12ce0e444e6c3ff17aa1124184830f299225824e4c3ff03e22d7c4e4899f12ce0e444b689cd17a624e24e6c6450416083c5068c6f0f1e258421b953c9393200447b898113920e444e64b5f883e0ffc22286910d0608245af8bd508920c44187895b12c2434420b88e497ab0ffc44f8bd3a1be327c2b58982977318b4a2d4bb38416005400e8209258237925ccc8010ff92e463ca8a7a871b082c107843902fe1eb41c64b8b8c5a19925c1c1971dc92de67948f9896bf25d40f8894e8b8305d42e04b418c92160c3324a8589b2177a53fc71b140d29ee18f93e294df026410f827694db1a3c9364a6b8e361c6456d40d58032003c06a40978c9e12bc04b47f78fee45f409d4a698642513252bc321074a0d6a525d3d10f19291e3118894938b10f498947f99002192c3d287f928b619b42fd89c4948b10f44c64a418616475a519d42f118128c6218831721ad00962188024942b10443188e41142a433a514c657144b43a49518606804b0f0c0124a238b2a05e42f14a178042006c3754a1589c225945ee4a11866e554a502c4af2c05274e14680c501e2520a4e3c3bf035d27162a985de9387192c40284350ff5268e3a28cd0933716eca6e85b6932b11dc28d47f98ca21fe24c6c64d2626005c0f449878b0619b24c0c63129091cfe39f873902c5245e9ad876710aa245c3cd497f86da0da47de49799e7e0dac79a45ed8caa17b24b8c09b012a00aa4b5c7ad02ea17924b2c0ab0096005a4acd0e907ae075a47bc7a71301016e02d88f6929b1e9c8cd49438b024c3248fc58b0c76172a48ac6472605005e00b90ea84c7005c131490f802e584a483c0172995240600b95c691ff005caf446eb802e1baa45ac0171b9122ce00b95b49157005cad8466f802e19ba444c01719d921fe00b94ec90d7005c6984861802e21fa3c1c0170f05210600b9428906b005c9954831802e3672413c0172595092e00b824a901b005ca1a47db802e32ea3d8c01729e91ebe00b8cdc8f43005c9f3453b802e14ea3abc0171a911bde00b8e068dcb005c77646c9802e356234cc0171ae11a3e00b8d148bb3005c2ec4611802e3aaa303c0171449174e00b92428a83005c48744a9802e1e8205fc017017d0fb600b94c486cf005c8b24303802e459a152c0171e590a8600b9202846b005c8f84163802e1a62015c017005503961d3919481c7440458a408d8b160206311944e80c3012424c4031811a00c425480610102002430886070bfe18346878d810d46038c6dd92551202217c8db8cd321ee37e4181935b042e00cc01c8c4f116609649538d57054a37ca071c0610012343c0408d811852023401884a904161bc41ef87d507da038c53386b90d7a37cc1ac8df90606302c3ed87cf0f5a1e3c969915b17f633c426b932d084e0d9c5d98bd305422832046c0310952082c03080810012343c6c08d9b02c6038c0728827120208d49698cf1011a313c12c8d570e9e37dc2a9880c846b002468786a31a2637f2072c0091a1e0104351915510be3104045821b01ca0c0a0b1c0091a1e1a8c3eb8dbb18e6495419783031202455442f81631882022c2cd878d01cb1adc38f8df2806312a40308031046a32fc2a98d9b099a313c12c8ca080630184254820b0062038c35c8df301ca09643aa8d5681cb21042a9854080631bc46dd8cad00621d243aa8df701ca355a2a0c7491bed12a603086f10102002413e80610de20204004827900c2020470084a91112150400483ed07be14e41ab8d811a5e334c8db833b10aa43cc2e9836b0f6e37f22e9cd2f07ce0fb49498dbb25a60e1457b454191121f646c08d2f19e22f1c431885f236e334c87b8d9b01160a6ca3f871b1be512a60048d0f0102018470084a90de21f546c083030f9e4b4c6dd8c731b3601248e4818d03461d5c6698f9d088a15ac40444a98102018470084a907ce181c2e985410aa60f9c1f6838300120f7c1ac87d51b0234bc67883031bee1b340cb8369236a1cd45ff454180ea1f642ff87d50a821b943a3930b062e498c4044541997e01d400483ed07be0d6437887d90c221f5c30383e70bfe1f540f4866710121f3c374838b19020c6418b922f2826150435c8df30606095a254c0811b020c0c6978dbb19e2065c9c840619bde12a4139806086070c0c6c042578e361c645ea40619bde3804254808100c2096c12b87c318bd095e61d8009186e30fc3ec87d707be0f9c1f68777067a0d6412b87bd18c1095e00b878f06d60e14518825680c300246878def1c02020434787c3006636046fc8dbb26b601840d088aa8d1f37bc2548e0101021b7c3e1825b0fb21f5c3de86ff0f5e) (ReplayFast.packedGroup 6 0xc6c38d89cd10fe259c229896d08360e447c58bcf0daa1ddc1a08989139230dc09a89aa88a725d4107844d139255044d5444f8416105c4e6420b8416114c227859d8d221a2c341831706322584393895b0e3637c44d691270b3a267a105c6910d161a0c105869514fe103422d897b085e10d4219843112da267c4aa941312c21cd40dc8fe91dc2415c1b284090632256a53fc6910d0608244b38405062e0c644b0872712b60a1438d89c9132e09ac82a8e191f6a249c19890db112208dc2148423133e25549b3896c889b25d44aa844d03ea2feca4f894894a7088499649918f062642246c5b3092a1232527c36722dd29362c6864f096a24aa524c2412b09264631a830321cd0e364b68991071a255251fc0f301da00ac4209564947b09fc023827880c7018c052933a895712ac0f44a378aaa0c02517c58f090128b637f94f294571c7c9e14a278f9a091c3e941878026003c0c3495f8f5a53da26ec95f1d05092e1d3824a86f713741bd446d8c5211b2354c40d0d51288e1c9951894070c3450147478c5a1d1a510c62d168117061d985c0943f194c5114459881e116250bc013142d11ce31684728e130e9c38448f78c8a582a46fc80111ed0cde1ef88de8553100419b429f85520a7a118c20704611d5e0658756879b4a8c68442eb879a0baa43ac1b910e928760e0939c943710049ed4a19999a47aa125c43704951e8632787a0941356dc64748ff882a23fa503c40b2831280e2048d928c230e9c30849ff97be57224fdc3bf2aed27ae21291488dcb083c37249e78b1a28124f2c14f14090c1621a8803060927862c885b8939b0a8c4ba49bd935625d2151c94f03fe0a8c4cb476586121d9477082e11fd126b6106820f0faa10d41fa497f887e0fd2405c43f101525ee348868b086a4832060c03901822e5a1a1c391063e0d0a405c74505fd11364aa899703f225d21e7c20b041e54fa151c94f03f625244a7880b088a0f3c1df82a30c8e0824821816f297a0f5c21e95f3089a1edc2f285e30bf61554905444d8546191c22286910d0619a43178bff14d61c94226831b20450a8e4a782a3101707c44aa42a385461a2640080dd0aae49b21c1c3a319310a8e151899f129e0e0c1c781f10c5611141e783fd041e25549f8896d1322278c49c90df0fc227d43bb8c510e36256a1c1c94f03e22732151c94f03f625220c0c0270d06082c00a820f041226b40c683c71bca56ec380844d05460cbc09d92b90d1257cc1ae81a3070625b40c087bd20351a2610582090f861ee47df8f811ff240a4803836b0d5a01049a442a3804e26b41e38de5089a1c04105820f079e1a2415187c31f7e3fe44cb902903f20dac40589548d13091c4bd42a3804e26b41e3844d2b76082c15181a3071206044b642a3804e0f3c4d683c71bca113438082a3101225fc4de896707221a224dec6910d061c9c1048ff51de63de47f8834114fd0a8e15187cc9017202c4b649ad935a0ef45d949ad804e0f3c4d5c9490402265a4d4c31f2a5525fe105820f087654f24bcc61d1e5d24067338f6303223c4a3fac14f0b951d1e32386648d3f0a1439a836e8d132824348868304121c9c38d90211efe0cf47f8444d92ea0c444ad42a3804e0824b1c8247146e294c78f91071f01009e107820905460f5c01383b906b2443c34f4181830211344bc8f38889b0dc44bf8fb683033fdc4bf8f3e804f1a2422681b9004e0a8c218842f086a10644e481810c8a1d1c1868a0714321014637861d27bd1d1e151843112c11a2622681b9004e0a8c218842f086a1064348868b13920f0c3a38de50de21c040c087f5140628b4510861d0d1106065438a3f0302286a3facde50e6a409c3e190248d1315f438d90e0804f27ec1518435004e1134344940b03ee26f2344c44d004e27ec1518689281610c40fb89aa8d1327ec226863f0d1231ba3b2c7310a7a0b941718eba8d13113401389fb0d12502c0fb89ac8d130a8c217896d127206e41518419063e5554a0581f7135111364fd82a3086210bc21a843313ce27fc4f5863d13ca27fc4f086910d161a0c39387470eca1cd438d8e10804f0a8c218843508661a4434586830fea1c9c01389e113fe11344f2402792b61a4434187270d160a8c3fa89fb086210d40138a3f143a113638d901e804f102431f81b90eee0a8c218842f086a10643bf8181004e289c524831f0a7d06062048a4f145e0c7c135828523b1009e34886830e4e1a2c15187f5086210bc013871b203e287a013c63f03720a8c2268431085e10cc20c83e707ca1a443458683003a009c34a876504d6249c86d87ed13c61e3c515858d022a193c93387cf0bc624040c08689034616f24fdc9c9054610c421784350866286454389fb149a28b451e81b90c8a1d9618f84050a7d0a8e1e182a307be115a34fc3b51bc90a8e4ad871b006e449c206841107ee0f0c00a802308be034c4a789f512622084315895b12ce1a44341820b041e08246f287270f860a8c3b2833d0f7a3dd4a9e869f215d0a8e7c58ff105463a223b2d0211f620cec3b24c379dfe3c6419e8ef098170e4418f94fe939327244a489c9079e1a0c34a8c0b0f1a00540138149100e0f0c22f87d304e630c2619c583247930c66188e4d033a38b2618c1a103363bf2614cc29032a066c7724c299c5a063c71b4c0f87861eaa605c3cf180f))) (q (ReplayFast.packedGroup 6 0x27bc32481b90cea30fc52f86410e5e15d42b2858114b1230e61f8bdf146a19349868575118626cc0ea94ad149e0f5c0f580ab14b207a4ab3872691874c342ba864d0cea30fc52f8a23148610e40f493131812282c38d88c314fd225e31c8649100e04444a846398cea2e5444b86390c824f4453c4897990e2e544dc83c5180e27dc2168807036e11ac234862b112a225c49c893129f21fb2643cb950c9a4f444c549b9972a06dc33a8c0714f226e432081ef13ee13840a7862b17fd2e560e281b70cea30fc235846914be19042b58a590c52225c4988c3f172932063208bfe8d03188428e86810b4931fe25b80a08acb119423584690c4e159253fc56b14b1293e38c8a4f118627448b48a0a94ab201c08846758c8e19d4318866912fb201c4b1cc3f12ed230e23284690c4e50b4a2c46758ad630fc36088c30cea2742461c8c3060a2682461c56b14fe30fc3608c7b12a2230c33aca550cea2962461c8c312ae2f748af89630e6a119c403866d0ab6155484448c38ad61b04232846b08d2191446188cb130a25f4a1345658e32159263dc1b712a12ffe235846717fd31d693685672b7931ce27d919d0b1a070c0e08c7102e612dca074c7186ce00ac24985b898db0fb49984c6b8062185261fcc3f0ad62612632d56718c311043414c5f893611ca62dc5752371315e20b8847018a433c065887e98a711942358c390efe47824d5c9ab26f9311e24c8497001e57e2621c46508d611a4310851b0d02168a620c1270ead30fe360846508d21c6431383ff193e24bc465897d0a3530ee23584690c824f744f1497d8af225f2527c46508d2293a33ac71908ca11a42bc86748d83160c3604c098c62105c42388b3219d2db61909172950f17ecb0146c1950e255c986895118121b040fd894a8d832a1c4ab930d12a206dc98889a10c9a30249058b770bf62db43208993095e1b0261bc5fb14093026619897697ff26ac46b85ca97f71ddc3f1871519452f5646b88d10b4928a632181b908d611a45238a28976712bc9599250973718c49314a2991ae28a25b6c46b08d22db25b2c7a524cd2a1e543856b16c92e5653689d096cb160cb0b866d0bf617f430b8631172a191432189a10b0620145b28a5e972b06e423584691182249c5ca8a6d12a12e5691e8a5896db2614313871916d92dde317916c96cb49443f99266950f07c42c181b908d611a4b0b856b0cda185c31889d71002277c38c8a86968b0da47e94a878c8a2db253fc62b0c4e275a536c71913e9293e38c8674948b18b4b0b4a3f813e06ca514c46b08ce05542e54a258ca6503a50ac40d23e90bc611f83b1086e569c1788306939b0c841d393b508a64d2a4e4c2bb01ad26f619083a31bba471401549ad8a4e49348c94015949a193c31a81bd0b1a177c93384b7006246742808503002926ae234846b1129267e2c09278932f10dca5147618ec224d4a43499180f644a226ece9709b90516025952d028926361898824931319343d0c7a103d114c629895b693070fecb08497b886e0c5c1d494a292eb195c27d86370c0e14dc1f383df03d2005c8674537837a14dc30a49718c0e4d5a4b6ccc70876511c1bf49679fca0dc47b14965882e075a4b0c3e12255007e400801e8bd7242448590db21be17aa4add15f12192556324858125d5253e4a78955168a047c5bb4955822e046c5cd494f972a2d9408c8c088e171c2ca6d4949808601bc903844f2489243e1a08f8d0435005600a8990920f005452748ff802a28fa45ac015145122ce00a8964915700544b8473f802a1cfa43fc015148921ae00a898c90c300545364857802a2892420c015142911be00a846e802f005400b4263802a098a41ac015121d20c600a890680ab005402a4829802a23fa413c01511691dbe00a876e901b005445947db802a22aa337c0150cdd1ec600a886a8f5f00544304783802a1e0a3d0c01510811d5e00a88348e4f005441846f7802a209a125c01504951b2600a880c8d3300543ed4695802a1ec2348c0150f5d1a3e00a87a08a77005429d468b802a1d5a341c0150ded184600a86c88c0f005434c459d802a1a3a2a0c0150c2112a600a860688a7005425443ed802a0fb21b3c01506cd0c0e00a8302889f00542a042a5802a0a920b1c01502c500ae00a802a80d301a494a444d962e2ac40f88ac6889707440e983d7079f17e40f442a390ae02e2013c7a5198d005601380150545009e151802712e9060621590ec802b00545ea8180804f00545ea802685470a8c4ba83c3054625d400a8027081e117c22b8433100e265c4aa81f3129d0e36142935c85eb436ca44420f8e3e4964a2c420d8812516438f93ee84170f1c3e842098c3a4fdc61c4023863e20ea00ec92d126621ec4119450802b005400e8975089611442ce401d802a0e3c184801d08361074210841f12da25844cf895524da4a3432c82f506fa468200ec3ff088a112444f90df139a0ffc64f898321a2256c38d826b2ac6265c311898917be272200ac309041600544ba820f0412273400e835706b2050408781330eee26244de89490c46113441481f51e5e267c496842111a61c1ca1b8395071900764e6801d12da25d422689c9079e26aa00ec967139a25d420d83910daa26240ea89c913790056105897506121a443418015041a0074104802307ae0f7c227872712b6) (q (ReplayFast.packedGroup 6 0x26be1df8d8e935715d439a896e934f201c45749a591be2c3a4d0c2371325266606387269327457c578498b90022f424c2c8af165925f618a922c92ef237c59d4975900e4faa4b7c3ff061e469a4abc89f21be327c4a5c56b1659155e3158627156a559c596446b88d6058a233c6bd092d00a6014855703fa07fc0f989771296255c52d89930c7625bc401928d1026053c233496f805206dc2ab861f03fe25dc0f9895703fa252c52d8993134230ec9a1896e88cf1e3c23345ed8bda28b429d48d98f521e7c0b145e989f632ba26dc0bd28bd11ae2c98d0488d3331c2c686590bd2136a233c0290c5606dc235846708d223624b4c63318e5258e25784fb0afe49224aec1270ded1ad621986530d6a0f724a8c0992a06024c01548dd82e2230a467c1cd027e098c45984a900f628920f6c65307da07b2462c57f199521e643c83428913163404b84fb091222cc8d548c3818e03340154895896e580a442d1df0b511b063bf85a88bcf02ac0d68dcd008600aa2e4c8ab036911963f687ef0f1e1cc45d942638ca6163431a81bd03ce43a44ac83ed07ce4b7a0efc0ef12e900a60ef89510052155c4c98465129617244ab904307ae07544c582630c7225a22e4c61d0c7a11ac23481b903f2230444a8977078a23ac49389390bce06d40d7865f290e4d3c339804300e205a439885fd0c6e00ac4c280c50aea51642bb9251141d11964c985c903ee18f44ab865308660f741c381e9131605e4131896908ca04f430344658ca610cc95183871316098c4b48691130a187423245e98ace17a235ac8b303d11a0695086068ceb11043d991628cd702cc181402992a2077c01489a10cd619d4540830514c119d633a8a5f105a200c4dd81f7053227e233ac30512ed19ae014899903f2264c4ab872d0402252a31cc16f0266271a2e7d459061655e228ec59502f204b499141df92a2077c31c85cf0cd6155c31d898508cb15ec23284690cbe1494476895d118e105ca37851c8cd704d409985cf1316314c4b445e7826604d42f3898a8b9f00a430e85ce8c73077c2ab863916b619ac0fc89768cd719ac31c41e5826a0792335c13512ae07960ea956703c918e64c58f330bcf098c4b4456588661a0a0f2d4ad07b2031c6bb872700560f5c6e681e487a310f42ce81e484c7188c62941df92960f440aa81df1382055c4e784392211077e2ab83d103be05540ab82630402053c4f78a4308723daa131c14f02aa098c9a6895684c7053c2b282632ae227da2b2c07b00de06542338e5687a3077c2ab83d10bce08044ab89770aca262a1e8c5e70c72270430e866b13be1964233846b0c76172c46e888510064d9c27e89cf0f1e26ac1e88a7b0d52272a335cc7b1901179e31d81b90c3a2ffa181c3032569173e3138a748acb104421988b4870f1044219885683bf00a44cc81df08ca0e1c6cb81df070e166c2e184670b9e36dc2b285e71895173e0ef838708ce173c2f3c61908ca11ac233819503362f5448f45cf9b6e1364625456580ea57e42f343878c321904232846b11862ffc467838683bf28a44ab81df134215942e74639840227422e7c0291332172610089768acb254414cc6a90531077e0ef8557805226620efc1df13410e1e0c785a483bf0804401897680530e1c014897d134a258c31c81df13be18c479b934f016e043c4d9846508d611a434041df92c61184325838712fa2694233866d130219a4317855b2b22275c9368ed11b6e15940ef89c0870f0e1c33a896300522a0c31c862512fa2694232846b08d222bc53987190a362324a3c88d31476134608f85a4870f00a426886430aae17241c38155137d0e1e4b1802909a2155c32185c902be2944217814f0c7218940db897d075638d41ec89b9070d172631c8625036e2ffa2abc6430c7218940db89631372270a270c55717b9134631c8625005225f44d2896308ca11ac233846909a2138450089c30f1e22bc4f987190a36310c462877f11aa27a42e7949902ae269a270c0291342258c5ee863908ce13840a7864d0c4a1b04232846b08c2270c63a878f0b9e235c46885a50ab625f44d286390b361b0423284670cd6416431781c726f63a3a268c4d112de00a44b19367134113460148963140227b4325950c8053258c31c846508d626bc32085c9036e189446188cf005232044d585a50b46053c3ca810f023e1ddc27089ed0d6a27a2014c6c103b624342e489af0c8218e431281b703de230c46788bb038a26944b1846508d6119c2688c8113561694042814f02be1e3c0878029078a06aa2e4c97d115e26c44d7864112fa258c31c89db13ae18c442085c913e628a44da49db936226bc32089630c72119423589db0372282c46288c911aa234c51a8631269e043c2d24a3592c611ac23389c10fea1382505c9a508ca11a4a1349db935e19044d28564936325f431c8621115e26124d7c675132526964b188070aea19b22e4c9630c7211942358467269e10440878e350b4a233c46a88c30b9206e43ca89ec8053258c31c89a51362047c01489ae93731e3c4d548c388d611a432088c08c73230c61f863914ca2ee452e48c3980e230a4d9c8af14ed26ae23584671355230e31c8a7d27fe276c40284610c9606dc33a8a79247a15d4334862f14e2159432189f70ab62f7244bc805130118e631c8c3f112e29744e88c3f1186) (ReplayFast.packedGroup 6 0x14b631e93ca850f084c155958315be084c1438b390c9a210440393d1156a1aa45998b0110922612143cadf0812084c155852d156a06dc0fe8a9d04d6249c86d8287167634d44018563161e544c580831f15e20a149b0452d95be084c135892721b60a1c59d829990060a62143c9a1042714b456582ab0612084c59d82870a7e2c6c0fc81f1083e2ce455a949f22d22c0459989890da914fe1438213167614b4565840f0f262ce40f9853e8f2710d4a48428784262cec5658287163607e40f88b39156a155e318945a850f2b7c1098b3b086a14b4565882d10062ad4a4681f3050e2c0229fc82d15690a1e59c864b27a2516c599862f10922cb2109c52d15960aac184842d0a7e084c58d81f91672527c580828722d2113c59986d5071e0e448788b0e850f14b429f8acb04262c6c0fc8b39293e2c041ff842d05560c2456f8287161e0e44224889f21be51644a5428795be14b429f8acb04262c6c1ff82ab06361c6c21b83af2a0608fc14383d92aa20e140a781710f1e283449c893f21be213c64f956311ee2cb42ab80df295e00aa143c52d0a7e2b2c1098b1b03f22ce4a4f8b01086e1c6c318864505560c240ea8e41219e2ccc05b86230efe30e447e93a5124e22cc14190db2a29084e29f852d15960aac5ad8b3310fe2ce4a4f8b011872249c86d821315be0c5443a421380522b2c296853f16b62ccc43f8b39293e2c0461c892721b6521c50686cf125a21ec499877f080a4f5408781c5031a11141018851082210b40dc898f292e2c3c18f879311320d141438213115921fe29f8acb085a1914155830910fe0c548688af1165a25de39a93ca90ff2b7c296853f082209ac49390db046e44fc5784875a9122bc229fcacb156a07c458d82ab06322b2c55a81f1163607cc59c923d0aea0aac1848adf226a1cd418b8af08a5b2b2c54e81f5163607bc55a841103ee2ce440393eb161e06140a988071ec50aae29f8b1b055614b443f949f160221d459d897713130e444d249778a5a0aac43f949f160218c44bb8b0f063e26ec1558875167614fc58d86891596107c4c44977855625dc43ac53f1636108429682ab10fe527c580863110ea4fc45878391137d21d629682ab10fe527c580853f16362b2c4dc838f088e0e445878875136a2b7a43ac52d055621fca4f8b010c6214fc58d83ff0e3621d4578856b23722cb42ba8c9f234e249c39890db1e42265a4dcc53f1636108429682ab10fe527c580863113722c3c4dfc31f131226ee868841722d22cb48678b330c4e55f24c4c52d078e26224dcc52d055621fc1d98989136b43c422749898a5a0aac43f949f160214fc58d8adf06221c6c5e786d51fe21ddc599867d295a04d4ab6487f8a5a14fc58d82ab156a07c456593f1161e21fc58083910a7e2c6c15581f113122b2a4d9c43d138a07a40b2859c93574434882898290ff2ad429f8b1b055607c4565887f15be1c6c886892f10e2457c2b58af1165a02f4a4e487f8a5a0aac29f8b1b03e22b2c3448b3b077e0ffc4d58447043a21fc5968c9f0e3224bc40f915f15e21cd44b7875d0af21bc46888b2493570aac29f8b1b13131a2459d842107fe21fc5968c9f1266208c224830f132521fe2b582aa8a5b14fc58d82ab153a07d40fd8acb156a06fc326863110fe1f54220928d24da4a8c6048adf13122c3c1e68187199a106c1ca860b10d620a4188930716022f3c36a922b0eee14b459949898556237c43f47078c623904867804b0e0d21fe29f8b1b16760aac54e81fb156a18c40fa8acb0c9a2624580839713662b7c8688417108e2cb4867804b018a1c1c43f8b0f15e20c7ca958b3313561cba4d9c53f16360e5c21081fb156a07d456582ab1306227c86f945912862cb24c4c53f16360aac54e81fb156a18c40fa8acb07fe10546428e41027a1c1c5878395131243440628b2d10fe2bc41879579193d26264a1898893631c6c4374989882a39043188c85027a1c1c66a8a1926611c1e21c898901564c4a29fd21d05572ce4155853f1636083e0fc8acb04022a7432c90f9161e457c57881ff156a0ffc3838adf050a0c2c1078b012af60e4459991d7295a319444f80b7165a454c38f949c8e0f196487c8b0f22be2bc4946926d22d22ccc3838b01061e55ea383d2a128ba02ac393453f855610d429f8ab5082244f229fc2ab167207f454e880328150aae59c82ab15e21c1c58d81f90a7d23f661c892721b651243c788668e0f0aac5788b3908621c1c44983c5153a07dc29f4707956a07cc29fd15f15950aae59c8b3b085614fc58d81f903fe08045658ab5153a18741ff875b15be0a14185820f16024d0c587957b063e0e4459991d70e0e52b409a889f016e454c66283410555083ea2e8f33016e083c596475b84022a740ff8ab503f22b2c215863d22d22ccc1e78b0118721dfc493892d21b621f443d87ef26862c3cabd831f07220d0c1718373021e053c1e381ae879f4a84881945d026617ec0628727079e0f8408687568a7f2cec16e8b390a7e2ad439a8237127224f486f881f0c3a09ac56f90d1165a1c642bd8c9f0fba1d6c20287770de22c041da821d075247443e743a9885e0ea4449453f8c7a06dc0fe81f3153a2b2c219912d1602100c29f88fd15bd14fe39a8285061a14fc0c0831f01be52fc587479d8caa1e723fdc0130b311e763fd879d0a75)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dd603a87749487307461c8c00944b0a3418982d093430f8c95182a08b3b194c21e90e903d205e42ce44b38c32186c5e444a98efe2f22131c2630cb612a465e83050cb6098c2548cbd011e118c32d8263095232f404784b303e6268455483b7154e2ae430e94891272437c18c90d7043a0f8caf98d2b21a5268625981f309522a9c55c861d04c6196c0478cbd080a522449c90df193e1f843f18c3915621ddc38a8ab3078a18cc2c685bb027204ac18c8f7b019200ac3b6c173283512ce131865b095232f41828263159e196c2548cbd011e2a8c1e29131157a08dc49c90df108a102c87d89f5193e1ddc38a8ac70966268418c876c8967098c32d84a9197a2a8c30e858d25a2043c0e580b706323dea254c263096612a40129158896712a4231841703aa434451284b303f22c6458b8af90af618fc10444b384c62b0c1318a25157e105c0ea8ac9095230e4a558931119a249c86d841703aa098c56490d1158e26fc2549607159e282c33b890d0f1e274c63384b2947712dc2f24a0b8aee46a240dc169005512a640d8263095228d4505826321a228b430d83050772581cae5842b0af61c6411b8735178224e418490df043a435c3ee87772be5282e13184a9146a287c8688a2d10360c1450595ca946b2af40fb8a8e945b2a640fb8ac6943f2a444f2c1f7157d12a640d88e10952206c5ad90d1060a279450f8b3693cb098c40d83052c0e43444f28aed134a2b924f2c81b078a28a41318b5b060a2684b0388e121a210a451a884f145a27944174a35927e24c4a448c39160928b646691a893cb279406289f6945305a409381ae93cb23843398965024e17ec2fe89f7051e02d406f89e503c126865648abd157e26845674a25a54212a24fbc02b1156528240dc26322b226fc254841704c645640ea90d1103619444fb81f915922b1c55e8abf061e15ec4b7957b0e623c9456049f7a1a22c5c2bd8263158618fc57c841722b207541048b189037098c868881b03f22b1c5678abd157e0fe4187857b288112ce259802a9037098c8ac841703aa2ba458c8af915862c7c4cc9488895304cc93d945d018a00ac0b989c684c706fc32994c11036105c8688263087a0a3487481e901da0fb406592a103a2259402885ff05b20fd49dc939e84c7206c25482628d030b4416a86af277912a652d8653070e12a44fb83dd29820c1459b8b1314021a0458249f785322a82254c4a90ca60f7486883870c3a530434089f7143f2bbc5958aff141710149ac823693ef18f450589a513ee2b92505cb0b14022bf24fbc63d13e526962bd820889530f7432983870c3a10cc52d8a9b0d022a44505838f1349098e4fb881b21a212a41008a990c36287ca608a93082e194c87481e704c60f8c0bc817d153617ac01580cb25420744548877f021e0c7c1c893e8943f1a045488a0f1536434454c861b29822a4c1c88a0a941f105c31a8965119f233c8674a0ba9822a4c18f84170ca61dfc9f4810f219e07442fd80c50196181c1f6810d07c207a2254ca9509525304583865321d2079c13183e3163217ac1f692a114022be2254d4c1160e2a5420b80f50d0212a457c8b1914030e4c4d442639426098a4fcc51d25421bdc303817d07da0a842f546818a3a1a024fbc9f7103501ee4df94bd02de179450f926100f617ec01580ab12c927de4df895d82de0f1c4ae8e1293e708dc2bd859e93df105c6de481ba2be546c4f74679903619e24f7d4c702de1cb41e381b3013e0264adf89ed13e607fc5538ab913de2aca4f9cae9163e2c644f7c63d046e15f48d191a893db410c1f0816f1aee1bda4f4c01b001e05224efc7311d6d276e065802a93af04242cc412d874608741908cab07e64714902828f025a00aa302c43d051a105c4df84ab07a21674393860521d112ae0b28127095514ee3c3853b0a7f1cfc29f49d18cfe4c3a2c2c62f0cc2161463549cf80e2062a4e6c735050a0dbc49349cb8c6226fc20b844f219e006462049c187a2180c0939340937f105cacb49bba4ae24724dcc735030126d6461914e934b0c6444949a1846e26668998c38932f03142fd87570e4e0432471c81711c5264e32b95670c6e077c7bb899912b1263e20981bf064205b421c94bf1b6620344e64989878a10cc69a880312461e74ac38682857f0adc15f83f4922717e466a48e18262032c33947818f02244c47049858fae46623fdc63118ad018e3fd92b8805300a4031495780524b52118c02904610036014800c91c700a44714679805219e2470c02911c1205e0148816901f00a4407494b882e1c1a47ec545284a45e2459c6230efe554a456d13b27152266357855090ff0c641d44875a12656dc8324851a6f646949834793882a1c1a154d0df2ac60aa48ea45ef882e22d2154c5ef05511d6e2ce94ae8bd7140c966453f8f6e331a155d2a90d210a1e5fd87e0842710d44019472841f084c1078b39050e1a2459d4287841e2ce429f8b1b07fe0a1c10982ab061210843ad8a9d27e22c3c3c98449071e0e445808313043a2bc439a8851165a1c644b785eb0aea15e43ae8b250de2027cae784ee90a3083c2b58b388f27083c59c853f16360ffc4ab475b8a7e2c6c210820f16720ffc143821305560c240fd8ab5082e43443838b2d161e327c1ca9120841f14fc58d82870426083c59d875b132514fe14383190555) (q (ReplayFast.packedGroup 6 0x54943ee8b050eee0ee49508a170cae25c265ac2b706b1310e219831919c525f60fe8ab8870f33c4675820f196a25f42bd863d0c36197c47590db046e457c1c3497d99d6083c65a863d0c3633e42bd865f12fa2f7c20881bd11d623b486d88d113c633dc86a83a1064251c462182b7021e0d643bb9437046e2bba67ccceb041e32d431e861b0af6197c8af88ed21be23ac86d82372a4a2b9267bc23715cd32d60fb863d196a186c0fb863d28c223ac86d89e315820eb48988237146933d62478aa499e315ec06d863d0c36197c47590db046e457c66f481599d6083a23ec81508f933b639892fe99d7298454c820114c22c5c07dc0fb14c22a6207dcceb004a03ea675ca6119d307f45584ce787f60fe45694a6181f6457c5304cd3949a1e0a530c0fb2956334c131857b14c1338e1e1889299a7334ca5580fa99a7098c0fb9607196b123c55d4c7d847e09f263cc43723e9300655180bd15752f0686f8b0e974314945d0448f8af6149207dc48f060a03ec6008bc115d9300607d8b30978303ec2478a2d07ba037c31e8c13050a32d45c4c30d030103ee07d8af501f615ec131863d070f149456840fb891e03ec1c383dd01be2a841318237127a21dc1c68a8c970b13cc6004387ab9618f45c480fb891e03ec5c28bc10ca60e1c1ee94c10866098c669876514d62cdc58989311136280405b8b05197232325e0c42b0c7a194c1c394c10866098c535857b0e6a31e45e08cdd0612435a5c2cb852b95226e30d88cd1136519a5c2c1f704c62e1455d40fb891e03ec550863d1713098c546840929f903ee0fe80fb29822aac1318aa51572108c296c735061a14b25c2c57b0e6a31f207dc1f703fa196c5c4857b0e3218f421582370e6a53f42968c7d12720fdc5c2830901f6437c86b821d076a474c1f092c499bf07f45534cdd95aa2b4c5008adc99af0a149e74cd3a8b22b8a5c2c40b080a2e12668d4e9154d238e55c80bd15c5123e24788e304022a6260ec2a1183904b620b812c9293252493a4c4182623102247c507091d327620b8c9c980306f4aae4a77880630021a8c35114ed1c8e209872296a3104c5a849ef877627ba665c3c721990e36186838c942b10bc50a4a2f8fae28ba5c8c42717212cee20f8b3a8427103410944d989b24d4a4c6c28d13190e0e21b838297a7193c5e942b187f60ac2345c2cf0d152e460ab8b90914319244504c1384c62b6a247c57b091d238e247857b162d11fe3d68c1288fb11fc23e88e2999302f456b4cc58ece1e02661c3ff29f929061fd8a408b9f0ffc2e7448f891e456263ec409061a469a247c48f04c631f23fec40b29f9123ea60848f0ff932e620a813d03a132d6598873515d931f65308201162e2c7caea8ad694c32a8454695d51531256687483e314c2256263ac7c52a011416961878902c50a5e2828296891f193c63a8cb52abe196c40487a516ca31f42ca848f24da456265accb504c6196c2c3882f197133063df85e4997f1efc9594c758cb620242578c7522b132ee13c827f008e028265cc67d17ce32de535900e996b098c18d4c2b8f7e178a234c17f0f6611a21f7c03718560fba658c4271961127e024849e996310ac5734caf98de2af251cc7d928951ea63d486ee85a745f451c82d28ecb15ec598453d8eca14f2656c81b140932ae3c785de98571c546154ca98b1a323c9334ca58d5e53ea650c6511e49327690989da9937087c8f743f3843a0fcc88e4c938b1a326464980a0851f0a3c05a4c99809201142dc4c9380e201d4a0749698c9e25a2648c4af25f1176e13d85db22e1323e3db85ba991b193c0f48c8b82f2181a596cb2d202d32263eb8721066d24ae2fd85f912551afe3e886bf0fa5321e02496089903590c8274c7f8cf63baa61dc60f187531ee9df82d498e7346488e4c65a2b6489c2f24c578786568229ac7690a69314e2a6861498973bdc7f681931e75310e99481d08d7f1afc46c4c3fa45e01dc51d42d785ae1aec1684c3b8c1a54cc1fa4c1d8056276c05a45eb851e17aa60bca0518fe580a609c8d92b1a36ca15bc009081e0adc9c146e1a2b61ef437095a30bc9300618f81172a9d2ffe0bc832c97f7442c5834bd5982e305423b8c129793139c02484ee977f104c8884235846a4c125d9c16f297a20344e3422b84561cfa5cacb090aee2c2a504c4970d7a28225b6c58d0bbe01fc93f4b3b8842106c5df454388ea150a59cc6ff2a7529c69c387a914e12cce9b582d4965b3bdc2d08ffc964b012498d4b1b898e42a239cc0470d851be60e0941489ff13fc064802a891f4de466386070ab61ce439f848f0df2139a275c4eb15662a6c08b8afe92ff1f54146897e961f1c64ab14b01882e433a578d1a526f6074256fc3a716d92b2e58c8c3915f12ad64ed896495072a0c6314a9d8bf64a1a541d4211ac52a062c696028e470fa464647218e461c840b144ff89fe00aa53fc35f0f760d5a53ec7b70f7e0d6a53ccdb30e4929de004922894cb108421590148dfb031453246f98df21bf40b14a75896a1ea42f24a738b26178a538c58d0f062364248962289ff0a8427f4a6581960fb2530c5fd0169297e1468313082e45fa52eceb72c052966062881a949f0a34189911d14b24c245274a5987760c4c10e80932961135625784d494a31eb40ba8866903705cc40d49db818a276a527c0c50055) (ReplayFast.packedGroup 6 0x1f3419294ee9a5f11043ce89af026e3182695cb3713c62c32693d275036932e61008d27151e080422294c717be2a6c30c8cb9151a098c868820f153218ec587c57b27ee2c3a65cc41504d61c6c493892f21b621c411b949d154202dc946926d1972074408086068f231e445ab4d2784022a4219fcef906760cfc7bf94b32041348e20084290661347e322815f0f2a50aa508c62b080202f45089459124e24c4448882128d931c63198c7094231c7c05e943f28b10ab69d182ac90db059ca8b47df880a52e2199c40521be2842198c2850e360ccc198829f194d1e8621c87a0866721b419987df05593476154889e821b0f640864d1b8026003c0c54d1781ba1ef46634d0b9dae3962684c053093532c603f8182973f2e7c9e2943a9957003c0a14ba1ab6e342a5cfc6411741213e42788f6864f0c9c09593f8972319045c8879502ae2e7a4f5ca0d127622044f54b4787662d1a653c30d27112df6194816283db140c0f64b67872a228a4cac5791329122e1fd848a89a30ffc1c882a92bf50d9643b836505d90f4e322842b02be1e54a1d9215127a0f4c9f6439d8b161342006c39d11160032451c42111452d8618f83912a992d1e0ba81b28fff10ec3ff477da046111c82a477b824a243226dc0b728b904962bc8124851704a409b802a8463102c18f81130ef60cfc3be883b06e60a2c1184361953e136c6538361195613845be8841168e2f74323915f16c21cd440393d10d5219b45bd8b67028e156cac04cab86c2329c6558bdd298221048af8647151232c454787190c52102c39a87e3124e436c3f5878f100e4f3433685fb0aaa177a5a4c5831691329e54c8d09151619146534d0986c20c145504cfd8c6252521b0ca99180e083c1b08641194f201c9ff8719194e4f6454487fd151d0d861b08cab95421386230880709c10d864038cab154210d432589c32a1a084c38c836115361e740a391c3152213ac773877f0d6e3ba2655c8971541329e33e80d91a023a925a9c40b10b92d3e39a847720d52d262578b3fa442498a4abc40508162d0a114c22900551e460a786f68d831c7c36094588e674a74a2c46f58e3e516405e86c1994e24ba26dca9909b62a52279c64129f9136e54f84db09e6457c54784f30c9a1074360873507fe189ca7e8b0f12de19044938d09041e436cb0b84af0fd617ec65546c18d122a82279ca9515322a2c62a8847016e18c40de83ff0c4e1c6464f8927125e436c4659617121a00c468486c10a422a6c279919d28b6083c550918913c62174547954315251bbe6fa86c889b72a7c26d8a9515322a3433e86ef22be2a3a379c80101b91bbe1ff8c9f125e21c438c8d1305ba10742e7949d14060c6c05b8d011aba390414f8cfc8ac3237c2b0448b8916517a26dca9f15322a5433e8a8b0c4e2c3c49988231a261c6420f8a8d1306136c547838f0c4e2c3c497881f124e436c1ff8c550c62585c4868d09234e1d8c39886f10de61bd44c5829515422834399878f0f221b0454d8bdf0f9e2a443c1839104862a4c377855505e11b063138b0f125e232c49688d307fe18c423b851b0e2e17d405b81d7260e105408786c115211e46931820f13c61e445498957047e3f6226dc71905ba136c18d8aa11002408a479c73510b9136e31387190e6a136c5aa88f3169d136e39a87190c4e0ffc587896f29fa217449785750c8221c45a98b9b1692136c59f448b8916290268ac64529f915be4c8856e88a719349e84329886e08fc1d8845306510a4e1ed829319b1344e1888a8c9a1f152c9524d0ba6ea0b62376c7430dda28da684c579152d3416547830f1529340654480bd1519008e202802299ff105c42b4561900203745cc86310ac133f620a8a9088cb160c2324971882625c25e0c627178221322b0c65908821f549368561079933e632c8441251a4a8c7c74ce9845633a41008b1699d333a440a829919f133a61158ce8921f1aac487481584562cc41158201162e08ac31e8ceb102a33a41078b0b13c6288c0ab879512762bf440e8bdf22262caa67dd13304d520561158cf919d220548af84330c7a2bb4637893921be09ac56d86570bde4d5c0f48b2b01de0a9448192a115f933e61158a2c99eb1044aa34ce391ae173263cc40d27d52e860ab879522252e7e8a89112825b1f54096422b840208aa1c3c41718f108ae1158b9f070e33ac107863b19c50e1e1c38299102a18ec0fe8cf4973f33ac0fb822b173e2f1431d857b17412e7e1c3821319d6083c31d81f7173e33de2bd8dd8973f186c67b8b9e943f15ec9fb432b82ae0554560422b870e186c67581f7143e33e4a638bdf2542083c5618b190c76110432c926d251a4a8c0a7857b0e32197c47588ed11aa437c5ab87dd0f1e1ddc30380ef198e0cac115882699f3287c0fb838719d6531c20b820f15f22b0c220865910ae240c58c4a1f870e33ac1098a1f03fa186c1078aa90c7633da50fc20f0c760a6430d8a1f19ef15ec9fb952498f3110432c885698470a4c63c4971843a28921c3c201070e2c7c4b88ceb070e308c6714cf1a2be2ba2671c48f15ad25c66758387041e07dc6118971037a186c561857b0cbe23ac47690db21be278c11b8b0715d2150456585ef887217ba4b8d4c7070f0e1c4b88ceb041e18ec57187650a4925c6675897d041e18ec30d95cb0eca197c47690df0e32))) (q (ReplayFast.packedGroup 6 0x20bc2c390929a8707cc1978b89146201e2679c1c10b22136a5f2c0d90b2d27c614a81628e8304cc20a81bd064210dc67c8a568e771c645f24383877e4b0c3d28cf30e821cec34c8505294a1f3a053c3210706029c4f84d4186b2002469d4d3f8afe0a1a69dc3212642308c1454d3780ee51ea611c1c3184534cea2e8f332be253540c549258f0a2492372c0ed01e61b92698c3532601305660f89e31829029e0a780a69a5f18ec10748c589f62312395c6370e5620a2492c789124a1a6406e4d27898a421267dce651c6e171c72b4cf9a3d2092a676c3e907b6535a492c7890f0a1edc4924c138446471a5d9cf590b8e42025b9c07d04f52d962bd8a9894c34794530874b0e9e4282530d0ab0eaa428a51ad0770b8e3d3a492c699198d223e20694748ef70764339804d22b2084c3bd95cb0c3a036c31d9189127224fc86f88cd04d6197c546857b21a228b23bdd159042620540fb80db21a22d922b8c67f0cf61ed2296c88f1c6d136e3ea86550ae1076610781d90ce6013426d892503e610a42838a6104c60c142968b5b0266517405b82630a0e29ac53089bb15c62b7411b8939118e332c3bd452d954a14b455c42b3850a0aca492c263060a15ecb038abb124a2b3a159d45908121c7c15944db83b219cc5b98a3503e60c1426d8f3303e6098c5c444db9562304c26d89ba971333ec55c4a3596e60764339804d04c633ac32d81f7011e28d45464b7383b219cc0268ac7060a025e1318097121a2aec0a6d6071039025e131809712c6037c3988abb2c0e05345674b65957628d68a780b713770a1418689bb04d50ace493892f112221c418e8d43056508ae1158b72943f02dc2f449bd874e54820ecc20f0ce601344de89af03b11e468d485f1132907665c38ceb077e0c3c32d813304c60c6c33e8a1f03b220243c84a1f8cb6161c417900c83b31e9420a92c316ca35442fd860b0e7e076469c94de937b0134561863f137a098c56b848f162d272637f87ce937b01344d7d1591e662e1a4c7c71b081223ca339cae500f301e4026867291f7278c3ca815f135d19ce449821310262bd479981330ce62bb405b898f04c60edc2bd820f11f62b9a4c7c813157a3ccc576863f091e2b4247dc71913c6226c49f4893957a07e4574488981be33b2413c1331a61207630e826b0afa4fda1dbd1030bfe04cc0de83b7081a10bc1908919057e3c8a409cabd03e62a9a372c28b036908cea7180ad139101e651a804d80f201341198ae511262ba21adca1f14d901e60268ae506b601343728079102a2a3a03cca8f00f22b448688cde80f32bd4135892721b6337c20680fb00f2083c3b9c9e315cd1b96109835b809a08cc574407980f21a4215dc735029b0a145c4404d809a0aec0a68233114e2be2177c40f100650220a6c2bb009a08cc57c8ad3050a0d6c37286591a6a49b457b80df084609ac493887305de1cc4401814c8dcb01341ad82bb04662be452d820f0c7610cc5698285160a1cd499e81808ac71dcc19642bb85760134119812d05322be215dc04d04662be415d832502590d6e1868ad2864b195c20888e903be4d5a15dc815152104b654881fd1551013615d804d0a7e04b215dc04d025a158c096804d063623ec49184412b1e1a0a096c04d0426013432c84410faa06fca63926d251a4a8c20a954501de33ac3d881d1064a04b495086e511120aec67c882714fe1f144094325943257c44de42ab838e1692026c04d112601341198b1f1766098c107898f05562c1c11b87951276207449c90df04c6083c20983bf0cb6202419290fb16321ddc5ab8d4d029e1b941ad4bb385562b5c98a823685570aac449c3b70aca04dc244c09903690f2e1db91031e6604cca2e83cf0bf2349c9ab42ab85562ab21adc35b02521bda155cf33079e196c5d9404d846612240268a95009a0aaca638ce9046e24e486f90d104d62b5a155cb1f009b10341dc82ab151203ec1e584331126103432b935703d24a8c07787b10ce601347918f8e855710cc67482ab1a5e10cc8f38cfa9a5f33a421982ab15710f2e21982aa81f71ad407d407988660e8403c83ca99f72a9467d823693cf09ac55246b58c6e4d3c35a81d68913071432b81fd298e2a84219823721d224f406f8877071a479c5464115822a00c42bf848913cd19d61d1867499730fec185936898c31e544f189afa78a2d5a119c1ff197208cc5728aa71e6618e41e78aed041e33dc568423383fe32e41198263041e26bc55489bf1a5e31845824d2f87fe434457e863b29f926be0ff83cf1a662ae429fd26d08820efc6978683101a35344d787850a7d34ce0ff898f15560efc131820f13c624e486f89790eee35346994233883a07fc65c844507fe08cc5698aa906160a1469b8b051a6a49b406f899315fa173ca2c820d071e249c108887324a61cc46638d170636474269bc63d13263176a7e8afc846732e422283bf046634dc799813328ba440c30e85f918ba349c8744c5da8ba02dc79983e10882317457195cd16621ddcae24d3783fe2ae447d892308821114341831b2b1d08ce65c84450cb61f9c1198bb386362f9c404867d0f2329ac81142339e662ecc10783bf03fe195c87c8aab13c61e5449c893b21be20744bc877704661b9434183d713f60d6c55981290f2134ce3728c509a631ddc3534325877e1e2c4fd94030fa6) (q (ReplayFast.packedGroup 6 0x2c640ea811507ae0f6c107834319e6540c58f89e3160d0d0e1a188c2975309ac49688d30c3a18fc3bf881d121a258c107858b0b4e2e960878cca8e8b1cc43a2885d163d2e5600e809b15852e4e40e84f492a3559c31b933f03ae165c09383d707b600ac1a1c6111a1900765ba809b00f207e41fd8abf0622007418d8abd083a0a1430e826b0e3626ec4979431016e21c419894ad29c2357419e94b71acd007604d81f9062201e455f8b7504d61c6c5c9801d159204d4a5680b7018e0ac41c78391158225440da401d89f609ac38d8311013601e40fc8abf07f62dd4ab386370efe2074486857f2b3e007405b82b1071e0e44560809f0e0231f200ec92d10f6559c31b933f03ae165c087812707b200741a1802b071e4c845604b939a5e52acb03432782ce0c9a5bac09b170d2dae05e8ad496af05cc44a4b0f88761e9c94f49ed8f4e0372417c61b161d161e0a581c1249903761d995ab086e21b4015409b8136457c4c480dc813727b404d8587105e037493680f501de0d9c6654acb867e3fc234bc04f0b7a1f143374587813603744f6915f06362f9c33e865b196e1104341926d0b0e156c95d88308d2b1a5c34a8cc693db026c06e853b837e196451784410a76110424986828d2f1a5434b49c1892620d206ec09b01ba083c2c6816f112a52f40778367035a02644f6486f863e0e445f54787826a18d492f85b90f0e57f23bcd343160d0aee8af8aa685671c645ed40dd85660aec3bc809b03aa0fdc31d80dd15b653f48af8ad081bb026c53594ad016e07541fb8b5b0c7621bc8af9343009a2f9c57480dd15cd25768af8aec8ef3026ca5680b715c626ec8af8af48913238c59842bb93260ace159863b091210cc32b915f268643a458980df15aa0aec573448989120acc32b90f903fe2c1a244c2b30cae43e455542b3a2be0134159809b0ef20f142b2813909111de60ff877884fb027c380827d22b613b23bcc1b70e562b5c50d8ae88567026c32b82b308660f142b292a30022026433742b385661caa3adc60321d1124e09c84930b79179e14281b714210f461fc80dc8137026c1e8829922be264c5f3831b095719f4535901287a32b2c8af804d07a22cdc56e8b2b15de18f420094fc87a32d5c565915f07a2083c04d844ba97a05bc4ae80130262179c22543d1a686162c026877918720204493810f21b6278c6658b9483a743e40b683b3138217e4098957303a50436ab3810d02ca1d6c393410d887a0f440f481270956180c0864b5796ae2dac52d8b1e96d72b2c107915f009a18ec3b2820896af457c222804d26862bd4ae68b55aaf62c4a565c9930135270687c816d138128c6401958a923f162c48f47798c7a0822377c30b01bb0e44451409b8c3a01e404d81b703fe1bbc69a877915ba2bfc58c8b0d080e0c7c69a8b0d24da037c401940b01ba0c24a8987312b122bba3bcc09b0dde07fc39680790ef2083c2c5891f15f1282ea60820e8ddf026c0ff81b700f21bbc56e8aff166e2c6452d820f22be4d0c5778a1b16191bbe04d81ff00f21bbc52d820f0b16457c026891f823e0202377c72b159618f449390db18de33c204dcab30dde026c3bcd15f1311026e396820f0b1618ec9468165029e49b403c8aa913ce249c496877f0412235446985a30aea247c23a84bd0c0e1284adf809b09d11bbe55986ef14b6083c9a1915f009a2ae461c892721b608dc4f18b928ddf1bbc107816f1b8a52f4a60831b17ce03d43bc8c652036412c7dd8f3b1fda0dc43df90188ddf1cac9a1877913c624e486f915f18720132159c9e31272437c4f340798c3a0cbc15980790ddd1e5e19786ef8ef6457c8ac41d9978a2c3c5e540a78c76207203cc0a7065e1e5c79986ef158e01e44d781d90c76282c476865f0af62b1a505d0df2bb126be799945d29aa57c409983bf0e820e0c30946ef865e076a03cc0a705661e5c7998ac7065e1bbc0ec8079159e18f4a2e94d52be202dc0998bdf082a0efc4d78a571e46332c3bb8211121a206432f88ed22a62344aac8ba519722f0a4d7c5c30c251bbe3cb8741077e04cc0d78d3328ba3ccc0da9275220617f432d92c302661bbca6f497d826e026c0da48198aee2b1a3cbc2b3065e076c5c34779960e07fc555472b957207fc58f44f792fa2a82159c32f03b60aca258c40921c50ace05382132c0e2aec197826b124e436c518807918de2b3a0edd15f0099029e0ed863f03ee07e405382b316aa26bc2478b6e8567029c0fc82b317be2c6415981db014e07e431f84b1026626bc58b94591262233450584f599962432258c0a703f22b5a23ec15f0b1618fc0dc857b0e32197c44d936311d623b449884f709ea212c46a88c7193e474c5ac8b570b96049428f83c90ef220643cb806708f90ace39580a78426029a115c24f2609029e0fc81f703b60cbc2588d43135e2f7c159877b16de2dd45b88ceb175208ac49388fb11aa2dac1d380a68567350c2588d45085a517405b91030bf60efc0998bdf03b626bc20a81f90c7e06e458c8b1715ae5164159892712622ba486d88cd0e8228345058b070f1e243447d9267041d35160fc8b1e9a8712c4395c1db170d12c60fb863f03b60cbc6a18bdf1a8a1decae58a8d08121c6c135881d10ba24c44868731119a351c395857f01ee12c26a3cb650cbd35166a18f330cfa04cc32d8a6b1996) (ReplayFast.packedGroup 6 0x434427d84db03be14dc1e6859928fa03344b689d125e9236e04d848f04122dc2455c63b09fa456400e90d122d22c5c4d28b1891071d6c00e4831a1a2007240ec31115b920561d7886d13b605c4a5d45e999d6098c00e44fda8d220740268659037e17a40c6809b0faa200c1828299237a13f410788150f1e18ec0fe890315562acc211815714f620c4441481d8bd206340a689e50b7e17a404d8305041e240c31d81f715762af440e8ac91376287c56245e98b7e17a223ec0b708f917a64558299003a2a3c455804d003a01e44ab8a8d137634044dd80b704d6249c1428a89153206dca9b8a932982083c48f80a7153617a454b463f803a2a2c00e861d0c7e2a3413589bb126202dc466914f1a8d22ae401843519ea007406d475b9156049c620875b0032276a455c9bf0d060f8420b81d1132e433a3adc6570262049c620860712b107961e381d5026a0794a5683d7036a433493a875b0f0d21e631d863d170118ce0df8633147229342c68a710f06266a418c8db19b6120240cc0710305205666f8a8e8f231e1439f47878f0e52b23bdc14d0e8a07cc5a144d589aa510a3a2c14d009a2d2a38fd0df108a102c4fa81cb0e2a02dc7bd435b8c3e0d6a35ac887175d19de20989fa8c3729945f984231831184e01083bb05162d422f6c595195916d638c83912861158e1d28d3a8a5f18844ca4525a6f62e82291c62328a90d0e1d8834289bb0fe44a8448f96ca0d8207dc41101f50afe00482be865319fc194429f8c9a33fa13ec4110d690536197877a8217042c2b140dd831a205204dc18d19d1025e29789ac807b00f4487401d8136037400e809716b6316206ec14d03e6007404b83c501ba10d440185ec81bb025c00e8b5b13ce249c86d871b00f22aa4200861d078a148c0a68b8915722a9c42e8a0d0e621e3c13e80d90b2e20c406e8aab13c6083c2c68cac84fb258c10789e3053d08b626e8f9e829b007404b809b00f20f140a683051006083ca058317014e243441890cd0e02303c4a694b30b6a09f20a6c09b04d6249c86d9607029a32bc567414d803a0f1418b822d0e8a026c0a6422d803a0c5c04b83c5013601e4531848f0272530c11686ff0f9e053404f94cf09da12bc2b8448f94c606d4a8285bc83b322ac877802a812f025c56e809703b2123c00e882d0a4a2b8c31f8c39124e436c637802515a1149603c8ad2891f076404b848e89ab0f6c9eb448f83e62a920ecc09b1576025e04d8097003a0764564861d105a2cdc4c7802515dd076604b809b159207cc559409789aa025c291848f1872249c86d884b0812007441683c50cb6184c1078a290a4a027c0128ccb03662d1c098814f13ee0764a4388f70e62037c28194de83b306e457a81d9162518665988c6f15d9184e5d2808c891f0074416861900f22c144c7848e8aef02dc4dd8abc89ab025c3c8809b09aa0072292d567229e031c4fb44d5905a581c5678c39124e436c63780251579123e0128672812f007404d80790966025c401877f0e36135204bc079013600742918097096618fc0f98b8915722a9c292848f1561149661c892721b628343c781f30e36100430c885d0e62258c10788fb053f25ec5554097803a026c03c861915462afc204877f109209ac0db811f158e24b4498808d10f6208410781cb060a2b3c04b8abd086244fc1ec89b71582109c18f9423053e0d12291c01d0136148c182814d829a2432291c09b121a029c10744f59f9641bc5e38f4e89ab42eca5b90b089672afc0f98aa883b3109466b401d83b22b5c259861b03b22dd4a2c871f125e232c27a801d163204d463181d5256a11d41ef80b7170a148a00ec09b16ea00740ec84b30e3e516449788cb1262233427a8525124e102403c865b0cfa2b0c0dc863f15f21dfc257896b160e109418f8891050a2e4c26a8ae905f652ac40490c88a4b243432e8613163113d6259809b03b22dd403c867710322c6409a84f50aee149240cc677041e516449688d3124e186c2c5852515862be40dc877f146519de31d863f178912ce0ec801d162d0cd6184950717cd07660ec809b066907660fc81d909661e445ba809b2bb21c7c49789311266232c46688230cee0f1c0d781b3026a027c5648613121919de0ba867715811e4604d8079157d19de20d83911305197609a858d0f0e4ad2309c5770c361e4228dc5f10a3512ce00e809b03f22b1a254c87912a107660fc881916ea076409a809b256a02dc25486c1157912a65ba81d9026a4ad433b801d013657c4a6a92d917a21e9c3df861283b307e400e809b096625e4254865d03b112a603c809b003a25e433b84a91266208c497881f01362e9c03c8bb707f60c443af89510e622c3c5de497999ee20624a8c41b2c19206600e809b158d19de107881916ea04d400e809b03f22b3c0ea92b5158e57641ec83d7016e249c36090db157a278c33b8ac10f1e0ecc64b4819803a083c04d8bcd00f207e455f8ac9011a0824087881909e912a6a2c897909522ed23a2c7011a2110a646185e8868710fc3d38c96803b026c00e8ad7066b07e455d401d96ea18dc0de8079003a2e540dc8af9080218741358927125e21c41a18ae908520a144c789bb1406224458f80b7066a136ca56858901022c621a1c01d172a09ac49390db0e36187403c8af908022dd4ab38637037a026c3a289511752)))) (q (q (ReplayFast.packedGroup 6 0x7404a8201151e11140268a8d050a3e1430e81f90e8a0fe40138aa10842531c2c58c390efe02341e686d5125a15d419d88d3041a0ab42d18a990e2a11d41c0404d812a111400e94c7082e08040fc8745004e2a845458657009a2a6c50992130bde1bdc4378a92809b0254222801d298e105c10081f90e8a009c5508a8b18720234493810f21b607444f180cb018a1e84549401d812a007402684452c1d007604a801d009a1814131820f21a210a2026c09b009a025400e8263041e07fc222809d017e1874553830f01220f44adf8aab02da0ecc51f40bf9106026a04ec09b003a02540ff80270eb62ae204dc095003a098c107863b03f21114013865b197a224c567916921a2576c4f98ac6812b025404d81c501b6457c04d81c5012a036c20581fd036e05343bd8a8f013a083c2f4826329822a3454982852a6e249c61c86331535027604d809503fa07143bd891f15362a3c0a6802709ee18f4205861f041208dc0488939013a2a5a04ac09522be025400e88a701360074131820f012a013448f863b0816187c0e280270e562ba458c823729fa024449c8b172b7e027686f8d3e812b007404d81c50cb632f404a84631025025604d81c5004e07cc567865b197a0074131820f0c76102c30f823729fa24e456388d121be27d487d87150eee0f14048890d013a2b0405f84b319c22b242c58c61029e15fc0d981af012a043c14585a50192150a05fc09b038a196c65e83c521be43ec3bb81f3003a098c107861f123e2b2464a8319021e1c7a04ec09b03e6071430f801d04c6083c0138acf0122243432d8cbd078a08dc49c90df21f61ddc4fa87150c76102ca7e8ac7081e3cac71a88c5159230e42598d4d017e0c84094835903b2070c15b40918c76024204dc09d013603748af80da81bb2a24013814d09ee04b455384050c7a009c06e861d171231bc1318939127e083c86f88cd12061f843f180910cbe2acc3bb8715155e15d4651409b8136009404d915f02e1026e04d809d004e076c23481db064a076c07d820f009a10142198411091e0f340fb8287116a2d8a143c0fb041e18ec2198411116a0a1a104c20915310a1ea7e8b7a83ef009c45a8b7e83b7009c0ed80dd03ee43448a785771575076e0a68027151e18fc13190d110f228b40ed8209a9fa1014548409b95d20824215863d02e20134202861d004e196c404809b21a22f9c18d8d6f15ae31bc38d8285066624e2104c027163d026e31e809d01362dbca7e8b5c82e3456404ec09d04120d6c00e846310260edc558847102e22acc2ba802715720074131820f0c761874637857d12722abc46290df050e1c5420291d31a7a12ca0b8c4711546009c55c801d081e098c107863b0c3a162c47d8aab1e560eac71a8c6f0afa24e455788d121be30e4259832112fa02fc08781290b4e07643bb81c3196902fe190840f1c6a0eac7958f23035e06d415b8171017d11c60138ab9003a098c107863b0c3a11c21dbc01d081e098c107802715722a8c1db8f2b1556278c47d89391566437c00e840f078a115c1f095250cee12ca1dbc42b04c6083c31d830912ed0826441809d09b60274104801d21a245a4131820f0c76009c3b2857b158e186459588fb12722c2c86f83b718722bf2104c01d21a2098c107863b0c3a009c104859f0c31082600e9169013a098c107863b004e0824339847d166e2b2457f871929fa1cd421583b728020f245868d1f05c251da23ec01d22d208243398263041e18ec30e865f11d6436c637801d04c6083c04e861d004e26745678b05076e517423e853684130074131820f0c76009c20283cd166e53f4577409d955a00748689169013a098c107863b0c3a009c58f8b19162e15ec104865f15f223ac88190db0bfe31bc4f18bfb15d114de0138b1289fb16344cd8fb281db03b4a5744db88c60072258c3910a4503ee52d80fa88d30c9406e435b914e00720edc09b004e2a8203cc9251a99009e01381db00f213f432d8263197a083c868835b085318ec0fc882f158d0d6e32d8cbd00f24564a2e80c5016e098c107863b21a2104c26d861d02662c6458b87190af6197c44d83bf11da24c446387dd024a1ddc4868a170b91076e1ad8027804e076a1adc02709fa2be40fc8abe84d7221c585422988260e94611856306423c8c9908228814f221c57e4027804e13f4a63826b09fa029c69a802703fe2aac1c8841b0c3a1014b078aa7061e55eca188ab30e3214ec558426b89fa029c396820f04d6247c58c863b0a760d6c58b43cd8c760822135c4fd004e2ab20efc6951381029e01384fd170d009e01383cd0cb211044418201251a49b4951861d03be2a6c42b8417151a344c1358933104613745498d7b08d205dc1078731014e12c454b8429091d077e61c89331046077c10782632982344c26e8a9283bf30e449888cd0c3a18ec0468d47021e077c99f43cd879a007427e9158879b0f3427e841709b707548ac43cd89fa0f34131801d22b10f3627e820f079a20c48ac43cd8c76009c0fc8ac7134a2b22013c4fd079a194413185e9003a18dc8ac8441251a49b4951802702f2230c99f84db0b1a19aa26dc01d065e464c2ad91ba879b13f4107865511561104441926d254603bc1e6830309b6077e06681de89b7026c54a43cd89fa083c455926d251a220c22086550c7606f43ea88db0c6e) (q (ReplayFast.packedGroup 6 0x2fe404d40cda2d2033207dc3b3004e10dc04d85c3021a190407b813501f645a40ea94ad035e06d41ec814f24ea2fe43c392ab0b123adc11f8731070a1e3ca2287e8839b189c59540f781362fe401880f6821b026c1d98027086e155c31885c317f219248dc856b006215d406480f7026a45a40ea8787035e06d414983d907ee182c93a92ab0ae620943988309234e2cc207bc02701360ecc064856b0c6246e432485c301ee19f414a810c81934c1c72085970262049c064410d813618c40138293076610dc2e181bd2be204340da8131039a14a44c293a8821b010c2948329246d03de32484370c6206f420b828d089e26141fa801b049203dc2cc8c5312c1032601583d92641026e00e8b03004e22e40648091003a2c4420d8391063e101401381d3165e043431b8acd0136057c59e843f21a22b84188871b179e260c36a84d10eee227459a8283109621f409a8b5906e616f42dd80df045e12442c78699060d074e00e841b004e189c38c88872862249c18483111096436c43e8ae113c60a343028b3d159a10fc0af8b592a120dca064c091019200741d9802703a62b3432190d115c207dc3bb877f166a04d464a85bd25a22c9c24886030b1e289c40486990ffd07de00e871b03a62b348ea892721b6540cab381f7167a521ca2487310f1e184417841f7aace18dc4f68343295e02acab440c98122007401381d3165e2b344438643083e249c42590db01922cf4a4394490e621e3c17894a710cd03266598026813700745668b611621009e04d949f004e2b9404d93ff0192190404d949f004e2be41ff856b18b9032604d8557293e009c582409b803a026c57940bfa20617fc1df8133082a06f41908f230752285453e822a81370074013809b017e2d6c41680c907962ff46068c110eb6188c4f18bd91272102438d8d5e819320b422281c5031a0254799801d159a2c4459e8b2f0c8653f41e482032a9a214c44640bf817e0324799945d079e07ce05b812c83cb4a743f0412d803a2c7459786c115c103260138094817f0074013809b012a170c5668b1d1622057c05f8ae106160074570831b0e363ccc699867d1e7902fe00e8b1d026610548688b2f03aa517459a80b7003a221c38c892f119604946658b268137009c1d9809b08224fac2178919012a04cc1908f2314fa093ca9e409ba686009c04a89d5082a04cc52b8777017e00745668b1d167a2cd432183ff013502fe20a813307660c8479181bd1cee51747998232812b00745814027804e02fc42089cb0c622f9c1798557025a02549f88993019207940ea8135295a0f5c0f594d5015649d434b868283cb2fdc1e88bec8193032441e8bf081932fa44f18bf2812b02fc0138557019204b44c981e5080a2cdc320809483b31c6c38c8be2825b02fc013858b025a18c45fc8993260e433c0f58949228d05361eb8cd4817f0074579801d004e05340ec80bf1679076e61c8b3483b3264c69a8171803a10742028b2f16220c3c31385b4829b053400e8b1d167a46245ad89390d4a2cd20a6c01d105a2c72064c75b004d02fe00e830f07a24d0c58840278192009c222832f017e04d40768557260e45a405b93d3063605345d88b9d07a21c6c5d583b301f606d435a867d00860cfc158414d826a4c1c05b855722d210145678abb0c8226c205fc0c9157a03240768557017d03b600e8acc8193009c22280c902e245a418d8be7026a4c1c2ab80ed0b862bd41e88ae701f605320b8c01d15e603b6064802701da45a4222831b17ce04d498385c30ad6053207dc13501f64c1a0a6c32f0cfa29acaf88d3929aa3b040ee8f3d03160ecc0da8043159503ee1d980fa81db007418781b922d252b457080b71a461c6c24540c9819203b4577877f0c4630e449688d30b162fe42b58aeb2aae2bb2076c0c901da190c202814d0ad602520a6c027088a05345f3831b0ad612aa0a6c58b0c62105c867812d821e0202064c01d01da190c59a8af301922cf2076c01d004e155c59a8af30b16190c187801d0aae1dfc0968b2f0caa107c0dc957b0daa2c4421d87a70ffe1cc4691896f15c203b420b881528c904b600e841f03724344570830f1a462f3a07dc32711ba06ba06ec6230efe143c28880dc81db188c3bf80ed0bee230446989270b52144c45940ed8c461dfc285850901bb221445940db8c461dfc46890df148e16a428688b2819b30843188417219e043c8688c1f0e321f7a04ec71b0565009e04e802715862af45ad8897017f2b2405f8ace819326646374027813a009c574841116b6225c5778af51872201c4938e3521b61dca013c643013a4ffc0134095966e53f45954027813a101401394fd012a2c5a05fd3371871027600e8405163a2bcc5668b5b0c8620b459a8b3d0efe026e31193df18dd02562b58091803a2c72046d39f2c09013600e8376804f155c58f401d803a025410081f9088a531c545804d041e17a4a6086530f2e2a4c5488391004e2a3c2ce80ed114a033499f8303021e148c54d4027812a080400e8445009a083c3cb8a9103f22a2ca608a930722098c6738a8d004e2a847c28a410d3e2272026c095003a08040fc8a8b22be025400e8201004e2a840fc8745151e0fe40268a8d0dde2a4c0468a9b012a08040fc801d151610e45478445298e195c87492a303d203bc18182a5016e03343608a98811b) (ReplayFast.packedGroup 6 0xe362968f44864b1c6c39d42998e362e3a13ec7190e362e8a0eac01701da0e0421281b9012a1044202827d0666076c0ea833f06b60a6438d88b285330c7c4938891050a44fc1bb427d802e03b41c0809514020d6c026832313d6288c3c78015041d0136401804c804b0e4c18f93f2802f310c420833f002e09f41b983dd01be0a64012832306ee0e34494945882ef3be40cd8e48802f083c01381772ae2333462183f908220c9432b8a19002e07421fcc177041e009c2198411030e23a49a6891303d10f3e1998381012a288c191417788663dac107802702ee05ec8c7887f079d0f5638c8372879f2104107817702f626d414c8323067e0dcc320840929fa03e41bb401788664d5c00b81e8879b221c1b943cb8c8224421e4d0d1010d0ede868808e844b089423543ab8a9618521cfc3d9248d0d861ff943080030dac3b389170f360004967401d803a0d821c0c01d16210dde00e8af286e70074597435b803a2cd21a1c01d18490cfe00e8ae0866b007455b4333803a2a7a191c01d16790c2e00e8c26860f007459342fd803a2fd2165c01d17c108ce11990e6855b102c2028aa884430ab4a98831304421b6c6528eef05f90886156953106260a9416582cd04420f6411f8307076209fa183c23f086e09a41c286e305fb0a545be42cb86261e6215bd0a920f212fc84742ad855a0ace21b8417051a06f44c283132a6208fc1d88b390d910ab611f82ad05960c4c4c682b1076209da158c0ab2a3d0ab61899531131a08fc14680ab01aa54bc903951f08de087c96d86af04f50a9614689d922490a4e00c850309190a1e8d2805311f902ce3269313016621aa141c58314cd098e3eb87d902c5093e32287fc8493007458e8b1107222c0a11bc3d71ee5082603a84b88357076c01383bb13de04cc107832328ba26fc06289db1036024c0d5420383b627bc1918a4e839b18ac0db81cc840341e4adb90b083f324c4410892f10e20c441fd80bd07aa072c19d82b0839b047c2c58c39124e24c4460882101ba4f22098c027041e04d431891b90aea155c0ed8ce70ad62fe4225871b0cfa19744288201039a2cec57e8aff160a2afc57d8627193e11dc1888645131e249c38b943115ca436c05b838f28924c1c2cb8a290f1e04c406641cd8cfa1c6c67381f908420c440e683910405073636a81cd2861080e5858b0d161211dc8384201804e083c31891b907662d1c0ba85c112d6155412c8335202507e659881f9159e2cdc594817512d611dc7a88555041104d600e81db19ce009c1078b0315c2112c56681b9083e0074013820f062204d436a8bcf1ad62cd209ac01d06220e441988b1114a22bca063c1351ac616340ea94ad22c2080c1ec80c70402069c9fe8c710f7601d42f2414d804e083ca5e814d208508ce51c8cd284570e7c731420983ba3b2a101d567035a4cfc063881a840318d409a858d295a32645418a29035e05cc46141ff8a664dea0f2cd0b03ca4244265906e83cb133caf541e1803a2c74570830b15e5076e013820f00f60f145148463060a296ca0283190eda201c4ed914d1ef6185c38a801d16062bcc59e8acd080a23ca07dc4170542276c168407b804e083c4df807b03b6191c318844f0cd205cc07d87bf282d076e03d8027041e076c3d2841703aa18143c7801d16062cf45668b35133228320edc027041e01ec4df80fa83a726fc20b90cf03a2296454e4189803a2c0c58e8b110722049a07dc9d318ce033640d8a3b005501ee3ad8027041e01ec3d687a50886009c107807b0f5a1e948688417037a03ec318844f003611fc91f81730c9e19a425b88950f7e182caba857280f7009c107807b019a30fc4b28a9d02ea211c86880fa819b009c10789bf082e17ac40d85e5056a2a7486784b70199049e00e8b031622148c59a410d8c9e18442af932e81f700745818af302e22c7207bc01d03b62c0a066c131024e3072064caf91632148c583409b87f212a2013c0270136032420a913e8193009c8af801d0192026c0138741293e2b8458880cd167a1ccc7998b2e819b026c01389af0193007404d813319ca009c3a0949f163a2cbc58883ff0c4e032459e882703c9032600e809b293e009c3028acd163a107c3a08b1102be190c0998ce5165e2f040f080df077e363c0de843f0bb245aa04dc0270136524c04d856b019a03ec0868189019a043412b809b0aae18c40138b0515fa2b4c32084210c4e0c4444387332862249c4978af7071e2354465881f17f246e40648afb0aea02dc07b8a2b0a421d8c09a85f5097e1fd40d7410d8136033442380b722d22bf457f88870e3224bc4658bf9024a2bea07dcaf9019b026c0139493013615ac1e3809b01f6155c01385c3019a04348af820310a208040e981ff021e29ac10441ff83fe4c1a104c20907220f44291881c84131f7c58641d38cfa074c49390db13c630545ea871920e1080e09a94ad03ff53540ff42018136033407d855703f22c7a0ffd307035e57c40c541fd8c9a26ca0fccb13166e2b8c1c8841b0efe2f3a066c09b089e024c06641f78efe0792066c09b089e06cc03e8077029e45a40868631108e02dc013828d01f6155c18982fd1a6e106439880cd18b607dc32087ef127224ec86f888111ce09aa0fbc3f916522cc46028b36819b026c8b48557019a19043f7893921be074ea928a42821b))) (q (ReplayFast.packedGroup 6 0x41c1ef865303d24c4c2a78b4902fa03d44aa8081019207643188c090c2a19f42c4817683b304545a4817f81ea038a064c017081a103c0a3894f0cfa03645358b8d1ce50206a60800f22be05fc8b88115020e194c5a4817d07b603d44aa801d0102005c206840f028e19f467780c922fa467c0248c3108a209ea064c67d028e0074064955f02c61bfc39c95e28193557c4038a4b039e1ac43dd83dc8103045408383df0ca607a4989817d03b203d408a895529822d240df854f0a72003c92293070092007432982230cc618542c48081077a0f9a040c01d09d603240fd8aa901022aca064c0c9160e0e4c57c4223822a012432981cf048e0ada0ecc115169205f44aa8223022a03d44aa801d03b21f143e18c3100a6578a111c483233e148c73341d9a982003c8af817f22e206fc08a810707be194c0f493130a9e2d240be83db07b2255407a86630c2a557c2eb81d902c6125c38995e30cfa0b1c16687c904ed076600e89c90f92578c42880530a5a37d42a1417f837e045408383df0ca607a4989854f169253048af817d001e03d44aa817f1256185411585890bae201c63f8177022a255437d87a9065a1f3a0bbc01d01c610546048be7063605dc087901304ae02040ec4177a60e25240bb82571dee046c0ec417f925605f408a8b4912aa19ec24b81bf020e0f7c32993130a9e003c00883db01ea00741159549105211a4698834b07ce038a0bec10707be04540df851d2626153c932417988e6014cb0c4107822a4c4c08a85130b064e5c0bc817f020e0fc41f4895501ea194c0df80ef01f2181c2a782230a3a05f40e7860906be157c29b801d18621f04af1917d14fe150c733455f81ea551c0714537828e0ef487287b919d90d7eaa380e3048e012415b417d837e04541f8854f0a3a2554077822302f2181c07c817d02fe03d4403858312aa0d7c403858312aa007429c924501c60fb41c783bd09d603240fd8aa9156626a455543ed808e012400e83e707ba09cc340867d17ce0fb21afc3e901c6007429b8c310f8a1f24af1917d06be14b42a1c4eb1e0e131c786453780a6051caf187c30f92535a296cc310f92578cadb8e5f1cc21d2472e45239636423a1dac3b506ad1476316919c8a272cfc08a44b1a48a3e6a1f6ca6b09d63be2083c1070ad2045408bc5830061041e08a89552626194c0f480ef0446045c0df83f507da4884331845b039e0ed408343ed822a2554989865303d203bc1118117100e08ae08a86530cd1088e3188c0919b1045e08a8b3f022a4c4c3298117191a2d2495194c122be06fc1fa80f512aa00742e18223122a177c0e78c3b2bae038c1f3835102064afc3e786e104560fb4817962d20750fb60d08e3d0342390c73280018dae00021f3cc3118261f0c1ee4223837e045432981e92626153c08b8c8d16924a8c1fa80f512aa041c2eb86150c5a198c11180e32bae00741f392bf09050f9e1ae87b907bb0f740ce902f208e12fc81d43dd9e0e3c3425f8f02822f06fc08b83f4865b0454304917104be097448a867b092e578a08bc65303d2557c1de8116839f22c433441719eae40ec0cc8e56827b1b1c36586cd1fa9045e0bf8bfe822b045c04880f5066604f404a81bf22be53041bb838102e20454500835a822f005c19a862b01ea0ccc09e8095022e06dc21984050ca606fca608381063e0e4ca1181270eee1634319830506e60c8c21383dd22be07a41bb8179133617fc2f3833f081e1cd464f81cf1a4a249a0e7c3d506e60cb4ac6867f0d1a557c93385550ace0c1c3928579213d04f609e8305039d0dbe8af8376839f0dbc09e867501ea06fc04894ab06660e0419f8377072a11c42e78623039e0dca1b7c9f9027a03d41828086827b04f48af94c106ee0e0400b8335064610cc205862b21ae0c2418c833f03e71c6c4e687e2839f04541ad413da2be03d4043813d06ee105464289f903a218dc0f9413d81ea0ccc56f838101220e541918377012203d432981bf010e530428e813d13f20e0437b860707da078419f90e90a0625641fd828514820f9c0e7889d0c2a0dbc2ea89de84d72f7c0434189a34a126402481b081eb0f1c053c72d1b8a05bc52d8653298252f482181b3035e03bc07a8419021e0d9c40680450eae319c2ca85ed0f1e580c4088567031215ac8d28513014e2bbc57384b115c9029e18785230e6a1fac49c894121be208c13584dd014d148e59b8b551609144e58a8b17163e2ba458c8579169d0626a5e83c702de06bc077880d01ea0d9ca608a5b021e0622288c41d050a347452043a3874622a2287c4c31cb914362678d268a1720043ce45098bf63eba27bc7670cf1136e1eb8dd0858f0b1c53c44d18bfa4ce2259ca9d237112a68af8be6891f07f44e280990dc912362088974891716342ca814888ff0ef43e8447d9f9641cc1748ec880af0b0c02b44718e36102420d8311072a50c2237d5b7166511aea4f856088d3201c354446386423504a19444b8216185221fc0c51036271a21dc31706ee10a618b831915a2201c38d8319062e10ec00b88af085110ee60388070e360c6418b843b1e6e18c48ae88af0b0607fc33e907b121a2bbc23b8aec8877201c18c8317115e1c6c214c67d01b23a946688aec87f319ec622419f8c5e515a0c8c1911dce3d240cf8e3883230fe477f81911c9d0fe60cc81931c5d) (q (ReplayFast.packedGroup 6 0xd6c08d8397024e240c50542b7811e01340488135011103de0478091009a04d404482b701ee023c048804d026a0b2c1e78a0f041d0b2e07b85ef00990ade026838701ef023c048804d026a02248af833f011e07840478091012a013409a8333072e03dc1bb424798de5224115c22b01d903de38d8510811f013400b80ed011e104404a944327d610ec4018323080a03dca448d152b5224e41b980b722a6434419f871b28bd03de026801701da023c2089443087603dc17a89268453013409dc027041d038e6aa822880f3038c58a830700f2201c14e890d08a611a409d820f1646240c57d413b921a01e409d8aaf29822c2415b880708d2114c9e682470c2e18bc00e8b2116462bec205871900490ade08a890c80f3243452d830700f2502c107813b078a589420785590c5e2e349f88b090c2e0fdc557915f131215945948099085210ac3ca8641036a043c0e5884321b61cd43f84079921a201c09d8aaf14b60adc58480790686443449390db13c6200c185407980f20b2a15bc2b72982243215bc80700f20b2c09d8aaf0686200c185910d124e436c8c482fd08763cac1ec954112190a261fc89d10f6909262c692dc827704ec00b890c82772c54071c90d049203d41838249121a1114071930d17320a24a60813b16120adc1ca83ff0892227c86f8887280d0ade183890d12860072124c2eb05121114071830704922ca4107890d152e0ffc5b38b090e0e1e4c20b8afb15b20e5c38d8511056d0bae183820f04922ca448693f11612278c49c90df110e15ac59042b792b62baa14ec8af00390a2622280e3121a0c1c8a187fb220d092618386891219091e08793d5129d08d66008ac6846330a400e41f38e2208d20efcf470eb23d0a03dd49f00f507560fa81fb154505b624d8771093104ee20d84211835023e0ea804c80f3013447081db004e04cca2e843f041d0136047816d009a229c02681f3070205b40478335012201e4191813b012a045410783d103030c3c1b7413b877e024419181811272211486f821d02760d6c312808787fa3cbc4fa87770e2a1a9c628810f27ca1c8a03cc3810122106c1fe926d010e0ddc41a862b0462077c1c78079049108c618483c72a4629bc9cd8d1683bf0a34a1884490e2a0f5444f8bbf03be08c2043c0910702021c29f8248810f0c3c20d83fd0c5650c422483d5113e437c29d853f01ed0136043816d011e10cc02691e701290136197804d011e07cc1c083330646288c11241f3811e4d0c0f94231a1be03da0f9c087290205b60f9833f011e0cd4118837702da4d9c191822b262a31ba0b6c30d050a1c6c19a862b0872101c0db8091048e558c20e80df124e50c44488873010e0e3c0b682ea848f52fc043423185ba07cc04780f904621cc4123843b09a9091e19a809103f634b41994231811e0cfc0f980f90e360cd43158231012249b4ab18323124e08ac482423185ba4d9c21d83230456443449390db0fd21e3cad341f3866a0cfc04781b703e6091c118424f850a0c349ca4247812a0e0408a804d041e0c8c50d836e846307cc1c0833f066a0244124841b135507ce1c0833f011e0cd40f98091010e08c4191844122be1a0c18d89232b1d08c61178407036e08ac1b78311050a1cd434f8c6f1372227449e836523ad07ce20384330426435c0f98322845f106420d8423084e024421d83231006129a0f9c62b061207cc21d418193c6091a047c335011e06041178cbd049e03641b9824f067e0c8c31480ed05120a741188376853b0dcc314833f017a1c741448095080e0f1421681b705ba10c421d84570cfa0f6c5088e8510ba0a74398874f1cf20bfc12a8ea285130f144c78276849f0f14191837301da44c41278376846302542018d1483030604117c22f042632f2117c04d1979060607683230c8a10b40478335197a0f14315840b03020b74218913108760cfc8ff8457012a0f641ed83df221a1c6c493885d1096436c39887ed27ae037c47b93b707020c7c4f1836d041e514c4b4835a83030cd4076808f197a102c31583c50646191421681b706ee0adca44873510ba24e449d893d0e2a437c440887721f61ddc0c08289045e0e04176809506321c7c087811d035e053c11842ed86321e8a117c33501da023c1918cbd2c2a0ada0c0d0df21f61ddc39a840b0c560f140db883b063a314404a80f7063e0ce424983810e3e10bc193830903020bb406f822f2a6a13fa15bc3770c56263c19f427786ee10ec8ff41eb8c624c1c867924500de07aa12bd28d00ee49b2123c0f5041d08ae3208225822a083a111c415037a0c8473b87b319424c14373871103db1414112835883c704cc0ba89c682ff56e4286850f1cad05e69e3814682ef051c618410782f2317a040c6d325cd004608a81770ada160c92e86530ae6041c0078011010210cc21e83d707c203d44aa801d1eee05fc9e68cbf25661edc0bc94d701c6051c618924507d9076657481fb154d05fe72086fd19b105f60c78f0082ef05dc08a80811692078c0838433087a0f5c07a89550ca6503cb0185fb219e038c86793fb003a30a4007924519820fb20bbc11501022d240f1810708660f5c0228053009639042f2817f048e578a083c107022a194c2b9850318d9041e04081e30c0e03262ca96028103020464680810ca607b42b94081822a2cfc8af81bf022a) (ReplayFast.packedGroup 6 0x50e022810100e2068c07d8142873b191c31686690b1a58642dc86bd0f8a1edc0c98a8507390e1e1c3908a873b126c87b8c9903250b9e2c184af09cd0aa638d831108420a1428882a905ce24e42f98c6e873304b4a2040e3886e038a1c9c40f1c690e36314807d07390e1e36290b887072a749e64381809205b21bbcc372c2d0dceb0b8583192108461088ac886df191c2f08cc10bf619a21b2c049047612621afc44d00fa2b2211dc62d04750d6e51a905a864b19f419284891d0901e6269807886af133403c434b88f601e21a1c4cb00f10cfe2648078867311e403c4335898e01e2199c4c500f10cc62618078865b130403c4329897e01e2191c4bd00f10c762528078861b128c03c4229899e01e209ac2292109046e08d8134827f0eec24740b3827e02ca063c0c70cb90c2e20683b4860f4dec2374305874a118a098c44502610206032808085fb006c30942f597de186a176c68d06510bae029849b257216b4018848085cf102419842cb865e2b2a160c2630edd0afe3189307008a24da15bc6b31a110aae00d8caa851f0dfc92d42898ff2013213bc5bd09ca06d2135d0d10039095e0fa801c848f087433e42319f120d5c79195f50315084655981f11631049658381f11555037655c81f1163d0336118807915862b3c551862b03aa2a2c65e856b089a221c38c8927125a24bc86d88d311960334107918913c62af456080dd15921fdc55f81f904422aea06ec12508ee162c15540cd910e24cc411892f11961c640ea8a8b0ad601e455183fd01ba2b2429780cd0be253f455e40dd806218b43fb895f0b1a2afc5608b5709ba0c2401b919d0466140c1b340cd910e24bc465892721b61c640ea8a8b0ad62a8c2cd81250a5e11dc05b81c7046a17c42fa859704220374a248777157e1e3c1df8d4d24f60332118cac3159e108465e864903aa2a2c5518b772c2e160c22685fb0bfa221c49390db0462083c93391bf24a108c6443892721b6585c3168ac90b061084320918913c60734a2487ef157a2b0455f878f0e6210dc1d9897d10da184494540bfa47a02fa117c2c1290d08ae3cf8a7284533d6c2e390a6844b071c54442239cae068481d42119592188c94885a8841b005c67e848d0309073e32381ce84073cdc05b93d5041e080c106814127ea0c2439a947728762e7c1e9893905ce454c48e831915b908361068203041e201c39a8b9f16be2bfa106c203041e0c7c1c98735242d080e1078795100e005c0c68363030a054c44b8203041a4f645118ad30e363da41448f66841b080c107880715ca2e445af8aee840710ec9fa41f3934e00720f2c0ef0e4d078e90f926283c306cc00e41d3837a06fc0ccc1d5158607bc5564193836a30c400e41278732049c1c64181820a04240bd417f8b56119a0bdc1ad046104d682890410ea23fba099c1e509e201e2096c57900f1046e096811b1fd504b63ac874f2089049e0c981991c59046e3a68ff2822b182c2ca828f005503de004917d26d6149c8c340ed80ea152c28e84b881632dcc2ed4095830e4722048c4ef02fe01e2047c76700790226af1807880fb11dc03c404d81ee01340478415037a0e9c07680911cee1c2434d822300fa022492087b10cb202c405689588113023c02680f701da0e9c05f80910f4e06f420a8e77064250cc9da878503e6331c04440918646023c02680f713aa0d6c05f8091064210540de80ed012a0cfc311811b0eee3cbc496893311a6208c08a8377086e33e208ac333017e02445208089033a0454a1b820e82370c8c05f8095067e03b404780f7074e0c84026841527560d64108811b06ee07841428127041a02dc2a38372824f02fc07680f7011e0134096808927421a4208dc08f01ee0e9c026841506420d6400480bf18461bac534817b01110256047804d01ee43441b981bd0a820ddc04a80bf19860242076c0f7011e01340f18228817f023c07b8321009a10540de8017085e0e840768bdf21aa116c08d835b024e0c8c05f8623048e263c49c833f21be0edc15f83d52bba0d6207bc08f01ee04cc1098090826704cc107813511ae437c114833301ee023c02681f501da095c34883cc8267023c07b804d060a1e940488181066604cc1c1837704060dcc1ea8887125e21c40e9945d128e0cfa101c08f03020ccc799804c8303045407b8305031a022209ac08f009a009c09a878f04060604135835a840713e407b4181809a009c19986230702023c11780f70faa02441ff839503ea03b42208471067e06041ea9431061e0ddc6aa8a5f10c106060268027079104d61c0804d004e0ccc0ab808f045e03dc09a835b0c46444c32180ed002e02441ff839508e20cfc6818377061e50c41e483d4826b01345ef808e824f084c04740f78646023c02680f7002e03b41dc8bdf06b6188c08d898f048e0cfc49c90d121be0f543ee8777043a57cc8f3411b84ee023a07bc32301220e0407b811b066607d40768127113a436c4f18224824f02441ff838101ee046c19981f501da0e5421381810891046e1ff8095011e01340998ce506e653f4101837681ef02441c0833f01ee0ccc026808f026608a419f871b07fe0efc31c939901da0d6c311885d0e623ccca2e9103036a17f493a94de81ef02441ca83fb062207d4451822501d90256322822a811f0adc04a808f009a024409a833301ee))))) (q (q (q (ReplayFast.packedGroup 6 0x84c598401780462bf402f8b1701fa2ac42068017158e013432283b9100e4fd422d8309086248f4576857518de1cd449c876121be1bc49d8405f888a008c57e8017158e013422681f5293e0072011c023003a017c58b8017158e01340438adb026207c45584087802e013403d844c80bf017c598804d100e502ca02804d283a2ac43158017158e2b6c4c7843a80bf101400b8ac70372013432588df0512155c585820f15620c7c212815f0c8618ac0f88b17086a270ca4893d10f1e103c5958adb14d61dfc2c5811f0fca249c496893110fa235407f8891118221ec41083790ba202a41428345279200e402f4023802e2b1c0268023166207bc5588257112e2c5a011c017158e008c0fa8b168047005c563804d0046083c67e81ef1561008e00b8ac7009a288c0f78b0b091a2ac200bc04d0c9a008c58b8017003a021c57e80b31616530410793d112062caa059c08715fa005c00e8023162e013432693d114022caa043c04d004611a458b4017809a008c58b801708d22bf200bc04d27e22c2c0118b17049e2cc452d820f002e2ac4315840b0c9a4f440fb8b2a8047021c57e82ef16620134011801d016607ec5858ab112962b6c154895c80470bbc598829f041e021c57e8421009a19349f8802716162ac41c8831f0f2a278c60583d1036e24e449d814f004622040f48375087a0b7c576429f810e2bf4a608b0b01660bda043c04d053e0074a4f8ab10c560bbc59893f116160efc220820f13c624e442290df13ea021c5354441853e0bde07a801c853f0bbc598804d03f62ac43c98bdf16162cac31193e1041e11c44fc8ada81670bbc598804d03f628045588a23165618c4107858d01660f5c4678e40816718c414f93130166552c98342ef8d12013212bc04d1562095c563928d08d649b46048afd095a2b6a12bcab1051204ec12b424f849e0bbc56d424f809a1104821813b156206dc20593f116164c4c06f82f7162e1184a4c873115fa0c7c518824f15d90bde14d804d0882410c09d8ab127e22c2c989844508361c6c33e89ab071e1bcc40082f70ef912b6256804d09562ac40fd89ab003a0e449f88b0a895b013420d88df161512ae2ab804c8263527c098444f96d62aaa1c0c19900390dee631813a86cb414c81c83292079085e3518216855f18c4b0b8067855e019c09d836500c20124541436580ce076c31886490cd219f409d949f18c60dec0988a6b15b60d9456e437b8276318c0ed867d100e29ac58b8b1906cb01f480040678c6219241b280670ccd0d9626980492c750abe2728ffd055e4024255829b03b609d4130826d1fda3eec7be86d900da01043568b9710aa43cc8e792ef252612b479d83630b8614e40f5818483b7527c0ed42af80ea0abc22784aa855f01d4992801d257e07ac050924504ea0984b0d8c4b07b20f5c93885dd0709019e0338075055e113c922884680cf404475f86491aae06f41f3900909c60184365806706ca16cc2a68a6086cb012424d86bd202e45f47be80611dee0d941c08591041e04ec00e81eb0142206403980b91e763eec42a81571d510abe6ab81bd055e01d427784d50c6206f409d930723020dec0d744ef9ffa3afc29c92bf26623cec09d8c6303ba2b2403e8ac689ab556c98344d39ffa40441f3833f0aaa4032267c1971c9910261948408883320148f642d985b2013420c84cf06ba321c0c9441985b2013420c84cf85f6201cb0e44199c1a0b668be804d148a4dd2163c4190099083633e8a6b0995080e2d7937082830b6435b82c681fb03f4026949f003a4f540a08017081a083467e880727d62c341018ac8841b1034026949f003a03f426784cd0419133e0268017158e33f440393eb04062c2a266cbf900990836026949f003a27fc03e8807077208347aa8197207103f6026949f003a4f540a08f37112e005c3188acf16622cdc67e93f5041a585c10789ff00fa055438c80fd1ea107f604c81fc899741c48508329210d13262238ac2898f35fc25f84c50366300c00e44c5a3025802261c71908990bfe139826107b60f5c17f855b07bd13063a590b6897f3934817832d207512f6196908e894f41d4845832d1cc512961ef895280d31b5c03444a3a0ca3964196908087db0fb480444938cc631aa247cf7d04e638ea241c229086e12068cf90a088f737541148dec88f3397c199908688ef022498d846fa142421c19a8e5e88c71f2409944579cbe11468388357214110fe72f9071065a421a21bc34320e110a67cf948b0082394214ccaa50e3a0a62211d0a90452426a20ed07921360d0c73341d5a982075220cc80718f110462fc85fb25f910267a78197205d101e0ce818f1e8910067fe900d0686391a072c7ad01c907ce0f9804c85e718bc17943fd8a4e16ca1fdcaa1009a200414e43f98f16320a067c313019d0bb600e90d118a9033e1d8898d05da08fc47f80cf147a1bec39043ed9c8e0cb47fe43e7a0223ff4194900887bf0f5c95843dd8b2216ea1eacd1315290f4e0848f6e879f10dc1469326879b2ecc84c415382a62b221e4cec91da20ca4769404b809615ac90343bb9d320ede74583291d210ed6853832920ed0d461a8814a874f1f2445743a58a8a01321b8c66d00990abe024849b00c219ec076406980d20dc447a41cb88023a141578ea50396115419d8e8887433d1481d85c72099) (q (ReplayFast.packedGroup 6 0x49c11f81db082e1fec31880d101ae0624996825129a201340ed80d103ef06dc00e4189809a182c3238631037a1c3496e828511b2333c37f80888013090c18983371912145402680090c8e18c40fb828082e317740444127809a191c0ed84170c6206f430a86f90916276cb0d40fb809a191c120831314be076c20b8631037a098412980a1144a4cb407d80d10b2a4b74667810b85ce0132062c0c50496013432380cb048208fc0ed84170ff618c44ed859529a2178a06bcb9b00990316026810b0ff6032c11f81db030a09041898417051a18c406290d1003a049c0c480d70e0205c206bc04d0112585c53340c58216032c120841704c2094c3e78a25265a1adc06280d10e4a1a3406b957e82e344a40b8418985a60bec694410b809a042c0658241082e18c40de825d04a2097c512932d01a20624099864925ba0aa20c4c04d193a333c141808882170134065823f0482297c20b828d0c6206f4305860d02160fd417c923118390606a0f804c819706240c08149036e013420b863103ae032c13581db0c8e19a40a48181031230c415987fb22de48cc5b687bd04ad0a160268631037a343a135d0d1009a1fec15981db030a06040a4801d04d601340ed801d0ff60acc195820e84d7300c71b42678aa628da0c0c04d0c6246e40268583029206020efc2a5146d06060268313082e0a3431890d103ae0b4c9fd81df0f92060404489db0aa629220efc04d0c6206f49fd86490f92124c2a58088831301340ed826a829301340ed8417037a19240c4838f14be0c4c266963b01420c0400d80750e86267c15281df0d16099c14281490ed2446c2c7854d0925077e1368eef2659062602682b303b6105c3fd863114be077c14f8f6f00e20404050961b19ca2d042c184af03121214154cccf26ea4cb214fc04d03be297c0ed8c170916099a0efc04d14be076c31881df0eea46e2142ca5313e1077e02687fb0566076c0c2820f051a0c4c4058a5f082e18c40ef826904ea289499680d1003a0abc14292db0ae21ae409a827f809a09fc2c1835b06560ca47ab4285809a0c04b0b963a83bf013452f81db05660c4c0ef8bf92c75077e026820f0ff6076c0c283a10c92105c31881bd13460c044cf85710e7a1d0c00e82af25b60b04996854d04da0cac0ef427f8eb20f32133c04d082e507a12bc31304fd05c62f28171041e33ec196835a849f04b400b408989da02220dbcc03036d092e423804c842f084c25c808884272d0402641f78f7e19a20e5d6170099072610286ab09ee4d6a0e2d129001e49ca06bc3030086327406b41b7899e38da0c4c6351951046635c849e81c7104c07183050fb2092a05ec04d02ea02cc193858d29ee589c932862d112a152c01892a5038600ac1b38c99224502ce02683af13ba2d1c04c81750ad6062407a864f031a0d8c4b585c10f5a319c20893cd016629d4433825304c20ad425988070f9e154c2aa80bb029616c4197850507c61c4c33e829b017a3df408c821710b6222c1cd8fec82333fbc08c8ffe81fb077426440bd81fa02f208cd347011503f610880170e9e01f483940bda0de4f041af40bb80f62f9c03340b384b21702054d07521160ca4852405f88f63132011c04d180e008a012c3ad100e10343c583210e6e1f4c13383588047008c012805f15ee100c586804d100e005c054801d0e3202ec42481ef041e2b545608289081e4f642198b130cda2b9c22e857506125102054c023004a017c57b8b0d009a201c00b9317078a013438c884911662b54493840f062a436c20c92fb15ce2c4ca448ac080bf0094026880700be02cc1c994b714d602a40e280d9038e3a92054c05f085e0134a4883d9136e083c403839307ee02cc3bb931711be005c0db864129fa10ea02fc025038a051c275804d100e4fac2078a6b0cfa3c6a012c2c7009a11a40118807002e2b04205805f009a5264a468b13086234545734023809a201c5af802500462cdc0548ac9009a201c00b80bd081a0ee422d84310816345457740bd804a2bfc20180a91592008c59b804d100e005c31481c51a2a1c640f78aef193e00749ec892f12624c5c0598add01b252dc4388821061202f40e540a9804a008c0268807038a005c5ee845308d22cdc1568c9f124e436c4f18118804b0134403802501fa0072012c04d015211a4011880700490466107866d01b7156c2aa8010804b07142cd818d028e046400b8629055a1c640128b051e3631fc8af924b15ca1cd478e40a981520ee4011804d002e4fd416c8309063210ec535867d186601f406d41b9a05e068472941b788da2b8a07fcc33009902a6054804d100e03f64c380b3009a201c98b859b0046005c03e8467280a0c24535867d0876036e0e280d9002e3a340e4839911c502ce1e2804d262e201c3e987cd04e606d40d98c33056e4b4ca028a6b0cfa10fa054c01d01521dfc2018017115a29da054c1ef157d008e00b8213004602a40598abf109216fc55d40b389c20132054c023009a021c2708ac8810f2ee402640238046017e0f7801c8047084c0e282ad0046109421a804d0c9606dc00b931729224f442078aff15ba29ac18f80bd194e10ea011c289041e057c3218213009a270c3c78435038a06dc00b858b03de0074a48840f14d619f406c802315a6047c06d8ce2804702f474d401780462bf402f8b17002e) (ReplayFast.packedGroup 6 0x854034905f1f9e400c81a855304ce111c83e811585c62ba2034c21504e60b7c13a8069022a1f3407a90630aaa17747aa8ecf200e07742649038822b0abc1398715006e085404f80930f7a032c2468099010a1bc42ba8079117a231c093867d002e147c05b81150aaa416a034c6ff0df6098c130827504da085404f80930132170c14a81db0f7a058c81b902b1f8235cc3b38069098a3d0214ac27305be09d437f821509160c143e6818511b203d414a830124122f9c80343018aa6130c82e416384c60abc2e181db0f7a032c37c802b038612342c98163052e154c7c98fc70002418210ac09f08620144236824f086201442368215002d0b4e12b87d085272d147ab4253961a01f414080168493093c84a42479e0e3c0c1948f0c84570ca4854422786262f9210ac0510e32424a0f1c6b303c506a61a283590b1a0abc5ab8a0506ce00c4149810682eb0a4c1b340c1855e03020acc58d090904de84b90a5067e41d208cd03f205e0d0c72640c1854a0922028c2d301820b1c24980510266068c07a81a9030a19f423080bf0e2a046421982c7030a185c1698469140a0c4c1088017025a01f4833902d1ff61d3c2238ac3155a2d4c58f411988d20b4c06082c7092601440998371034611743db811901ea10cc15785e100ea10440d4818518fe118405f8431031a45c41138a050a56084400b812d00fa3e7c84b8e95205a3f2461a8f4c823303d416380c105a6124c028813303461044157822b068e17fc0c2867d057a180416683f50d764b6c12982650352118405f844302320c0208dc0dd159d046621982c7030a0b4c23480170236084450284d3025a01f42238f4d1f920da45834051858e06141b8867d08c202fc060860105a610cc23486af0f7a1c9422e92610e1e05a40ba811900a20b3c1a88247103504661b887bd08ba05a406081a308660b1c93080bf05a6124c23481190296061435787250d1a3bbc33e83710f861f24380868f2b820c4c2008017025a3e7c84b903f067a056208cc3710f7a11740ba81690182068c21982af0bbe01fc16381850d5e1c9434692611dde1f2433e829b18fe02fc169849308d206341978137002e3784096868f0c2210a47cf9171042a216c445835d021701f410840c186e203043e182d308c60f1c163818502321c5405f810a86bb40b48368fc906d60e6a085c46905a6384c10882c7030a005c085812d00fa21d2123c5970885030606083c7058e0614123835c8183118c1e381af1c260b1c0c282d302320abc1b884330e2a11a405f867d053656b424f86af1dde09b43de87250bbe1a3426f868f013209cc158881b0146030484b90b30ea2405a060c4ad1f2a3a2c43a812d0d560302256c21100fa113224fc2d3058e0614ad68463078e06bc08c849f0f9e4b4c198449f88c60f1c0d782c7030a0b4c08c84e70bba1f3c06294b488c70b1c0c282d308c656dca9381b50f920dc2231c1b508c60dc2249c05323051246851832921110cc6248906520b60cc4837449189224204194909089230c8c19f908481772a042c681a30475013605d804c804b00940264131826201320cfc19f0099019e033804c891b124c02641fd83fa01321cec39d0099122ea0e804c86e70dcc026436f86de01321bbc37700990e0e1c1804c874f0e9c026404b8096013211dc23b009912165a6804c88f739c40264473930e0132179c2f300990a7614e804c857f0afc02640ed81da0132238d157009911b647c804c839f073c026446ba446013203dc07b009905b60b6804c88d3486c0264107820e01320bcc1790099119628e804c83d707ac0264461a622013222ec4b30099114e5c5804c8897114c026444188d201320f1c1e3009910f6379804c886b142c02644338a120132218c4d1009904fe09f804c88571cbc0264287850e0132212cb4900991066232804c881b214402644058b0a0132201ca5500990446088804c87bb262c026401f803e01321e8c94900990f36604804c8773267c02643af8e8e01321d6ca2100990e6646f804c872726040264379922a01321bac8a100990d7e4e2804c84330864026435988e601321a2d61900990cde457804c864f527c02643219c82013218acf3700990c169e6804c860751ac02642f9a78e013217bd45b00990b9e9fd804c85bf4c5c02642d9a516013216bd30700990b4e932804c858f46e402642b5a4160132159d17900990abe323804c8553192402642a58c5a013214fc64b00990a36326804c8507160c02642818b020132135c8010099095e403804c848719a402642418cce013210bc6650099076e331804c836f198402641898c6201320c2c62f009904be02684fb0c9218bc24887ae824f15ac02641178c4a2d4a07dc42b084e2eb41828bba81af066c72f40d1822e0132065c54b2565031635786b70f9d002602688470196090c11f8009018a035c09387b50d1a15c420b80d101f6094c4724127809a105c31881bd0faa192c225897e81f701340ed80d1003a09044ed87fb047e061412184170c6206dc128825f0f761efc9968217199e04bc1ee40d7809a1fec065823f03b600240c280c5082e092c068801d01ae4cb41288253036d035e026870d131615c43924009818a032c12182410626297c20b828d0f3e03ec004812701ae449416b872125d1035e0268a5f0196090406280fb0012))) (q (ReplayFast.packedGroup 6 0x1c5401884a10aaa01d4104854b00f21be455a803d25a613140df83eb07ca00dc7b7826f04b20e1201ec1b704ae079c0cc402d8002093c63f804b0412014400e802d0bba1efc81f81971eb100b6000804b00ea31fc104805101424afc00e824f164a00b401e87c5207e0674785402d849e0004025807518fe082402880a1008e3e7c01686af0f921f0c13087250e060a1481f404b80022c9409b4001849e19f402b81932776000409986af0f7a1f0c77787250e06064c9dd814b041a0464218813305520b1c2b7818900a22a740a291ad028e00b410f8c731f3e096c142400183b606dc02b81932776093c63f867d04ae09ac38a8031034a053c09c81c90356046c00080df0aaa022437886af0f86012c18487631212212c47b80cc8097076c0c9810100ee1554253807f2b8206ac02591af0a9e156c00b81b700620fb488e8587020e083c0c5864106c603c4263844715d20ab4a7e40f181120634729833901e2095425f8e431cc2111c08a40f1897e4ebc71e407f8aaa06ac00b819301e20c4c3ed836707da084403e8e530062131c223877f15f1000633e8193277607240d5801718fe1c540ef92d300fe580426285c3168e070c01b8c4d120e0a2c16184c706260844ad695cf04b601f46908dad1b52000468341df81121c2c63441c998fe19f400e819903a60f34262870b1132022209cc057032609ac33e8c7f27724eec0db81db034a040401881bf22be1314925808900221abc3de87c3041e1c9425387030e1a1c2c24686070b3200b410f8139003a12fc11181a1061a38f40e48e64834b06cc0fb4057a77231fc33e825704d61c5401887c9052606dc0ed82970112155402b81a503ce09ec16182cd059e0af41a6803704a2077c1d8808c84f71f2414981b718fe0a5c04485550062095c0ed867d00ae06940f382db14ce0b444b282c904f50b6e2a581db036e095c01884b70df22ad4168c3c7033106960d284c503a6007202bc71502f6580426281bf038606f401b8199103627f402b42978f920a4c3e287bf18fe31dc29893bb0d72166c083817b0e4a4b6cb00870305a242148538f0d214a428c7d086d10ece0814355829685a30a5419a908d1e0e422c0478f98852b39847318e651c7a0a54716429786821e0214ac6cf040a1a8c1a08cc4852704cc10695b6826f0cc4777846a807b04dc02380451f3e426478590650ece168401e4285a132425c7eb86d70391085615782a51925052e251814b1ca60c8c72b420d854a0b1a04ec27d03ea02720ccc19918a907b61968e60839f1c6400b41c1830a125a0d4c2a905f105b612187c90325052e25183330686416a08bc30f1579042e1378273017702ec82340fd9586045c55640ed876a03f47818fcb01da3e5207ec3291f423c347ed80ed867620aa05dc329205d026e03c809f0132049c0b6849905f6068c0d4407981ea049c0264065864e06ac569813115f1013610a804d013606ac04f806500d20f1c144801700f2076c3e8821100fa418c2aa85dd1d9e3d540ee80cc80cb027c04c8065017501e600b8215009a01a404f8031013606ac076810b043a0264049927b0056070c15785030c2a0a8420992c3042a013403483c70aea027c042814b05a2434c13c80b701561c5428f88c91ffa22fc03c874f01fa068c2eb8bd31bea174a07ec1c10aa640ac7a580fd07910706766903301fa3d4a0a5c099012649ec01581c3054206ac10a804d00d20f1c144809f017a0964189844302961f3c69881af2302416a0a5c503038608540268069078e027c05e809902de4a948158f4b1f8e0da40928ac081db0abc04f8031013606ac1e3809901da1f3c0b781af0296161c2a580c882df0abc40d85d702c7070c16d40ed855e090c034809f0062026c0d583c7012602643db95ad18ce00ac0a581c3035e460426184ca8137027c03483c7017a19f407681bd03120c9c1bd8031002e29ac1068285215e154c2aa91810f9e06bc3bb810f14c20c2412c809b1f9a3b2c8188f5106d64e3204dc07d04a62c6404d8afe81db19f404f8069078e02f406c80ed0386140c2cb831b17ce0f9c2a98555096a456c14b948327020fa41ed83f10d7e076c95287cf03da31d2076c2af013e024c04c881b005607042ca80c90a96123433e8a6b216101a61e38289055e100c12b82df063210ec18287d104b2061403485550aa6177433e80ed14d63f9c76e82e9217d03b606c867d01da08d4244873514d63b7c0ee8f6481db39bc74e82e90e9239f206ecfdb21460ba47694069813e0c641064065813e024c157858d090a068c1b3803124fe070c37480ec809b09cc04f82df00ca01a407a8127009a005c03e821106061f0c1ac406980d2019413982df04c209b410a809f03fa099c06e835902c608441a5908b031a16847cc8f07275e068c149416384c209d41398093013206242458a290f7a00ac2f281a305ae433c05583de80d309cc1308275042a01a4133903a81bb1ee43e181ce80d3019437f86fb04c609cc16f8275042a027c81d80f5024e013403483ef01da12b2034c67d17ce03647408ff10a321132032c27305be0a24130827504da1bc410a8575013e02140c680791176436c03487b90f860e0c0e7848b034605bc2aa8267207203742478ebd1dea3ee4802833b00ca4b2206ec44709920374a448ae880d309cc16f826104ea) (q (ReplayFast.packedGroup 6 0x1566f8805b00aa02040c282a9050213ec1d2819f009e0cdc85086b30dbe574c12282eb233a28bc4c8856f2c02083c1d3812f0e621cfc0c881b10f7a07cc1fd83891a0a1d7417a8641126a1fba040c05b010201567028da30d660152040c05b017241c40a58df1027245f42aa855314ce311c0e2812b0101052e6f8854b08ca120209ec1b30f821f241c140b98172397c21b90688173397c02d8df1027a02e4232919f0906427209ec05b027a02e60e290a081033eb476e90bf1fce430478a808121ea02e209ec5fd00b637c4850919f056e08ca02dc05b1cbd04e623382a90a9616aa09bc2810a964b4c23291a502f504ae154854b0b6503de2a580ec80b704ac02d82291be237cc84981370a960a0423291a501ed04de6f98df10552152c1408c470b6603de06b8f0e80b708a484980f714ce3f742aa82810aa63b5400e917d215604ec7d18c4910c621a442f803324ee23bc02d829b01b23a6a07bc229212637cc6f882af01ee0a942c683aa81ef0abc6f880f71f4607fc74d855505020a1c76a84671e1e016c15190ac82571bc422841199706007208ac3b92ab504361da908c81d30a0424c406d80da093c84c406d80da154c00f854b01d20abc2aa80171bf637f485a8465233e41dc03e8b370e6a2bbc1788b0d021a175424690bc821b3d8426b815281d3155436f820f14ce58042a98fe31ec242d476c82e902aa055c074406d831a42340868e6504e61394130826d203241dc7f18fa9064601b436c9099022a215487981bb2502152208ad3b301163a7c14d955a821b42341969077056e066c7884107833a065c7838c2f1ead041684d8e670666423a077c3ed019200040774101820e040408240ef887e1d2c077410ba036130485841078202430a082d0c70e9e408a080c1010e921d548134101a18a1d2c80e40fd80fe03f408083351da60b9485141019c4e0b9473040fda1120b9476840fb892e342424d817b03260e741d8818681e3399c854835720f103be84481ed20e503b62468242819341e425e8e66818b58a450640bb84fa07bc14c40b38eea491400982be80ff40447238335201101e61bf91c880a309cc0b6404d97ce0c6c1f3404b817640ea016cf571e9e0ca47ad4001800200b40db805100f2012c0df8f770a9e12347bb80ef078e02640d781050ead012e0008b25005a012c02880790cfa06ac0ed81b7277231fc12b826b00fe046c00b804d041e1ed41ad807d042203143e487c31dde09dc05985b701323adc09587950c2242d439a8056818b19f40d5801700fa084409a83291b720f1c96e81af0b5e1f3a059c07900022c940258051002e01341078c7f04d64ee403f87b506b60ce40c687c90f8609b41d08387275e2de2026c2570cfa01e40d58001164a00b40258051002e09ac08d807f031a076c0db824f0e2a00c42f28cc12c06503c026878f0f7a1edc0d7860b042202ec022807d0c42161c20980ed0d76346406280b3167610b407d40c5802e01f4064811b049e31fc33e8715018a184452e87310ebe111c07e40c5865e1794592824f0e2a492c8e68a5d07a2447418480c481db0cbcb01860f0bca1e3c592824f0cfa1c54018872525b61c3c38583d1021a182488e82f5061202cc062c7630ebe04f439a8fcb236a3d3a059c9091216436c463851b0fd901fe03c80510766000403f87bd04c20e2203fc0790cfa06ac135825718fe00040258b250442492c08d80570e6a1244839407980a2012c01681db036e00049dc8c7f0cfa095c135801d00f202cc03f83b1044248ec38587250d5e06644b2924500361a2a059c2570bca330406487bd03321a2c4b2407f84d619f463f93b9000200b40258051003a01e40ed81b7164a095c10787b5033225941e882c90e160d3c2a8827f0d5e04d203cc1b703d23ddc1eb83e3087201bcb1d80db19361ed495f820f04de0e842038b8280a3012c0008c7f04d601c402881a701420ec400981871ede457c925801080a300040388539009600b40db8b25049e4ee463f867d04ae09ac38a8051041e01e400e92450142092c009818706fe3e0ca9481bf0a9e12342cc85bd0f861e0c387807f061202cc1e581d881672c7c0fd8ab880ff326c1f383f7002e076418784f3163d01e60288001009600b40db93b918fe09ac03c816521f21ed406287250e160264303407980a2000429c802d036e4ee438a80790d5e1f0c13982770e4a00dc38689d7091901e61358001005a014429c81db164a4ee463f867d00f21ed44e787cf05fa2784ad6407984ae19f40d5826b0236000404c820f00e214e40a7804b005a06dc59293b918fe1c540b38221074600ac92581c30a0615cc24680df0b3216f43bb8079019a23dc42690df23822b9203cc11b231224fc42780cc80a30004025802d03b606dc12b826b00a214e41ce80b302d22c9403c867d0356384c0c6807118fe00c404c816f018a1c9438583d10c2245c403f827304ca03b4085407f873a19f438a83f32b5a046c1088b2d00ae1cd418780fc80af2af455381f115d101460008539073a01c40258c7f0cfa095c13592450142092c023805107e6015cad682610f9e493c8e8915f0331015e0008071248a0284023867d04d6095c63f804b049601441cf801319761a043de8eef07ae00441c28f6e80a30c4c92580110331012e01681db036e00045928c7f0cfa) (ReplayFast.packedGroup 6 0x224137804b0a72002c08192bf00de0f240398019008a00e41db8753099600ec1948fcb1f2a00fc00181dd02c100fe0448103257e01bc477829b022900ee34e808902064afc022905b1b723e64020808b26b6086c847829b01520cbcaad852913d216bc202403990c6217c8aa88690112040c95f806f079201cc02c80a50072416c7e98f990d4200ec103821b102e0cbc0a889e9054e007201cc0a510ca20dc431885f06523f2c7ca82070d4600e44078b9702b60a6c07582dd0099002e0448103257e01bc1e4807300b23e84842906f1eb63f6c10286ad008223c4431886922aa217c045821b05360cbc4f4859b090e141c00e955b02a20eec0528816800f05cc083820f01120f9c0058f0d210a41bc18e830d007e3e8419d851710aa216442d90f3106620fc12c8fdb0186480447892e505ba04347ad836300e2025409d8099000e3a6406e81652a5e56541dc40dd85ba00ac0c580ab24da382c06e40c3a10a30f47ed403f84ca0222005c173020e02241f3833102c6057c82d81751f3246dc19d885510b2216c8798833107e222c0c38f5700e206747e986cd000e423c1db9245027627f4265833103b606dc6dc839b0e920d8c1b59089021a1b8c3db87f30a9a1ed4361868d0581001e01f81c70246048403e8007001608e445b80c2833b0f9c12c8088830f43cc0448bc704b23f4a0bac08904ca0f9a0afc32902c6083c04483e704ca09647ca815f1f9646dc1b1836b06d221540868f4f21e630f416e8095013206940ba847d0fe6382a0bac089012a0794041417381120f9c13781718282012a0b1cf0306523c1a0afc3290d960c747ca8fcb0b8a4b92083c08907ce008c0f9826f0096041c0a0c19d048d041e1f38089004609bc02581f30a7255c40cb8f5b0812041a09acf0506523c5a094c4550485046ea6c92be81cb1cdc21789bd04b60392081c1a3012503de583815f158503162d991a4813f024c0d982af086630aa049c09f0125026e011811b098603340628aac812704d408580310126128403a809b0276299c104912907161a1c33d82a9024e4cd413583c70f9e06bc0228bd70406040c3c682a501ee10aa081c103004604a41aa8353051609e4113831b08860a8416281408127042c04987bd0126042c3e48261024e13940008135004617941c4820f02760e841ad84ad018209b45bc826b0f86073c08d8387215e0cf43ca8af68127049c085800100620f1c0d780990126058c0e784ca82c70aa424c8175093504d60938f77051a07a41eb8135031206ac66a41359eee0ac404f810b00460a344a281e9000203d410781350636099426d4135821600041e381af1eee01bc146894503d24d0c011823717ce04d48ad824d069d04d60118be70b8604d43de9325069d04d61e3802304f245f4a61804d07161f3a085c10b09ae0dc4141837105020dc40b1810b026a0aa417c806102e208241c586ed04de1f420b8c48b004606940c341358552008c24584e505f205c2085c2e702c6026404f8023091617ec152818500c205cc1c58135030e4d0c94686f70ae256bc1e385350dba09cc0854187895a416a0b9c37102c6024c0b99197041505ce8478135830a027c15280610bf2058c011820f091605cc1ad8329095a04d40f48f770dfe09cc13683d705620d3c63d8be682e7008c04f8185054a01842458173268605c20b9c09f030a0a9403081630046122c0d286dd04e6042c9468171895a41e2085c1850215058e04d830509422a1a085c7b525124ee40854153830a0902034c3d925c5008e12b806902760aa4093847305f2073c00b8023156601f4100414594d63a6a034c06905be095c1828273030a03fca028152817f12bc14181a080d3051412b8a5b017e049c0b183c10fa6321c03441638136128415782a50b1a0c0c9818a810346323a0a2c3c5036606d4093814501fe0b4c8d28170828b06cc0b980ef055e0a942c681630cdd03be2ff80d1058d030615281cb024e1fda042c42f21b101b60ef808502de1bec37f806d07860512036c08502de19f40ef83ef0dfe4b6c00086fb04c60aa40a2825f0f820ec403680c112020bac077855504ce14f44b38ae6818319f41f78001031a0784077919f24e603040c341e18aaa1314133853d031207620a2c67d07de1c9414885010002098c0c682a9190247f417580c92c024b4c26284650f9a06240a2911d2b59077e042816f0dfe000438a80170de215d418482710c4e0aa48708dff190247f43bb82eb0f9a4b4c06441c983d6011429c963b1eed070e146963b0142079c00d8f828383085403041bb830a090a0d8ccc91559069e84781a5845641e20acc159150214e404441a1812213a402981e2833f049c106806081db152c1408013001e56cc25c80ed0cf61a1400283ef0e51064655c87951555046600e819d023105be0e7805482db013c02982d682d358ec1dc41578e3201520a9c67d025f29ac02ac055010204bc199909280ab01540408479210504be02a808108f2396a040c05508de0154040843e81af0a0400e4081a6ca3a6c0408f0f055204bc3e482d701ae06d4112412f8d6602e617c81c10485020614082b680ab0154040847508ad020672f90b100aa04bc36f80b908ea02046f887c90062412426281a103c1052e0fa8ac8825f02e40ed90b08173397c02a8343212502060c2828128ad)))) (q (q (ReplayFast.packedGroup 6 0x1f2c008837d02f500860448607092a03ea00dc019001a0224ae0959505520a042a78499054a46742d995a502f5002e140800b078e005401780890552006c010831b077a0ec4018802d0081004691f80110ae101067bb80fb24da543c88a86bd247e0f8c92e8eb713361492016c015005e00640068089031208642068b01005a16ca018c31b0032003404483810312105c5788a13093619fc17b8b0103ae0ae40464021802a00bc0448129054a46140e7846e80370f0c017801b002a002c07e854d00fe0aa4044917d003200345f383b1060e02c4010400b80360054017826f078609741408eb9001648fcae1800307ce0f240ac830f05c2005c58c807d1f95002e135828900060184152800a803701641e1801b002a00bc01882a5030a076c03081a6806300bc00a801b00620ef413782690082012c001804d06de07640a18b008097138c53040418552005417b923f0772153496d818d076209bc1348015005e074c0ec86150392019c1e98be706de0b5448d8002804316cc0bd401b802a00bc00c8089031a076400d816d036e00e40e784768037122c0ec4015800a0f1c017801500420a041d8802b0eea004c0208349003501061e38075257e00543ba826f000a008415487c503b616f40764021802a0a041e384d9000a0f0c00a801d188e00c401080fb0cf6074c0ca819b2c0204ac772403f84d619c4b00801a807b00040974021800a311c152859b07860f1c00e80150aa6152c154917d0062136401781d31cce3974730802102561efc000805b0e0a0a5200ac127005e005402f8133000a311c8be82a90b36114c01887bf0f8a00041279099212e3e7c0478f0b0b66157484a4015800a00bc1e384d900ea0824922930b056631fc1244005878e0ef41d88005002a00f413784d9042a09a403a924508e20dc400e92450142000412784b1045a337201ec005005e0054157815300be04cc01e95b702dd00f61528031233900562188005800a0054969801a802b005401780050f960a041e380f10d7a03ea00ac02f000a1f2c1e382810aa60ef413782152b5a0402002c5530aaa12dc14083bd078e0f0c3df87c503b600040188015007e09bc059800517a600f201fc03f00a9005600a84fc807f0abc2a586f9050200742a98555096e074c5e9817b1eee051c55a809c805f0f1c0174033854a46041bc402f8f920a743e4802f066e01b41b8402f8f9209d4733401b807e003e0198371005e003c7b1818d008209bc00d804b0aa6063c78b8efb0e9e3c72025c18f026a3c2200dc045257e1dd400d8003042a4bda020c18d00660dc4017800f1ec601040228775032e0d92020c0411ec500ce0078f63006600fc13a8041832e05f201fc371001e024c06b4033801e040c14e800f020609d41368273008a0dc43ba963b04c200bc7b18f77032e117c81e8fc520723fe47c88ec716d207741888ac2805f003c085802f2136093c007804909b205a2017c00f00920a04014c1a90931003e0078105083a00a42118e66805300a415783af042e06148cf4029866e0712007cf63001e03c473390a900520a048548335211e37fc01881390f9500a67338335211e37fc01885550dd20a0409b8edb22fa299c25c85531f563f9485b80330d9a0ba4014400f801e1284064802f120247f402995d31502083c01f87c1217900be00784a101924d947b1806b1cce3a840178041041e00fc85e87b92c7242ec0258fab04aa3f949d38e6880971a4c73340418d660abc05c4035804607ca007c035001e423c8cb828100ae010201acf631cce423c2aa8edb009641e401a806314ce44a47f282810aa642dc17486d30053081c02e848b041e035475080a501ce00a441c815d0479018e7b1804b20f20abc02b80630f8e1ee482790bd24fe0db4140801d017a094a031ce6700ba42ec03190bd2c7201bc7f282550d263eaa037ce6720f200d42aa8edb185a0da424e901a80c71e3c3e68059878e035a02bce67050201b2025c28124e5010609e801c807f171c7b1403b881a00e60de853306420b5c20a83fd012d00ae01580f0805b02240488527005700040b740218ed61af430a85ab00c500666f78c4f066a36ea006cded1b720cd46264007800606a406b80e90092014c1bf8c288007083c00c80070006091c010800d03e60f5400e8d05019e0bb2006c00301120f1c0258447004604ec9a1809302ce01c41b1800706122b0c5568973038e0eec021802b014602ac05683c9104a2f9c02b83a301c22be4089811d0019008600c80070112000c016802302760f1c049804b088e00e44e78d1b004204242428211155a00ec0e382fd01a60eea01dcaad023e2be201cc0030112006401683c70096111c049813b00460a345838aad038e0eec02181fd0e4e02ac057926d0ae62c7c7058795021900b60f983d5012a341426b82ec8033001c044818d0282012c123818f005a01c40508013069205041d8804a800f022400183090662040c95f8539003601cc003820f00320724016815506560ea4561811706220f3c55d40198112040c02280190386095c0cc40198112040c95f94d907f20aaa005c29f0485001e08181f307aa341400e911f029253c2001c33107ce0224083820f04de012c00382650112040c95f80730a7209bc025800b0032000c5e384f506523f4a00ccf5706523d3a001c86310be) (q (ReplayFast.packedGroup 6 0x5c443892721b600544f18009003a002c01080d9088a0c9409f831a802b049c004801d00164d0c00b8b13002a2b52001c127001200740058017110e00849a1800305ee008c014802b1556006c57b402b824e005c44389331046249c86d86270e32002400e800b083613741b08b05071e278c053820e8053049c00b88871266208c56984dd15a9008e00584450951000e154824304d60aa40938009003a002c12080d10aea090c00b8887125e232c49388d521b6189c1ff8719268606fc07a81cb041e001c000801900aa053c0b2810301321d5c0f289a10a06520c30a80b70b121c5c290847500fa17c469585bd0f86000c25085ca804306240d5814c8017049c004801d000a049c222800b04d6021c23984ad001a41e2005c127002e002c443892721b6212c551841f0c4e1c641ff8009003a111455c885d0c8a52245068731154e1e3c0118191041e106407780070032053c47b80df05b200a41848447006e2f4c01081db095a003481c402980162ae42228127002e221c49390db1546191420f8a0d0012007438c884b125e207c1ff862710ba1cc4a448aa7004606441078419000e093c555878f1266208c1b084dd0ec60dac55486f10182575c23f84ad0056000480082591f99008e506878f0c8a107c1d994a8801711140f880cd024e005c0f88887125a21ec011800b157e0e4418f8a07010e2b22005c1f104d60a241cc8127002e002400e83bf00320bdc230857507ba2af4041896f0e6211cc01f925c801307ec014800903ea2a8a004c00b07fe049c00b88871266208c014814b054a11140fa82f717be2afc00983971306112455d8009022d00a609380170e32002c0c6802d03f62acc0c48028805b07ec0178bdf024e005c44389331046249c86d83ff005900be017818d03f600c4554402f831a00bc0fd8031010e2ae2018c2a5024e005c38c802980520862017c397024e005c443893310460ffc38c818d084207ec224830f05760aa415282f9024e00a2005c1fb024e005c00583ff110e249c49990db104607d4551802d805a2aac20d839508920c3c15d402d8732075455c820f23120aea005c02d0552049c00b87190312166c0c684450016090c206807d000241c2016c2a90312166c0c68127002e0ad406881cb00fa072401d8007037100a60e580258002072402a402387322b02001c1590005006e38e801a804300cc7d94005804601ec24581270312072c01e810305ae11a453580d1037a001409d91810cfa031c20684cb03020bfc0328007055201440218be70595001609d801906de001404980bf0359006e31481f88027004c216841f163d004e5618421159d00460d88016801f003c07f8006801f0aa412b82f901fe0aa401a82570222008c009814729b2110412b8011004645bc007401384ae004c01a8c3104e6117a009c2a904ae044401180350026006c08d800d02e20aa416982570222008c009801b02364b4c03a80a1008e095c3b487d3006a008c034830b080e073c08c957f1dfd006e12b800d01e1004e15482570375004612b8023053a0aa412b80110f5a1f34ab78c5700260a9422987830b1a0de406583370aa619f449040138026095c00887ad05a609cc130808480270aa401182570222004407281768023095c19b80110552095c088956f01b1004612b956f0552004c00d803504ae0444107867d00423a6c008827c804308d4008820e80270aa421782570222008c009844b0882116c0bc840f0cfa13ac0e78f1a8037009412b8283075a084c014847b06ea17fc00d8023196210bc1cc8257264a55bc01087ab0ed2287491f84ba8053095c01180770306565422c8025062e223c380823f2a021eaa012c02300f2006a010c317047e129200dc03518620aa4011837f04ae044414780252359006604981b2802b111414d871d062200640e580148033141c0c4867d01b2113c0928e852b062b0200ac3110e3a1114096801502620494560915f01ea2b9c1e5820e802b1c74283801d03f607d45558ac10312086415a81c900020202008c1551ec50036003919f08ce1f4a005c4cd0701001e0178015000e02440cf8330800f0f1c005800d000e00441af81988023001c0068015005e00440058eb104ae4f641408089003a00b405d846e800f005401780110112001c12b83150a66013c0144007802a00bc00880190112006c0108039055e06dc003401b8022002c018915f003500c6017801513fe022200dc015005e0044044800d005a002c004801b003900b6154870b1ce9006e04e846e801b0054017801100320034044800b00360ef400482812ac20aa42a780c505ad008614680388037002c1e1828101f20e02008c00b002a00bc1e383bd0762004400d963b009249c41b78002803700bc00a800b078e09bc1e183bd04ba004413483df0036138c9968199064214ccaad401b80160f1c12e826f07be00bc00a83bd0006006c050807106dd006e0018159008a010c12381d109d500461af81c901e658ec95f8049048e000c0ac84ea80170054017800b00220f1c91d963b01b60124001401384ae0bca008c281005e005400583c700360a3400c800d0112153c0628015005e0224006801900160f1c00d828d0a9e05fc00880130932164411d4011805e005400583c70036156c21e80db0a9e0a3400680890042125c33f8599091a) (ReplayFast.packedGroup 4 0x1c64536840b124e212c005820f013e03d40a78ac310ba222447b400b8552000c2348aad024e005c0048a6d124e436c2158b190c8246244f181cd15d22c1c57c80e30cfa004406c81448013000c0078b1f04d60e4c0078003155a0a24107826b024e005c38c80871632002457c88b3125a11cc469838c8013003c001808716322ab420580090512083c1cc826b05de2b0c07b81ef152a0efc00583e11b4a005400f87910f9900561df800900160f84144820f024e005c3c78015124e362c9c540158c86162c46a85cc801709ac21a86ff0f121f4a004c00f0006049c00b8ad70e3a0024255801101b219f474283dd0635002600783dd17cd000e0938009003a002c07a8127002e221c49390db001200740059343041e457c00d80031626462457340038552049c004801d0016457c10780030bfa005c4438933104624c4410892721b6189c1ff802113c62ae457a830f0dea475c0158ae3071e104c00c816b043a005488a823107c6043c14593e50169005600c801503c9006e177800a802b203404c819280070aa40938017110e249c86d87190012007400593430486000c060801505ee0efc053820f1a56072c09380170002282403e9070802b0aa4121826b0006049c004801d0016005c443892721b60efc053820f002a278c5718311024e))) (q (ReplayFast.packedGroup 3 0x2ab2006c2a9024e00740c482430002009402a904900f2065c7ae400b801219040938005003a000c00b840b29fa2ba40f7915f158500160048003024e005c00580050c82009c556800d14da102c49394fd0506212c86d8ae90fda1fbc4f1915f0f1e1cc45838ac3000e52a2006c0090fce000c21387790025001610782a90012000c07a8ac3024e005c0028aad0c52002c14187e701a215d438c8a6d0816249c4978d1510ba026c42588cb15d21cc43c780070032053c47b80df00220be43e6800d095a41ec28f867d277255fc05b897080230a0c0ed80011be22f4a005c2a90012000c093801706e209042348627155a) (q (ReplayFast.packedGroup 2 0x5c0028007041e002c58c8719001201f4100800100aa070483840098552001c10780090006072c141842506e612bc1bb85fb06e21cc406f85df029e1ef41178bc919162b0a005c2a9000e083c0938005002e0a9418181cb0002324c0ab40078006002c55684cd000e049c00285c30006005c38c800d0016) (ReplayFast.packedGroup 0 0x78003024e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39820 : (runProg 6 (evenMask 217) (s39820,get4 s39820 0) p39820).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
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
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h44 h56 h62 h64 h72 h80 h84 h103 h108 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s39820 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3296 124),Z7647,(R u1 Z3 1)⟩,⟨(R u16 Z796 16),Z4251,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1505 29),Z5599,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2317 109),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3575,(R (R Z7769 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R u84 Z1041 84),Z4675,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1734,(R (R Z6074 u44 44) u108 108),Z1734,Z1734⟩,⟨(R u113 Z2509 113),Z6971,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3794,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1197,(R (R Z4832 u8 8) u72 72),Z1197,Z1197⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6292 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z7247 u64 64),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z559,(R (R Z4013 u8 8) u72 72),Z559,Z559⟩,⟨Z1406,Z5046,Z1406,Z1406⟩,⟨(R u103 Z2058 103),(R (R Z6508 u44 44) u108 108),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2970 u60 60),(R Z7511 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3337,Z7679,(R u65 Z28 65)⟩,⟨(R u84 Z922 84),Z4382,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1557 29),Z5737,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2334 45),(R Z6706 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3617,(R (R Z7818 u44 44) u108 108),(R Z189 u72 72)⟩,⟨Z1102,(R (R Z4750 u8 8) u72 72),Z1102,Z1102⟩,⟨Z1765,Z6128,Z1765,Z1765⟩,⟨(R u49 Z2525 49),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z480,Z3861,Z480,Z480⟩,⟨(R u93 Z1281 93),(R (R Z4859 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1948,Z6410,Z1948,Z1948⟩,⟨Z2770,Z7307,Z2770,Z2770⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4047 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1440,Z5211,Z1440,Z1440⟩,⟨Z2156,Z6550,Z2156,Z2156⟩,⟨(R u124 Z3029 124),(R (R Z7546 u44 44) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3427,Z7706,(R u1 Z45 1)⟩,⟨(R u84 Z968 84),Z4468,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1595 93),Z5990,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2394 45),Z6809,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3665,Z7834,(R Z270 u8 8)⟩,⟨Z1133,(R (R Z4772 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1822,(R Z6168 u64 64),Z1822,Z1822⟩,⟨(R u113 Z2558 113),Z7113,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z504,Z3886,Z504,Z504⟩,⟨Z1327,Z4906,Z1327,Z1327⟩,⟨Z1972,Z6444,Z1972,Z1972⟩,⟨Z2831,Z7343,Z2831,Z2831⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4123,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1456 84),Z5258,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R Z2188 u108 108),Z6582,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3087 124),Z7578,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3498,Z7739,(R u1 Z92 1)⟩,⟨(R u84 Z1025 84),Z4535,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1658 u80 80),Z6024,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2469,(R (R Z6865 u44 44) u108 108),Z2469,Z2469⟩⟩,⟨⟨Z317,Z3735,Z317,Z317⟩,⟨Z1154,(R (R Z4808 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1856,Z6246,Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R Z7169 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z533,(R (R Z3994 u8 8) u72 72),Z533,Z533⟩,⟨Z1359,Z4970,Z1359,Z1359⟩,⟨(R u103 Z2019 103),Z6476,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7381 u44 44) u108 108),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z750,Z4194,Z750,Z750⟩,⟨(R u93 Z1489 93),Z5468,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2237 u108 108),Z6614,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7615 u44 44) u108 108),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3314 u120 120) u126 126),(R (R Z7653 u44 44) u108 108),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4322,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5610,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2321 109),Z6660,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z163 u8 8),Z3582,(R (R Z7778 u44 44) u108 108),(R Z163 u8 8)⟩,⟨(R u29 Z1056 29),(R (R Z4733 u8 8) u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1749,Z6082,Z1749,Z1749⟩,⟨(R u113 Z2513 113),Z6987,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3826,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1201,(R (R Z4839 u8 8) u72 72),Z1201,Z1201⟩,⟨Z1925,Z6366,Z1925,Z1925⟩,⟨(R u49 Z2693 49),(R Z7264 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z563,(R (R Z4022 u8 8) u72 72),Z563,Z563⟩,⟨Z1410,Z5072,Z1410,Z1410⟩,⟨Z2083,Z6524,Z2083,Z2083⟩,⟨(R u124 Z2987 124),Z7516,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3355,(R Z7687 u64 64),(R u65 Z32 65)⟩,⟨Z926,Z4396,Z926,Z926⟩,⟨(R u29 Z1567 29),(R (R Z5926 u44 44) u108 108),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2338 45),(R Z6747 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3633,(R (R (R Z7822 u44 44) u64 64) u108 108),(R u1 Z213 1)⟩,⟨Z1114,(R (R Z4755 u8 8) u72 72),Z1114,Z1114⟩,⟨(R Z1788 u39 39),Z6136,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2530 49),Z7054,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z488,Z3874,Z488,Z488⟩,⟨(R u93 Z1293 93),(R (R Z4867 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1954,Z6418,Z1954,Z1954⟩,⟨(R Z2783 u120 120),(R (R Z7313 u44 44) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z605,Z4062,Z605,Z605⟩,⟨(R u84 Z1444 84),Z5217,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2161,Z6558,Z2161,Z2161⟩,⟨(R u124 Z3033 124),(R (R Z7550 u44 44) u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3458,(R (R Z7713 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z979,Z4486,Z979,Z979⟩,⟨(R Z1628 u64 64),Z5998,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6824,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z283,Z3674,(R Z7847 u64 64),Z283⟩,⟨Z1137,(R (R Z4777 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1830,Z6188,Z1830,Z1830⟩,⟨(R u49 Z2577 49),(R (R Z7130 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z509,(R (R Z3974 u8 8) u72 72),Z509,Z509⟩,⟨Z1343,Z4922,Z1343,Z1343⟩,⟨Z1976,Z6454,Z1976,Z1976⟩,⟨(R u56 Z2841 56),Z7348,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u16 Z685 16),Z4138,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u29 Z1469 29),Z5278,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2210 u44 44),Z6590,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3096 124),Z7589,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3505,Z7743,(R u1 Z102 1)⟩,⟨(R u84 Z1029 84),Z4556,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6034,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6877 u64 64),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3756,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1167,(R (R Z4815 u8 8) u72 72),Z1167,Z1167⟩,⟨(R Z1866 u108 108),Z6258,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2615 113),Z7185,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z542,(R (R Z3999 u8 8) u72 72),Z542,Z542⟩,⟨Z1368,Z4986,Z1368,Z1368⟩,⟨(R u103 Z2024 103),Z6484,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u113 Z2921 113),(R Z7397 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z773 u80 80),Z4203,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1493 93),Z5521,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2241,Z6624,Z2241,Z2241⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7629 u64 64),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3320,(R (R Z7667 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z883,Z4332,Z883,Z883⟩,⟨(R u93 Z1529 93),Z5646,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2325 109),Z6673,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3589,(R (R Z7797 u44 44) u108 108),(R (R Z167 u8 8) u20 20)⟩,⟨(R u93 Z1077 93),(R (R Z4738 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1755,Z6092,Z1755,Z1755⟩,⟨(R u113 Z2517 113),(R (R Z7002 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z460,Z3843,Z460,Z460⟩,⟨(R u56 Z1216 56),(R (R Z4844 u8 8) u72 72),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1934,Z6378,Z1934,Z1934⟩,⟨(R u113 Z2720 113),(R (R Z7276 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z567,(R (R Z4026 u8 8) u72 72),Z567,Z567⟩,⟨Z1414,Z5097,Z1414,Z1414⟩,⟨(R u109 Z2116 109),Z6536,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3011,(R Z7521 u64 64),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3373,Z7692,(R u1 Z37 1)⟩,⟨Z953,Z4422,Z953,Z953⟩,⟨(R u93 Z1581 93),Z5964,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2359 109),Z6766,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3642,(R (R (R Z7826 u44 44) u64 64) u108 108),(R u65 Z232 65)⟩,⟨Z1119,(R (R Z4759 u8 8) u72 72),Z1119,Z1119⟩,⟨(R u103 Z1798 103),(R (R Z6144 u44 44) u108 108),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2550 113),Z7086,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z496,Z3878,Z496,Z496⟩,⟨Z1309,(R (R Z4875 u8 8) u72 72),Z1309,Z1309⟩,⟨Z1962,Z6426,Z1962,Z1962⟩,⟨Z2787,Z7318,Z2787,Z2787⟩⟩,⟨⟨(R Z615 u108 108),Z4075,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5234,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2179,(R Z6568 u64 64),Z2179,Z2179⟩,⟨Z3038,Z7558,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3470,Z7719,(R u65 Z69 65)⟩,⟨(R u84 Z1017 84),Z4511,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1643,Z6006,Z1643,Z1643⟩,⟨(R u109 Z2420 109),Z6840,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z293,Z3708,Z293,Z293⟩,⟨Z1142,(R (R Z4799 u8 8) u72 72),Z1142,Z1142⟩,⟨(R Z1840 u44 44),(R (R Z6206 u44 44) u108 108),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2587 49),(R (R Z7138 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z516,(R (R Z3979 u8 8) u72 72),Z516,Z516⟩,⟨Z1350,Z4927,Z1350,Z1350⟩,⟨(R u103 Z2008 103),Z6462,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u56 Z2850 56),Z7357,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z718 u80 80),Z4147,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1475 29),Z5432,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2215,(R Z6598 u64 64),Z2215,Z2215⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7596 u64 64),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3531,(R (R Z7749 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u84 Z1033 84),Z4595,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6050,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2490 49),Z6903,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3763,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1175,(R (R Z4820 u8 8) u72 72),Z1175,Z1175⟩,⟨(R Z1870 u108 108),(R (R Z6268 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2628,Z7210,Z2628,Z2628⟩⟩,⟨⟨Z546,(R (R Z4004 u8 8) u72 72),Z546,Z546⟩,⟨Z1380,Z5005,Z1380,Z1380⟩,⟨(R u103 Z2028 103),(R Z6490 u64 64),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u113 Z2934 113),(R (R Z7494 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z780 16),Z4212,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1497 93),Z5533,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2303 45),(R (R Z6634 u44 44) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3237 u61 61),Z7638,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3326,(R (R Z7671 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R Z906 u20 20),Z4350,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1553,Z5662,Z1553,Z1553⟩,⟨(R u45 Z2330 45),(R Z6685 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3596,(R (R Z7801 u44 44) u108 108),(R u84 Z181 84)⟩,⟨Z1091,(R (R Z4742 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1760,Z6118,Z1760,Z1760⟩,⟨(R u113 Z2521 113),(R (R Z7016 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z472,Z3852,Z472,Z472⟩,⟨(R u84 Z1238 84),(R (R Z4852 u8 8) u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1943,(R Z6398 u64 64),Z1943,Z1943⟩,⟨(R u62 (R u56 Z2748 56) 62),Z7284,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z573,(R (R Z4031 u8 8) u72 72),Z573,Z573⟩,⟨(R (R Z1435 u20 20) u60 60),Z5148,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2133,(R (R Z6542 u44 44) u108 108),Z2133,Z2133⟩,⟨(R Z3021 u60 60),(R (R Z7532 u44 44) u108 108),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3388,(R Z7696 u64 64),(R u1 Z41 1)⟩,⟨(R Z959 u20 20),Z4432,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1591 93),Z5978,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2382,Z6774,Z2382,Z2382⟩⟩,⟨⟨Z255,Z3651,(R (R Z7830 u44 44) u108 108),Z255⟩,⟨Z1124,(R (R Z4767 u8 8) u72 72),Z1124,Z1124⟩,⟨Z1815,Z6152,Z1815,Z1815⟩,⟨(R u113 Z2554 113),(R (R Z7100 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z500,Z3882,Z500,Z500⟩,⟨Z1317,(R (R Z4889 u8 8) u72 72),Z1317,Z1317⟩,⟨Z1966,Z6434,Z1966,Z1966⟩,⟨(R u103 Z2827 103),Z7332,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4095,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 Z1452 124),Z5242,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2184 u108 108),(R (R Z6574 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3080 124),Z7568,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨Z88,Z3491,Z7733,Z88⟩,⟨(R u84 Z1021 84),Z4519,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1654,Z6014,Z1654,Z1654⟩,⟨(R u109 Z2424 109),(R (R Z6856 u44 44) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3719,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1146,(R (R Z4803 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1848,Z6218,Z1848,Z1848⟩,⟨(R u49 Z2591 49),(R (R Z7156 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z524,(R (R Z3984 u8 8) u72 72),Z524,Z524⟩,⟨Z1355,Z4961,Z1355,Z1355⟩,⟨(R u103 Z2012 103),Z6470,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u56 Z2859 56),(R (R Z7370 u44 44) u108 108),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z722,Z4156,Z722,Z722⟩,⟨(R u93 Z1485 93),Z5438,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2232,Z6606,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7607,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,(R (R (R Z7753 u44 44) u64 64) u108 108),(R u65 Z126 65)⟩,⟨(R u84 Z1037 84),Z4651,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1725,Z6066,Z1725,Z1725⟩,⟨(R u49 Z2505 49),Z6954,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3771,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1191,(R (R Z4827 u8 8) u72 72),Z1191,Z1191⟩,⟨(R Z1894 u39 39),Z6280,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u124 Z2662 124),Z7233,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z551,(R (R Z4008 u8 8) u72 72),Z551,Z551⟩,⟨Z1386,Z5015,Z1386,Z1386⟩,⟨(R u56 Z2042 56),Z6500,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 Z2952 62),Z7501,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u16 Z787 16),Z4231,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1501 29),Z5587,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),(R (R Z6644 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3258,(R Z7642 u64 64),Z3258,Z3258⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3297 124),Z7649,(R u1 Z5 1)⟩,⟨(R u16 (R Z803 u8 8) 16),Z4314,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u29 Z1506 29),Z5602,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2318 109),Z6654,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z139,Z3578,Z7771,Z139⟩,⟨Z1042,Z4691,Z1042,Z1042⟩,⟨Z1735,(R (R Z6076 u44 44) u108 108),Z1735,Z1735⟩,⟨(R u113 Z2510 113),Z6974,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3799,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1198,(R (R Z4833 u8 8) u72 72),Z1198,Z1198⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6350,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2681,(R (R Z7250 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨Z560,(R (R Z4014 u8 8) u72 72),Z560,Z560⟩,⟨Z1407,Z5058,Z1407,Z1407⟩,⟨(R u103 Z2061 103),Z6512,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z2975 124),Z7512,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3339,(R Z7681 u64 64),(R u65 Z29 65)⟩,⟨(R u84 Z923 84),Z4384,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1564 29),Z5742,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6724 u44 44) u108 108),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z194,Z3619,(R (R Z7819 u44 44) u108 108),Z194⟩,⟨Z1107,(R (R Z4751 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1773,Z6130,Z1773,Z1773⟩,⟨(R u49 Z2526 49),Z7022,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z482,Z3866,Z482,Z482⟩,⟨(R u93 Z1286 93),(R (R Z4861 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1949,Z6412,Z1949,Z1949⟩,⟨Z2779,Z7308,Z2779,Z2779⟩⟩,⟨⟨Z593,(R (R Z4048 u8 8) u72 72),Z593,Z593⟩,⟨(R u84 Z1441 84),Z5213,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2157 u44 44),Z6552,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3030 124),(R (R Z7547 u44 44) u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3451,Z7707,(R u65 Z62 65)⟩,⟨(R u84 Z969 84),Z4471,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1604,Z5992,Z1604,Z1604⟩,⟨(R u45 Z2395 45),(R (R Z6811 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z272,Z3670,(R Z7836 u64 64),Z272⟩,⟨Z1134,(R (R Z4773 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1824,Z6184,Z1824,Z1824⟩,⟨Z2574,(R Z7117 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z506,Z3902,Z506,Z506⟩,⟨Z1330,Z4908,Z1330,Z1330⟩,⟨Z1973,(R Z6446 u64 64),Z1973,Z1973⟩,⟨(R u103 Z2832 103),Z7345,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4124,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5261,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2189,Z6584,Z2189,Z2189⟩,⟨(R u124 Z3089 124),(R (R Z7581 u44 44) u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3500,(R Z7740 u64 64),(R u1 Z99 1)⟩,⟨(R u84 Z1026 84),Z4536,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1659,(R Z6026 u64 64),Z1659,Z1659⟩,⟨Z2475,(R (R Z6866 u44 44) u108 108),Z2475,Z2475⟩⟩,⟨⟨(R Z321 u8 8),Z3737,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1155,(R (R Z4812 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1857,Z6248,Z1857,Z1857⟩,⟨(R u113 Z2612 113),Z7177,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z536,(R (R Z3995 u8 8) u72 72),Z536,Z536⟩,⟨Z1360,Z4972,Z1360,Z1360⟩,⟨(R u103 Z2020 103),Z6478,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R (R Z7382 u44 44) u64 64) u108 108),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z767,Z4196,Z767,Z767⟩,⟨(R u93 Z1490 93),Z5474,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2238 u108 108),Z6616,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7616 u44 44) u108 108),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3317,(R Z7659 u64 64),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4327,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5616,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2322 109),Z6662,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3585,(R (R Z7779 u44 44) u108 108),(R (R Z164 u8 8) u20 20)⟩,⟨(R u29 Z1057 29),(R (R Z4734 u8 8) u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1751,Z6084,Z1751,Z1751⟩,⟨(R u113 Z2514 113),(R (R Z6994 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3827,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1203,(R (R Z4840 u8 8) u72 72),Z1203,Z1203⟩,⟨Z1927,Z6368,Z1927,Z1927⟩,⟨(R u113 Z2708 113),(R (R Z7265 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z564,(R (R Z4023 u8 8) u72 72),Z564,Z564⟩,⟨Z1411,Z5089,Z1411,Z1411⟩,⟨(R u45 Z2084 45),Z6526,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2988 124),Z7517,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3357,Z7688,(R u65 Z34 65)⟩,⟨Z927,Z4398,Z927,Z927⟩,⟨(R u29 Z1568 29),Z5954,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6753,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u65 Z221 65),Z3635,(R (R Z7823 u44 44) u108 108),(R u65 Z221 65)⟩,⟨Z1116,(R (R Z4756 u8 8) u72 72),Z1116,Z1116⟩,⟨Z1789,Z6138,Z1789,Z1789⟩,⟨(R u49 Z2531 49),Z7082,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z489,Z3875,Z489,Z489⟩,⟨(R u93 Z1299 93),(R (R Z4869 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1956,Z6420,Z1956,Z1956⟩,⟨(R (R Z2784 u120 120) u126 126),Z7314,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z612 u80 80),Z4066,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1445,Z5223,Z1445,Z1445⟩,⟨Z2170,Z6560,Z2170,Z2170⟩,⟨(R u124 Z3034 124),(R (R (R Z7551 u44 44) u64 64) u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3460,(R (R Z7714 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z980,Z4488,Z980,Z980⟩,⟨Z1637,(R (R Z6001 u44 44) u108 108),Z1637,Z1637⟩,⟨(R u109 Z2411 109),(R Z6828 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z290,Z3675,Z290,Z290⟩,⟨Z1138,(R (R Z4778 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1831,Z6194,Z1831,Z1831⟩,⟨(R u49 Z2578 49),Z7132,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z510,(R (R Z3975 u8 8) u72 72),Z510,Z510⟩,⟨Z1346,Z4924,Z1346,Z1346⟩,⟨(R u103 Z2004 103),Z6456,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u56 Z2844 56),Z7353,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z696,Z4139,Z696,Z696⟩,⟨(R u29 Z1470 29),Z5279,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2211 u44 44),Z6592,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7590 u44 44) u108 108),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3506,Z7744,(R u1 Z103 1)⟩,⟨(R u84 Z1030 84),Z4564,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6036,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2485 u80 80),(R Z6880 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z326 u39 39),Z3758,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1169,(R (R Z4816 u8 8) u72 72),Z1169,Z1169⟩,⟨Z1867,Z6260,Z1867,Z1867⟩,⟨(R u113 Z2616 113),Z7202,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z543,(R (R Z4000 u8 8) u72 72),Z543,Z543⟩,⟨Z1369,Z4991,Z1369,Z1369⟩,⟨(R u103 Z2025 103),Z6486,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u113 Z2927 113),Z7489,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z774 u80 80),Z4206,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1494 93),Z5522,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2297 45),(R Z6626 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7635,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3321,(R (R Z7668 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z901,Z4334,Z901,Z901⟩,⟨(R u93 Z1531 93),Z5653,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2326 109),Z6674,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3591,(R (R Z7798 u44 44) u108 108),(R u84 Z175 84)⟩,⟨(R u93 Z1082 93),(R (R Z4739 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1756,(R Z6098 u64 64),Z1756,Z1756⟩,⟨(R u113 Z2518 113),(R Z7008 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z465,Z3847,Z465,Z465⟩,⟨(R u84 Z1228 84),(R (R Z4848 u8 8) u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1936,Z6382,Z1936,Z1936⟩,⟨Z2731,(R (R (R Z7277 u44 44) u64 64) u108 108),Z2731,Z2731⟩⟩,⟨⟨Z568,(R (R Z4027 u8 8) u72 72),Z568,Z568⟩,⟨Z1416,Z5103,Z1416,Z1416⟩,⟨(R u109 Z2121 109),Z6538,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3012,Z7522,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3375,Z7693,(R u1 Z38 1)⟩,⟨Z954,Z4426,Z954,Z954⟩,⟨(R u93 Z1582 93),Z5968,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2360 109),Z6768,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3644,(R (R Z7827 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z1120,(R (R Z4761 u8 8) u72 72),Z1120,Z1120⟩,⟨Z1800,Z6146,Z1800,Z1800⟩,⟨(R u113 Z2551 113),(R (R Z7088 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z497,Z3879,Z497,Z497⟩,⟨Z1311,(R (R Z4883 u8 8) u72 72),Z1311,Z1311⟩,⟨Z1963,Z6428,Z1963,Z1963⟩,⟨(R u56 Z2789 56),(R Z7319 u64 64),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4079,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u124 Z1449 124),Z5237,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2180,Z6570,Z2180,Z2180⟩,⟨Z3044,Z7559,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3473,(R Z7722 u64 64),(R u65 Z70 65)⟩,⟨(R u84 Z1018 84),Z4514,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1647,Z6008,Z1647,Z1647⟩,⟨(R u109 Z2421 109),(R (R Z6841 u44 44) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3710,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1143,(R (R Z4800 u8 8) u72 72),Z1143,Z1143⟩,⟨Z1841,(R (R Z6208 u44 44) u108 108),Z1841,Z1841⟩,⟨(R u49 Z2588 49),(R (R Z7152 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z518,(R (R Z3980 u8 8) u72 72),Z518,Z518⟩,⟨Z1352,Z4931,Z1352,Z1352⟩,⟨(R u103 Z2009 103),Z6464,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u56 Z2852 56),Z7358,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z719 u80 80),Z4148,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1477 29),Z5433,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2229,(R Z6600 u64 64),Z2229,Z2229⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7598 u44 44) u108 108),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3536,(R (R Z7750 u44 44) u108 108),(R u65 Z117 65)⟩,⟨(R u84 Z1034 84),Z4599,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6054,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2494 49),Z6912,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z343,Z3765,Z343,Z343⟩,⟨Z1181,(R (R Z4821 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1871,Z6270,Z1871,Z1871⟩,⟨(R u56 Z2634 56),Z7227,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z547,(R (R Z4005 u8 8) u72 72),Z547,Z547⟩,⟨Z1381,Z5006,Z1381,Z1381⟩,⟨(R u103 Z2029 103),Z6494,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2939 113),Z7495,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 Z781 16),Z4219,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1498 93),Z5541,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2305 45),(R (R Z6636 u44 44) u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3242,Z7639,Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R (R (R Z7672 u44 44) u64 64) u108 108),(R u65 Z25 65)⟩,⟨(R Z907 u20 20),Z4366,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1554 29),Z5671,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2331 45),(R Z6688 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z182,Z3613,(R (R (R Z7802 u44 44) u64 64) u108 108),Z182⟩,⟨Z1095,(R (R Z4744 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1761,Z6120,Z1761,Z1761⟩,⟨Z2522,(R (R Z7017 u44 44) u108 108),Z2522,Z2522⟩⟩,⟨⟨Z475,Z3854,Z475,Z475⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4853 u8 8) u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1945,(R Z6400 u64 64),Z1945,Z1945⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z7286 u64 64),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4032 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5150,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2136,(R (R Z6544 u44 44) u108 108),Z2136,Z2136⟩,⟨(R Z3023 u60 60),Z7533,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3401,(R (R Z7698 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R Z960 u20 20),Z4447,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1592 93),Z5980,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2383 45),Z6796,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z256,Z3652,(R (R (R Z7831 u44 44) u64 64) u108 108),Z256⟩,⟨Z1127,(R (R Z4769 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1818,Z6154,Z1818,Z1818⟩,⟨(R u113 Z2555 113),(R Z7106 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z501,Z3883,Z501,Z501⟩,⟨Z1321,(R (R Z4893 u8 8) u72 72),Z1321,Z1321⟩,⟨Z1967,Z6436,Z1967,Z1967⟩,⟨Z2828,(R (R Z7336 u44 44) u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4099,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u84 Z1453 84),Z5247,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R Z2185 u108 108),(R (R Z6576 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3082 124),(R (R Z7571 u44 44) u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3493,(R (R Z7734 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R u84 Z1022 84),Z4520,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1655 u80 80),Z6016,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2435,Z6858,Z2435,Z2435⟩⟩,⟨⟨Z298,Z3722,Z298,Z298⟩,⟨Z1147,(R (R Z4804 u8 8) u72 72),Z1147,Z1147⟩,⟨Z1850,Z6222,Z1850,Z1850⟩,⟨(R u113 Z2602 113),(R (R (R Z7157 u44 44) u64 64) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z525,(R (R Z3990 u8 8) u72 72),Z525,Z525⟩,⟨Z1356,Z4966,Z1356,Z1356⟩,⟨(R u103 Z2013 103),Z6472,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7377 u44 44) u108 108),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z724,Z4163,Z724,Z724⟩,⟨(R u93 Z1486 93),Z5455,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2234,Z6608,Z2234,Z2234⟩,⟨(R u62 Z3176 62),(R (R Z7612 u44 44) u108 108),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3566,(R Z7762 u64 64),(R u65 Z127 65)⟩,⟨(R u84 Z1038 84),Z4656,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1727,Z6068,Z1727,Z1727⟩,⟨(R u113 Z2506 113),(R Z6958 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3773,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1193,(R (R Z4828 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6284,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z7237 u64 64),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z555,(R (R Z4010 u8 8) u72 72),Z555,Z555⟩,⟨Z1394,Z5022,Z1394,Z1394⟩,⟨(R u56 Z2044 56),Z6502,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 Z2953 62),Z7503,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u16 Z789 16),Z4234,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1502 29),Z5588,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2314 109),(R (R Z6646 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3260,Z7644,Z3260,Z3260⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3300,Z7650,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4316,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5607,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2319 109),Z6656,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z141,Z3579,(R (R Z7776 u44 44) u108 108),Z141⟩,⟨(R u29 Z1044 29),Z4692,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1736,Z6078,Z1736,Z1736⟩,⟨(R u113 Z2511 113),Z6977,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3821,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1199,(R (R Z4837 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u109 Z1917 109),Z6354,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2682 49),(R Z7256 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z561,(R (R Z4015 u8 8) u72 72),Z561,Z561⟩,⟨Z1408,Z5060,Z1408,Z1408⟩,⟨Z2067,Z6516,Z2067,Z2067⟩,⟨(R u124 Z2976 124),Z7513,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3351,Z7682,(R u65 Z30 65)⟩,⟨(R u84 Z924 84),Z4388,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1565 29),Z5774,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2336 45),(R Z6730 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3620,(R (R Z7820 u44 44) u108 108),(R u1 Z195 1)⟩,⟨Z1108,(R (R Z4753 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1774,Z6132,Z1774,Z1774⟩,⟨(R u49 Z2528 49),(R Z7030 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z485,Z3868,Z485,Z485⟩,⟨(R u93 Z1287 93),(R (R Z4862 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1950,Z6414,Z1950,Z1950⟩,⟨(R (R Z2781 u120 120) u126 126),Z7309,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z594,Z4051,Z594,Z594⟩,⟨Z1442,Z5215,Z1442,Z1442⟩,⟨(R Z2158 u44 44),Z6554,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3031 124),(R (R Z7548 u44 44) u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3452,Z7708,(R u65 Z63 65)⟩,⟨(R u84 Z970 84),Z4476,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1606,Z5994,Z1606,Z1606⟩,⟨(R u45 Z2398 45),(R Z6817 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z281,Z3671,(R Z7839 u64 64),Z281⟩,⟨Z1135,(R (R Z4774 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1825,Z6185,Z1825,Z1825⟩,⟨Z2575,(R (R Z7121 u44 44) u108 108),Z2575,Z2575⟩⟩,⟨⟨Z507,Z3922,Z507,Z507⟩,⟨Z1332,Z4911,Z1332,Z1332⟩,⟨Z1974,(R Z6448 u64 64),Z1974,Z1974⟩,⟨(R u103 Z2833 103),(R (R Z7346 u44 44) u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z671,Z4132,Z671,Z671⟩,⟨(R u124 Z1458 124),Z5262,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2206,Z6586,Z2206,Z2206⟩,⟨(R u124 Z3091 124),(R Z7587 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3501,(R (R Z7741 u44 44) u108 108),(R u1 Z100 1)⟩,⟨(R u84 Z1027 84),Z4551,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6028 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2482 u108 108),(R (R Z6867 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3738,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1158,(R (R Z4813 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1860,Z6254,Z1860,Z1860⟩,⟨(R u113 Z2613 113),(R (R Z7181 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z539,(R (R Z3996 u8 8) u72 72),Z539,Z539⟩,⟨Z1362,Z4981,Z1362,Z1362⟩,⟨(R u103 Z2021 103),Z6480,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2893,Z7388,Z2893,Z2893⟩⟩,⟨⟨(R Z771 u80 80),Z4198,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1491 93),Z5480,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2239 u108 108),Z6618,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R (R Z7617 u44 44) u64 64) u108 108),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3318,(R (R Z7660 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4328,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1527 93),Z5633,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2323 109),Z6666,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3586,(R (R Z7780 u44 44) u108 108),(R Z165 u20 20)⟩,⟨(R u93 Z1070 93),(R (R Z4736 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1753,Z6086,Z1753,Z1753⟩,⟨(R u113 Z2515 113),Z6996,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z455,Z3829,Z455,Z455⟩,⟨(R u56 Z1205 56),(R (R Z4842 u8 8) u72 72),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1930,(R (R Z6374 u44 44) u108 108),Z1930,Z1930⟩,⟨(R u113 Z2713 113),(R (R Z7272 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z565,(R (R Z4024 u8 8) u72 72),Z565,Z565⟩,⟨Z1412,Z5092,Z1412,Z1412⟩,⟨(R u109 Z2110 109),Z6528,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2997 u126 126),Z7518,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3359,Z7689,Z35⟩,⟨Z934,Z4402,Z934,Z934⟩,⟨(R u29 Z1569 29),Z5958,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2356 109),(R (R Z6757 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3639,(R (R Z7824 u44 44) u108 108),(R u65 Z226 65)⟩,⟨Z1117,(R (R Z4757 u8 8) u72 72),Z1117,Z1117⟩,⟨(R Z1791 u39 39),Z6140,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2532 49),Z7083,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z491,Z3876,Z491,Z491⟩,⟨Z1304,(R (R Z4870 u8 8) u72 72),Z1304,Z1304⟩,⟨Z1957,(R (R Z6422 u44 44) u108 108),Z1957,Z1957⟩,⟨(R Z2785 u126 126),Z7315,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4070,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u124 Z1446 124),Z5224,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2171,Z6562,Z2171,Z2171⟩,⟨(R u124 Z3035 124),Z7552,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3462,(R (R Z7716 u44 44) u108 108),(R u65 Z67 65)⟩,⟨Z988,Z4494,Z988,Z988⟩,⟨Z1639,(R (R Z6002 u44 44) u108 108),Z1639,Z1639⟩,⟨(R u109 Z2412 109),(R (R Z6832 u44 44) u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z291,Z3677,Z291,Z291⟩,⟨Z1139,(R (R Z4779 u8 8) u72 72),Z1139,Z1139⟩,⟨Z1834,Z6198,Z1834,Z1834⟩,⟨(R u49 Z2579 49),Z7133,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z511,(R (R Z3976 u8 8) u72 72),Z511,Z511⟩,⟨Z1347,Z4925,Z1347,Z1347⟩,⟨(R u103 Z2006 103),Z6458,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u56 Z2846 56),Z7354,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z714,Z4142,Z714,Z714⟩,⟨(R u29 Z1473 29),Z5302,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2212 u44 44),Z6594,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7592,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3527,Z7746,(R u1 Z104 1)⟩,⟨(R u84 Z1031 84),Z4568,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6038,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6882 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z340,Z3759,Z340,Z340⟩,⟨Z1170,(R (R Z4817 u8 8) u72 72),Z1170,Z1170⟩,⟨(R Z1868 u108 108),Z6262,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2617 113),(R (R Z7208 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z544,(R (R Z4002 u8 8) u72 72),Z544,Z544⟩,⟨Z1370,Z5002,Z1370,Z1370⟩,⟨(R u103 Z2026 103),Z6488,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u113 Z2928 113),Z7490,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z776,Z4207,Z776,Z776⟩,⟨(R u93 Z1495 93),Z5525,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2299 45),(R (R Z6630 u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7636 u44 44) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3323,(R (R Z7669 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R Z904 u20 20),Z4336,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1532 93),Z5654,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2328 109),Z6676,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z176,Z3593,(R (R Z7799 u44 44) u108 108),Z176⟩,⟨(R u93 Z1083 93),(R (R Z4740 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1758,Z6106,Z1758,Z1758⟩,⟨(R u113 Z2519 113),(R (R Z7009 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z466,Z3848,Z466,Z466⟩,⟨Z1229,(R (R Z4849 u8 8) u72 72),Z1229,Z1229⟩,⟨Z1937,Z6386,Z1937,Z1937⟩,⟨Z2734,Z7278,Z2734,Z2734⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4028 u8 8) u72 72),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1419,Z5117,Z1419,Z1419⟩,⟨(R u109 Z2122 109),Z6540,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3018,(R (R Z7524 u44 44) u108 108),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3382,Z7694,(R u1 Z39 1)⟩,⟨(R Z957 u20 20),Z4427,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1583 93),Z5974,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2362 109),Z6770,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z244,Z3645,(R (R Z7828 u44 44) u108 108),Z244⟩,⟨Z1121,(R (R Z4762 u8 8) u72 72),Z1121,Z1121⟩,⟨(R u103 Z1808 103),Z6148,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2552 113),Z7089,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z498,Z3880,Z498,Z498⟩,⟨Z1315,(R (R Z4884 u8 8) u72 72),Z1315,Z1315⟩,⟨Z1964,Z6430,Z1964,Z1964⟩,⟨(R u56 Z2796 56),Z7320,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4087,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u84 Z1450 84),Z5238,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2182,Z6572,Z2182,Z2182⟩,⟨Z3051,(R Z7560 u64 64),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,(R Z7726 u64 64),(R u65 Z71 65)⟩,⟨(R u84 Z1019 84),Z4515,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1650,Z6010,Z1650,Z1650⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6847 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3716,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1144,(R (R Z4801 u8 8) u72 72),Z1144,Z1144⟩,⟨Z1845,Z6210,Z1845,Z1845⟩,⟨(R u49 Z2589 49),(R (R Z7153 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z519,(R (R Z3982 u8 8) u72 72),Z519,Z519⟩,⟨Z1353,Z4955,Z1353,Z1353⟩,⟨(R u103 Z2010 103),(R (R Z6466 u44 44) u108 108),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u56 Z2853 56),(R Z7361 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z720 u80 80),Z4152,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5434,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2230,(R (R Z6602 u44 44) u108 108),Z2230,Z2230⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7601,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3538,(R (R Z7751 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R u84 Z1035 84),Z4603,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1712,Z6058,Z1712,Z1712⟩,⟨(R u49 Z2496 49),Z6948,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3767,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1184,(R (R Z4825 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u45 Z1879 45),Z6272,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u56 Z2640 56),Z7228,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z548,(R (R Z4006 u8 8) u72 72),Z548,Z548⟩,⟨Z1382,Z5011,Z1382,Z1382⟩,⟨Z2030,Z6496,Z2030,Z2030⟩,⟨Z2942,Z7496,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z783 16),Z4220,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1499 93),Z5546,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2306 45),(R (R Z6638 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3246,Z7640,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3333,(R Z7677 u64 64),(R u65 Z26 65)⟩,⟨(R u84 Z920 84),Z4370,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1555 29),Z5718,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6696,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u84 Z183 84),Z3614,Z7803,(R u84 Z183 84)⟩,⟨Z1096,(R (R Z4745 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1762,Z6122,Z1762,Z1762⟩,⟨(R u49 Z2523 49),(R (R Z7018 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z476,Z3855,Z476,Z476⟩,⟨Z1254,(R (R Z4854 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1946,Z6402,Z1946,Z1946⟩,⟨(R u56 Z2750 56),(R Z7289 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4045 u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5208,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2144,Z6546,Z2144,Z2144⟩,⟨(R u124 Z3026 124),Z7534,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3403,(R Z7704 u64 64),(R u1 Z43 1)⟩,⟨Z962,Z4450,Z962,Z962⟩,⟨(R u93 Z1593 93),Z5986,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2385 45),(R (R Z6799 u44 44) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z267,Z3653,(R (R (R Z7832 u44 44) u64 64) u108 108),Z267⟩,⟨Z1128,(R (R Z4770 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1819,Z6156,Z1819,Z1819⟩,⟨(R u113 Z2556 113),Z7108,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z502,Z3884,Z502,Z502⟩,⟨Z1322,(R (R Z4897 u8 8) u72 72),Z1322,Z1322⟩,⟨Z1969,Z6438,Z1969,Z1969⟩,⟨(R u103 Z2829 103),Z7338,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4118,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5252,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R Z2186 u108 108),Z6578,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3083 124),Z7576,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3495,Z7736,(R u1 Z90 1)⟩,⟨(R u84 Z1023 84),Z4527,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1656 u80 80),Z6018,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u16 Z2444 16),(R (R Z6863 u44 44) u108 108),(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨(R Z299 u72 72),Z3724,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1148,(R (R Z4806 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1851,Z6242,Z1851,Z1851⟩,⟨(R u113 Z2603 113),Z7158,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z528,(R (R Z3991 u8 8) u72 72),Z528,Z528⟩,⟨Z1357,Z4968,Z1357,Z1357⟩,⟨(R u103 Z2015 103),Z6473,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R Z7378 u44 44) u108 108),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u16 Z729 16),Z4172,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1487 93),Z5464,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2235,Z6610,Z2235,Z2235⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7613 u44 44) u108 108),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3572,Z7763,(R u65 Z128 65)⟩,⟨(R u84 Z1039 84),Z4671,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1729,Z6070,Z1729,Z1729⟩,⟨(R u113 Z2507 113),Z6966,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z406,Z3774,Z406,Z406⟩,⟨Z1195,(R (R Z4829 u8 8) u72 72),Z1195,Z1195⟩,⟨(R u109 Z1905 109),Z6288,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2668 124),(R (R Z7241 u44 44) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z556,(R (R Z4011 u8 8) u72 72),Z556,Z556⟩,⟨Z1396,Z5028,Z1396,Z1396⟩,⟨(R u56 Z2047 56),Z6504,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 Z2964 62),(R (R Z7505 u44 44) u108 108),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u16 Z790 16),Z4236,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1503 29),Z5593,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2315 109),(R (R Z6648 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3261,(R (R Z7645 u44 44) u108 108),Z3261,Z3261⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3309 124),(R Z7651 u64 64),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4318,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1508 29),Z5608,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2320 109),Z6658,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3581,(R (R Z7777 u44 44) u108 108),(R (R Z162 u8 8) u20 20)⟩,⟨(R u29 Z1051 29),Z4706,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1737,Z6080,Z1737,Z1737⟩,⟨(R u113 Z2512 113),(R Z6981 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1200,(R (R Z4838 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1924,Z6362,Z1924,Z1924⟩,⟨(R u49 Z2687 49),(R (R Z7258 u44 44) u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z562,(R (R Z4016 u8 8) u72 72),Z562,Z562⟩,⟨Z1409,Z5063,Z1409,Z1409⟩,⟨(R (R Z2082 u72 72) u120 120),Z6520,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z2986 124),(R (R Z7515 u44 44) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3352,(R Z7684 u64 64),(R u65 Z31 65)⟩,⟨(R u84 Z925 84),Z4394,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1566 29),Z5782,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6741 u44 44) u108 108),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u1 Z201 1),Z3632,(R (R Z7821 u44 44) u108 108),(R u1 Z201 1)⟩,⟨Z1111,(R (R Z4754 u8 8) u72 72),Z1111,Z1111⟩,⟨(R Z1786 u39 39),Z6134,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2529 49),(R Z7035 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z486,Z3873,Z486,Z486⟩,⟨(R u93 Z1292 93),(R (R Z4863 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1951,Z6416,Z1951,Z1951⟩,⟨(R (R Z2782 u120 120) u126 126),Z7311,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z599,Z4055,Z599,Z599⟩,⟨(R u124 Z1443 124),Z5216,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2159 u44 44),Z6556,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3032 124),(R (R Z7549 u44 44) u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3456,(R (R Z7712 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R u84 Z972 84),Z4480,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u16 Z1623 16),Z5996,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2409 109),(R (R Z6822 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z282,Z3672,(R Z7845 u64 64),Z282⟩,⟨Z1136,(R (R Z4775 u8 8) u72 72),Z1136,Z1136⟩,⟨Z1828,Z6186,Z1828,Z1828⟩,⟨(R u49 Z2576 49),(R Z7127 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z508,(R (R Z3973 u8 8) u72 72),Z508,Z508⟩,⟨Z1341,Z4912,Z1341,Z1341⟩,⟨Z1975,Z6452,Z1975,Z1975⟩,⟨(R Z2835 u120 120),Z7347,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u16 Z682 16),Z4136,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5271,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨Z2209,Z6588,Z2209,Z2209⟩,⟨(R u124 Z3093 124),Z7588,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3503,Z7742,(R u1 Z101 1)⟩,⟨(R u84 Z1028 84),Z4553,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6030,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R (R Z6868 u44 44) u64 64) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3739,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1160,(R (R Z4814 u8 8) u72 72),Z1160,Z1160⟩,⟨(R Z1865 u108 108),Z6256,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2614 113),Z7183,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z541,(R (R Z3998 u8 8) u72 72),Z541,Z541⟩,⟨Z1363,Z4982,Z1363,Z1363⟩,⟨(R u103 Z2022 103),Z6481,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u49 Z2895 49),(R Z7391 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z772 u80 80),Z4202,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1492 93),Z5514,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2240 u108 108),Z6620,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3211,Z7618,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3319,Z7662,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4331,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1528 93),Z5638,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2324 109),Z6668,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3587,(R (R (R Z7781 u44 44) u64 64) u108 108),(R (R Z166 u8 8) u20 20)⟩,⟨(R u93 Z1076 93),(R (R Z4737 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1754,Z6090,Z1754,Z1754⟩,⟨(R u113 Z2516 113),Z7001,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z459,Z3830,Z459,Z459⟩,⟨(R u56 Z1210 56),(R (R Z4843 u8 8) u72 72),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1931,(R (R Z6376 u44 44) u108 108),Z1931,Z1931⟩,⟨(R u113 Z2714 113),(R (R Z7273 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4025 u8 8) u72 72),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1413,Z5093,Z1413,Z1413⟩,⟨(R u109 Z2115 109),Z6534,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2999,Z7520,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3372,(R (R Z7690 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z936,Z4418,Z936,Z936⟩,⟨(R u93 Z1580 93),Z5962,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2357 109),Z6759,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3641,(R (R Z7825 u44 44) u108 108),(R u65 Z227 65)⟩,⟨Z1118,(R (R Z4758 u8 8) u72 72),Z1118,Z1118⟩,⟨(R u103 Z1796 103),(R (R Z6142 u44 44) u108 108),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2549 113),Z7084,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z492,Z3877,Z492,Z492⟩,⟨Z1307,(R (R Z4871 u8 8) u72 72),Z1307,Z1307⟩,⟨Z1961,(R (R Z6424 u44 44) u108 108),Z1961,Z1961⟩,⟨(R (R Z2786 u120 120) u126 126),Z7316,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4071,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u84 Z1447 84),Z5226,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2172,Z6564,Z2172,Z2172⟩,⟨Z3037,Z7553,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3465,(R (R (R Z7717 u44 44) u64 64) u108 108),(R u65 Z68 65)⟩,⟨(R u84 Z1016 84),Z4510,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1641,(R (R Z6004 u44 44) u108 108),Z1641,Z1641⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6834,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z292,Z3707,Z292,Z292⟩,⟨Z1140,(R (R Z4783 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1837,Z6202,Z1837,Z1837⟩,⟨(R u49 Z2586 49),(R Z7136 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z512,(R (R Z3978 u8 8) u72 72),Z512,Z512⟩,⟨Z1348,Z4926,Z1348,Z1348⟩,⟨(R u103 Z2007 103),Z6460,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u56 Z2847 56),(R (R Z7355 u44 44) u108 108),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z715,Z4143,Z715,Z715⟩,⟨(R u29 Z1474 29),Z5418,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2213 u44 44),Z6596,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7594,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3528,(R (R Z7748 u44 44) u108 108),(R u65 Z115 65)⟩,⟨(R u84 Z1032 84),Z4588,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6046,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6894 u44 44) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u103 Z341 103),Z3762,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1172,(R (R Z4819 u8 8) u72 72),Z1172,Z1172⟩,⟨(R Z1869 u108 108),(R (R Z6266 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2626,Z7209,Z2626,Z2626⟩⟩,⟨⟨Z545,(R (R Z4003 u8 8) u72 72),Z545,Z545⟩,⟨Z1375,Z5003,Z1375,Z1375⟩,⟨(R u103 Z2027 103),(R Z6489 u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u113 Z2933 113),Z7492,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z778 16),Z4211,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1496 93),Z5531,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2301 45),(R (R Z6632 u44 44) u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7637,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,(R (R Z7670 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R Z905 u20 20),Z4344,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1534 93),Z5656,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2329,Z6680,Z2329,Z2329⟩⟩,⟨⟨(R u84 Z177 84),Z3594,(R (R Z7800 u44 44) u108 108),(R u84 Z177 84)⟩,⟨(R u93 Z1088 93),(R (R Z4741 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1759,Z6114,Z1759,Z1759⟩,⟨(R u113 Z2520 113),Z7011,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z471,Z3850,Z471,Z471⟩,⟨(R u84 Z1232 84),(R (R Z4850 u8 8) u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1940,Z6392,Z1940,Z1940⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z7282 u64 64),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4030 u8 8) u72 72),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1425,Z5138,Z1425,Z1425⟩,⟨(R u109 Z2128 109),(R (R Z6541 u44 44) u108 108),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3019,(R Z7530 u64 64),Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3385,Z7695,(R u1 Z40 1)⟩,⟨(R Z958 u20 20),Z4430,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1590 93),Z5976,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2364 109),(R (R Z6772 u44 44) u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z247,Z3649,(R (R (R Z7829 u44 44) u64 64) u108 108),Z247⟩,⟨Z1122,(R (R Z4763 u8 8) u72 72),Z1122,Z1122⟩,⟨(R u103 Z1809 103),Z6150,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2553 113),Z7091,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z499,Z3881,Z499,Z499⟩,⟨Z1316,(R (R Z4888 u8 8) u72 72),Z1316,Z1316⟩,⟨Z1965,Z6432,Z1965,Z1965⟩,⟨(R Z2813 u39 39),Z7323,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4088,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1451,Z5241,Z1451,Z1451⟩,⟨(R Z2183 u108 108),(R (R Z6573 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3079 124),Z7567,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨Z87,Z3489,(R Z7729 u64 64),Z87⟩,⟨(R u84 Z1020 84),Z4516,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1653 u80 80),Z6012,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6849 u44 44) u108 108),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3718,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1145,(R (R Z4802 u8 8) u72 72),Z1145,Z1145⟩,⟨Z1847,Z6216,Z1847,Z1847⟩,⟨(R u49 Z2590 49),(R (R Z7154 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z522,(R (R Z3983 u8 8) u72 72),Z522,Z522⟩,⟨Z1354,Z4957,Z1354,Z1354⟩,⟨(R u103 Z2011 103),(R (R Z6468 u44 44) u108 108),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u56 Z2856 56),(R (R Z7363 u44 44) u108 108),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z721 u80 80),Z4155,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1484 93),Z5436,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2231,(R (R Z6604 u44 44) u108 108),Z2231,Z2231⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7605 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3540,(R (R Z7752 u44 44) u108 108),(R u65 Z125 65)⟩,⟨(R u84 Z1036 84),Z4619,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1723,Z6062,Z1723,Z1723⟩,⟨(R u49 Z2497 49),(R (R Z6952 u44 44) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3769,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1190,(R (R Z4826 u8 8) u72 72),Z1190,Z1190⟩,⟨(R u45 Z1880 45),Z6276,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7231 u44 44) u108 108),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z550,(R (R Z4007 u8 8) u72 72),Z550,Z550⟩,⟨Z1383,Z5014,Z1383,Z1383⟩,⟨Z2041,Z6498,Z2041,Z2041⟩,⟨Z2946,Z7499,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z784 16),Z4227,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1500,Z5571,Z1500,Z1500⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6640 u44 44) u108 108),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3255,Z7641,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3335,Z7678,(R u65 Z27 65)⟩,⟨(R u84 Z921 84),Z4374,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1556 29),Z5724,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2333 45),(R Z6700 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u84 Z187 84),Z3615,Z7808,(R u84 Z187 84)⟩,⟨Z1101,(R (R Z4746 u8 8) u72 72),Z1101,Z1101⟩,⟨Z1763,Z6126,Z1763,Z1763⟩,⟨(R u49 Z2524 49),(R (R Z7020 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z478,Z3857,Z478,Z478⟩,⟨(R u29 Z1255 29),(R (R Z4858 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1947,Z6408,Z1947,Z1947⟩,⟨(R u62 Z2754 62),(R Z7291 u64 64),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z579,(R (R Z4046 u8 8) u72 72),Z579,Z579⟩,⟨(R (R Z1439 u20 20) u60 60),Z5209,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2153,Z6548,Z2153,Z2153⟩,⟨(R u124 Z3028 124),(R (R Z7539 u44 44) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3417,(R (R Z7705 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u84 Z967 84),Z4466,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1594 93),Z5988,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2386 45),(R Z6805 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z268 u8 8),Z3654,Z7833,(R Z268 u8 8)⟩,⟨Z1132,(R (R Z4771 u8 8) u72 72),Z1132,Z1132⟩,⟨Z1821,Z6164,Z1821,Z1821⟩,⟨(R u113 Z2557 113),(R (R Z7111 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z503,Z3885,Z503,Z503⟩,⟨Z1323,Z4904,Z1323,Z1323⟩,⟨Z1971,Z6440,Z1971,Z1971⟩,⟨(R u103 Z2830 103),Z7341,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4119,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1455 124),Z5257,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2187,Z6580,Z2187,Z2187⟩,⟨(R u124 Z3085 124),(R Z7577 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3496,Z7738,(R u1 Z91 1)⟩,⟨(R u84 Z1024 84),Z4531,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1657 u80 80),Z6020,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6864 u44 44) u108 108),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z300,Z3733,Z300,Z300⟩,⟨Z1149,(R (R Z4807 u8 8) u72 72),Z1149,Z1149⟩,⟨Z1854,Z6244,Z1854,Z1854⟩,⟨(R u113 Z2604 113),Z7163,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z531,(R (R Z3992 u8 8) u72 72),Z531,Z531⟩,⟨Z1358,Z4969,Z1358,Z1358⟩,⟨(R u103 Z2016 103),Z6474,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7380 u44 44) u108 108),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u16 Z733 16),Z4187,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u93 Z1488 93),Z5466,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2236 u108 108),Z6612,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7614 u44 44) u108 108),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3574,(R Z7767 u64 64),(R u65 Z129 65)⟩,⟨(R u84 Z1040 84),Z4672,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1730,Z6072,Z1730,Z1730⟩,⟨(R u113 Z2508 113),(R Z6970 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z429,Z3793,Z429,Z429⟩,⟨Z1196,(R (R Z4831 u8 8) u72 72),Z1196,Z1196⟩,⟨(R u109 Z1906 109),(R Z6290 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7243,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z557,(R (R Z4012 u8 8) u72 72),Z557,Z557⟩,⟨Z1402,Z5041,Z1402,Z1402⟩,⟨(R u103 Z2057 103),(R (R Z6506 u44 44) u108 108),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u62 Z2965 62),Z7507,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u16 Z793 16),Z4250,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5597,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2316 109),(R (R (R Z6650 u44 44) u64 64) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3263,Z7646,Z3263,Z3263⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39820 ok39820)
